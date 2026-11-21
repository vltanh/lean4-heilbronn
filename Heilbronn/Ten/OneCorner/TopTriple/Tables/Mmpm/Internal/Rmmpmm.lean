module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmpmm in the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmpmmStage0 : Stage :=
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
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨6, 0, 1, 2, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .capacity ⟨(0, 7, 9), [6], 8, ((0, 7, 8), false)⟩ true ((mkRat (57994315693) 100000000000)),
    .plucker ⟨7, 0, 1, 6, 8⟩ ((6, 7, 8), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 2, 7) true, ((mkRat (5577356889) 15625000000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.floor (0, 3, 7) true, ((mkRat (40383) 62500))),
    (.floor (0, 3, 9) true, ((mkRat (2616218543) 6250000000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (4784799299) 31250000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (57994315693) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 7, 8) false .box, ((mkRat (314549183877) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (28651098651) 50000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (28651098651) 50000000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [39, 32, 12], ⟨areaIndex (0, 4, 9), false, ((mkRat (269683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [5, 1, 38, 35, 39], ⟨areaIndex (0, 1, 3), true, ((mkRat (513317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [6, 10, 7, 9, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (170739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [27, 18, 29, 16, 44], ⟨areaIndex (1, 3, 9), true, ((mkRat (33211) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [28, 50, 30, 18, 45], ⟨areaIndex (1, 3, 8), true, ((mkRat (67097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [26, 30, 27, 28, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (7983) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 0, 21, 5, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (179523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [27, 8, 32, 5, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (189149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [26, 33, 52, 32, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (33341) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [20, 12, 23, 8, 36], ⟨areaIndex (4, 7, 9), true, ((mkRat (98701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [26, 12, 56, 6, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (4413) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [26, 23, 57, 20, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (101059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [58, 13, 33, 12, 47], ⟨areaIndex (7, 8, 9), true, ((mkRat (100381) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 8 9), [51, 54, 30, 0, 24, 5, 40], ⟨areaIndex (1, 3, 9), true, ((mkRat (142147) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [18, 10, 23, 49, 60, 9, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (32683) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [14, 9, 17, 4, 15, 6, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (26011) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [53, 9, 19, 6, 17, 8, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (77077) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [53, 12, 55, 1, 21, 6, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (13903) 62500))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [63, 12, 31, 6, 55, 9, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (63367) 500000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [5, 23, 55, 1, 7, 20, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (244461) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [52, 23, 33, 18, 30, 20, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (16903) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [1, 67, 23, 5, 12, 53, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (71869) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 67, 12, 63, 10, 26, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (971) 8000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [53, 59, 20, 30, 18, 33, 44], ⟨areaIndex (1, 8, 9), true, ((mkRat (112967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 36, 68], ⟨areaIndex (0, 7, 9), false, ((mkRat (107263) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [26, 5, 38], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [26, 5, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 10, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (2459) 8000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [62, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (63211) 200000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [23, 22, 69], ⟨areaIndex (1, 6, 7), true, ((mkRat (2459) 8000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [23, 70, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (76587) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [36, 76, 9, 61, 48, 73], ⟨areaIndex (0, 3, 6), true, ((mkRat (36467) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 3, true⟩, [36, 23, 74, 68, 34, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (82209) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [36, 23, 74, 68, 0, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (24109) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [36, 23, 74, 68, 5, 53, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (298433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 7, true⟩, [36, 23, 74, 68, 72, 20], ⟨areaIndex (4, 7, 9), true, ((mkRat (52657) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 7, 8, true⟩, [36, 23, 74, 68, 11, 77], ⟨areaIndex (7, 8, 9), true, ((mkRat (7009) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [79, 65, 10, 78, 0, 53, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (25697) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [39, 82, 74, 66, 73, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (318513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 4, true⟩, [71, 69, 10, 9, 72, 66], ⟨areaIndex (0, 4, 6), true, ((mkRat (169117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [42, 28, 77, 51, 34, 36], ⟨areaIndex (0, 1, 8), false, ((mkRat (164381) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 85, 23, 64, 34, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (410281) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [44, 82, 85, 67, 17, 84, 76], ⟨areaIndex (1, 6, 9), true, ((mkRat (33191) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [44, 82, 85, 67, 44], ⟨areaIndex (3, 7, 9), false, ((mkRat (141719) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [90, 83, 30, 28, 17, 76, 89], ⟨areaIndex (1, 6, 8), true, ((mkRat (134693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [90, 83, 30, 28, 26, 67], ⟨areaIndex (3, 4, 8), true, ((mkRat (3401) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [46, 83, 33, 82, 84, 76, 91], ⟨areaIndex (1, 6, 9), true, ((mkRat (28371) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [46, 83, 33, 82, 26, 92], ⟨areaIndex (3, 4, 9), true, ((mkRat (34409) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 72, 3, 73, 37], ⟨areaIndex (0, 2, 7), true, ((mkRat (370319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 9, 73, 86, 39], ⟨areaIndex (0, 3, 6), true, ((mkRat (14523) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [92, 73, 28, 5, 44], ⟨areaIndex (0, 3, 8), true, ((mkRat (46469) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [94, 97, 30, 5, 88], ⟨areaIndex (3, 4, 8), true, ((mkRat (29287) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [94, 0, 21, 5, 80], ⟨areaIndex (1, 3, 4), true, ((mkRat (13089) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [94, 72, 82, 5, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (248251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [98, 100, 33, 5, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (72423) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [85, 33, 30, 82, 81], ⟨areaIndex (7, 8, 9), true, ((mkRat (33019) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [75, 9, 17, 95, 15, 73, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (1797) 12500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [99, 9, 84, 73, 17, 72, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (177313) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [99, 74, 101, 1, 21, 73, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (127753) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [17, 74, 93, 73, 105, 9, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (2659) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [1, 101, 23, 5, 74, 99, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (313439) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 101, 74, 104, 10, 26, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (133891) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [101, 5, 88], ⟨areaIndex (0, 4, 9), true, ((mkRat (272457) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [101, 5, 80], ⟨areaIndex (0, 3, 9), true, ((mkRat (610839) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 10, 108], ⟨areaIndex (0, 7, 9), true, ((mkRat (319891) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [103, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (2061) 6250))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [42, 105, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (68757) 125000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [23, 93, 108], ⟨areaIndex (1, 6, 7), true, ((mkRat (184373) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [44, 98, 28], ⟨areaIndex (4, 7, 8), false, ((mkRat (567979) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [82, 33, 102], ⟨areaIndex (4, 7, 8), true, ((mkRat (33039) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [36, 23, 111, 107, 36], ⟨areaIndex (0, 1, 9), false, ((mkRat (5039) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [36, 23, 111, 107, 0, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (117117) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [36, 23, 111, 107, 5, 99, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (137263) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 7, true⟩, [36, 23, 111, 107, 72, 20], ⟨areaIndex (4, 7, 9), true, ((mkRat (106583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [88, 106, 10, 96, 0, 99, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (21239) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [39, 120, 111, 109, 73, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (164531) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 122, 23, 105, 34, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (410181) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [42, 122, 23, 105, 36, 73], ⟨areaIndex (0, 7, 9), false, ((mkRat (242789) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [44, 116, 28, 98, 5, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (120877) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [44, 120, 122, 101, 17, 121, 114], ⟨areaIndex (1, 6, 9), true, ((mkRat (29569) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [113, 102, 30, 28, 17, 114, 126], ⟨areaIndex (1, 6, 8), true, ((mkRat (74447) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [115, 102, 33, 120, 121, 114, 127], ⟨areaIndex (1, 6, 9), true, ((mkRat (157197) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [23, 107, 111], ⟨areaIndex (0, 1, 7), true, ((mkRat (72633) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [73, 10, 110, 9, 124], ⟨areaIndex (0, 3, 6), true, ((mkRat (128479) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [101, 125, 30, 5, 123], ⟨areaIndex (3, 4, 8), true, ((mkRat (75087) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [101, 0, 21, 5, 118], ⟨areaIndex (1, 3, 4), true, ((mkRat (43397) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [131, 109, 33, 5, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (75077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [21, 111, 23, 109, 117], ⟨areaIndex (4, 7, 9), true, ((mkRat (27331) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [122, 33, 30, 134, 119], ⟨areaIndex (7, 8, 9), true, ((mkRat (14851) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [112, 9, 17, 95, 15, 73, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (2903) 20000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [132, 9, 121, 73, 17, 72, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (45199) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [132, 111, 133, 129, 21, 73, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (54081) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [17, 111, 128, 73, 138, 9, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (185187) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [5, 23, 133, 129, 110, 20, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (35341) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [129, 133, 23, 5, 111, 132, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (66051) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 133, 111, 137, 10, 26, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (68879) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [133, 5, 118], ⟨areaIndex (0, 3, 9), true, ((mkRat (629859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 10, 142], ⟨areaIndex (0, 7, 9), true, ((mkRat (161879) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [136, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (6623) 20000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [42, 138, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (535157) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [23, 128, 142], ⟨areaIndex (1, 6, 7), true, ((mkRat (77591) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [44, 131, 28], ⟨areaIndex (4, 7, 8), false, ((mkRat (7053) 12500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [28, 30, 135], ⟨areaIndex (3, 7, 9), true, ((mkRat (33451) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [134, 33, 135], ⟨areaIndex (4, 7, 8), true, ((mkRat (175417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [36, 23, 144, 141, 36], ⟨areaIndex (0, 1, 9), false, ((mkRat (500033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [36, 23, 144, 141, 0, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (58029) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [36, 23, 144, 141, 5, 132, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (267567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [123, 139, 10, 130, 0, 132, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (21411) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 149, 23, 138, 34, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (51267) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [42, 149, 23, 138, 36, 73], ⟨areaIndex (0, 7, 9), false, ((mkRat (58797) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [44, 150, 28, 131, 5, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (122569) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [146, 135, 30, 28, 17, 147, 128], ⟨areaIndex (1, 6, 8), true, ((mkRat (155413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [148, 135, 33, 134, 154, 147, 158], ⟨areaIndex (1, 6, 9), true, ((mkRat (162723) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [23, 141, 144], ⟨areaIndex (0, 1, 7), true, ((mkRat (747013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [73, 10, 143, 9, 156], ⟨areaIndex (0, 3, 6), true, ((mkRat (269023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [133, 157, 30, 5, 155], ⟨areaIndex (3, 4, 8), true, ((mkRat (76187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [133, 0, 21, 5, 152], ⟨areaIndex (1, 3, 4), true, ((mkRat (55007) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [162, 140, 33, 5, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (152671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [21, 144, 23, 140, 151], ⟨areaIndex (4, 7, 9), true, ((mkRat (56399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [149, 33, 30, 165, 153], ⟨areaIndex (7, 8, 9), true, ((mkRat (155473) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [145, 9, 17, 95, 15, 73, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (145291) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [163, 9, 154, 73, 17, 72, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (181791) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [163, 144, 164, 160, 21, 73, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (277877) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [17, 144, 159, 73, 169, 9, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (95371) 500000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [5, 23, 164, 160, 143, 20, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (145123) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [160, 164, 23, 5, 144, 163, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (33869) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 164, 144, 168, 10, 26, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (139027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [164, 5, 152], ⟨areaIndex (0, 3, 9), true, ((mkRat (159153) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 10, 173], ⟨areaIndex (0, 7, 9), true, ((mkRat (325027) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [167, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (331291) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [42, 169, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (105537) 200000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [23, 159, 173], ⟨areaIndex (1, 6, 7), true, ((mkRat (1579) 4000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [44, 162, 28], ⟨areaIndex (4, 7, 8), false, ((mkRat (14051) 25000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [28, 30, 166], ⟨areaIndex (3, 7, 9), true, ((mkRat (341473) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [165, 33, 166], ⟨areaIndex (4, 7, 8), true, ((mkRat (361271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [36, 23, 175, 172, 36], ⟨areaIndex (0, 1, 9), false, ((mkRat (124691) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [36, 23, 175, 172, 0, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (231421) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [36, 23, 175, 172, 5, 163, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (26507) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [155, 170, 10, 161, 0, 163, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (53701) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 180, 23, 169, 34, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (820227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [42, 180, 23, 169, 36, 73], ⟨areaIndex (0, 7, 9), false, ((mkRat (462753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [44, 181, 28, 162, 5, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (24713) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [177, 166, 30, 28, 17, 178, 159], ⟨areaIndex (1, 6, 8), true, ((mkRat (39617) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [179, 166, 33, 165, 185, 178, 189], ⟨areaIndex (1, 6, 9), true, ((mkRat (165197) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [23, 172, 175], ⟨areaIndex (0, 1, 7), true, ((mkRat (756717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [73, 10, 174, 9, 187], ⟨areaIndex (0, 3, 6), true, ((mkRat (274811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [164, 188, 30, 5, 186], ⟨areaIndex (3, 4, 8), true, ((mkRat (30701) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [164, 0, 21, 5, 183], ⟨areaIndex (1, 3, 4), true, ((mkRat (44239) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [193, 171, 33, 5, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (77193) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [21, 175, 23, 171, 182], ⟨areaIndex (4, 7, 9), true, ((mkRat (28681) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [180, 33, 30, 196, 184], ⟨areaIndex (7, 8, 9), true, ((mkRat (160057) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [176, 9, 17, 95, 15, 73, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (29061) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [194, 9, 185, 73, 17, 72, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (91093) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [194, 175, 195, 191, 21, 73, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (281649) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [17, 175, 190, 73, 200, 9, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (96613) 500000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [5, 23, 195, 191, 174, 20, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (147019) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [191, 195, 23, 5, 175, 194, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (85737) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 195, 175, 199, 10, 26, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (139551) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [195, 5, 183], ⟨areaIndex (0, 3, 9), true, ((mkRat (639717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 10, 204], ⟨areaIndex (0, 7, 9), true, ((mkRat (325551) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [198, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (66261) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [42, 200, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (523913) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [23, 190, 204], ⟨areaIndex (1, 6, 7), true, ((mkRat (99437) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [44, 193, 28], ⟨areaIndex (4, 7, 8), false, ((mkRat (560909) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [28, 30, 197], ⟨areaIndex (3, 7, 9), true, ((mkRat (346057) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [196, 33, 197], ⟨areaIndex (4, 7, 8), true, ((mkRat (367781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [36, 23, 206, 203, 36], ⟨areaIndex (0, 1, 9), false, ((mkRat (1557) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [36, 23, 206, 203, 0, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (115567) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [36, 23, 206, 203, 5, 194, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (264069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [186, 201, 10, 192, 0, 194, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (21507) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 211, 23, 200, 34, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (205051) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [42, 211, 23, 200, 36, 73], ⟨areaIndex (0, 7, 9), false, ((mkRat (57363) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [44, 212, 28, 193, 5, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (248153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [208, 197, 30, 28, 17, 209, 190], ⟨areaIndex (1, 6, 8), true, ((mkRat (159911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [210, 197, 33, 196, 216, 209, 220], ⟨areaIndex (1, 6, 9), true, ((mkRat (33273) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [23, 203, 206], ⟨areaIndex (0, 1, 7), true, ((mkRat (761499) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [196, 202, 206], ⟨areaIndex (0, 4, 7), true, ((mkRat (734313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 223, 3, 73, 37], ⟨areaIndex (0, 2, 7), true, ((mkRat (46331) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [73, 10, 205, 9, 218], ⟨areaIndex (0, 3, 6), true, ((mkRat (138873) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [195, 219, 30, 5, 217], ⟨areaIndex (3, 4, 8), true, ((mkRat (154219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [195, 0, 21, 5, 214], ⟨areaIndex (1, 3, 4), true, ((mkRat (44363) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [226, 202, 33, 5, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (155307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [21, 206, 23, 202, 213], ⟨areaIndex (4, 7, 9), true, ((mkRat (2313) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [211, 33, 30, 229, 215], ⟨areaIndex (7, 8, 9), true, ((mkRat (40651) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [207, 9, 17, 224, 15, 73, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (7267) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [227, 9, 216, 73, 17, 223, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (18271) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [227, 206, 228, 222, 21, 73, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (141789) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [17, 206, 221, 73, 233, 9, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (97203) 500000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [5, 23, 228, 222, 205, 20, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (295961) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [222, 228, 23, 5, 206, 227, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (86281) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 228, 206, 232, 10, 26, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (69953) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [228, 5, 214], ⟨areaIndex (0, 3, 9), true, ((mkRat (160303) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 10, 237], ⟨areaIndex (0, 7, 9), true, ((mkRat (162953) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [231, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (16567) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [42, 233, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (8156) 15625))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [23, 221, 237], ⟨areaIndex (1, 6, 7), true, ((mkRat (399271) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [44, 226, 28], ⟨areaIndex (4, 7, 8), false, ((mkRat (112039) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [28, 30, 230], ⟨areaIndex (3, 7, 9), true, ((mkRat (87151) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [229, 33, 230], ⟨areaIndex (4, 7, 8), true, ((mkRat (185627) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [36, 23, 239, 236, 36], ⟨areaIndex (0, 1, 9), false, ((mkRat (99577) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [36, 23, 239, 236, 0, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (461879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [36, 23, 239, 236, 5, 227, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (5269) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [217, 234, 10, 225, 0, 227, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (21521) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 244, 23, 233, 34, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (25631) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [42, 244, 23, 233, 36, 73], ⟨areaIndex (0, 7, 9), false, ((mkRat (57117) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [44, 245, 28, 226, 5, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (311) 1250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [241, 230, 30, 28, 17, 242, 221], ⟨areaIndex (1, 6, 8), true, ((mkRat (80319) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [243, 230, 33, 229, 249, 242, 253], ⟨areaIndex (1, 6, 9), true, ((mkRat (166973) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [23, 236, 239], ⟨areaIndex (0, 1, 7), true, ((mkRat (76403) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [229, 235, 239], ⟨areaIndex (0, 4, 7), true, ((mkRat (737517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 256, 3, 73, 37], ⟨areaIndex (0, 2, 7), true, ((mkRat (370949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [73, 10, 238, 9, 251], ⟨areaIndex (0, 3, 6), true, ((mkRat (139623) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [228, 252, 30, 5, 250], ⟨areaIndex (3, 4, 8), true, ((mkRat (77311) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [228, 0, 21, 5, 247], ⟨areaIndex (1, 3, 4), true, ((mkRat (222187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [259, 235, 33, 5, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (15579) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [21, 239, 23, 235, 246], ⟨areaIndex (4, 7, 9), true, ((mkRat (58079) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [244, 33, 30, 262, 248], ⟨areaIndex (7, 8, 9), true, ((mkRat (5127) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [240, 9, 17, 257, 15, 73, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (72687) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [260, 9, 249, 73, 17, 256, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (183129) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [260, 239, 261, 255, 21, 73, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (284633) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [17, 239, 254, 73, 266, 9, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (195033) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [5, 23, 261, 255, 238, 20, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (74241) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [255, 261, 23, 5, 239, 260, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (86579) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 261, 239, 265, 10, 26, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (28031) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [261, 5, 247], ⟨areaIndex (0, 3, 9), true, ((mkRat (160521) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 10, 270], ⟨areaIndex (0, 7, 9), true, ((mkRat (65231) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [264, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (165687) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [42, 266, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (520929) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [23, 254, 270], ⟨areaIndex (1, 6, 7), true, ((mkRat (6252) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [44, 259, 28], ⟨areaIndex (4, 7, 8), false, ((mkRat (34987) 62500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [28, 30, 263], ⟨areaIndex (3, 7, 9), true, ((mkRat (21879) 62500))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [262, 33, 263], ⟨areaIndex (4, 7, 8), true, ((mkRat (186611) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [36, 23, 272, 269, 36], ⟨areaIndex (0, 1, 9), false, ((mkRat (124409) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [36, 23, 272, 269, 0, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (230803) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [36, 23, 272, 269, 5, 260, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (131519) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [250, 267, 10, 258, 0, 260, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (1682) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 277, 23, 266, 34, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (410093) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [42, 277, 23, 266, 36, 73], ⟨areaIndex (0, 7, 9), false, ((mkRat (22793) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [44, 278, 28, 259, 5, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (62291) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [274, 263, 30, 28, 17, 275, 254], ⟨areaIndex (1, 6, 8), true, ((mkRat (40259) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [276, 263, 33, 262, 282, 275, 286], ⟨areaIndex (1, 6, 9), true, ((mkRat (41829) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [23, 269, 272], ⟨areaIndex (0, 1, 7), true, ((mkRat (765471) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [262, 268, 272], ⟨areaIndex (0, 4, 7), true, ((mkRat (739277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 289, 3, 73, 37], ⟨areaIndex (0, 2, 7), true, ((mkRat (74223) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [73, 10, 271, 9, 284], ⟨areaIndex (0, 3, 6), true, ((mkRat (280083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [261, 285, 30, 5, 283], ⟨areaIndex (3, 4, 8), true, ((mkRat (154839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [261, 0, 21, 5, 280], ⟨areaIndex (1, 3, 4), true, ((mkRat (13901) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [292, 268, 33, 5, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (78023) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [21, 272, 23, 268, 279], ⟨areaIndex (4, 7, 9), true, ((mkRat (2329) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [277, 33, 30, 295, 281], ⟨areaIndex (7, 8, 9), true, ((mkRat (164941) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [273, 9, 17, 290, 15, 73, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (72697) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [293, 9, 282, 73, 17, 289, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (36673) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [293, 272, 294, 288, 21, 73, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (285237) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [17, 272, 287, 73, 299, 9, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (195393) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [5, 23, 294, 288, 271, 20, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (148761) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [288, 294, 23, 5, 272, 293, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (346997) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 294, 272, 298, 10, 26, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (140303) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 296, 289, 30, 73, 33, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (22689) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [294, 5, 280], ⟨areaIndex (0, 3, 9), true, ((mkRat (642613) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 10, 303], ⟨areaIndex (0, 7, 9), true, ((mkRat (326303) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [297, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (165697) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [42, 299, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (20813) 40000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [23, 287, 303], ⟨areaIndex (1, 6, 7), true, ((mkRat (400619) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [44, 292, 28], ⟨areaIndex (4, 7, 8), false, ((mkRat (22383) 40000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [28, 30, 296], ⟨areaIndex (3, 7, 9), true, ((mkRat (350941) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [295, 33, 296], ⟨areaIndex (4, 7, 8), true, ((mkRat (374391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [36, 23, 306, 302, 36], ⟨areaIndex (0, 1, 9), false, ((mkRat (31093) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [36, 23, 306, 302, 0, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (115361) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [36, 23, 306, 302, 5, 293, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (26279) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [283, 300, 10, 291, 0, 293, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (53837) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 311, 23, 299, 34, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (410091) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [42, 311, 23, 299, 36, 73], ⟨areaIndex (0, 7, 9), false, ((mkRat (113811) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [44, 312, 28, 292, 5, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (249361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [308, 296, 30, 28, 17, 309, 287], ⟨areaIndex (1, 6, 8), true, ((mkRat (10079) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [310, 296, 33, 295, 316, 309, 320], ⟨areaIndex (1, 6, 9), true, ((mkRat (167513) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [23, 302, 306], ⟨areaIndex (0, 1, 7), true, ((mkRat (7663) 10000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [295, 301, 306], ⟨areaIndex (0, 4, 7), true, ((mkRat (29611) 40000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [311, 299, 23], ⟨areaIndex (1, 3, 7), true, ((mkRat (364589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 323, 3, 73, 37], ⟨areaIndex (0, 2, 7), true, ((mkRat (371209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [73, 10, 305, 9, 318], ⟨areaIndex (0, 3, 6), true, ((mkRat (28057) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [11, 10, 304, 9, 318], ⟨areaIndex (0, 6, 8), true, ((mkRat (93159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [294, 319, 30, 5, 317], ⟨areaIndex (3, 4, 8), true, ((mkRat (30991) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [294, 0, 21, 5, 314], ⟨areaIndex (1, 3, 4), true, ((mkRat (44509) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [328, 301, 33, 5, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (78093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [21, 306, 23, 301, 313], ⟨areaIndex (4, 7, 9), true, ((mkRat (116617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [311, 33, 30, 331, 315], ⟨areaIndex (7, 8, 9), true, ((mkRat (82733) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [324, 10, 23, 326, 299, 9, 308], ⟨areaIndex (0, 1, 6), true, ((mkRat (115729) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [307, 9, 17, 325, 15, 73, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (72703) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [329, 9, 316, 73, 17, 323, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (367) 2000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [329, 306, 330, 322, 21, 73, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (285579) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [17, 306, 321, 73, 336, 9, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (489) 2500))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [5, 23, 330, 322, 305, 20, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (3723) 12500))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [322, 330, 23, 5, 306, 329, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (347383) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 330, 306, 335, 10, 26, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (35097) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [330, 5, 314], ⟨areaIndex (0, 3, 9), true, ((mkRat (128583) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 10, 340], ⟨areaIndex (0, 7, 9), true, ((mkRat (81597) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [334, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (165703) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [42, 336, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (519983) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [23, 321, 340], ⟨areaIndex (1, 6, 7), true, ((mkRat (400901) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [44, 328, 28], ⟨areaIndex (4, 7, 8), false, ((mkRat (559459) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [28, 30, 332], ⟨areaIndex (3, 7, 9), true, ((mkRat (175733) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [331, 33, 332], ⟨areaIndex (4, 7, 8), true, ((mkRat (375083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [36, 23, 342, 339, 36], ⟨areaIndex (0, 1, 9), false, ((mkRat (497403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [36, 23, 342, 339, 0, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (461351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [36, 23, 342, 339, 5, 329, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (262649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [87, 320, 327, 333, 338, 21, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (133191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [317, 337, 10, 326, 0, 329, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (107689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 347, 23, 336, 34, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (41009) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [42, 347, 23, 336, 36, 73], ⟨areaIndex (0, 7, 9), false, ((mkRat (90979) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [44, 348, 28, 328, 5, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (124733) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [344, 332, 30, 28, 17, 345, 321], ⟨areaIndex (1, 6, 8), true, ((mkRat (32279) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [346, 332, 33, 331, 353, 345, 357], ⟨areaIndex (1, 6, 9), true, ((mkRat (1341) 8000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [23, 339, 342], ⟨areaIndex (0, 1, 7), true, ((mkRat (766771) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [331, 338, 342], ⟨areaIndex (0, 4, 7), true, ((mkRat (148169) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [347, 336, 23], ⟨areaIndex (1, 3, 7), true, ((mkRat (146009) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 360, 3, 73, 37], ⟨areaIndex (0, 2, 7), true, ((mkRat (185631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [73, 10, 341, 9, 355], ⟨areaIndex (0, 3, 6), true, ((mkRat (280847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [330, 356, 30, 5, 354], ⟨areaIndex (3, 4, 8), true, ((mkRat (77509) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [25, 329, 26, 343, 42], ⟨areaIndex (2, 3, 4), true, ((mkRat (17437) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [330, 0, 21, 5, 350], ⟨areaIndex (1, 3, 4), true, ((mkRat (111309) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [364, 338, 33, 5, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (78133) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [21, 342, 23, 338, 349], ⟨areaIndex (4, 7, 9), true, ((mkRat (14589) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [347, 33, 30, 368, 351], ⟨areaIndex (7, 8, 9), true, ((mkRat (82887) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [361, 10, 23, 363, 336, 9, 344], ⟨areaIndex (0, 1, 6), true, ((mkRat (57969) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [26, 10, 368, 363, 367, 9, 344], ⟨areaIndex (0, 4, 6), true, ((mkRat (53777) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [343, 9, 17, 362, 15, 73, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (36353) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [366, 9, 353, 73, 17, 360, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (183577) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [366, 342, 367, 359, 21, 73, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (142887) 500000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [5, 23, 367, 359, 341, 20, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (149011) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [359, 367, 23, 5, 342, 366, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (347603) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 367, 342, 373, 10, 26, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (140437) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [17, 363, 370], ⟨areaIndex (0, 1, 3), true, ((mkRat (605723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 376, 342], ⟨areaIndex (0, 1, 7), true, ((mkRat (766991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [367, 5, 350], ⟨areaIndex (0, 3, 9), true, ((mkRat (40193) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 10, 377], ⟨areaIndex (0, 7, 9), true, ((mkRat (326437) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [372, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (82853) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [347, 374, 23], ⟨areaIndex (1, 3, 7), true, ((mkRat (2282) 3125))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [23, 358, 377], ⟨areaIndex (1, 6, 7), true, ((mkRat (200531) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [28, 30, 369], ⟨areaIndex (3, 7, 9), true, ((mkRat (175887) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [368, 352, 377], ⟨areaIndex (4, 6, 7), true, ((mkRat (19517) 50000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [368, 33, 369], ⟨areaIndex (4, 7, 8), true, ((mkRat (187743) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 1, false⟩, [36, 384, 9, 370, 36], ⟨areaIndex (0, 1, 6), false, ((mkRat (422729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 4, false⟩, [36, 384, 9, 370, 0, 39], ⟨areaIndex (0, 4, 6), false, ((mkRat (205397) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 3, 7, false⟩, [36, 384, 9, 370, 73, 383], ⟨areaIndex (3, 6, 7), true, ((mkRat (393777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [36, 23, 381, 376, 0, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (461297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [36, 23, 381, 376, 5, 366, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (32821) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [37, 373, 371, 363, 2, 3], ⟨areaIndex (0, 2, 6), true, ((mkRat (27227) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 385, 23, 374, 34, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (820179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [44, 387, 28, 364, 5, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (249523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 4, false⟩, [44, 387, 28, 364, 44], ⟨areaIndex (3, 4, 8), false, ((mkRat (21183) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 378 (0, 1, 3) false, [((mkRat (-605723) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 379 (0, 1, 7) false, [((mkRat (-766991) 1000000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 365 (2, 3, 4) true, [((mkRat (45063) 62500), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 382 (1, 2, 3) true, [((mkRat (-82853) 250000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 393 (0, 2, 6) true, [((mkRat (-27227) 200000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 390 (3, 6, 7) false, [((mkRat (-393777) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 386 (4, 6, 7) true, [((mkRat (-19517) 50000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 370 (0, 1, 6) false, [((mkRat (-57969) 250000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 388 (0, 1, 6) false, [((mkRat (422729) 1000000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 387 (4, 7, 8) false, [((mkRat (-187743) 500000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 364 (3, 4, 8) false, [((mkRat (-577509) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 385 (3, 7, 9) true, [((mkRat (-175887) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 368 (4, 7, 9) false, [((mkRat (-14589) 125000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 367 (3, 4, 9) false, [((mkRat (-578133) 500000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 10 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 380 (0, 3, 9) true, [((mkRat (-40193) 62500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 389 (0, 4, 6) false, [((mkRat (205397) 500000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 384 (1, 6, 7) true, [((mkRat (-200531) 500000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (999) 2000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 395, (mkRat (249523) 1000000)⟩, ⟨.record 30, (mkRat (93) 1000)⟩, ⟨.record 33, (mkRat (93) 1000)⟩, ⟨.record 5, (mkRat (37926928039) 40000000000)⟩, ⟨.record 394, (mkRat (820179) 1000000)⟩, ⟨.record 375, (mkRat (149011) 500000)⟩, ⟨.record 392, (mkRat (32821) 125000)⟩⟩, false, ⟨.record 391, (mkRat (461297) 1000000)⟩⟩, [((mkRat (-35889747639) 40000000000), []), ((mkRat (35889747639) 40000000000), [2, 3]), ((mkRat (-54341627639) 40000000000), [2, 12]), ((mkRat (54341627639) 40000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (5459) 10000)), ⟨.record 30, (mkRat (93) 1000)⟩, ⟨.record 33, (mkRat (93) 1000)⟩, ⟨.record 375, (mkRat (149011) 500000)⟩, ⟨.record 395, (mkRat (249523) 1000000)⟩, ⟨.record 396, (mkRat (21183) 62500)⟩, ⟨.record 5, (mkRat (37926928039) 40000000000)⟩, ⟨.record 40, (mkRat (42987801349) 50000000000)⟩⟩, false, ⟨.record 37, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-284811932799) 200000000000), []), ((mkRat (284811932799) 200000000000), [2, 3]), ((mkRat (-247427583039) 250000000000), [2, 10]), ((mkRat (-284811932799) 200000000000), [3, 11]), ((mkRat (284811932799) 200000000000), [10]), ((mkRat (247427583039) 250000000000), [11])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 26 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 20 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 28 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩],
    [⟨0, 0, true, ((mkRat (605723) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (766991) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (56477) 62500))⟩,
    ⟨3, 1, false, ((mkRat (5309) 6250))⟩,
    ⟨4, 7, true, ((mkRat (20033) 125000))⟩,
    ⟨5, 6, false, ((mkRat (56177) 100000))⟩,
    ⟨6, 7, false, ((mkRat (113119) 200000))⟩,
    ⟨7, 6, true, ((mkRat (252921) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (551153) 1000000))⟩,
    ⟨9, 11, false, ((mkRat (291063) 500000))⟩,
    ⟨10, 10, true, ((mkRat (691829) 1000000))⟩,
    ⟨10, 11, true, ((mkRat (377449) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (121703) 200000))⟩,
    ⟨12, 13, false, ((mkRat (870113) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (405231) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (666829) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (540861) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (156999) 500000))⟩,
    ⟨15, 6, true, ((mkRat (126559) 500000))⟩,
    ⟨16, 13, true, ((mkRat (684193) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (107911) 200000))⟩,
    ⟨18, 7, false, ((mkRat (897) 1600))⟩,
    ⟨19, 13, true, ((mkRat (6863) 10000))⟩,
    ⟨20, 10, true, ((mkRat (138609) 200000))⟩,
    ⟨21, 2, true, ((mkRat (109483) 1000000))⟩,
    ⟨22, 3, false, ((mkRat (110339) 500000))⟩,
    ⟨22, 8, true, ((mkRat (22019) 25000))⟩,
    ⟨22, 9, true, ((mkRat (220457) 250000))⟩,
    ⟨23, 0, false, ((mkRat (57133) 62500))⟩,
    ⟨7, 6, true, ((mkRat (126829) 500000))⟩,
    ⟨24, 10, false, ((mkRat (895567) 1000000))⟩,
    ⟨10, 10, true, ((mkRat (697163) 1000000))⟩,
    ⟨10, 11, true, ((mkRat (192749) 500000))⟩,
    ⟨11, 12, false, ((mkRat (302489) 500000))⟩,
    ⟨13, 12, true, ((mkRat (50997) 125000))⟩,
    ⟨14, 6, false, ((mkRat (530291) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (158341) 500000))⟩,
    ⟨15, 6, true, ((mkRat (255367) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (343877) 500000))⟩,
    ⟨18, 7, false, ((mkRat (139651) 250000))⟩,
    ⟨19, 13, true, ((mkRat (172289) 250000))⟩,
    ⟨25, 3, true, ((mkRat (12717) 125000))⟩,
    ⟨3, 1, false, ((mkRat (169771) 200000))⟩,
    ⟨22, 2, false, ((mkRat (227399) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (440529) 500000))⟩,
    ⟨22, 9, true, ((mkRat (220521) 250000))⟩,
    ⟨23, 0, false, ((mkRat (114257) 125000))⟩,
    ⟨9, 11, false, ((mkRat (145497) 250000))⟩,
    ⟨10, 10, true, ((mkRat (34873) 50000))⟩,
    ⟨10, 11, true, ((mkRat (38559) 100000))⟩,
    ⟨12, 13, false, ((mkRat (87007) 100000))⟩,
    ⟨13, 12, true, ((mkRat (204137) 500000))⟩,
    ⟨14, 6, false, ((mkRat (263923) 500000))⟩,
    ⟨14, 7, true, ((mkRat (63651) 200000))⟩,
    ⟨15, 6, true, ((mkRat (128113) 500000))⟩,
    ⟨18, 7, false, ((mkRat (13959) 25000))⟩,
    ⟨19, 13, true, ((mkRat (689189) 1000000))⟩],
    [((mkRat (766991) 1000000), (mkRat (114257) 125000)), ((mkRat (6383) 15625), (mkRat (169771) 200000)), ((mkRat (109483) 1000000), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (110339) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (128113) 500000), (mkRat (263923) 500000)), ((mkRat (63651) 200000), (mkRat (13959) 25000)), ((mkRat (440529) 500000), 1), ((mkRat (220521) 250000), 1), ((mkRat (34873) 50000), (mkRat (895567) 1000000)), ((mkRat (38559) 100000), (mkRat (145497) 250000)), ((mkRat (204137) 500000), (mkRat (302489) 500000)), ((mkRat (689189) 1000000), (mkRat (87007) 100000))]⟩⟩

def mmpm_node_rmmpmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-99111673723) 500000000000)),
    .box (0, 3, 8) true ((mkRat (-181938959767) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-275808803889) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-1662602899) 12500000000)),
    .box (0, 4, 8) false ((mkRat (-71128506517) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-10813434627) 50000000000)),
    .box (0, 7, 8) false ((mkRat (-415378833) 12500000000)),
    .box (0, 7, 9) true ((mkRat (-1118740981) 500000000000)),
    .box (0, 8, 9) true ((mkRat (-32147955919) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-18892649133) 100000000000)),
    .box (1, 2, 9) true ((mkRat (-182305822059) 1000000000000)),
    .box (1, 3, 8) true ((mkRat (2477510439) 50000000000)),
    .box (1, 3, 9) true ((mkRat (-27738600009) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-26663228827) 125000000000)),
    .box (1, 6, 8) true ((mkRat (27904607493) 500000000000)),
    .box (1, 6, 9) true ((mkRat (-13263141111) 500000000000)),
    .box (1, 7, 8) false ((mkRat (-121635568477) 500000000000)),
    .box (1, 8, 9) true ((mkRat (65808733957) 1000000000000)),
    .box (2, 4, 8) false ((mkRat (-9082376943) 100000000000)),
    .box (2, 4, 9) false ((mkRat (7648321547) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-3105612723) 100000000000)),
    .box (2, 6, 8) false ((mkRat (-5627047437) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-64603752597) 500000000000)),
    .box (2, 8, 9) true ((mkRat (1884385761) 50000000000)),
    .box (3, 6, 8) false ((mkRat (12719213763) 500000000000)),
    .box (3, 6, 9) false ((mkRat (-4049157511) 500000000000)),
    .box (4, 6, 8) true ((mkRat (-64465113) 50000000000)),
    .box (4, 6, 9) true ((mkRat (197207747) 15625000000)),
    .box (6, 7, 8) false ((mkRat (7222324719) 250000000000)),
    .box (6, 7, 9) true ((mkRat (1129323243) 15625000000)),
    .box (6, 8, 9) true ((mkRat (-765987783) 500000000000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (766991) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (98261517983) 500000000000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (156571241767) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 2, 7) true, ((mkRat (1407585543) 3906250000))),
    (.floor (0, 3, 4) true, ((mkRat (474909021739) 500000000000))),
    (.floor (0, 3, 7) true, ((mkRat (130937) 200000))),
    (.floor (0, 3, 9) true, ((mkRat (275808803889) 500000000000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (19475217069) 125000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (114257) 125000))),
    (.cap (0, 1, 7) false .box, ((mkRat (114257) 125000))),
    (.cap (0, 3, 4) true .box, ((mkRat (123607704689) 125000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (451769563493) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (28445634443) 31250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (10704232697) 12500000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (66857833487) 125000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (47263318803) 125000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (890517) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (99989920311) 125000000000))),
    (.cap (3, 4, 9) false .box, ((mkRat (165717057297) 500000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (263471031171) 500000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (6898779803) 12500000000)))], #[⟨.relation (.fan (0, 1, 7) 9), [32, 24, 4], ⟨areaIndex (0, 7, 9), false, ((mkRat (253957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [9, 13, 10, 12, 44], ⟨areaIndex (0, 3, 6), true, ((mkRat (55219) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [26, 0, 18, 10, 33], ⟨areaIndex (1, 3, 9), true, ((mkRat (39761) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [27, 46, 28, 20, 42], ⟨areaIndex (1, 3, 8), true, ((mkRat (150553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 28, 26, 27, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (138897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 1, 23, 8, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (181321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 1, 23, 8, 38], ⟨areaIndex (0, 4, 9), true, ((mkRat (128247) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [48, 50, 30, 8, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (28951) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [22, 15, 24, 11, 32], ⟨areaIndex (4, 7, 9), true, ((mkRat (98997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [25, 15, 52, 9, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (70979) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [25, 24, 53, 22, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (102127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [53, 30, 28, 54, 41], ⟨areaIndex (7, 8, 9), true, ((mkRat (108323) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [25, 13, 54, 45, 51, 12, 42], ⟨areaIndex (0, 4, 6), true, ((mkRat (190839) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [16, 12, 19, 7, 17, 9, 32], ⟨areaIndex (2, 3, 6), true, ((mkRat (131659) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [49, 12, 21, 9, 19, 11, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (155669) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [49, 15, 51, 3, 23, 9, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (58207) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [58, 15, 29, 9, 51, 12, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (129391) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [51, 2, 50, 19, 10, 21, 33], ⟨areaIndex (1, 6, 9), true, ((mkRat (104769) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [8, 24, 51, 3, 10, 22, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (269611) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [12, 51, 15, 58, 13, 25, 33], ⟨areaIndex (6, 7, 9), true, ((mkRat (122803) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [49, 55, 22, 28, 20, 30, 40], ⟨areaIndex (1, 8, 9), true, ((mkRat (116051) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [25, 8, 34], ⟨areaIndex (0, 4, 7), true, ((mkRat (370139) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [25, 8, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (733557) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (308803) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [57, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (317659) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 61, 63], ⟨areaIndex (1, 6, 7), true, ((mkRat (80143) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [24, 64, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (158687) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [54, 29, 63], ⟨areaIndex (4, 6, 7), true, ((mkRat (31793) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [32, 69, 12, 2, 0, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (29469) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 3, true⟩, [32, 24, 67, 4, 31, 34], ⟨areaIndex (0, 3, 9), false, ((mkRat (408727) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [32, 24, 67, 4, 1, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (478707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [32, 24, 67, 4, 8, 49, 40], ⟨areaIndex (3, 4, 9), false, ((mkRat (145197) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 7, true⟩, [32, 24, 67, 4, 65, 22], ⟨areaIndex (4, 7, 9), true, ((mkRat (53369) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 7, 8, true⟩, [32, 24, 67, 4, 14, 70], ⟨areaIndex (7, 8, 9), true, ((mkRat (116683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [73, 60, 13, 72, 1, 49, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (12881) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 71, 12, 56, 8, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (125417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [35, 76, 67, 62, 66, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (160727) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [39, 27, 70, 47, 31, 32], ⟨areaIndex (0, 1, 8), false, ((mkRat (409299) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [39, 80, 24, 59, 31, 34], ⟨areaIndex (0, 3, 9), false, ((mkRat (815849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [40, 76, 80, 51, 19, 78, 69], ⟨areaIndex (1, 6, 9), true, ((mkRat (138219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [42, 77, 28, 27, 19, 69, 83], ⟨areaIndex (1, 6, 8), true, ((mkRat (17643) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [42, 77, 28, 27, 25, 51], ⟨areaIndex (3, 4, 8), true, ((mkRat (148031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [43, 77, 30, 76, 78, 69, 84], ⟨areaIndex (1, 6, 9), true, ((mkRat (14707) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [43, 77, 30, 76, 25, 85], ⟨areaIndex (3, 4, 9), true, ((mkRat (145573) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [24, 4, 67], ⟨areaIndex (0, 1, 7), true, ((mkRat (142989) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 65, 6, 66, 33], ⟨areaIndex (0, 2, 7), true, ((mkRat (372663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [85, 66, 27, 8, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (246177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [87, 90, 28, 8, 82], ⟨areaIndex (3, 4, 8), true, ((mkRat (152197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [87, 1, 23, 8, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (42561) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [91, 62, 30, 8, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (151069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [80, 30, 28, 76, 75], ⟨areaIndex (7, 8, 9), true, ((mkRat (13713) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [68, 12, 19, 89, 17, 66, 32], ⟨areaIndex (2, 3, 6), true, ((mkRat (144871) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [92, 12, 78, 66, 19, 65, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (179669) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [92, 67, 93, 88, 23, 66, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (265793) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [19, 67, 86, 66, 97, 12, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (176489) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [88, 93, 24, 8, 67, 92, 40], ⟨areaIndex (0, 1, 9), true, ((mkRat (819) 2500))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [12, 93, 67, 96, 13, 25, 33], ⟨areaIndex (6, 7, 9), true, ((mkRat (135583) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 76, 66, 23, 88, 93, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (9057) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [93, 8, 74], ⟨areaIndex (0, 3, 9), true, ((mkRat (31109) 50000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 100], ⟨areaIndex (0, 7, 9), true, ((mkRat (321583) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [95, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (330871) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 86, 100], ⟨areaIndex (1, 6, 7), true, ((mkRat (375653) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [76, 30, 94], ⟨areaIndex (4, 7, 8), true, ((mkRat (84217) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [32, 24, 103, 99, 32], ⟨areaIndex (0, 1, 9), false, ((mkRat (499473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [32, 24, 103, 99, 1, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (11617) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [32, 24, 103, 99, 8, 92, 40], ⟨areaIndex (3, 4, 9), false, ((mkRat (132799) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 7, true⟩, [32, 24, 103, 99, 65, 22], ⟨areaIndex (4, 7, 9), true, ((mkRat (54019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [82, 98, 13, 79, 1, 92, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (3333) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [35, 110, 103, 101, 66, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (166123) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [39, 112, 24, 97, 31, 34], ⟨areaIndex (0, 3, 9), false, ((mkRat (815459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [39, 112, 24, 97, 32, 66], ⟨areaIndex (0, 7, 9), false, ((mkRat (469171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [40, 106, 27, 91, 8, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (124999) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [40, 110, 112, 93, 19, 111, 105], ⟨areaIndex (1, 6, 9), true, ((mkRat (38013) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [42, 94, 28, 27, 19, 105, 116], ⟨areaIndex (1, 6, 8), true, ((mkRat (153307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [43, 94, 30, 110, 111, 105, 117], ⟨areaIndex (1, 6, 9), true, ((mkRat (40279) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [24, 99, 103], ⟨areaIndex (0, 1, 7), true, ((mkRat (742183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [66, 13, 102, 12, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (4199) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [93, 115, 28, 8, 113], ⟨areaIndex (3, 4, 8), true, ((mkRat (38659) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [93, 1, 23, 8, 108], ⟨areaIndex (1, 3, 4), true, ((mkRat (220329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [121, 101, 30, 8, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (155487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [23, 103, 24, 101, 107], ⟨areaIndex (4, 7, 9), true, ((mkRat (113841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [112, 30, 28, 124, 109], ⟨areaIndex (7, 8, 9), true, ((mkRat (78099) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [104, 12, 19, 89, 17, 66, 32], ⟨areaIndex (2, 3, 6), true, ((mkRat (29243) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [122, 12, 111, 66, 19, 65, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (18333) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [122, 103, 123, 119, 23, 66, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (139781) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [19, 103, 118, 66, 128, 12, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (190463) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [119, 123, 24, 8, 103, 122, 40], ⟨areaIndex (0, 1, 9), true, ((mkRat (85817) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [12, 123, 103, 127, 13, 25, 33], ⟨areaIndex (6, 7, 9), true, ((mkRat (17439) 125000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 124, 66, 23, 119, 123, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (60849) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [123, 8, 108], ⟨areaIndex (0, 3, 9), true, ((mkRat (41) 64))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 131], ⟨areaIndex (0, 7, 9), true, ((mkRat (40689) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [126, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (66443) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [39, 128, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (103591) 200000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 118, 131], ⟨areaIndex (1, 6, 7), true, ((mkRat (98407) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 125], ⟨areaIndex (3, 7, 9), true, ((mkRat (171099) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [124, 30, 125], ⟨areaIndex (4, 7, 8), true, ((mkRat (363039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [32, 24, 134, 130, 32], ⟨areaIndex (0, 1, 9), false, ((mkRat (61943) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [32, 24, 134, 130, 1, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (28773) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [32, 24, 134, 130, 8, 122, 40], ⟨areaIndex (3, 4, 9), false, ((mkRat (51713) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [113, 129, 13, 120, 1, 122, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (107521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [39, 138, 24, 128, 31, 34], ⟨areaIndex (0, 3, 9), false, ((mkRat (815297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [39, 138, 24, 128, 32, 66], ⟨areaIndex (0, 7, 9), false, ((mkRat (227519) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [40, 139, 27, 121, 8, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (126117) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [136, 125, 28, 27, 19, 137, 118], ⟨areaIndex (1, 6, 8), true, ((mkRat (19901) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [43, 125, 30, 124, 143, 137, 147], ⟨areaIndex (1, 6, 9), true, ((mkRat (166393) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [24, 130, 134], ⟨areaIndex (0, 1, 7), true, ((mkRat (38089) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [124, 132, 134], ⟨areaIndex (0, 4, 7), true, ((mkRat (371799) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 150, 6, 66, 33], ⟨areaIndex (0, 2, 7), true, ((mkRat (14919) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [66, 13, 133, 12, 145], ⟨areaIndex (0, 3, 6), true, ((mkRat (280853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [123, 146, 28, 8, 144], ⟨areaIndex (3, 4, 8), true, ((mkRat (4889) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [123, 1, 23, 8, 141], ⟨areaIndex (1, 3, 4), true, ((mkRat (44657) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [153, 132, 30, 8, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (31747) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [23, 134, 24, 132, 140], ⟨areaIndex (4, 7, 9), true, ((mkRat (29547) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [138, 30, 28, 156, 142], ⟨areaIndex (7, 8, 9), true, ((mkRat (16559) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [135, 12, 19, 151, 17, 66, 32], ⟨areaIndex (2, 3, 6), true, ((mkRat (9149) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [154, 12, 143, 66, 19, 150, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (184663) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [154, 134, 155, 149, 23, 66, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (71909) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [19, 134, 148, 66, 160, 12, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (195919) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [149, 155, 24, 8, 134, 154, 40], ⟨areaIndex (0, 1, 9), true, ((mkRat (70491) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [12, 155, 134, 159, 13, 25, 33], ⟨areaIndex (6, 7, 9), true, ((mkRat (17623) 125000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 156, 66, 23, 149, 155, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (314189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [155, 8, 141], ⟨areaIndex (0, 3, 9), true, ((mkRat (129637) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 163], ⟨areaIndex (0, 7, 9), true, ((mkRat (40873) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [158, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (10387) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [39, 160, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (509881) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 148, 163], ⟨areaIndex (1, 6, 7), true, ((mkRat (400377) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [40, 153, 27], ⟨areaIndex (4, 7, 8), false, ((mkRat (68809) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 157], ⟨areaIndex (3, 7, 9), true, ((mkRat (35159) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [156, 30, 157], ⟨areaIndex (4, 7, 8), true, ((mkRat (188389) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [32, 24, 166, 162, 32], ⟨areaIndex (0, 1, 9), false, ((mkRat (61759) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [32, 24, 166, 162, 1, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (7168) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [32, 24, 166, 162, 8, 154, 40], ⟨areaIndex (3, 4, 9), false, ((mkRat (51173) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [144, 161, 13, 152, 1, 154, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (107861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [39, 171, 24, 160, 31, 34], ⟨areaIndex (0, 3, 9), false, ((mkRat (815201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [39, 171, 24, 160, 32, 66], ⟨areaIndex (0, 7, 9), false, ((mkRat (446751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [40, 172, 27, 153, 8, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (31737) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [168, 157, 28, 27, 19, 169, 148], ⟨areaIndex (1, 6, 8), true, ((mkRat (3249) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [170, 157, 30, 156, 176, 169, 180], ⟨areaIndex (1, 6, 9), true, ((mkRat (169) 1000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [24, 162, 166], ⟨areaIndex (0, 1, 7), true, ((mkRat (772439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [156, 164, 166], ⟨areaIndex (0, 4, 7), true, ((mkRat (759361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 183, 6, 66, 33], ⟨areaIndex (0, 2, 7), true, ((mkRat (187229) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [66, 13, 165, 12, 178], ⟨areaIndex (0, 3, 6), true, ((mkRat (71909) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [155, 179, 28, 8, 177], ⟨areaIndex (3, 4, 8), true, ((mkRat (31559) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [155, 1, 23, 8, 174], ⟨areaIndex (1, 3, 4), true, ((mkRat (22473) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [186, 164, 30, 8, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (80523) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [23, 166, 24, 164, 173], ⟨areaIndex (4, 7, 9), true, ((mkRat (120689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [171, 30, 28, 189, 175], ⟨areaIndex (7, 8, 9), true, ((mkRat (8583) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [167, 12, 19, 184, 17, 66, 32], ⟨areaIndex (2, 3, 6), true, ((mkRat (18319) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [187, 12, 176, 66, 19, 183, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (186687) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [187, 166, 188, 182, 23, 66, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (18271) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [19, 166, 181, 66, 193, 12, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (198639) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [182, 188, 24, 8, 166, 187, 40], ⟨areaIndex (0, 1, 9), true, ((mkRat (89451) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [12, 188, 166, 192, 13, 25, 33], ⟨areaIndex (6, 7, 9), true, ((mkRat (71073) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 189, 66, 23, 182, 188, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (40031) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [188, 8, 174], ⟨areaIndex (0, 3, 9), true, ((mkRat (40757) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 196], ⟨areaIndex (0, 7, 9), true, ((mkRat (164073) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [191, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (41569) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [39, 193, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (505181) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 181, 196], ⟨areaIndex (1, 6, 7), true, ((mkRat (202073) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [40, 186, 27], ⟨areaIndex (4, 7, 8), false, ((mkRat (4393) 8000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 190], ⟨areaIndex (3, 7, 9), true, ((mkRat (17883) 50000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [189, 30, 190], ⟨areaIndex (4, 7, 8), true, ((mkRat (385349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [32, 24, 199, 195, 32], ⟨areaIndex (0, 1, 9), false, ((mkRat (49291) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [32, 24, 199, 195, 1, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (457477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [32, 24, 199, 195, 8, 187, 40], ⟨areaIndex (3, 4, 9), false, ((mkRat (50809) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [177, 194, 13, 185, 1, 187, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (27007) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [39, 204, 24, 193, 31, 34], ⟨areaIndex (0, 3, 9), false, ((mkRat (407573) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [39, 204, 24, 193, 32, 66], ⟨areaIndex (0, 7, 9), false, ((mkRat (441927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [40, 205, 27, 186, 8, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (255131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [201, 190, 28, 27, 19, 202, 181], ⟨areaIndex (1, 6, 8), true, ((mkRat (16427) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [203, 190, 30, 189, 209, 202, 213], ⟨areaIndex (1, 6, 9), true, ((mkRat (170539) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [24, 195, 199], ⟨areaIndex (0, 1, 7), true, ((mkRat (15579) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [189, 197, 199], ⟨areaIndex (0, 4, 7), true, ((mkRat (769083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 216, 6, 66, 33], ⟨areaIndex (0, 2, 7), true, ((mkRat (93843) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [66, 13, 198, 12, 211], ⟨areaIndex (0, 3, 6), true, ((mkRat (145801) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [188, 212, 28, 8, 210], ⟨areaIndex (3, 4, 8), true, ((mkRat (15877) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [188, 1, 23, 8, 207], ⟨areaIndex (1, 3, 4), true, ((mkRat (112913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [219, 197, 30, 8, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (162527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [23, 199, 24, 197, 206], ⟨areaIndex (4, 7, 9), true, ((mkRat (3823) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [204, 30, 28, 222, 208], ⟨areaIndex (7, 8, 9), true, ((mkRat (35143) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [200, 12, 19, 217, 17, 66, 32], ⟨areaIndex (2, 3, 6), true, ((mkRat (73331) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [220, 12, 209, 66, 19, 216, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (93961) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [220, 199, 221, 215, 23, 66, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (295437) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [19, 199, 214, 66, 226, 12, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (50077) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [215, 221, 24, 8, 199, 220, 40], ⟨areaIndex (0, 1, 9), true, ((mkRat (361333) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [12, 221, 199, 225, 13, 25, 33], ⟨areaIndex (6, 7, 9), true, ((mkRat (71457) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 222, 66, 23, 215, 221, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (324139) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [221, 8, 207], ⟨areaIndex (0, 3, 9), true, ((mkRat (163717) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 229], ⟨areaIndex (0, 7, 9), true, ((mkRat (164457) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [224, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (166331) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [39, 226, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (1569) 3125))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 214, 229], ⟨areaIndex (1, 6, 7), true, ((mkRat (406453) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [40, 219, 27], ⟨areaIndex (4, 7, 8), false, ((mkRat (10963) 20000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 223], ⟨areaIndex (3, 7, 9), true, ((mkRat (72343) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [32, 24, 232, 228, 32], ⟨areaIndex (0, 1, 9), false, ((mkRat (246071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [32, 24, 232, 228, 1, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (228317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [32, 24, 232, 228, 8, 220, 40], ⟨areaIndex (3, 4, 9), false, ((mkRat (25279) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [210, 227, 13, 218, 1, 220, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (54077) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [39, 237, 24, 226, 31, 34], ⟨areaIndex (0, 3, 9), false, ((mkRat (815109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [39, 237, 24, 226, 32, 66], ⟨areaIndex (0, 7, 9), false, ((mkRat (54843) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, false⟩, [234, 223, 28, 27, 66, 231], ⟨areaIndex (0, 3, 8), true, ((mkRat (257177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [234, 223, 28, 27, 19, 235, 214], ⟨areaIndex (1, 6, 8), true, ((mkRat (165423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [236, 223, 30, 222, 241, 235, 245], ⟨areaIndex (1, 6, 9), true, ((mkRat (34309) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [24, 228, 232], ⟨areaIndex (0, 1, 7), true, ((mkRat (783247) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [222, 230, 232], ⟨areaIndex (0, 4, 7), true, ((mkRat (775389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 248, 6, 66, 33], ⟨areaIndex (0, 2, 7), true, ((mkRat (75193) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [66, 13, 231, 12, 243], ⟨areaIndex (0, 3, 6), true, ((mkRat (147151) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [221, 244, 28, 8, 242], ⟨areaIndex (3, 4, 8), true, ((mkRat (4989) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [221, 1, 23, 8, 239], ⟨areaIndex (1, 3, 4), true, ((mkRat (14159) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [251, 230, 30, 8, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (163581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [23, 232, 24, 230, 238], ⟨areaIndex (4, 7, 9), true, ((mkRat (123407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [237, 30, 28, 254, 240], ⟨areaIndex (7, 8, 9), true, ((mkRat (178473) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [233, 12, 19, 249, 17, 66, 32], ⟨areaIndex (2, 3, 6), true, ((mkRat (73367) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [252, 12, 241, 66, 19, 248, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (188737) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [252, 232, 253, 247, 23, 66, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (297561) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [19, 232, 246, 66, 258, 12, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (20141) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [247, 253, 24, 8, 232, 252, 40], ⟨areaIndex (0, 1, 9), true, ((mkRat (291) 800))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [12, 253, 232, 257, 13, 25, 33], ⟨areaIndex (6, 7, 9), true, ((mkRat (14343) 100000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 254, 66, 23, 247, 253, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (326773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [253, 8, 239], ⟨areaIndex (0, 3, 9), true, ((mkRat (131353) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 261], ⟨areaIndex (0, 7, 9), true, ((mkRat (32943) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [256, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (166367) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [237, 258, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (188069) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [39, 258, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (124989) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 246, 261], ⟨areaIndex (1, 6, 7), true, ((mkRat (16319) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [40, 251, 27], ⟨areaIndex (4, 7, 8), false, ((mkRat (68409) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 255], ⟨areaIndex (3, 7, 9), true, ((mkRat (364473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [32, 24, 264, 260, 32], ⟨areaIndex (0, 1, 9), false, ((mkRat (245813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [32, 24, 264, 260, 1, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (456067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [32, 24, 264, 260, 8, 252, 40], ⟨areaIndex (3, 4, 9), false, ((mkRat (15747) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [242, 259, 13, 250, 1, 252, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (27059) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [39, 270, 24, 258, 31, 34], ⟨areaIndex (0, 3, 9), false, ((mkRat (203771) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [39, 270, 24, 258, 32, 66], ⟨areaIndex (0, 7, 9), false, ((mkRat (109141) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [267, 255, 28, 27, 266, 258], ⟨areaIndex (1, 3, 8), true, ((mkRat (97643) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [267, 255, 28, 27, 19, 268, 246], ⟨areaIndex (1, 6, 8), true, ((mkRat (166201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [269, 255, 30, 254, 252, 266, 277], ⟨areaIndex (1, 3, 9), true, ((mkRat (300131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [269, 255, 30, 254, 274, 268, 278], ⟨areaIndex (1, 6, 9), true, ((mkRat (86121) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [24, 260, 264], ⟨areaIndex (0, 1, 7), true, ((mkRat (39309) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [254, 262, 264], ⟨areaIndex (0, 4, 7), true, ((mkRat (77961) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [270, 279, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (189401) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [39, 279, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (248693) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 282, 6, 66, 33], ⟨areaIndex (0, 2, 7), true, ((mkRat (188181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [66, 13, 263, 12, 276], ⟨areaIndex (0, 3, 6), true, ((mkRat (18511) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [27, 279, 28, 283, 284], ⟨areaIndex (1, 3, 8), true, ((mkRat (49443) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 28, 253, 27, 284], ⟨areaIndex (3, 4, 8), true, ((mkRat (40087) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [253, 1, 23, 8, 272], ⟨areaIndex (1, 3, 4), true, ((mkRat (227041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [288, 262, 30, 8, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (164339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [23, 264, 24, 262, 271], ⟨areaIndex (4, 7, 9), true, ((mkRat (31033) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [270, 30, 28, 291, 273], ⟨areaIndex (7, 8, 9), true, ((mkRat (2818) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [265, 12, 19, 285, 17, 66, 32], ⟨areaIndex (2, 3, 6), true, ((mkRat (146781) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [289, 12, 274, 66, 19, 282, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (189283) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [19, 264, 280, 66, 279, 12, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (202283) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [281, 290, 24, 8, 264, 289, 40], ⟨areaIndex (0, 1, 9), true, ((mkRat (73089) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [12, 290, 264, 294, 13, 25, 33], ⟨areaIndex (6, 7, 9), true, ((mkRat (71891) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 291, 66, 23, 281, 290, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (65721) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 292, 282, 28, 66, 30, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (390071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [290, 8, 272], ⟨areaIndex (0, 3, 9), true, ((mkRat (65809) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 297], ⟨areaIndex (0, 7, 9), true, ((mkRat (164891) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [276, 299, 292], ⟨areaIndex (0, 7, 8), true, ((mkRat (133859) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [293, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (332781) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 280, 297], ⟨areaIndex (1, 6, 7), true, ((mkRat (6391) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [40, 288, 27], ⟨areaIndex (4, 7, 8), false, ((mkRat (136643) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 292], ⟨areaIndex (3, 7, 9), true, ((mkRat (22897) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [32, 24, 301, 296, 32], ⟨areaIndex (0, 1, 9), false, ((mkRat (245637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [32, 24, 301, 296, 1, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (455681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [32, 24, 301, 296, 8, 289, 40], ⟨areaIndex (3, 4, 9), false, ((mkRat (251377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [275, 295, 13, 286, 1, 289, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (108293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [39, 306, 24, 279, 31, 34], ⟨areaIndex (0, 3, 9), false, ((mkRat (407527) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [39, 306, 24, 279, 32, 66], ⟨areaIndex (0, 7, 9), false, ((mkRat (216963) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [284, 292, 28, 27, 19, 304, 280], ⟨areaIndex (1, 6, 8), true, ((mkRat (33381) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [305, 292, 30, 291, 289, 283, 287], ⟨areaIndex (1, 3, 9), true, ((mkRat (151343) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [305, 292, 30, 291, 310, 304, 313], ⟨areaIndex (1, 6, 9), true, ((mkRat (86387) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [24, 296, 301], ⟨areaIndex (0, 1, 7), true, ((mkRat (788227) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [291, 298, 301], ⟨areaIndex (0, 4, 7), true, ((mkRat (782519) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [306, 314, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (381019) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [39, 314, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (494831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 317, 6, 66, 33], ⟨areaIndex (0, 2, 7), true, ((mkRat (94159) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [66, 13, 300, 12, 312], ⟨areaIndex (0, 3, 6), true, ((mkRat (14913) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [302, 13, 299, 12, 312], ⟨areaIndex (0, 6, 8), true, ((mkRat (112289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [27, 314, 28, 318, 319], ⟨areaIndex (1, 3, 8), true, ((mkRat (200107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 28, 290, 27, 319], ⟨areaIndex (3, 4, 8), true, ((mkRat (80659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [290, 1, 23, 8, 308], ⟨areaIndex (1, 3, 4), true, ((mkRat (56847) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [324, 298, 30, 8, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (33011) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [23, 301, 24, 298, 307], ⟨areaIndex (4, 7, 9), true, ((mkRat (24927) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [306, 30, 28, 327, 309], ⟨areaIndex (7, 8, 9), true, ((mkRat (90823) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [318, 13, 24, 321, 314, 12, 319], ⟨areaIndex (0, 1, 6), true, ((mkRat (256163) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [303, 12, 19, 320, 17, 66, 32], ⟨areaIndex (2, 3, 6), true, ((mkRat (73407) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [325, 12, 310, 66, 19, 317, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (9483) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [19, 301, 315, 66, 314, 12, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (101503) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [316, 326, 24, 8, 301, 325, 40], ⟨areaIndex (0, 1, 9), true, ((mkRat (183407) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [12, 326, 301, 331, 13, 25, 33], ⟨areaIndex (6, 7, 9), true, ((mkRat (72021) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 327, 66, 23, 316, 326, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (6601) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [326, 8, 308], ⟨areaIndex (0, 3, 9), true, ((mkRat (82399) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 334], ⟨areaIndex (0, 7, 9), true, ((mkRat (165021) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [330, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (166407) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 315, 334], ⟨areaIndex (1, 6, 7), true, ((mkRat (51227) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [40, 324, 27], ⟨areaIndex (4, 7, 8), false, ((mkRat (272801) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 328], ⟨areaIndex (3, 7, 9), true, ((mkRat (183823) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [32, 24, 337, 333, 32], ⟨areaIndex (0, 1, 9), false, ((mkRat (245507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [32, 24, 337, 333, 1, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (113849) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 4, false⟩, [32, 24, 337, 333, 8, 325, 40], ⟨areaIndex (3, 4, 9), false, ((mkRat (3137) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [81, 313, 322, 329, 335, 23, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (35333) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [311, 332, 13, 321, 1, 325, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (54167) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 7, true⟩, [39, 341, 24, 314, 32, 66], ⟨areaIndex (0, 7, 9), false, ((mkRat (431303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [319, 328, 28, 27, 19, 339, 315], ⟨areaIndex (1, 6, 8), true, ((mkRat (10471) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [340, 328, 30, 327, 325, 318, 323], ⟨areaIndex (1, 3, 9), true, ((mkRat (76243) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [340, 328, 30, 327, 346, 339, 348], ⟨areaIndex (1, 6, 9), true, ((mkRat (86623) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [24, 333, 337], ⟨areaIndex (0, 1, 7), true, ((mkRat (24683) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [327, 335, 337], ⟨areaIndex (0, 4, 7), true, ((mkRat (784727) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [341, 349, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (382809) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [39, 349, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (98509) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 352, 6, 66, 33], ⟨areaIndex (0, 2, 7), true, ((mkRat (376843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [66, 13, 336, 12, 347], ⟨areaIndex (0, 3, 6), true, ((mkRat (37539) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 28, 326, 27, 354], ⟨areaIndex (3, 4, 8), true, ((mkRat (81101) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [326, 1, 23, 8, 343], ⟨areaIndex (1, 3, 4), true, ((mkRat (56919) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [357, 335, 30, 8, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (165667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [23, 337, 24, 335, 342], ⟨areaIndex (4, 7, 9), true, ((mkRat (3907) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [341, 30, 28, 360, 344], ⟨areaIndex (7, 8, 9), true, ((mkRat (45643) 250000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [353, 13, 24, 356, 349, 12, 354], ⟨areaIndex (0, 1, 6), true, ((mkRat (258847) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [338, 12, 19, 355, 17, 66, 32], ⟨areaIndex (2, 3, 6), true, ((mkRat (73419) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [358, 12, 346, 66, 19, 352, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (189947) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [351, 359, 24, 8, 337, 358, 40], ⟨areaIndex (0, 1, 9), true, ((mkRat (91987) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [12, 359, 337, 364, 13, 25, 33], ⟨areaIndex (6, 7, 9), true, ((mkRat (72123) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [24, 365, 337], ⟨areaIndex (0, 1, 7), true, ((mkRat (79099) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [359, 8, 343], ⟨areaIndex (0, 3, 9), true, ((mkRat (660089) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 366], ⟨areaIndex (0, 7, 9), true, ((mkRat (165123) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [363, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (166419) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 350, 366], ⟨areaIndex (1, 6, 7), true, ((mkRat (102623) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 361], ⟨areaIndex (3, 7, 9), true, ((mkRat (92143) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [360, 345, 366], ⟨areaIndex (4, 6, 7), true, ((mkRat (205301) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [360, 30, 361], ⟨areaIndex (4, 7, 8), true, ((mkRat (100149) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 1, false⟩, [32, 371, 12, 362, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (102641) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [354, 361, 28, 27, 25, 359], ⟨areaIndex (3, 4, 8), true, ((mkRat (81159) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 367 (0, 1, 7) false, [((mkRat (-79099) 100000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 370 (1, 2, 3) true, [((mkRat (-166419) 500000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 25 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 22 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 373 (4, 6, 7) true, [((mkRat (-205301) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 362 (0, 1, 6) false, [((mkRat (-258847) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 375 (0, 1, 6) false, [((mkRat (102641) 250000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 374 (4, 7, 8) false, [((mkRat (-100149) 250000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 376 (3, 4, 8) false, [((mkRat (-581159) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 372 (3, 7, 9) true, [((mkRat (-92143) 250000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 360 (4, 7, 9) false, [((mkRat (-3907) 31250), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 359 (3, 4, 9) false, [((mkRat (-1165667) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 12 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 368 (0, 3, 9) true, [((mkRat (-660089) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 369 (0, 7, 9) true, [((mkRat (-165123) 500000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 27 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩],
    [⟨0, 1, true, ((mkRat (102243) 250000))⟩,
    ⟨0, 2, true, ((mkRat (109559) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (79099) 100000))⟩,
    ⟨2, 1, false, ((mkRat (423223) 500000))⟩,
    ⟨3, 3, false, ((mkRat (220611) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (7049) 8000))⟩,
    ⟨3, 9, true, ((mkRat (11027) 12500))⟩,
    ⟨4, 0, false, ((mkRat (57127) 62500))⟩,
    ⟨5, 7, false, ((mkRat (271447) 500000))⟩,
    ⟨6, 6, true, ((mkRat (35399) 125000))⟩,
    ⟨7, 6, false, ((mkRat (519051) 1000000))⟩,
    ⟨8, 11, false, ((mkRat (277017) 500000))⟩,
    ⟨9, 10, true, ((mkRat (733909) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (49223) 125000))⟩,
    ⟨10, 12, false, ((mkRat (3663) 6250))⟩,
    ⟨11, 13, false, ((mkRat (53801) 62500))⟩,
    ⟨12, 12, true, ((mkRat (428193) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (44019) 62500))⟩,
    ⟨13, 6, false, ((mkRat (63749) 125000))⟩,
    ⟨13, 7, true, ((mkRat (17141) 50000))⟩,
    ⟨14, 13, true, ((mkRat (707001) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (35399) 50000))⟩,
    ⟨0, 2, true, ((mkRat (109871) 1000000))⟩,
    ⟨16, 3, true, ((mkRat (50873) 500000))⟩,
    ⟨3, 3, false, ((mkRat (110169) 500000))⟩,
    ⟨3, 8, true, ((mkRat (13772) 15625))⟩,
    ⟨3, 9, true, ((mkRat (11031) 12500))⟩,
    ⟨4, 0, false, ((mkRat (91393) 100000))⟩,
    ⟨6, 6, true, ((mkRat (35403) 125000))⟩,
    ⟨17, 10, false, ((mkRat (895521) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (91767) 125000))⟩,
    ⟨9, 11, true, ((mkRat (98527) 250000))⟩,
    ⟨10, 12, false, ((mkRat (117187) 200000))⟩,
    ⟨12, 12, true, ((mkRat (107079) 250000))⟩,
    ⟨13, 6, false, ((mkRat (509807) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (342939) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (354113) 500000))⟩,
    ⟨16, 3, true, ((mkRat (50879) 500000))⟩,
    ⟨2, 1, false, ((mkRat (423209) 500000))⟩,
    ⟨3, 2, false, ((mkRat (11369) 50000))⟩,
    ⟨3, 8, true, ((mkRat (44071) 50000))⟩,
    ⟨3, 9, true, ((mkRat (882491) 1000000))⟩,
    ⟨5, 7, false, ((mkRat (542883) 1000000))⟩,
    ⟨8, 11, false, ((mkRat (554023) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (734153) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (214163) 500000))⟩,
    ⟨13, 6, false, ((mkRat (127447) 250000))⟩,
    ⟨15, 13, true, ((mkRat (708239) 1000000))⟩],
    [((mkRat (79099) 100000), (mkRat (91393) 100000)), ((mkRat (102243) 250000), (mkRat (423209) 500000)), ((mkRat (109871) 1000000), (mkRat (11369) 50000)), ((mkRat (50879) 500000), (mkRat (110169) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35403) 125000), (mkRat (127447) 250000)), ((mkRat (342939) 1000000), (mkRat (542883) 1000000)), ((mkRat (44071) 50000), 1), ((mkRat (882491) 1000000), 1), ((mkRat (734153) 1000000), (mkRat (895521) 1000000)), ((mkRat (98527) 250000), (mkRat (554023) 1000000)), ((mkRat (214163) 500000), (mkRat (117187) 200000)), ((mkRat (708239) 1000000), (mkRat (53801) 62500))]⟩⟩

def mmpm_node_rmmpmmStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rmmpmmStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))

def mmpm_node_rmmpmmStage0SignData1 : List SignStep := (mmpm_node_rmmpmmStage0.signs.drop 0).take 8
def mmpm_node_rmmpmmStage0Facts1 : List SFact := mmpm_node_rmmpmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmStage0Facts0
theorem mmpm_node_rmmpmmStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts0 mmpm_node_rmmpmmStage0SignData1 = some mmpm_node_rmmpmmStage0Facts1 := by
  decide +kernel

def mmpm_node_rmmpmmStage0SignData2 : List SignStep := (mmpm_node_rmmpmmStage0.signs.drop 8).take 8
def mmpm_node_rmmpmmStage0Facts2 : List SFact := mmpm_node_rmmpmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmStage0Facts1
theorem mmpm_node_rmmpmmStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts1 mmpm_node_rmmpmmStage0SignData2 = some mmpm_node_rmmpmmStage0Facts2 := by
  decide +kernel

def mmpm_node_rmmpmmStage0SignData3 : List SignStep := (mmpm_node_rmmpmmStage0.signs.drop 16).take 8
def mmpm_node_rmmpmmStage0Facts3 : List SFact := mmpm_node_rmmpmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmStage0Facts2
theorem mmpm_node_rmmpmmStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts2 mmpm_node_rmmpmmStage0SignData3 = some mmpm_node_rmmpmmStage0Facts3 := by
  decide +kernel

def mmpm_node_rmmpmmStage0SignData4 : List SignStep := (mmpm_node_rmmpmmStage0.signs.drop 24).take 7
def mmpm_node_rmmpmmStage0Facts4 : List SFact := mmpm_node_rmmpmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmStage0Facts3
theorem mmpm_node_rmmpmmStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts3 mmpm_node_rmmpmmStage0SignData4 = some mmpm_node_rmmpmmStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts0 mmpm_node_rmmpmmStage0.signs = some mmpm_node_rmmpmmStage0Facts4 := by
  let chunks := mmpm_node_rmmpmmStage0SignData1 ++ (mmpm_node_rmmpmmStage0SignData2 ++ (mmpm_node_rmmpmmStage0SignData3 ++ (mmpm_node_rmmpmmStage0SignData4)))
  have hSteps : chunks = mmpm_node_rmmpmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts0 steps = some mmpm_node_rmmpmmStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmpmmStage0Signs1_checked (replaySigns_compose mmpm_node_rmmpmmStage0Signs2_checked (replaySigns_compose mmpm_node_rmmpmmStage0Signs3_checked (mmpm_node_rmmpmmStage0Signs4_checked))))

theorem mmpm_node_rmmpmmStage0Seeds0_checked :
    (listSlice mmpm_node_rmmpmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Seeds1_checked :
    (listSlice mmpm_node_rmmpmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Seeds2_checked :
    (listSlice mmpm_node_rmmpmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Seeds3_checked :
    (listSlice mmpm_node_rmmpmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Seeds4_checked :
    (listSlice mmpm_node_rmmpmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Seeds5_checked :
    (listSlice mmpm_node_rmmpmmStage0.area.seeds (40,7)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Seeds_checked : mmpm_node_rmmpmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmmStage0Seeds0_checked, mmpm_node_rmmpmmStage0Seeds1_checked, mmpm_node_rmmpmmStage0Seeds2_checked, mmpm_node_rmmpmmStage0Seeds3_checked, mmpm_node_rmmpmmStage0Seeds4_checked, mmpm_node_rmmpmmStage0Seeds5_checked]

def mmpm_node_rmmpmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨27, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (40383) 62500))⟩,
    ⟨39, true, ((mkRat (2616218543) 6250000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (4784799299) 31250000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (916791) 1000000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨17, false, ((mkRat (916791) 1000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨79, false, ((mkRat (57994315693) 100000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨178, false, ((mkRat (314549183877) 500000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨478, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨49, false, ((mkRat (269683) 500000))⟩,
    ⟨13, true, ((mkRat (513317) 1000000))⟩,
    ⟨36, true, ((mkRat (170739) 1000000))⟩,
    ⟨139, true, ((mkRat (33211) 250000))⟩,
    ⟨138, true, ((mkRat (67097) 500000))⟩,
    ⟨348, true, ((mkRat (7983) 62500))⟩,
    ⟨134, true, ((mkRat (179523) 1000000))⟩,
    ⟨49, true, ((mkRat (189149) 1000000))⟩,
    ⟨349, true, ((mkRat (33341) 250000))⟩,
    ⟨479, true, ((mkRat (98701) 1000000))⟩,
    ⟨379, true, ((mkRat (4413) 15625))⟩,
    ⟨479, true, ((mkRat (101059) 1000000))⟩,
    ⟨789, true, ((mkRat (100381) 1000000))⟩,
    ⟨139, true, ((mkRat (142147) 1000000))⟩,
    ⟨16, true, ((mkRat (32683) 200000))⟩,
    ⟨236, true, ((mkRat (26011) 200000))⟩,
    ⟨346, true, ((mkRat (77077) 500000))⟩,
    ⟨139, true, ((mkRat (13903) 62500))⟩,
    ⟨369, true, ((mkRat (63367) 500000))⟩,
    ⟨49, true, ((mkRat (244461) 1000000))⟩,
    ⟨349, true, ((mkRat (16903) 125000))⟩,
    ⟨19, true, ((mkRat (71869) 250000))⟩,
    ⟨679, true, ((mkRat (971) 8000))⟩,
    ⟨189, true, ((mkRat (112967) 1000000))⟩,
    ⟨79, false, ((mkRat (107263) 200000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨79, true, ((mkRat (2459) 8000))⟩,
    ⟨123, true, ((mkRat (63211) 200000))⟩,
    ⟨167, true, ((mkRat (2459) 8000))⟩,
    ⟨178, true, ((mkRat (76587) 250000))⟩,
    ⟨36, true, ((mkRat (36467) 200000))⟩,
    ⟨39, false, ((mkRat (82209) 100000))⟩,
    ⟨49, false, ((mkRat (24109) 50000))⟩,
    ⟨349, false, ((mkRat (298433) 1000000))⟩,
    ⟨479, true, ((mkRat (52657) 500000))⟩,
    ⟨789, true, ((mkRat (7009) 62500))⟩,
    ⟨146, true, ((mkRat (25697) 250000))⟩,
    ⟨379, true, ((mkRat (318513) 1000000))⟩,
    ⟨46, true, ((mkRat (169117) 1000000))⟩,
    ⟨18, false, ((mkRat (164381) 200000))⟩,
    ⟨39, false, ((mkRat (410281) 500000))⟩,
    ⟨169, true, ((mkRat (33191) 250000))⟩,
    ⟨379, false, ((mkRat (141719) 250000))⟩,
    ⟨168, true, ((mkRat (134693) 1000000))⟩,
    ⟨348, true, ((mkRat (3401) 25000))⟩,
    ⟨169, true, ((mkRat (28371) 200000))⟩,
    ⟨349, true, ((mkRat (34409) 250000))⟩,
    ⟨27, true, ((mkRat (370319) 1000000))⟩,
    ⟨36, true, ((mkRat (14523) 62500))⟩,
    ⟨38, true, ((mkRat (46469) 200000))⟩,
    ⟨348, true, ((mkRat (29287) 200000))⟩,
    ⟨134, true, ((mkRat (13089) 62500))⟩,
    ⟨49, true, ((mkRat (248251) 1000000))⟩,
    ⟨349, true, ((mkRat (72423) 500000))⟩,
    ⟨789, true, ((mkRat (33019) 250000))⟩,
    ⟨236, true, ((mkRat (1797) 12500))⟩,
    ⟨346, true, ((mkRat (177313) 1000000))⟩,
    ⟨139, true, ((mkRat (127753) 500000))⟩,
    ⟨369, true, ((mkRat (2659) 15625))⟩,
    ⟨19, true, ((mkRat (313439) 1000000))⟩,
    ⟨679, true, ((mkRat (133891) 1000000))⟩,
    ⟨49, true, ((mkRat (272457) 1000000))⟩,
    ⟨39, true, ((mkRat (610839) 1000000))⟩,
    ⟨79, true, ((mkRat (319891) 1000000))⟩,
    ⟨123, true, ((mkRat (2061) 6250))⟩,
    ⟨379, false, ((mkRat (68757) 125000))⟩,
    ⟨167, true, ((mkRat (184373) 500000))⟩,
    ⟨478, false, ((mkRat (567979) 1000000))⟩,
    ⟨478, true, ((mkRat (33039) 100000))⟩,
    ⟨19, false, ((mkRat (5039) 10000))⟩,
    ⟨49, false, ((mkRat (117117) 250000))⟩,
    ⟨349, false, ((mkRat (137263) 500000))⟩,
    ⟨479, true, ((mkRat (106583) 1000000))⟩,
    ⟨146, true, ((mkRat (21239) 200000))⟩,
    ⟨379, true, ((mkRat (164531) 500000))⟩,
    ⟨39, false, ((mkRat (410181) 500000))⟩,
    ⟨79, false, ((mkRat (242789) 500000))⟩,
    ⟨38, true, ((mkRat (120877) 500000))⟩,
    ⟨169, true, ((mkRat (29569) 200000))⟩,
    ⟨168, true, ((mkRat (74447) 500000))⟩,
    ⟨169, true, ((mkRat (157197) 1000000))⟩,
    ⟨17, true, ((mkRat (72633) 100000))⟩,
    ⟨36, true, ((mkRat (128479) 500000))⟩,
    ⟨348, true, ((mkRat (75087) 500000))⟩,
    ⟨134, true, ((mkRat (43397) 200000))⟩,
    ⟨349, true, ((mkRat (75077) 500000))⟩,
    ⟨479, true, ((mkRat (27331) 250000))⟩,
    ⟨789, true, ((mkRat (14851) 100000))⟩,
    ⟨236, true, ((mkRat (2903) 20000))⟩,
    ⟨346, true, ((mkRat (45199) 250000))⟩,
    ⟨139, true, ((mkRat (54081) 200000))⟩,
    ⟨369, true, ((mkRat (185187) 1000000))⟩,
    ⟨49, true, ((mkRat (35341) 125000))⟩,
    ⟨19, true, ((mkRat (66051) 200000))⟩,
    ⟨679, true, ((mkRat (68879) 500000))⟩,
    ⟨39, true, ((mkRat (629859) 1000000))⟩,
    ⟨79, true, ((mkRat (161879) 500000))⟩,
    ⟨123, true, ((mkRat (6623) 20000))⟩,
    ⟨379, false, ((mkRat (535157) 1000000))⟩,
    ⟨167, true, ((mkRat (77591) 200000))⟩,
    ⟨478, false, ((mkRat (7053) 12500))⟩,
    ⟨379, true, ((mkRat (33451) 100000))⟩,
    ⟨478, true, ((mkRat (175417) 500000))⟩,
    ⟨19, false, ((mkRat (500033) 1000000))⟩,
    ⟨49, false, ((mkRat (58029) 125000))⟩,
    ⟨349, false, ((mkRat (267567) 1000000))⟩,
    ⟨146, true, ((mkRat (21411) 200000))⟩,
    ⟨39, false, ((mkRat (51267) 62500))⟩,
    ⟨79, false, ((mkRat (58797) 125000))⟩,
    ⟨38, true, ((mkRat (122569) 500000))⟩,
    ⟨168, true, ((mkRat (155413) 1000000))⟩,
    ⟨169, true, ((mkRat (162723) 1000000))⟩,
    ⟨17, true, ((mkRat (747013) 1000000))⟩,
    ⟨36, true, ((mkRat (269023) 1000000))⟩,
    ⟨348, true, ((mkRat (76187) 500000))⟩,
    ⟨134, true, ((mkRat (55007) 250000))⟩,
    ⟨349, true, ((mkRat (152671) 1000000))⟩,
    ⟨479, true, ((mkRat (56399) 500000))⟩,
    ⟨789, true, ((mkRat (155473) 1000000))⟩,
    ⟨236, true, ((mkRat (145291) 1000000))⟩,
    ⟨346, true, ((mkRat (181791) 1000000))⟩,
    ⟨139, true, ((mkRat (277877) 1000000))⟩,
    ⟨369, true, ((mkRat (95371) 500000))⟩,
    ⟨49, true, ((mkRat (145123) 500000))⟩,
    ⟨19, true, ((mkRat (33869) 100000))⟩,
    ⟨679, true, ((mkRat (139027) 1000000))⟩,
    ⟨39, true, ((mkRat (159153) 250000))⟩,
    ⟨79, true, ((mkRat (325027) 1000000))⟩,
    ⟨123, true, ((mkRat (331291) 1000000))⟩,
    ⟨379, false, ((mkRat (105537) 200000))⟩,
    ⟨167, true, ((mkRat (1579) 4000))⟩,
    ⟨478, false, ((mkRat (14051) 25000))⟩,
    ⟨379, true, ((mkRat (341473) 1000000))⟩,
    ⟨478, true, ((mkRat (361271) 1000000))⟩,
    ⟨19, false, ((mkRat (124691) 250000))⟩,
    ⟨49, false, ((mkRat (231421) 500000))⟩,
    ⟨349, false, ((mkRat (26507) 100000))⟩,
    ⟨146, true, ((mkRat (53701) 500000))⟩,
    ⟨39, false, ((mkRat (820227) 1000000))⟩,
    ⟨79, false, ((mkRat (462753) 1000000))⟩,
    ⟨38, true, ((mkRat (24713) 100000))⟩,
    ⟨168, true, ((mkRat (39617) 250000))⟩,
    ⟨169, true, ((mkRat (165197) 1000000))⟩,
    ⟨17, true, ((mkRat (756717) 1000000))⟩,
    ⟨36, true, ((mkRat (274811) 1000000))⟩,
    ⟨348, true, ((mkRat (30701) 200000))⟩,
    ⟨134, true, ((mkRat (44239) 200000))⟩,
    ⟨349, true, ((mkRat (77193) 500000))⟩,
    ⟨479, true, ((mkRat (28681) 250000))⟩,
    ⟨789, true, ((mkRat (160057) 1000000))⟩,
    ⟨236, true, ((mkRat (29061) 200000))⟩,
    ⟨346, true, ((mkRat (91093) 500000))⟩,
    ⟨139, true, ((mkRat (281649) 1000000))⟩,
    ⟨369, true, ((mkRat (96613) 500000))⟩,
    ⟨49, true, ((mkRat (147019) 500000))⟩,
    ⟨19, true, ((mkRat (85737) 250000))⟩,
    ⟨679, true, ((mkRat (139551) 1000000))⟩,
    ⟨39, true, ((mkRat (639717) 1000000))⟩,
    ⟨79, true, ((mkRat (325551) 1000000))⟩,
    ⟨123, true, ((mkRat (66261) 200000))⟩,
    ⟨379, false, ((mkRat (523913) 1000000))⟩,
    ⟨167, true, ((mkRat (99437) 250000))⟩,
    ⟨478, false, ((mkRat (560909) 1000000))⟩,
    ⟨379, true, ((mkRat (346057) 1000000))⟩,
    ⟨478, true, ((mkRat (367781) 1000000))⟩,
    ⟨19, false, ((mkRat (1557) 3125))⟩,
    ⟨49, false, ((mkRat (115567) 250000))⟩,
    ⟨349, false, ((mkRat (264069) 1000000))⟩,
    ⟨146, true, ((mkRat (21507) 200000))⟩,
    ⟨39, false, ((mkRat (205051) 250000))⟩,
    ⟨79, false, ((mkRat (57363) 125000))⟩,
    ⟨38, true, ((mkRat (248153) 1000000))⟩,
    ⟨168, true, ((mkRat (159911) 1000000))⟩,
    ⟨169, true, ((mkRat (33273) 200000))⟩,
    ⟨17, true, ((mkRat (761499) 1000000))⟩,
    ⟨47, true, ((mkRat (734313) 1000000))⟩,
    ⟨27, true, ((mkRat (46331) 125000))⟩,
    ⟨36, true, ((mkRat (138873) 500000))⟩,
    ⟨348, true, ((mkRat (154219) 1000000))⟩,
    ⟨134, true, ((mkRat (44363) 200000))⟩,
    ⟨349, true, ((mkRat (155307) 1000000))⟩,
    ⟨479, true, ((mkRat (2313) 20000))⟩,
    ⟨789, true, ((mkRat (40651) 250000))⟩,
    ⟨236, true, ((mkRat (7267) 50000))⟩,
    ⟨346, true, ((mkRat (18271) 100000))⟩,
    ⟨139, true, ((mkRat (141789) 500000))⟩,
    ⟨369, true, ((mkRat (97203) 500000))⟩,
    ⟨49, true, ((mkRat (295961) 1000000))⟩,
    ⟨19, true, ((mkRat (86281) 250000))⟩,
    ⟨679, true, ((mkRat (69953) 500000))⟩,
    ⟨39, true, ((mkRat (160303) 250000))⟩,
    ⟨79, true, ((mkRat (162953) 500000))⟩,
    ⟨123, true, ((mkRat (16567) 50000))⟩,
    ⟨379, false, ((mkRat (8156) 15625))⟩,
    ⟨167, true, ((mkRat (399271) 1000000))⟩,
    ⟨478, false, ((mkRat (112039) 200000))⟩,
    ⟨379, true, ((mkRat (87151) 250000))⟩,
    ⟨478, true, ((mkRat (185627) 500000))⟩,
    ⟨19, false, ((mkRat (99577) 200000))⟩,
    ⟨49, false, ((mkRat (461879) 1000000))⟩,
    ⟨349, false, ((mkRat (5269) 20000))⟩,
    ⟨146, true, ((mkRat (21521) 200000))⟩,
    ⟨39, false, ((mkRat (25631) 31250))⟩,
    ⟨79, false, ((mkRat (57117) 125000))⟩,
    ⟨38, true, ((mkRat (311) 1250))⟩,
    ⟨168, true, ((mkRat (80319) 500000))⟩,
    ⟨169, true, ((mkRat (166973) 1000000))⟩,
    ⟨17, true, ((mkRat (76403) 100000))⟩,
    ⟨47, true, ((mkRat (737517) 1000000))⟩,
    ⟨27, true, ((mkRat (370949) 1000000))⟩,
    ⟨36, true, ((mkRat (139623) 500000))⟩,
    ⟨348, true, ((mkRat (77311) 500000))⟩,
    ⟨134, true, ((mkRat (222187) 1000000))⟩,
    ⟨349, true, ((mkRat (15579) 100000))⟩,
    ⟨479, true, ((mkRat (58079) 500000))⟩,
    ⟨789, true, ((mkRat (5127) 31250))⟩,
    ⟨236, true, ((mkRat (72687) 500000))⟩,
    ⟨346, true, ((mkRat (183129) 1000000))⟩,
    ⟨139, true, ((mkRat (284633) 1000000))⟩,
    ⟨369, true, ((mkRat (195033) 1000000))⟩,
    ⟨49, true, ((mkRat (74241) 250000))⟩,
    ⟨19, true, ((mkRat (86579) 250000))⟩,
    ⟨679, true, ((mkRat (28031) 200000))⟩,
    ⟨39, true, ((mkRat (160521) 250000))⟩,
    ⟨79, true, ((mkRat (65231) 200000))⟩,
    ⟨123, true, ((mkRat (165687) 500000))⟩,
    ⟨379, false, ((mkRat (520929) 1000000))⟩,
    ⟨167, true, ((mkRat (6252) 15625))⟩,
    ⟨478, false, ((mkRat (34987) 62500))⟩,
    ⟨379, true, ((mkRat (21879) 62500))⟩,
    ⟨478, true, ((mkRat (186611) 500000))⟩,
    ⟨19, false, ((mkRat (124409) 250000))⟩,
    ⟨49, false, ((mkRat (230803) 500000))⟩,
    ⟨349, false, ((mkRat (131519) 500000))⟩,
    ⟨146, true, ((mkRat (1682) 15625))⟩,
    ⟨39, false, ((mkRat (410093) 500000))⟩,
    ⟨79, false, ((mkRat (22793) 50000))⟩,
    ⟨38, true, ((mkRat (62291) 250000))⟩,
    ⟨168, true, ((mkRat (40259) 250000))⟩,
    ⟨169, true, ((mkRat (41829) 250000))⟩,
    ⟨17, true, ((mkRat (765471) 1000000))⟩,
    ⟨47, true, ((mkRat (739277) 1000000))⟩,
    ⟨27, true, ((mkRat (74223) 200000))⟩,
    ⟨36, true, ((mkRat (280083) 1000000))⟩,
    ⟨348, true, ((mkRat (154839) 1000000))⟩,
    ⟨134, true, ((mkRat (13901) 62500))⟩,
    ⟨349, true, ((mkRat (78023) 500000))⟩,
    ⟨479, true, ((mkRat (2329) 20000))⟩,
    ⟨789, true, ((mkRat (164941) 1000000))⟩,
    ⟨236, true, ((mkRat (72697) 500000))⟩,
    ⟨346, true, ((mkRat (36673) 200000))⟩,
    ⟨139, true, ((mkRat (285237) 1000000))⟩,
    ⟨369, true, ((mkRat (195393) 1000000))⟩,
    ⟨49, true, ((mkRat (148761) 500000))⟩,
    ⟨19, true, ((mkRat (346997) 1000000))⟩,
    ⟨679, true, ((mkRat (140303) 1000000))⟩,
    ⟨89, true, ((mkRat (22689) 62500))⟩,
    ⟨39, true, ((mkRat (642613) 1000000))⟩,
    ⟨79, true, ((mkRat (326303) 1000000))⟩,
    ⟨123, true, ((mkRat (165697) 500000))⟩,
    ⟨379, false, ((mkRat (20813) 40000))⟩,
    ⟨167, true, ((mkRat (400619) 1000000))⟩,
    ⟨478, false, ((mkRat (22383) 40000))⟩,
    ⟨379, true, ((mkRat (350941) 1000000))⟩,
    ⟨478, true, ((mkRat (374391) 1000000))⟩,
    ⟨19, false, ((mkRat (31093) 62500))⟩,
    ⟨49, false, ((mkRat (115361) 250000))⟩,
    ⟨349, false, ((mkRat (26279) 100000))⟩,
    ⟨146, true, ((mkRat (53837) 500000))⟩,
    ⟨39, false, ((mkRat (410091) 500000))⟩,
    ⟨79, false, ((mkRat (113811) 250000))⟩,
    ⟨38, true, ((mkRat (249361) 1000000))⟩,
    ⟨168, true, ((mkRat (10079) 62500))⟩,
    ⟨169, true, ((mkRat (167513) 1000000))⟩,
    ⟨17, true, ((mkRat (7663) 10000))⟩,
    ⟨47, true, ((mkRat (29611) 40000))⟩,
    ⟨137, true, ((mkRat (364589) 500000))⟩,
    ⟨27, true, ((mkRat (371209) 1000000))⟩,
    ⟨36, true, ((mkRat (28057) 100000))⟩,
    ⟨68, true, ((mkRat (93159) 1000000))⟩,
    ⟨348, true, ((mkRat (30991) 200000))⟩,
    ⟨134, true, ((mkRat (44509) 200000))⟩,
    ⟨349, true, ((mkRat (78093) 500000))⟩,
    ⟨479, true, ((mkRat (116617) 1000000))⟩,
    ⟨789, true, ((mkRat (82733) 500000))⟩,
    ⟨16, true, ((mkRat (115729) 500000))⟩,
    ⟨236, true, ((mkRat (72703) 500000))⟩,
    ⟨346, true, ((mkRat (367) 2000))⟩,
    ⟨139, true, ((mkRat (285579) 1000000))⟩,
    ⟨369, true, ((mkRat (489) 2500))⟩,
    ⟨49, true, ((mkRat (3723) 12500))⟩,
    ⟨19, true, ((mkRat (347383) 1000000))⟩,
    ⟨679, true, ((mkRat (35097) 250000))⟩,
    ⟨39, true, ((mkRat (128583) 200000))⟩,
    ⟨79, true, ((mkRat (81597) 250000))⟩,
    ⟨123, true, ((mkRat (165703) 500000))⟩,
    ⟨379, false, ((mkRat (519983) 1000000))⟩,
    ⟨167, true, ((mkRat (400901) 1000000))⟩,
    ⟨478, false, ((mkRat (559459) 1000000))⟩,
    ⟨379, true, ((mkRat (175733) 500000))⟩,
    ⟨478, true, ((mkRat (375083) 1000000))⟩,
    ⟨19, false, ((mkRat (497403) 1000000))⟩,
    ⟨49, false, ((mkRat (461351) 1000000))⟩,
    ⟨349, false, ((mkRat (262649) 1000000))⟩,
    ⟨469, true, ((mkRat (133191) 1000000))⟩,
    ⟨146, true, ((mkRat (107689) 1000000))⟩,
    ⟨39, false, ((mkRat (41009) 50000))⟩,
    ⟨79, false, ((mkRat (90979) 200000))⟩,
    ⟨38, true, ((mkRat (124733) 500000))⟩,
    ⟨168, true, ((mkRat (32279) 200000))⟩,
    ⟨169, true, ((mkRat (1341) 8000))⟩,
    ⟨17, true, ((mkRat (766771) 1000000))⟩,
    ⟨47, true, ((mkRat (148169) 200000))⟩,
    ⟨137, true, ((mkRat (146009) 200000))⟩,
    ⟨27, true, ((mkRat (185631) 500000))⟩,
    ⟨36, true, ((mkRat (280847) 1000000))⟩,
    ⟨348, true, ((mkRat (77509) 500000))⟩,
    ⟨234, true, ((mkRat (17437) 62500))⟩,
    ⟨134, true, ((mkRat (111309) 500000))⟩,
    ⟨349, true, ((mkRat (78133) 500000))⟩,
    ⟨479, true, ((mkRat (14589) 125000))⟩,
    ⟨789, true, ((mkRat (82887) 500000))⟩,
    ⟨16, true, ((mkRat (57969) 250000))⟩,
    ⟨46, true, ((mkRat (53777) 250000))⟩,
    ⟨236, true, ((mkRat (36353) 250000))⟩,
    ⟨346, true, ((mkRat (183577) 1000000))⟩,
    ⟨139, true, ((mkRat (142887) 500000))⟩,
    ⟨49, true, ((mkRat (149011) 500000))⟩,
    ⟨19, true, ((mkRat (347603) 1000000))⟩,
    ⟨679, true, ((mkRat (140437) 1000000))⟩,
    ⟨13, true, ((mkRat (605723) 1000000))⟩,
    ⟨17, true, ((mkRat (766991) 1000000))⟩,
    ⟨39, true, ((mkRat (40193) 62500))⟩,
    ⟨79, true, ((mkRat (326437) 1000000))⟩,
    ⟨123, true, ((mkRat (82853) 250000))⟩,
    ⟨137, true, ((mkRat (2282) 3125))⟩,
    ⟨167, true, ((mkRat (200531) 500000))⟩,
    ⟨379, true, ((mkRat (175887) 500000))⟩,
    ⟨467, true, ((mkRat (19517) 50000))⟩,
    ⟨478, true, ((mkRat (187743) 500000))⟩,
    ⟨16, false, ((mkRat (422729) 1000000))⟩,
    ⟨46, false, ((mkRat (205397) 500000))⟩,
    ⟨367, true, ((mkRat (393777) 1000000))⟩,
    ⟨49, false, ((mkRat (461297) 1000000))⟩,
    ⟨349, false, ((mkRat (32821) 125000))⟩,
    ⟨26, true, ((mkRat (27227) 200000))⟩,
    ⟨39, false, ((mkRat (820179) 1000000))⟩,
    ⟨38, true, ((mkRat (249523) 1000000))⟩,
    ⟨348, false, ((mkRat (21183) 62500))⟩]
theorem mmpm_node_rmmpmmStage0Records_eq : mmpm_node_rmmpmmStage0Records = mmpm_node_rmmpmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmpmmStage0Area0_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area1_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area2_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area3_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area4_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area5_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area6_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area7_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area8_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area9_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area10_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area11_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area12_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area13_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area14_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area15_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area16_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area17_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area18_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area19_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area20_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area21_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area22_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area23_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area24_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area25_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area26_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area27_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (324,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area28_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (336,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area29_checked :
    mmpm_node_rmmpmmStage0.area.checkSlice .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records (348,2) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Area_checked :
    mmpm_node_rmmpmmStage0.area.check .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmpmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 2)] mmpm_node_rmmpmmStage0Records_eq (by decide +kernel) mmpm_node_rmmpmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmmStage0Area0_checked, mmpm_node_rmmpmmStage0Area1_checked, mmpm_node_rmmpmmStage0Area2_checked, mmpm_node_rmmpmmStage0Area3_checked, mmpm_node_rmmpmmStage0Area4_checked, mmpm_node_rmmpmmStage0Area5_checked, mmpm_node_rmmpmmStage0Area6_checked, mmpm_node_rmmpmmStage0Area7_checked, mmpm_node_rmmpmmStage0Area8_checked, mmpm_node_rmmpmmStage0Area9_checked, mmpm_node_rmmpmmStage0Area10_checked, mmpm_node_rmmpmmStage0Area11_checked, mmpm_node_rmmpmmStage0Area12_checked, mmpm_node_rmmpmmStage0Area13_checked, mmpm_node_rmmpmmStage0Area14_checked, mmpm_node_rmmpmmStage0Area15_checked, mmpm_node_rmmpmmStage0Area16_checked, mmpm_node_rmmpmmStage0Area17_checked, mmpm_node_rmmpmmStage0Area18_checked, mmpm_node_rmmpmmStage0Area19_checked, mmpm_node_rmmpmmStage0Area20_checked, mmpm_node_rmmpmmStage0Area21_checked, mmpm_node_rmmpmmStage0Area22_checked, mmpm_node_rmmpmmStage0Area23_checked, mmpm_node_rmmpmmStage0Area24_checked, mmpm_node_rmmpmmStage0Area25_checked, mmpm_node_rmmpmmStage0Area26_checked, mmpm_node_rmmpmmStage0Area27_checked, mmpm_node_rmmpmmStage0Area28_checked, mmpm_node_rmmpmmStage0Area29_checked]

theorem mmpm_node_rmmpmmStage0Factors0_checked :
    (listSlice mmpm_node_rmmpmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Factors1_checked :
    (listSlice mmpm_node_rmmpmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Factors2_checked :
    (listSlice mmpm_node_rmmpmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Factors3_checked :
    (listSlice mmpm_node_rmmpmmStage0.coordinate.factors (24,2)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Factors_checked : mmpm_node_rmmpmmStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmmStage0Factors0_checked, mmpm_node_rmmpmmStage0Factors1_checked, mmpm_node_rmmpmmStage0Factors2_checked, mmpm_node_rmmpmmStage0Factors3_checked]

def mmpm_node_rmmpmmStage0CutData1 : List Cut := (mmpm_node_rmmpmmStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rmmpmmStage0CutBox1 : Box := [((mkRat (766991) 1000000), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (5309) 6250)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (20033) 125000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmpmmStage0Cut1_checked : fastRefineBox (mmpm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0CutData1 = some mmpm_node_rmmpmmStage0CutBox1 := by
  decide +kernel

def mmpm_node_rmmpmmStage0CutData2 : List Cut := (mmpm_node_rmmpmmStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rmmpmmStage0CutBox2 : Box := [((mkRat (766991) 1000000), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (5309) 6250)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (252921) 1000000), (mkRat (551153) 1000000)), ((mkRat (20033) 125000), (mkRat (113119) 200000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (291063) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmpmmStage0Cut2_checked : fastRefineBox (mmpm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage0CutBox1 mmpm_node_rmmpmmStage0CutData2 = some mmpm_node_rmmpmmStage0CutBox2 := by
  decide +kernel

def mmpm_node_rmmpmmStage0CutData3 : List Cut := (mmpm_node_rmmpmmStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rmmpmmStage0CutBox3 : Box := [((mkRat (766991) 1000000), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (5309) 6250)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (252921) 1000000), (mkRat (551153) 1000000)), ((mkRat (20033) 125000), (mkRat (113119) 200000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (691829) 1000000), (mkRat (448253) 500000)), ((mkRat (377449) 1000000), (mkRat (291063) 500000)), ((mkRat (405231) 1000000), (mkRat (121703) 200000)), ((mkRat (143891) 250000), (mkRat (870113) 1000000))]
theorem mmpm_node_rmmpmmStage0Cut3_checked : fastRefineBox (mmpm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage0CutBox2 mmpm_node_rmmpmmStage0CutData3 = some mmpm_node_rmmpmmStage0CutBox3 := by
  decide +kernel

def mmpm_node_rmmpmmStage0CutData4 : List Cut := (mmpm_node_rmmpmmStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rmmpmmStage0CutBox4 : Box := [((mkRat (766991) 1000000), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (5309) 6250)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (126559) 500000), (mkRat (540861) 1000000)), ((mkRat (156999) 500000), (mkRat (113119) 200000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (691829) 1000000), (mkRat (448253) 500000)), ((mkRat (377449) 1000000), (mkRat (291063) 500000)), ((mkRat (405231) 1000000), (mkRat (121703) 200000)), ((mkRat (684193) 1000000), (mkRat (870113) 1000000))]
theorem mmpm_node_rmmpmmStage0Cut4_checked : fastRefineBox (mmpm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage0CutBox3 mmpm_node_rmmpmmStage0CutData4 = some mmpm_node_rmmpmmStage0CutBox4 := by
  decide +kernel

def mmpm_node_rmmpmmStage0CutData5 : List Cut := (mmpm_node_rmmpmmStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rmmpmmStage0CutBox5 : Box := [((mkRat (766991) 1000000), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (5309) 6250)), ((mkRat (109483) 1000000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (126559) 500000), (mkRat (107911) 200000)), ((mkRat (156999) 500000), (mkRat (897) 1600)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (138609) 200000), (mkRat (448253) 500000)), ((mkRat (377449) 1000000), (mkRat (291063) 500000)), ((mkRat (405231) 1000000), (mkRat (121703) 200000)), ((mkRat (6863) 10000), (mkRat (870113) 1000000))]
theorem mmpm_node_rmmpmmStage0Cut5_checked : fastRefineBox (mmpm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage0CutBox4 mmpm_node_rmmpmmStage0CutData5 = some mmpm_node_rmmpmmStage0CutBox5 := by
  decide +kernel

def mmpm_node_rmmpmmStage0CutData6 : List Cut := (mmpm_node_rmmpmmStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rmmpmmStage0CutBox6 : Box := [((mkRat (766991) 1000000), (mkRat (57133) 62500)), ((mkRat (6383) 15625), (mkRat (5309) 6250)), ((mkRat (109483) 1000000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (110339) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (126829) 500000), (mkRat (107911) 200000)), ((mkRat (156999) 500000), (mkRat (897) 1600)), ((mkRat (22019) 25000), 1), ((mkRat (220457) 250000), 1), ((mkRat (138609) 200000), (mkRat (448253) 500000)), ((mkRat (377449) 1000000), (mkRat (291063) 500000)), ((mkRat (405231) 1000000), (mkRat (121703) 200000)), ((mkRat (6863) 10000), (mkRat (870113) 1000000))]
theorem mmpm_node_rmmpmmStage0Cut6_checked : fastRefineBox (mmpm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage0CutBox5 mmpm_node_rmmpmmStage0CutData6 = some mmpm_node_rmmpmmStage0CutBox6 := by
  decide +kernel

def mmpm_node_rmmpmmStage0CutData7 : List Cut := (mmpm_node_rmmpmmStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rmmpmmStage0CutBox7 : Box := [((mkRat (766991) 1000000), (mkRat (57133) 62500)), ((mkRat (6383) 15625), (mkRat (5309) 6250)), ((mkRat (109483) 1000000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (110339) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (126829) 500000), (mkRat (107911) 200000)), ((mkRat (156999) 500000), (mkRat (897) 1600)), ((mkRat (22019) 25000), 1), ((mkRat (220457) 250000), 1), ((mkRat (697163) 1000000), (mkRat (895567) 1000000)), ((mkRat (192749) 500000), (mkRat (291063) 500000)), ((mkRat (50997) 125000), (mkRat (302489) 500000)), ((mkRat (6863) 10000), (mkRat (870113) 1000000))]
theorem mmpm_node_rmmpmmStage0Cut7_checked : fastRefineBox (mmpm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage0CutBox6 mmpm_node_rmmpmmStage0CutData7 = some mmpm_node_rmmpmmStage0CutBox7 := by
  decide +kernel

def mmpm_node_rmmpmmStage0CutData8 : List Cut := (mmpm_node_rmmpmmStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rmmpmmStage0CutBox8 : Box := [((mkRat (766991) 1000000), (mkRat (57133) 62500)), ((mkRat (6383) 15625), (mkRat (5309) 6250)), ((mkRat (109483) 1000000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (110339) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (255367) 1000000), (mkRat (530291) 1000000)), ((mkRat (158341) 500000), (mkRat (139651) 250000)), ((mkRat (22019) 25000), 1), ((mkRat (220457) 250000), 1), ((mkRat (697163) 1000000), (mkRat (895567) 1000000)), ((mkRat (192749) 500000), (mkRat (291063) 500000)), ((mkRat (50997) 125000), (mkRat (302489) 500000)), ((mkRat (343877) 500000), (mkRat (870113) 1000000))]
theorem mmpm_node_rmmpmmStage0Cut8_checked : fastRefineBox (mmpm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage0CutBox7 mmpm_node_rmmpmmStage0CutData8 = some mmpm_node_rmmpmmStage0CutBox8 := by
  decide +kernel

def mmpm_node_rmmpmmStage0CutData9 : List Cut := (mmpm_node_rmmpmmStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rmmpmmStage0CutBox9 : Box := [((mkRat (766991) 1000000), (mkRat (57133) 62500)), ((mkRat (6383) 15625), (mkRat (169771) 200000)), ((mkRat (109483) 1000000), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (110339) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (255367) 1000000), (mkRat (530291) 1000000)), ((mkRat (158341) 500000), (mkRat (139651) 250000)), ((mkRat (440529) 500000), 1), ((mkRat (220457) 250000), 1), ((mkRat (697163) 1000000), (mkRat (895567) 1000000)), ((mkRat (192749) 500000), (mkRat (291063) 500000)), ((mkRat (50997) 125000), (mkRat (302489) 500000)), ((mkRat (172289) 250000), (mkRat (870113) 1000000))]
theorem mmpm_node_rmmpmmStage0Cut9_checked : fastRefineBox (mmpm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage0CutBox8 mmpm_node_rmmpmmStage0CutData9 = some mmpm_node_rmmpmmStage0CutBox9 := by
  decide +kernel

def mmpm_node_rmmpmmStage0CutData10 : List Cut := (mmpm_node_rmmpmmStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rmmpmmStage0CutBox10 : Box := [((mkRat (766991) 1000000), (mkRat (114257) 125000)), ((mkRat (6383) 15625), (mkRat (169771) 200000)), ((mkRat (109483) 1000000), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (110339) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (255367) 1000000), (mkRat (530291) 1000000)), ((mkRat (158341) 500000), (mkRat (139651) 250000)), ((mkRat (440529) 500000), 1), ((mkRat (220521) 250000), 1), ((mkRat (34873) 50000), (mkRat (895567) 1000000)), ((mkRat (38559) 100000), (mkRat (145497) 250000)), ((mkRat (50997) 125000), (mkRat (302489) 500000)), ((mkRat (172289) 250000), (mkRat (870113) 1000000))]
theorem mmpm_node_rmmpmmStage0Cut10_checked : fastRefineBox (mmpm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage0CutBox9 mmpm_node_rmmpmmStage0CutData10 = some mmpm_node_rmmpmmStage0CutBox10 := by
  decide +kernel

def mmpm_node_rmmpmmStage0CutData11 : List Cut := (mmpm_node_rmmpmmStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rmmpmmStage0CutBox11 : Box := [((mkRat (766991) 1000000), (mkRat (114257) 125000)), ((mkRat (6383) 15625), (mkRat (169771) 200000)), ((mkRat (109483) 1000000), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (110339) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (128113) 500000), (mkRat (263923) 500000)), ((mkRat (63651) 200000), (mkRat (139651) 250000)), ((mkRat (440529) 500000), 1), ((mkRat (220521) 250000), 1), ((mkRat (34873) 50000), (mkRat (895567) 1000000)), ((mkRat (38559) 100000), (mkRat (145497) 250000)), ((mkRat (204137) 500000), (mkRat (302489) 500000)), ((mkRat (172289) 250000), (mkRat (87007) 100000))]
theorem mmpm_node_rmmpmmStage0Cut11_checked : fastRefineBox (mmpm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage0CutBox10 mmpm_node_rmmpmmStage0CutData11 = some mmpm_node_rmmpmmStage0CutBox11 := by
  decide +kernel

def mmpm_node_rmmpmmStage0CutData12 : List Cut := (mmpm_node_rmmpmmStage0.coordinate.updates.drop 55).take 2
def mmpm_node_rmmpmmStage0CutBox12 : Box := [((mkRat (766991) 1000000), (mkRat (114257) 125000)), ((mkRat (6383) 15625), (mkRat (169771) 200000)), ((mkRat (109483) 1000000), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (110339) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (128113) 500000), (mkRat (263923) 500000)), ((mkRat (63651) 200000), (mkRat (13959) 25000)), ((mkRat (440529) 500000), 1), ((mkRat (220521) 250000), 1), ((mkRat (34873) 50000), (mkRat (895567) 1000000)), ((mkRat (38559) 100000), (mkRat (145497) 250000)), ((mkRat (204137) 500000), (mkRat (302489) 500000)), ((mkRat (689189) 1000000), (mkRat (87007) 100000))]
theorem mmpm_node_rmmpmmStage0Cut12_checked : fastRefineBox (mmpm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage0CutBox11 mmpm_node_rmmpmmStage0CutData12 = some mmpm_node_rmmpmmStage0CutBox12 := by
  decide +kernel

theorem mmpm_node_rmmpmmStage0Cuts_checked :
    fastRefineBox (mmpm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0.coordinate.updates = some mmpm_node_rmmpmmStage0.coordinate.final := by
  let chunks := mmpm_node_rmmpmmStage0CutData1 ++ (mmpm_node_rmmpmmStage0CutData2 ++ (mmpm_node_rmmpmmStage0CutData3 ++ (mmpm_node_rmmpmmStage0CutData4 ++ (mmpm_node_rmmpmmStage0CutData5 ++ (mmpm_node_rmmpmmStage0CutData6 ++ (mmpm_node_rmmpmmStage0CutData7 ++ (mmpm_node_rmmpmmStage0CutData8 ++ (mmpm_node_rmmpmmStage0CutData9 ++ (mmpm_node_rmmpmmStage0CutData10 ++ (mmpm_node_rmmpmmStage0CutData11 ++ (mmpm_node_rmmpmmStage0CutData12)))))))))))
  have hUpdates : chunks = mmpm_node_rmmpmmStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmpmmStage0CutBox12 = mmpm_node_rmmpmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage0Input updates = some mmpm_node_rmmpmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmpmmStage0Cut1_checked (fastRefineBox_compose mmpm_node_rmmpmmStage0Cut2_checked (fastRefineBox_compose mmpm_node_rmmpmmStage0Cut3_checked (fastRefineBox_compose mmpm_node_rmmpmmStage0Cut4_checked (fastRefineBox_compose mmpm_node_rmmpmmStage0Cut5_checked (fastRefineBox_compose mmpm_node_rmmpmmStage0Cut6_checked (fastRefineBox_compose mmpm_node_rmmpmmStage0Cut7_checked (fastRefineBox_compose mmpm_node_rmmpmmStage0Cut8_checked (fastRefineBox_compose mmpm_node_rmmpmmStage0Cut9_checked (fastRefineBox_compose mmpm_node_rmmpmmStage0Cut10_checked (fastRefineBox_compose mmpm_node_rmmpmmStage0Cut11_checked (mmpm_node_rmmpmmStage0Cut12_checked)))))))))))))

theorem mmpm_node_rmmpmmStage0Coordinate_checked :
    mmpm_node_rmmpmmStage0.coordinate.check .mmpm mmpm_node_rmmpmmStage0Input mmpm_node_rmmpmmStage0Facts4 mmpm_node_rmmpmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmpmmStage0Factors_checked mmpm_node_rmmpmmStage0Cuts_checked

theorem mmpm_node_rmmpmmStage0_checked : mmpm_node_rmmpmmStage0.check .mmpm mmpm_node_rmmpmmStage0Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmpmmStage0Signs_checked mmpm_node_rmmpmmStage0Area_checked (mmpm_node_rmmpmmStage0Records_eq ▸ mmpm_node_rmmpmmStage0Coordinate_checked)

def mmpm_node_rmmpmmStage1Input : Box := [((mkRat (766991) 1000000), (mkRat (114257) 125000)), ((mkRat (6383) 15625), (mkRat (169771) 200000)), ((mkRat (109483) 1000000), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (110339) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (128113) 500000), (mkRat (263923) 500000)), ((mkRat (63651) 200000), (mkRat (13959) 25000)), ((mkRat (440529) 500000), 1), ((mkRat (220521) 250000), 1), ((mkRat (34873) 50000), (mkRat (895567) 1000000)), ((mkRat (38559) 100000), (mkRat (145497) 250000)), ((mkRat (204137) 500000), (mkRat (302489) 500000)), ((mkRat (689189) 1000000), (mkRat (87007) 100000))]

def mmpm_node_rmmpmmStage1Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))

def mmpm_node_rmmpmmStage1SignData1 : List SignStep := (mmpm_node_rmmpmmStage1.signs.drop 0).take 8
def mmpm_node_rmmpmmStage1Facts1 : List SFact := mmpm_node_rmmpmmStage1SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmStage1Facts0
theorem mmpm_node_rmmpmmStage1Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts0 mmpm_node_rmmpmmStage1SignData1 = some mmpm_node_rmmpmmStage1Facts1 := by
  decide +kernel

def mmpm_node_rmmpmmStage1SignData2 : List SignStep := (mmpm_node_rmmpmmStage1.signs.drop 8).take 8
def mmpm_node_rmmpmmStage1Facts2 : List SFact := mmpm_node_rmmpmmStage1SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmStage1Facts1
theorem mmpm_node_rmmpmmStage1Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts1 mmpm_node_rmmpmmStage1SignData2 = some mmpm_node_rmmpmmStage1Facts2 := by
  decide +kernel

def mmpm_node_rmmpmmStage1SignData3 : List SignStep := (mmpm_node_rmmpmmStage1.signs.drop 16).take 8
def mmpm_node_rmmpmmStage1Facts3 : List SFact := mmpm_node_rmmpmmStage1SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmStage1Facts2
theorem mmpm_node_rmmpmmStage1Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts2 mmpm_node_rmmpmmStage1SignData3 = some mmpm_node_rmmpmmStage1Facts3 := by
  decide +kernel

def mmpm_node_rmmpmmStage1SignData4 : List SignStep := (mmpm_node_rmmpmmStage1.signs.drop 24).take 7
def mmpm_node_rmmpmmStage1Facts4 : List SFact := mmpm_node_rmmpmmStage1SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmmStage1Facts3
theorem mmpm_node_rmmpmmStage1Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts3 mmpm_node_rmmpmmStage1SignData4 = some mmpm_node_rmmpmmStage1Facts4 := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Signs_checked :
    replaySigns .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts0 mmpm_node_rmmpmmStage1.signs = some mmpm_node_rmmpmmStage1Facts4 := by
  let chunks := mmpm_node_rmmpmmStage1SignData1 ++ (mmpm_node_rmmpmmStage1SignData2 ++ (mmpm_node_rmmpmmStage1SignData3 ++ (mmpm_node_rmmpmmStage1SignData4)))
  have hSteps : chunks = mmpm_node_rmmpmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts0 steps = some mmpm_node_rmmpmmStage1Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmpmmStage1Signs1_checked (replaySigns_compose mmpm_node_rmmpmmStage1Signs2_checked (replaySigns_compose mmpm_node_rmmpmmStage1Signs3_checked (mmpm_node_rmmpmmStage1Signs4_checked))))

theorem mmpm_node_rmmpmmStage1Seeds0_checked :
    (listSlice mmpm_node_rmmpmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Seeds1_checked :
    (listSlice mmpm_node_rmmpmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Seeds2_checked :
    (listSlice mmpm_node_rmmpmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Seeds3_checked :
    (listSlice mmpm_node_rmmpmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Seeds4_checked :
    (listSlice mmpm_node_rmmpmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Seeds5_checked :
    (listSlice mmpm_node_rmmpmmStage1.area.seeds (40,4)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Seeds_checked : mmpm_node_rmmpmmStage1.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmmStage1Seeds0_checked, mmpm_node_rmmpmmStage1Seeds1_checked, mmpm_node_rmmpmmStage1Seeds2_checked, mmpm_node_rmmpmmStage1Seeds3_checked, mmpm_node_rmmpmmStage1Seeds4_checked, mmpm_node_rmmpmmStage1Seeds5_checked]

def mmpm_node_rmmpmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (766991) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (98261517983) 500000000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (156571241767) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨27, true, ((mkRat (1407585543) 3906250000))⟩,
    ⟨34, true, ((mkRat (474909021739) 500000000000))⟩,
    ⟨37, true, ((mkRat (130937) 200000))⟩,
    ⟨39, true, ((mkRat (275808803889) 500000000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (19475217069) 125000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (114257) 125000))⟩,
    ⟨17, false, ((mkRat (114257) 125000))⟩,
    ⟨34, false, ((mkRat (123607704689) 125000000000))⟩,
    ⟨37, false, ((mkRat (451769563493) 500000000000))⟩,
    ⟨47, false, ((mkRat (28445634443) 31250000000))⟩,
    ⟨48, false, ((mkRat (10704232697) 12500000000))⟩,
    ⟨49, false, ((mkRat (66857833487) 125000000000))⟩,
    ⟨134, false, ((mkRat (47263318803) 125000000000))⟩,
    ⟨137, false, ((mkRat (890517) 1000000))⟩,
    ⟨347, false, ((mkRat (99989920311) 125000000000))⟩,
    ⟨349, false, ((mkRat (165717057297) 500000000000))⟩,
    ⟨379, false, ((mkRat (263471031171) 500000000000))⟩,
    ⟨478, false, ((mkRat (6898779803) 12500000000))⟩,
    ⟨79, false, ((mkRat (253957) 500000))⟩,
    ⟨36, true, ((mkRat (55219) 250000))⟩,
    ⟨139, true, ((mkRat (39761) 250000))⟩,
    ⟨138, true, ((mkRat (150553) 1000000))⟩,
    ⟨348, true, ((mkRat (138897) 1000000))⟩,
    ⟨134, true, ((mkRat (181321) 1000000))⟩,
    ⟨49, true, ((mkRat (128247) 500000))⟩,
    ⟨349, true, ((mkRat (28951) 200000))⟩,
    ⟨479, true, ((mkRat (98997) 1000000))⟩,
    ⟨379, true, ((mkRat (70979) 250000))⟩,
    ⟨479, true, ((mkRat (102127) 1000000))⟩,
    ⟨789, true, ((mkRat (108323) 1000000))⟩,
    ⟨46, true, ((mkRat (190839) 1000000))⟩,
    ⟨236, true, ((mkRat (131659) 1000000))⟩,
    ⟨346, true, ((mkRat (155669) 1000000))⟩,
    ⟨139, true, ((mkRat (58207) 250000))⟩,
    ⟨369, true, ((mkRat (129391) 1000000))⟩,
    ⟨169, true, ((mkRat (104769) 1000000))⟩,
    ⟨49, true, ((mkRat (269611) 1000000))⟩,
    ⟨679, true, ((mkRat (122803) 1000000))⟩,
    ⟨189, true, ((mkRat (116051) 1000000))⟩,
    ⟨47, true, ((mkRat (370139) 500000))⟩,
    ⟨37, true, ((mkRat (733557) 1000000))⟩,
    ⟨79, true, ((mkRat (308803) 1000000))⟩,
    ⟨123, true, ((mkRat (317659) 1000000))⟩,
    ⟨167, true, ((mkRat (80143) 250000))⟩,
    ⟨178, true, ((mkRat (158687) 500000))⟩,
    ⟨467, true, ((mkRat (31793) 100000))⟩,
    ⟨36, true, ((mkRat (29469) 125000))⟩,
    ⟨39, false, ((mkRat (408727) 500000))⟩,
    ⟨49, false, ((mkRat (478707) 1000000))⟩,
    ⟨349, false, ((mkRat (145197) 500000))⟩,
    ⟨479, true, ((mkRat (53369) 500000))⟩,
    ⟨789, true, ((mkRat (116683) 1000000))⟩,
    ⟨146, true, ((mkRat (12881) 125000))⟩,
    ⟨36, true, ((mkRat (125417) 500000))⟩,
    ⟨379, true, ((mkRat (160727) 500000))⟩,
    ⟨18, false, ((mkRat (409299) 500000))⟩,
    ⟨39, false, ((mkRat (815849) 1000000))⟩,
    ⟨169, true, ((mkRat (138219) 1000000))⟩,
    ⟨168, true, ((mkRat (17643) 125000))⟩,
    ⟨348, true, ((mkRat (148031) 1000000))⟩,
    ⟨169, true, ((mkRat (14707) 100000))⟩,
    ⟨349, true, ((mkRat (145573) 1000000))⟩,
    ⟨17, true, ((mkRat (142989) 200000))⟩,
    ⟨27, true, ((mkRat (372663) 1000000))⟩,
    ⟨38, true, ((mkRat (246177) 1000000))⟩,
    ⟨348, true, ((mkRat (152197) 1000000))⟩,
    ⟨134, true, ((mkRat (42561) 200000))⟩,
    ⟨349, true, ((mkRat (151069) 1000000))⟩,
    ⟨789, true, ((mkRat (13713) 100000))⟩,
    ⟨236, true, ((mkRat (144871) 1000000))⟩,
    ⟨346, true, ((mkRat (179669) 1000000))⟩,
    ⟨139, true, ((mkRat (265793) 1000000))⟩,
    ⟨369, true, ((mkRat (176489) 1000000))⟩,
    ⟨19, true, ((mkRat (819) 2500))⟩,
    ⟨679, true, ((mkRat (135583) 1000000))⟩,
    ⟨49, true, ((mkRat (9057) 31250))⟩,
    ⟨39, true, ((mkRat (31109) 50000))⟩,
    ⟨79, true, ((mkRat (321583) 1000000))⟩,
    ⟨123, true, ((mkRat (330871) 1000000))⟩,
    ⟨167, true, ((mkRat (375653) 1000000))⟩,
    ⟨478, true, ((mkRat (84217) 250000))⟩,
    ⟨19, false, ((mkRat (499473) 1000000))⟩,
    ⟨49, false, ((mkRat (11617) 25000))⟩,
    ⟨349, false, ((mkRat (132799) 500000))⟩,
    ⟨479, true, ((mkRat (54019) 500000))⟩,
    ⟨146, true, ((mkRat (3333) 31250))⟩,
    ⟨379, true, ((mkRat (166123) 500000))⟩,
    ⟨39, false, ((mkRat (815459) 1000000))⟩,
    ⟨79, false, ((mkRat (469171) 1000000))⟩,
    ⟨38, true, ((mkRat (124999) 500000))⟩,
    ⟨169, true, ((mkRat (38013) 250000))⟩,
    ⟨168, true, ((mkRat (153307) 1000000))⟩,
    ⟨169, true, ((mkRat (40279) 250000))⟩,
    ⟨17, true, ((mkRat (742183) 1000000))⟩,
    ⟨36, true, ((mkRat (4199) 15625))⟩,
    ⟨348, true, ((mkRat (38659) 250000))⟩,
    ⟨134, true, ((mkRat (220329) 1000000))⟩,
    ⟨349, true, ((mkRat (155487) 1000000))⟩,
    ⟨479, true, ((mkRat (113841) 1000000))⟩,
    ⟨789, true, ((mkRat (78099) 500000))⟩,
    ⟨236, true, ((mkRat (29243) 200000))⟩,
    ⟨346, true, ((mkRat (18333) 100000))⟩,
    ⟨139, true, ((mkRat (139781) 500000))⟩,
    ⟨369, true, ((mkRat (190463) 1000000))⟩,
    ⟨19, true, ((mkRat (85817) 250000))⟩,
    ⟨679, true, ((mkRat (17439) 125000))⟩,
    ⟨49, true, ((mkRat (60849) 200000))⟩,
    ⟨39, true, ((mkRat (41) 64))⟩,
    ⟨79, true, ((mkRat (40689) 125000))⟩,
    ⟨123, true, ((mkRat (66443) 200000))⟩,
    ⟨379, false, ((mkRat (103591) 200000))⟩,
    ⟨167, true, ((mkRat (98407) 250000))⟩,
    ⟨379, true, ((mkRat (171099) 500000))⟩,
    ⟨478, true, ((mkRat (363039) 1000000))⟩,
    ⟨19, false, ((mkRat (61943) 125000))⟩,
    ⟨49, false, ((mkRat (28773) 62500))⟩,
    ⟨349, false, ((mkRat (51713) 200000))⟩,
    ⟨146, true, ((mkRat (107521) 1000000))⟩,
    ⟨39, false, ((mkRat (815297) 1000000))⟩,
    ⟨79, false, ((mkRat (227519) 500000))⟩,
    ⟨38, true, ((mkRat (126117) 500000))⟩,
    ⟨168, true, ((mkRat (19901) 125000))⟩,
    ⟨169, true, ((mkRat (166393) 1000000))⟩,
    ⟨17, true, ((mkRat (38089) 50000))⟩,
    ⟨47, true, ((mkRat (371799) 500000))⟩,
    ⟨27, true, ((mkRat (14919) 40000))⟩,
    ⟨36, true, ((mkRat (280853) 1000000))⟩,
    ⟨348, true, ((mkRat (4889) 31250))⟩,
    ⟨134, true, ((mkRat (44657) 200000))⟩,
    ⟨349, true, ((mkRat (31747) 200000))⟩,
    ⟨479, true, ((mkRat (29547) 250000))⟩,
    ⟨789, true, ((mkRat (16559) 100000))⟩,
    ⟨236, true, ((mkRat (9149) 62500))⟩,
    ⟨346, true, ((mkRat (184663) 1000000))⟩,
    ⟨139, true, ((mkRat (71909) 250000))⟩,
    ⟨369, true, ((mkRat (195919) 1000000))⟩,
    ⟨19, true, ((mkRat (70491) 200000))⟩,
    ⟨679, true, ((mkRat (17623) 125000))⟩,
    ⟨49, true, ((mkRat (314189) 1000000))⟩,
    ⟨39, true, ((mkRat (129637) 200000))⟩,
    ⟨79, true, ((mkRat (40873) 125000))⟩,
    ⟨123, true, ((mkRat (10387) 31250))⟩,
    ⟨379, false, ((mkRat (509881) 1000000))⟩,
    ⟨167, true, ((mkRat (400377) 1000000))⟩,
    ⟨478, false, ((mkRat (68809) 125000))⟩,
    ⟨379, true, ((mkRat (35159) 100000))⟩,
    ⟨478, true, ((mkRat (188389) 500000))⟩,
    ⟨19, false, ((mkRat (61759) 125000))⟩,
    ⟨49, false, ((mkRat (7168) 15625))⟩,
    ⟨349, false, ((mkRat (51173) 200000))⟩,
    ⟨146, true, ((mkRat (107861) 1000000))⟩,
    ⟨39, false, ((mkRat (815201) 1000000))⟩,
    ⟨79, false, ((mkRat (446751) 1000000))⟩,
    ⟨38, true, ((mkRat (31737) 125000))⟩,
    ⟨168, true, ((mkRat (3249) 20000))⟩,
    ⟨169, true, ((mkRat (169) 1000))⟩,
    ⟨17, true, ((mkRat (772439) 1000000))⟩,
    ⟨47, true, ((mkRat (759361) 1000000))⟩,
    ⟨27, true, ((mkRat (187229) 500000))⟩,
    ⟨36, true, ((mkRat (71909) 250000))⟩,
    ⟨348, true, ((mkRat (31559) 200000))⟩,
    ⟨134, true, ((mkRat (22473) 100000))⟩,
    ⟨349, true, ((mkRat (80523) 500000))⟩,
    ⟨479, true, ((mkRat (120689) 1000000))⟩,
    ⟨789, true, ((mkRat (8583) 50000))⟩,
    ⟨236, true, ((mkRat (18319) 125000))⟩,
    ⟨346, true, ((mkRat (186687) 1000000))⟩,
    ⟨139, true, ((mkRat (18271) 62500))⟩,
    ⟨369, true, ((mkRat (198639) 1000000))⟩,
    ⟨19, true, ((mkRat (89451) 250000))⟩,
    ⟨679, true, ((mkRat (71073) 500000))⟩,
    ⟨49, true, ((mkRat (40031) 125000))⟩,
    ⟨39, true, ((mkRat (40757) 62500))⟩,
    ⟨79, true, ((mkRat (164073) 500000))⟩,
    ⟨123, true, ((mkRat (41569) 125000))⟩,
    ⟨379, false, ((mkRat (505181) 1000000))⟩,
    ⟨167, true, ((mkRat (202073) 500000))⟩,
    ⟨478, false, ((mkRat (4393) 8000))⟩,
    ⟨379, true, ((mkRat (17883) 50000))⟩,
    ⟨478, true, ((mkRat (385349) 1000000))⟩,
    ⟨19, false, ((mkRat (49291) 100000))⟩,
    ⟨49, false, ((mkRat (457477) 1000000))⟩,
    ⟨349, false, ((mkRat (50809) 200000))⟩,
    ⟨146, true, ((mkRat (27007) 250000))⟩,
    ⟨39, false, ((mkRat (407573) 500000))⟩,
    ⟨79, false, ((mkRat (441927) 1000000))⟩,
    ⟨38, true, ((mkRat (255131) 1000000))⟩,
    ⟨168, true, ((mkRat (16427) 100000))⟩,
    ⟨169, true, ((mkRat (170539) 1000000))⟩,
    ⟨17, true, ((mkRat (15579) 20000))⟩,
    ⟨47, true, ((mkRat (769083) 1000000))⟩,
    ⟨27, true, ((mkRat (93843) 250000))⟩,
    ⟨36, true, ((mkRat (145801) 500000))⟩,
    ⟨348, true, ((mkRat (15877) 100000))⟩,
    ⟨134, true, ((mkRat (112913) 500000))⟩,
    ⟨349, true, ((mkRat (162527) 1000000))⟩,
    ⟨479, true, ((mkRat (3823) 31250))⟩,
    ⟨789, true, ((mkRat (35143) 200000))⟩,
    ⟨236, true, ((mkRat (73331) 500000))⟩,
    ⟨346, true, ((mkRat (93961) 500000))⟩,
    ⟨139, true, ((mkRat (295437) 1000000))⟩,
    ⟨369, true, ((mkRat (50077) 250000))⟩,
    ⟨19, true, ((mkRat (361333) 1000000))⟩,
    ⟨679, true, ((mkRat (71457) 500000))⟩,
    ⟨49, true, ((mkRat (324139) 1000000))⟩,
    ⟨39, true, ((mkRat (163717) 250000))⟩,
    ⟨79, true, ((mkRat (164457) 500000))⟩,
    ⟨123, true, ((mkRat (166331) 500000))⟩,
    ⟨379, false, ((mkRat (1569) 3125))⟩,
    ⟨167, true, ((mkRat (406453) 1000000))⟩,
    ⟨478, false, ((mkRat (10963) 20000))⟩,
    ⟨379, true, ((mkRat (72343) 200000))⟩,
    ⟨19, false, ((mkRat (246071) 500000))⟩,
    ⟨49, false, ((mkRat (228317) 500000))⟩,
    ⟨349, false, ((mkRat (25279) 100000))⟩,
    ⟨146, true, ((mkRat (54077) 500000))⟩,
    ⟨39, false, ((mkRat (815109) 1000000))⟩,
    ⟨79, false, ((mkRat (54843) 125000))⟩,
    ⟨38, true, ((mkRat (257177) 1000000))⟩,
    ⟨168, true, ((mkRat (165423) 1000000))⟩,
    ⟨169, true, ((mkRat (34309) 200000))⟩,
    ⟨17, true, ((mkRat (783247) 1000000))⟩,
    ⟨47, true, ((mkRat (775389) 1000000))⟩,
    ⟨27, true, ((mkRat (75193) 200000))⟩,
    ⟨36, true, ((mkRat (147151) 500000))⟩,
    ⟨348, true, ((mkRat (4989) 31250))⟩,
    ⟨134, true, ((mkRat (14159) 62500))⟩,
    ⟨349, true, ((mkRat (163581) 1000000))⟩,
    ⟨479, true, ((mkRat (123407) 1000000))⟩,
    ⟨789, true, ((mkRat (178473) 1000000))⟩,
    ⟨236, true, ((mkRat (73367) 500000))⟩,
    ⟨346, true, ((mkRat (188737) 1000000))⟩,
    ⟨139, true, ((mkRat (297561) 1000000))⟩,
    ⟨369, true, ((mkRat (20141) 100000))⟩,
    ⟨19, true, ((mkRat (291) 800))⟩,
    ⟨679, true, ((mkRat (14343) 100000))⟩,
    ⟨49, true, ((mkRat (326773) 1000000))⟩,
    ⟨39, true, ((mkRat (131353) 200000))⟩,
    ⟨79, true, ((mkRat (32943) 100000))⟩,
    ⟨123, true, ((mkRat (166367) 500000))⟩,
    ⟨137, true, ((mkRat (188069) 250000))⟩,
    ⟨379, false, ((mkRat (124989) 250000))⟩,
    ⟨167, true, ((mkRat (16319) 40000))⟩,
    ⟨478, false, ((mkRat (68409) 125000))⟩,
    ⟨379, true, ((mkRat (364473) 1000000))⟩,
    ⟨19, false, ((mkRat (245813) 500000))⟩,
    ⟨49, false, ((mkRat (456067) 1000000))⟩,
    ⟨349, false, ((mkRat (15747) 62500))⟩,
    ⟨146, true, ((mkRat (27059) 250000))⟩,
    ⟨39, false, ((mkRat (203771) 250000))⟩,
    ⟨79, false, ((mkRat (109141) 250000))⟩,
    ⟨138, true, ((mkRat (97643) 500000))⟩,
    ⟨168, true, ((mkRat (166201) 1000000))⟩,
    ⟨139, true, ((mkRat (300131) 1000000))⟩,
    ⟨169, true, ((mkRat (86121) 500000))⟩,
    ⟨17, true, ((mkRat (39309) 50000))⟩,
    ⟨47, true, ((mkRat (77961) 100000))⟩,
    ⟨137, true, ((mkRat (189401) 250000))⟩,
    ⟨379, false, ((mkRat (248693) 500000))⟩,
    ⟨27, true, ((mkRat (188181) 500000))⟩,
    ⟨36, true, ((mkRat (18511) 62500))⟩,
    ⟨138, true, ((mkRat (49443) 250000))⟩,
    ⟨348, true, ((mkRat (40087) 250000))⟩,
    ⟨134, true, ((mkRat (227041) 1000000))⟩,
    ⟨349, true, ((mkRat (164339) 1000000))⟩,
    ⟨479, true, ((mkRat (31033) 250000))⟩,
    ⟨789, true, ((mkRat (2818) 15625))⟩,
    ⟨236, true, ((mkRat (146781) 1000000))⟩,
    ⟨346, true, ((mkRat (189283) 1000000))⟩,
    ⟨369, true, ((mkRat (202283) 1000000))⟩,
    ⟨19, true, ((mkRat (73089) 200000))⟩,
    ⟨679, true, ((mkRat (71891) 500000))⟩,
    ⟨49, true, ((mkRat (65721) 200000))⟩,
    ⟨89, true, ((mkRat (390071) 1000000))⟩,
    ⟨39, true, ((mkRat (65809) 100000))⟩,
    ⟨79, true, ((mkRat (164891) 500000))⟩,
    ⟨78, true, ((mkRat (133859) 1000000))⟩,
    ⟨123, true, ((mkRat (332781) 1000000))⟩,
    ⟨167, true, ((mkRat (6391) 15625))⟩,
    ⟨478, false, ((mkRat (136643) 250000))⟩,
    ⟨379, true, ((mkRat (22897) 62500))⟩,
    ⟨19, false, ((mkRat (245637) 500000))⟩,
    ⟨49, false, ((mkRat (455681) 1000000))⟩,
    ⟨349, false, ((mkRat (251377) 1000000))⟩,
    ⟨146, true, ((mkRat (108293) 1000000))⟩,
    ⟨39, false, ((mkRat (407527) 500000))⟩,
    ⟨79, false, ((mkRat (216963) 500000))⟩,
    ⟨168, true, ((mkRat (33381) 200000))⟩,
    ⟨139, true, ((mkRat (151343) 500000))⟩,
    ⟨169, true, ((mkRat (86387) 500000))⟩,
    ⟨17, true, ((mkRat (788227) 1000000))⟩,
    ⟨47, true, ((mkRat (782519) 1000000))⟩,
    ⟨137, true, ((mkRat (381019) 500000))⟩,
    ⟨379, false, ((mkRat (494831) 1000000))⟩,
    ⟨27, true, ((mkRat (94159) 250000))⟩,
    ⟨36, true, ((mkRat (14913) 50000))⟩,
    ⟨68, true, ((mkRat (112289) 1000000))⟩,
    ⟨138, true, ((mkRat (200107) 1000000))⟩,
    ⟨348, true, ((mkRat (80659) 500000))⟩,
    ⟨134, true, ((mkRat (56847) 250000))⟩,
    ⟨349, true, ((mkRat (33011) 200000))⟩,
    ⟨479, true, ((mkRat (24927) 200000))⟩,
    ⟨789, true, ((mkRat (90823) 500000))⟩,
    ⟨16, true, ((mkRat (256163) 1000000))⟩,
    ⟨236, true, ((mkRat (73407) 500000))⟩,
    ⟨346, true, ((mkRat (9483) 50000))⟩,
    ⟨369, true, ((mkRat (101503) 500000))⟩,
    ⟨19, true, ((mkRat (183407) 500000))⟩,
    ⟨679, true, ((mkRat (72021) 500000))⟩,
    ⟨49, true, ((mkRat (6601) 20000))⟩,
    ⟨39, true, ((mkRat (82399) 125000))⟩,
    ⟨79, true, ((mkRat (165021) 500000))⟩,
    ⟨123, true, ((mkRat (166407) 500000))⟩,
    ⟨167, true, ((mkRat (51227) 125000))⟩,
    ⟨478, false, ((mkRat (272801) 500000))⟩,
    ⟨379, true, ((mkRat (183823) 500000))⟩,
    ⟨19, false, ((mkRat (245507) 500000))⟩,
    ⟨49, false, ((mkRat (113849) 250000))⟩,
    ⟨349, false, ((mkRat (3137) 12500))⟩,
    ⟨469, true, ((mkRat (35333) 250000))⟩,
    ⟨146, true, ((mkRat (54167) 500000))⟩,
    ⟨79, false, ((mkRat (431303) 1000000))⟩,
    ⟨168, true, ((mkRat (10471) 62500))⟩,
    ⟨139, true, ((mkRat (76243) 250000))⟩,
    ⟨169, true, ((mkRat (86623) 500000))⟩,
    ⟨17, true, ((mkRat (24683) 31250))⟩,
    ⟨47, true, ((mkRat (784727) 1000000))⟩,
    ⟨137, true, ((mkRat (382809) 500000))⟩,
    ⟨379, false, ((mkRat (98509) 200000))⟩,
    ⟨27, true, ((mkRat (376843) 1000000))⟩,
    ⟨36, true, ((mkRat (37539) 125000))⟩,
    ⟨348, true, ((mkRat (81101) 500000))⟩,
    ⟨134, true, ((mkRat (56919) 250000))⟩,
    ⟨349, true, ((mkRat (165667) 1000000))⟩,
    ⟨479, true, ((mkRat (3907) 31250))⟩,
    ⟨789, true, ((mkRat (45643) 250000))⟩,
    ⟨16, true, ((mkRat (258847) 1000000))⟩,
    ⟨236, true, ((mkRat (73419) 500000))⟩,
    ⟨346, true, ((mkRat (189947) 1000000))⟩,
    ⟨19, true, ((mkRat (91987) 250000))⟩,
    ⟨679, true, ((mkRat (72123) 500000))⟩,
    ⟨17, true, ((mkRat (79099) 100000))⟩,
    ⟨39, true, ((mkRat (660089) 1000000))⟩,
    ⟨79, true, ((mkRat (165123) 500000))⟩,
    ⟨123, true, ((mkRat (166419) 500000))⟩,
    ⟨167, true, ((mkRat (102623) 250000))⟩,
    ⟨379, true, ((mkRat (92143) 250000))⟩,
    ⟨467, true, ((mkRat (205301) 500000))⟩,
    ⟨478, true, ((mkRat (100149) 250000))⟩,
    ⟨16, false, ((mkRat (102641) 250000))⟩,
    ⟨348, true, ((mkRat (81159) 500000))⟩]
theorem mmpm_node_rmmpmmStage1Records_eq : mmpm_node_rmmpmmStage1Records = mmpm_node_rmmpmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmpmmStage1Area0_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area1_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area2_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area3_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area4_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area5_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area6_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area7_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area8_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area9_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area10_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area11_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area12_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area13_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area14_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area15_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area16_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area17_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area18_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area19_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area20_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area21_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area22_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area23_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area24_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area25_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area26_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area27_checked :
    mmpm_node_rmmpmmStage1.area.checkSlice .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records (324,9) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Area_checked :
    mmpm_node_rmmpmmStage1.area.check .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmpmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 9)] mmpm_node_rmmpmmStage1Records_eq (by decide +kernel) mmpm_node_rmmpmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmmStage1Area0_checked, mmpm_node_rmmpmmStage1Area1_checked, mmpm_node_rmmpmmStage1Area2_checked, mmpm_node_rmmpmmStage1Area3_checked, mmpm_node_rmmpmmStage1Area4_checked, mmpm_node_rmmpmmStage1Area5_checked, mmpm_node_rmmpmmStage1Area6_checked, mmpm_node_rmmpmmStage1Area7_checked, mmpm_node_rmmpmmStage1Area8_checked, mmpm_node_rmmpmmStage1Area9_checked, mmpm_node_rmmpmmStage1Area10_checked, mmpm_node_rmmpmmStage1Area11_checked, mmpm_node_rmmpmmStage1Area12_checked, mmpm_node_rmmpmmStage1Area13_checked, mmpm_node_rmmpmmStage1Area14_checked, mmpm_node_rmmpmmStage1Area15_checked, mmpm_node_rmmpmmStage1Area16_checked, mmpm_node_rmmpmmStage1Area17_checked, mmpm_node_rmmpmmStage1Area18_checked, mmpm_node_rmmpmmStage1Area19_checked, mmpm_node_rmmpmmStage1Area20_checked, mmpm_node_rmmpmmStage1Area21_checked, mmpm_node_rmmpmmStage1Area22_checked, mmpm_node_rmmpmmStage1Area23_checked, mmpm_node_rmmpmmStage1Area24_checked, mmpm_node_rmmpmmStage1Area25_checked, mmpm_node_rmmpmmStage1Area26_checked, mmpm_node_rmmpmmStage1Area27_checked]

theorem mmpm_node_rmmpmmStage1Factors0_checked :
    (listSlice mmpm_node_rmmpmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Factors1_checked :
    (listSlice mmpm_node_rmmpmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Factors2_checked :
    (listSlice mmpm_node_rmmpmmStage1.coordinate.factors (16,2)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Factors_checked : mmpm_node_rmmpmmStage1.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmmStage1Factors0_checked, mmpm_node_rmmpmmStage1Factors1_checked, mmpm_node_rmmpmmStage1Factors2_checked]

def mmpm_node_rmmpmmStage1CutData1 : List Cut := (mmpm_node_rmmpmmStage1.coordinate.updates.drop 0).take 5
def mmpm_node_rmmpmmStage1CutBox1 : Box := [((mkRat (79099) 100000), (mkRat (114257) 125000)), ((mkRat (102243) 250000), (mkRat (423223) 500000)), ((mkRat (109559) 1000000), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (220611) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (128113) 500000), (mkRat (263923) 500000)), ((mkRat (63651) 200000), (mkRat (13959) 25000)), ((mkRat (440529) 500000), 1), ((mkRat (220521) 250000), 1), ((mkRat (34873) 50000), (mkRat (895567) 1000000)), ((mkRat (38559) 100000), (mkRat (145497) 250000)), ((mkRat (204137) 500000), (mkRat (302489) 500000)), ((mkRat (689189) 1000000), (mkRat (87007) 100000))]
theorem mmpm_node_rmmpmmStage1Cut1_checked : fastRefineBox (mmpm_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1CutData1 = some mmpm_node_rmmpmmStage1CutBox1 := by
  decide +kernel

def mmpm_node_rmmpmmStage1CutData2 : List Cut := (mmpm_node_rmmpmmStage1.coordinate.updates.drop 5).take 5
def mmpm_node_rmmpmmStage1CutBox2 : Box := [((mkRat (79099) 100000), (mkRat (57127) 62500)), ((mkRat (102243) 250000), (mkRat (423223) 500000)), ((mkRat (109559) 1000000), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (220611) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35399) 125000), (mkRat (263923) 500000)), ((mkRat (63651) 200000), (mkRat (271447) 500000)), ((mkRat (7049) 8000), 1), ((mkRat (11027) 12500), 1), ((mkRat (34873) 50000), (mkRat (895567) 1000000)), ((mkRat (38559) 100000), (mkRat (145497) 250000)), ((mkRat (204137) 500000), (mkRat (302489) 500000)), ((mkRat (689189) 1000000), (mkRat (87007) 100000))]
theorem mmpm_node_rmmpmmStage1Cut2_checked : fastRefineBox (mmpm_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage1CutBox1 mmpm_node_rmmpmmStage1CutData2 = some mmpm_node_rmmpmmStage1CutBox2 := by
  decide +kernel

def mmpm_node_rmmpmmStage1CutData3 : List Cut := (mmpm_node_rmmpmmStage1.coordinate.updates.drop 10).take 5
def mmpm_node_rmmpmmStage1CutBox3 : Box := [((mkRat (79099) 100000), (mkRat (57127) 62500)), ((mkRat (102243) 250000), (mkRat (423223) 500000)), ((mkRat (109559) 1000000), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (220611) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35399) 125000), (mkRat (519051) 1000000)), ((mkRat (63651) 200000), (mkRat (271447) 500000)), ((mkRat (7049) 8000), 1), ((mkRat (11027) 12500), 1), ((mkRat (733909) 1000000), (mkRat (895567) 1000000)), ((mkRat (49223) 125000), (mkRat (277017) 500000)), ((mkRat (204137) 500000), (mkRat (3663) 6250)), ((mkRat (689189) 1000000), (mkRat (87007) 100000))]
theorem mmpm_node_rmmpmmStage1Cut3_checked : fastRefineBox (mmpm_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage1CutBox2 mmpm_node_rmmpmmStage1CutData3 = some mmpm_node_rmmpmmStage1CutBox3 := by
  decide +kernel

def mmpm_node_rmmpmmStage1CutData4 : List Cut := (mmpm_node_rmmpmmStage1.coordinate.updates.drop 15).take 5
def mmpm_node_rmmpmmStage1CutBox4 : Box := [((mkRat (79099) 100000), (mkRat (57127) 62500)), ((mkRat (102243) 250000), (mkRat (423223) 500000)), ((mkRat (109559) 1000000), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (220611) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35399) 125000), (mkRat (63749) 125000)), ((mkRat (17141) 50000), (mkRat (271447) 500000)), ((mkRat (7049) 8000), 1), ((mkRat (11027) 12500), 1), ((mkRat (733909) 1000000), (mkRat (895567) 1000000)), ((mkRat (49223) 125000), (mkRat (277017) 500000)), ((mkRat (428193) 1000000), (mkRat (3663) 6250)), ((mkRat (44019) 62500), (mkRat (53801) 62500))]
theorem mmpm_node_rmmpmmStage1Cut4_checked : fastRefineBox (mmpm_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage1CutBox3 mmpm_node_rmmpmmStage1CutData4 = some mmpm_node_rmmpmmStage1CutBox4 := by
  decide +kernel

def mmpm_node_rmmpmmStage1CutData5 : List Cut := (mmpm_node_rmmpmmStage1.coordinate.updates.drop 20).take 5
def mmpm_node_rmmpmmStage1CutBox5 : Box := [((mkRat (79099) 100000), (mkRat (57127) 62500)), ((mkRat (102243) 250000), (mkRat (423223) 500000)), ((mkRat (109871) 1000000), (mkRat (227399) 1000000)), ((mkRat (50873) 500000), (mkRat (110169) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35399) 125000), (mkRat (63749) 125000)), ((mkRat (17141) 50000), (mkRat (271447) 500000)), ((mkRat (7049) 8000), 1), ((mkRat (11027) 12500), 1), ((mkRat (733909) 1000000), (mkRat (895567) 1000000)), ((mkRat (49223) 125000), (mkRat (277017) 500000)), ((mkRat (428193) 1000000), (mkRat (3663) 6250)), ((mkRat (35399) 50000), (mkRat (53801) 62500))]
theorem mmpm_node_rmmpmmStage1Cut5_checked : fastRefineBox (mmpm_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage1CutBox4 mmpm_node_rmmpmmStage1CutData5 = some mmpm_node_rmmpmmStage1CutBox5 := by
  decide +kernel

def mmpm_node_rmmpmmStage1CutData6 : List Cut := (mmpm_node_rmmpmmStage1.coordinate.updates.drop 25).take 5
def mmpm_node_rmmpmmStage1CutBox6 : Box := [((mkRat (79099) 100000), (mkRat (91393) 100000)), ((mkRat (102243) 250000), (mkRat (423223) 500000)), ((mkRat (109871) 1000000), (mkRat (227399) 1000000)), ((mkRat (50873) 500000), (mkRat (110169) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35403) 125000), (mkRat (63749) 125000)), ((mkRat (17141) 50000), (mkRat (271447) 500000)), ((mkRat (13772) 15625), 1), ((mkRat (11031) 12500), 1), ((mkRat (733909) 1000000), (mkRat (895521) 1000000)), ((mkRat (49223) 125000), (mkRat (277017) 500000)), ((mkRat (428193) 1000000), (mkRat (3663) 6250)), ((mkRat (35399) 50000), (mkRat (53801) 62500))]
theorem mmpm_node_rmmpmmStage1Cut6_checked : fastRefineBox (mmpm_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage1CutBox5 mmpm_node_rmmpmmStage1CutData6 = some mmpm_node_rmmpmmStage1CutBox6 := by
  decide +kernel

def mmpm_node_rmmpmmStage1CutData7 : List Cut := (mmpm_node_rmmpmmStage1.coordinate.updates.drop 30).take 5
def mmpm_node_rmmpmmStage1CutBox7 : Box := [((mkRat (79099) 100000), (mkRat (91393) 100000)), ((mkRat (102243) 250000), (mkRat (423223) 500000)), ((mkRat (109871) 1000000), (mkRat (227399) 1000000)), ((mkRat (50873) 500000), (mkRat (110169) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35403) 125000), (mkRat (509807) 1000000)), ((mkRat (17141) 50000), (mkRat (271447) 500000)), ((mkRat (13772) 15625), 1), ((mkRat (11031) 12500), 1), ((mkRat (91767) 125000), (mkRat (895521) 1000000)), ((mkRat (98527) 250000), (mkRat (277017) 500000)), ((mkRat (107079) 250000), (mkRat (117187) 200000)), ((mkRat (35399) 50000), (mkRat (53801) 62500))]
theorem mmpm_node_rmmpmmStage1Cut7_checked : fastRefineBox (mmpm_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage1CutBox6 mmpm_node_rmmpmmStage1CutData7 = some mmpm_node_rmmpmmStage1CutBox7 := by
  decide +kernel

def mmpm_node_rmmpmmStage1CutData8 : List Cut := (mmpm_node_rmmpmmStage1.coordinate.updates.drop 35).take 5
def mmpm_node_rmmpmmStage1CutBox8 : Box := [((mkRat (79099) 100000), (mkRat (91393) 100000)), ((mkRat (102243) 250000), (mkRat (423209) 500000)), ((mkRat (109871) 1000000), (mkRat (11369) 50000)), ((mkRat (50879) 500000), (mkRat (110169) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35403) 125000), (mkRat (509807) 1000000)), ((mkRat (342939) 1000000), (mkRat (271447) 500000)), ((mkRat (13772) 15625), 1), ((mkRat (11031) 12500), 1), ((mkRat (91767) 125000), (mkRat (895521) 1000000)), ((mkRat (98527) 250000), (mkRat (277017) 500000)), ((mkRat (107079) 250000), (mkRat (117187) 200000)), ((mkRat (354113) 500000), (mkRat (53801) 62500))]
theorem mmpm_node_rmmpmmStage1Cut8_checked : fastRefineBox (mmpm_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage1CutBox7 mmpm_node_rmmpmmStage1CutData8 = some mmpm_node_rmmpmmStage1CutBox8 := by
  decide +kernel

def mmpm_node_rmmpmmStage1CutData9 : List Cut := (mmpm_node_rmmpmmStage1.coordinate.updates.drop 40).take 5
def mmpm_node_rmmpmmStage1CutBox9 : Box := [((mkRat (79099) 100000), (mkRat (91393) 100000)), ((mkRat (102243) 250000), (mkRat (423209) 500000)), ((mkRat (109871) 1000000), (mkRat (11369) 50000)), ((mkRat (50879) 500000), (mkRat (110169) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35403) 125000), (mkRat (509807) 1000000)), ((mkRat (342939) 1000000), (mkRat (542883) 1000000)), ((mkRat (44071) 50000), 1), ((mkRat (882491) 1000000), 1), ((mkRat (734153) 1000000), (mkRat (895521) 1000000)), ((mkRat (98527) 250000), (mkRat (554023) 1000000)), ((mkRat (107079) 250000), (mkRat (117187) 200000)), ((mkRat (354113) 500000), (mkRat (53801) 62500))]
theorem mmpm_node_rmmpmmStage1Cut9_checked : fastRefineBox (mmpm_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage1CutBox8 mmpm_node_rmmpmmStage1CutData9 = some mmpm_node_rmmpmmStage1CutBox9 := by
  decide +kernel

def mmpm_node_rmmpmmStage1CutData10 : List Cut := (mmpm_node_rmmpmmStage1.coordinate.updates.drop 45).take 3
def mmpm_node_rmmpmmStage1CutBox10 : Box := [((mkRat (79099) 100000), (mkRat (91393) 100000)), ((mkRat (102243) 250000), (mkRat (423209) 500000)), ((mkRat (109871) 1000000), (mkRat (11369) 50000)), ((mkRat (50879) 500000), (mkRat (110169) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35403) 125000), (mkRat (127447) 250000)), ((mkRat (342939) 1000000), (mkRat (542883) 1000000)), ((mkRat (44071) 50000), 1), ((mkRat (882491) 1000000), 1), ((mkRat (734153) 1000000), (mkRat (895521) 1000000)), ((mkRat (98527) 250000), (mkRat (554023) 1000000)), ((mkRat (214163) 500000), (mkRat (117187) 200000)), ((mkRat (708239) 1000000), (mkRat (53801) 62500))]
theorem mmpm_node_rmmpmmStage1Cut10_checked : fastRefineBox (mmpm_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage1CutBox9 mmpm_node_rmmpmmStage1CutData10 = some mmpm_node_rmmpmmStage1CutBox10 := by
  decide +kernel

theorem mmpm_node_rmmpmmStage1Cuts_checked :
    fastRefineBox (mmpm_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1.coordinate.updates = some mmpm_node_rmmpmmStage1.coordinate.final := by
  let chunks := mmpm_node_rmmpmmStage1CutData1 ++ (mmpm_node_rmmpmmStage1CutData2 ++ (mmpm_node_rmmpmmStage1CutData3 ++ (mmpm_node_rmmpmmStage1CutData4 ++ (mmpm_node_rmmpmmStage1CutData5 ++ (mmpm_node_rmmpmmStage1CutData6 ++ (mmpm_node_rmmpmmStage1CutData7 ++ (mmpm_node_rmmpmmStage1CutData8 ++ (mmpm_node_rmmpmmStage1CutData9 ++ (mmpm_node_rmmpmmStage1CutData10)))))))))
  have hUpdates : chunks = mmpm_node_rmmpmmStage1.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmpmmStage1CutBox10 = mmpm_node_rmmpmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage1Input updates = some mmpm_node_rmmpmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmpmmStage1Cut1_checked (fastRefineBox_compose mmpm_node_rmmpmmStage1Cut2_checked (fastRefineBox_compose mmpm_node_rmmpmmStage1Cut3_checked (fastRefineBox_compose mmpm_node_rmmpmmStage1Cut4_checked (fastRefineBox_compose mmpm_node_rmmpmmStage1Cut5_checked (fastRefineBox_compose mmpm_node_rmmpmmStage1Cut6_checked (fastRefineBox_compose mmpm_node_rmmpmmStage1Cut7_checked (fastRefineBox_compose mmpm_node_rmmpmmStage1Cut8_checked (fastRefineBox_compose mmpm_node_rmmpmmStage1Cut9_checked (mmpm_node_rmmpmmStage1Cut10_checked)))))))))))

theorem mmpm_node_rmmpmmStage1Coordinate_checked :
    mmpm_node_rmmpmmStage1.coordinate.check .mmpm mmpm_node_rmmpmmStage1Input mmpm_node_rmmpmmStage1Facts4 mmpm_node_rmmpmmStage1Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmpmmStage1Factors_checked mmpm_node_rmmpmmStage1Cuts_checked

theorem mmpm_node_rmmpmmStage1_checked : mmpm_node_rmmpmmStage1.check .mmpm mmpm_node_rmmpmmStage1Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmpmmStage1Signs_checked mmpm_node_rmmpmmStage1Area_checked (mmpm_node_rmmpmmStage1Records_eq ▸ mmpm_node_rmmpmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
