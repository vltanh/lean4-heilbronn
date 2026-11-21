module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmpppmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (12123880797) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-186680490831) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-553779239) 15625000000)),
    .box (0, 4, 9) false ((mkRat (-21895899871) 125000000000)),
    .box (0, 7, 9) true ((mkRat (16802864457) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (362618077) 200000000000)),
    .box (2, 7, 9) true ((mkRat (3911652041) 250000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(6, 8, 9), [], 2, ((2, 6, 9), true)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (82753328237) 500000000000))),
    (.floor (0, 1, 3) false, ((mkRat (414839) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (6756482793) 20000000000))),
    (.floor (0, 1, 9) false, ((mkRat (38405379781) 250000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (199483) 500000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 7) true, ((mkRat (58149095017) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (118469530919) 125000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (246417757039) 500000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (169287955257) 250000000000))),
    (.floor (0, 4, 9) false, ((mkRat (21895899871) 125000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (5387772597) 50000000000))),
    (.cost (1, 2, 8) true [9], ((mkRat (279) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (3359585887) 31250000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (2, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (481483) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (26977973973) 125000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (392847276013) 500000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (101266152207) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (24741688561) 25000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (94693299193) 100000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (20777262121) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (242963505639) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93745092693) 125000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (855443605407) 1000000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (34289773137) 50000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33576318791) 50000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (59066034359) 100000000000))),
    (.cap (2, 3, 9) true .box, ((mkRat (66251186839) 125000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (78615518873) 100000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (143871) 200000))),
    (.cap (3, 4, 7) false .box, ((mkRat (114092103123) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (12847536429) 20000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (101932747371) 200000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [26, 4, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (339621) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [47, 14, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (361167) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [59, 47, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (563961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 10, 12, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (99593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [19, 73, 20, 9, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (102649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 37, 5, 62], ⟨areaIndex (0, 3, 7), true, ((mkRat (72067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [29, 9, 39, 5, 57], ⟨areaIndex (2, 3, 4), true, ((mkRat (328571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [38, 75, 42, 9, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (135547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [39, 2, 23, 9, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (1373) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [46, 2, 23, 13, 72], ⟨areaIndex (1, 4, 7), true, ((mkRat (127001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [77, 71, 45, 9, 58], ⟨areaIndex (3, 4, 8), true, ((mkRat (161227) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [77, 14, 46, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (921) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [81, 71, 47, 9, 68], ⟨areaIndex (0, 4, 9), true, ((mkRat (100969) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [43, 5, 32, 9, 30, 73, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (5993) 40000))⟩⟩,
    ⟨.relation (.six 0 4 2 3 6 9), [27, 82, 41, 6, 33, 9, 64], ⟨areaIndex (0, 4, 6), true, ((mkRat (271741) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 8), [32, 3, 24, 8, 18, 15, 60], ⟨areaIndex (1, 2, 6), true, ((mkRat (26247) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 9), [78, 16, 81, 70, 23, 11, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (134531) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 7 8), [28, 24, 42, 85, 34, 20, 63], ⟨areaIndex (1, 6, 7), true, ((mkRat (26097) 250000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [9, 25, 77, 70, 75, 22, 58], ⟨areaIndex (1, 3, 8), true, ((mkRat (166621) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [1, 83, 20, 6, 73, 17, 62], ⟨areaIndex (0, 1, 6), true, ((mkRat (163789) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [40, 6, 15, 76, 75, 83, 65], ⟨areaIndex (0, 3, 6), true, ((mkRat (56767) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 8), [1, 32, 88, 7, 70, 27, 56], ⟨areaIndex (1, 2, 6), true, ((mkRat (4273) 40000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 32, 80, 7, 71, 27, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (8011) 50000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [9, 35, 81, 8, 82, 28, 57], ⟨areaIndex (2, 4, 7), true, ((mkRat (44609) 125000))⟩⟩,
    ⟨.relation (.six 2 7 3 4 6 8), [74, 34, 43, 28, 80, 31, 65], ⟨areaIndex (3, 6, 8), true, ((mkRat (107579) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [70, 81, 26, 9, 16, 78, 68], ⟨areaIndex (0, 1, 9), true, ((mkRat (55731) 250000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [31, 80, 34, 74, 32, 77, 62], ⟨areaIndex (6, 7, 8), true, ((mkRat (26519) 250000))⟩⟩,
    ⟨.relation (.six 4 6 2 3 7 8), [28, 43, 42, 92, 34, 74, 63], ⟨areaIndex (4, 6, 7), true, ((mkRat (58821) 500000))⟩⟩,
    ⟨.relation (.six 4 7 1 2 8 9), [18, 46, 36, 79, 26, 93, 69], ⟨areaIndex (1, 2, 9), true, ((mkRat (139203) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 1 6 8 9), [24, 46, 49, 79, 26, 97, 69], ⟨areaIndex (1, 6, 9), true, ((mkRat (1911) 20000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 43, 9, 32, 6, 94, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (14613) 62500))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 44, 9, 33, 6, 41, 62], ⟨areaIndex (0, 6, 9), true, ((mkRat (199387) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 50, 77, 16, 75, 47, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (117457) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 95, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (102231) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [81, 9, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (23179) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [47, 104, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (41779) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [15, 101, 48], ⟨areaIndex (0, 7, 9), true, ((mkRat (385387) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [31, 91, 87], ⟨areaIndex (1, 2, 7), true, ((mkRat (304213) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [36, 98, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (325203) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [102, 86, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (86247) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [26, 99, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (5631) 20000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [27, 92, 74], ⟨areaIndex (2, 3, 4), true, ((mkRat (355869) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [31, 32, 96], ⟨areaIndex (2, 7, 8), true, ((mkRat (73019) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [81, 102, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (162791) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 20, 90, 89, 9, 78], ⟨areaIndex (3, 4, 6), true, ((mkRat (22353) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [51, 20, 90, 89, 13, 79, 77], ⟨areaIndex (4, 6, 7), true, ((mkRat (90793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 20, 90, 89, 104, 23, 81], ⟨areaIndex (4, 6, 9), true, ((mkRat (110167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [53, 26, 16, 95, 2, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (561413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [53, 26, 16, 95, 75, 21, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (24763) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [55, 114, 84, 90, 106, 118, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (127681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [56, 94, 100, 90, 9, 105], ⟨areaIndex (0, 4, 6), true, ((mkRat (142051) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [56, 94, 100, 90, 2, 78, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (112413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [58, 115, 15, 120, 9, 75], ⟨areaIndex (0, 3, 6), true, ((mkRat (33207) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [58, 115, 15, 120, 5, 111, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (59077) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [59, 47, 16, 104, 7, 92, 32], ⟨areaIndex (2, 6, 9), true, ((mkRat (20267) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 47, 16, 104, 75, 77, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (104617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 7, 8, false⟩, [62, 114, 92, 123, 112, 42, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (158859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [63, 94, 32, 123, 0, 1, 103], ⟨areaIndex (0, 1, 6), true, ((mkRat (15841) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [63, 94, 32, 123, 6, 9, 105], ⟨areaIndex (0, 4, 6), true, ((mkRat (489139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 3, 8, true⟩, [63, 94, 32, 123, 63], ⟨areaIndex (3, 6, 8), false, ((mkRat (379507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 50, 47, 46, 17, 107, 108], ⟨areaIndex (1, 2, 9), true, ((mkRat (91641) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [69, 50, 47, 46, 78, 21, 109], ⟨areaIndex (1, 3, 9), true, ((mkRat (9583) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 50, 47, 46, 121, 87, 110], ⟨areaIndex (1, 6, 9), true, ((mkRat (138179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [69, 50, 47, 46, 114, 40, 94], ⟨areaIndex (3, 6, 9), true, ((mkRat (24771) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 122, 127], ⟨areaIndex (0, 1, 3), true, ((mkRat (119821) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [115, 128, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (30549) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 100, 126], ⟨areaIndex (0, 7, 8), true, ((mkRat (485667) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [36, 130, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (184641) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [102, 131, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (72757) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [26, 132, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (324179) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [47, 116, 49], ⟨areaIndex (4, 6, 8), true, ((mkRat (296167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 135, 6, 75, 55], ⟨areaIndex (0, 2, 7), true, ((mkRat (8117) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 6, 7⟩), [6, 15, 141, 128, 58], ⟨areaIndex (0, 2, 6), true, ((mkRat (103543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 75, 128, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (163237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [78, 143, 20, 9, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (7539) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 77, 5, 62], ⟨areaIndex (0, 3, 7), true, ((mkRat (150027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [113, 145, 42, 9, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (18083) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 8⟩), [42, 20, 40, 138, 129], ⟨areaIndex (1, 3, 7), true, ((mkRat (111937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [81, 2, 23, 9, 117], ⟨areaIndex (1, 3, 4), true, ((mkRat (176069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [46, 2, 23, 135, 117], ⟨areaIndex (1, 4, 7), true, ((mkRat (141919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [146, 105, 45, 9, 58], ⟨areaIndex (3, 4, 8), true, ((mkRat (334271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [146, 104, 46, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (31299) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [45, 16, 47, 136, 59], ⟨areaIndex (7, 8, 9), true, ((mkRat (94823) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [32, 134, 139, 5, 137, 143, 56], ⟨areaIndex (1, 2, 6), true, ((mkRat (17821) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 135, 40, 2, 147, 128, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (135831) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [149, 16, 46, 103, 23, 136, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (128533) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 155, 146, 95, 145, 23, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (34577) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 32, 150, 142, 105, 123, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (181761) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [103, 151, 26, 9, 16, 148, 68], ⟨areaIndex (0, 1, 9), true, ((mkRat (121199) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [45, 143, 136, 144, 105, 40, 58], ⟨areaIndex (3, 6, 8), true, ((mkRat (147121) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 140, 9, 32, 6, 159, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (129839) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 116, 9, 124, 6, 133, 62], ⟨areaIndex (0, 6, 9), true, ((mkRat (217143) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 152, 146, 16, 145, 47, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (120671) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 143, 127], ⟨areaIndex (0, 1, 3), true, ((mkRat (509693) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 158, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (214199) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [151, 9, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (241861) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [47, 165, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (427861) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 160, 126], ⟨areaIndex (0, 7, 8), true, ((mkRat (511537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [15, 161, 119], ⟨areaIndex (0, 7, 9), true, ((mkRat (6841) 15625))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [31, 153, 154], ⟨areaIndex (1, 2, 7), true, ((mkRat (371399) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [162, 156, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (96639) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [123, 157, 144], ⟨areaIndex (2, 3, 4), true, ((mkRat (420539) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [151, 162, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (338867) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [46, 47, 152], ⟨areaIndex (4, 7, 8), true, ((mkRat (280823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 20, 143, 127, 9, 148], ⟨areaIndex (3, 4, 6), true, ((mkRat (121377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [51, 20, 143, 127, 135, 149, 146], ⟨areaIndex (4, 6, 7), true, ((mkRat (202693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 20, 143, 127, 165, 23, 151], ⟨areaIndex (4, 6, 9), true, ((mkRat (2317) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [55, 174, 128, 143, 5, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (11177) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [55, 174, 128, 143, 167, 42, 173], ⟨areaIndex (6, 7, 8), true, ((mkRat (17531) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [55, 174, 128, 143, 168, 125, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (17629) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [56, 159, 160, 143, 2, 148, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (5789) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [58, 175, 15, 128, 9, 145], ⟨areaIndex (0, 3, 6), true, ((mkRat (166203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [58, 175, 15, 128, 5, 171, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (124343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [59, 47, 16, 165, 177, 157, 32], ⟨areaIndex (2, 6, 9), true, ((mkRat (53167) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 47, 16, 165, 145, 146, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (53239) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [59, 47, 16, 165, 167, 173], ⟨areaIndex (7, 8, 9), true, ((mkRat (98257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [63, 159, 32, 182, 0, 163, 164], ⟨areaIndex (0, 1, 6), true, ((mkRat (275041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [63, 159, 32, 182, 6, 9, 166], ⟨areaIndex (0, 4, 6), true, ((mkRat (7679) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 3, 8, true⟩, [63, 159, 32, 182, 63], ⟨areaIndex (3, 6, 8), false, ((mkRat (186659) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 185, 47, 46, 17, 169, 137], ⟨areaIndex (1, 2, 9), true, ((mkRat (3181) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [69, 185, 47, 46, 148, 147, 170], ⟨areaIndex (1, 3, 9), true, ((mkRat (174411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 185, 47, 46, 180, 154, 139], ⟨areaIndex (1, 6, 9), true, ((mkRat (78733) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [69, 185, 47, 46, 174, 40, 159], ⟨areaIndex (3, 6, 9), true, ((mkRat (54173) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 181, 186], ⟨areaIndex (0, 1, 3), true, ((mkRat (133561) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [175, 187, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (787149) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 160, 178], ⟨areaIndex (0, 7, 8), true, ((mkRat (131997) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [162, 190, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (194041) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [26, 191, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (171733) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [155, 26, 185], ⟨areaIndex (1, 7, 8), true, ((mkRat (31979) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [182, 157, 174], ⟨areaIndex (2, 3, 4), true, ((mkRat (427481) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [157, 31, 175], ⟨areaIndex (2, 4, 7), true, ((mkRat (238727) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [47, 176, 49], ⟨areaIndex (4, 6, 8), true, ((mkRat (6037) 20000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [46, 47, 185], ⟨areaIndex (4, 7, 8), true, ((mkRat (284257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 193, 54, 52, 55], ⟨areaIndex (0, 1, 2), true, ((mkRat (85601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [181, 2, 187, 193, 55], ⟨areaIndex (0, 1, 6), true, ((mkRat (70229) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 187, 6, 181, 55], ⟨areaIndex (0, 2, 6), true, ((mkRat (3537) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 194, 6, 145, 55], ⟨areaIndex (0, 2, 7), true, ((mkRat (134449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 145, 187, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (166561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [148, 207, 20, 9, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (24397) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 146, 5, 62], ⟨areaIndex (0, 3, 7), true, ((mkRat (151289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [172, 209, 42, 9, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (7361) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 8⟩), [42, 20, 40, 196, 188], ⟨areaIndex (1, 3, 7), true, ((mkRat (23969) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [199, 2, 148, 6, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (111149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [151, 2, 23, 9, 117], ⟨areaIndex (1, 3, 4), true, ((mkRat (88869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [46, 2, 23, 194, 117], ⟨areaIndex (1, 4, 7), true, ((mkRat (145799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [210, 166, 202, 9, 58], ⟨areaIndex (3, 4, 8), true, ((mkRat (171011) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [210, 165, 46, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (127331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [202, 16, 47, 195, 59], ⟨areaIndex (7, 8, 9), true, ((mkRat (100723) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 194, 40, 2, 211, 187, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (142221) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [214, 16, 46, 164, 23, 195, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (68339) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [9, 198, 210, 164, 209, 22, 58], ⟨areaIndex (1, 3, 8), true, ((mkRat (391233) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 219, 210, 158, 209, 23, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (36897) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 8), [193, 32, 220, 205, 164, 182, 56], ⟨areaIndex (1, 2, 6), true, ((mkRat (31097) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 32, 215, 205, 166, 182, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (2971) 15625))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [202, 207, 195, 208, 166, 40, 58], ⟨areaIndex (3, 6, 8), true, ((mkRat (38983) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [164, 46, 26, 194, 16, 214, 69], ⟨areaIndex (0, 1, 9), true, ((mkRat (248409) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 175, 199, 15, 6, 40, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (96709) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 201, 9, 32, 6, 224, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (2657) 10000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 176, 9, 183, 6, 192, 62], ⟨areaIndex (0, 6, 9), true, ((mkRat (28811) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 217, 200, 16, 206, 47, 58], ⟨areaIndex (2, 8, 9), true, ((mkRat (99903) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 217, 210, 16, 209, 47, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (12679) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 207, 204], ⟨areaIndex (0, 1, 3), true, ((mkRat (540477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 225, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (434409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [216, 9, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (60999) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [47, 233, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (107499) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 227, 178], ⟨areaIndex (0, 7, 8), true, ((mkRat (53401) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [15, 228, 179], ⟨areaIndex (0, 7, 9), true, ((mkRat (11613) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [226, 222, 218], ⟨areaIndex (1, 2, 7), true, ((mkRat (78883) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [229, 189, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (396487) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [230, 221, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (16171) 40000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [219, 26, 217], ⟨areaIndex (1, 7, 8), true, ((mkRat (330401) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [182, 223, 208], ⟨areaIndex (2, 3, 4), true, ((mkRat (54559) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [216, 230, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (347121) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [46, 47, 217], ⟨areaIndex (4, 7, 8), true, ((mkRat (286723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 20, 207, 204, 9, 213], ⟨areaIndex (3, 4, 6), true, ((mkRat (122273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [51, 20, 207, 204, 194, 214, 210], ⟨areaIndex (4, 6, 7), true, ((mkRat (26019) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 20, 207, 204, 233, 23, 216], ⟨areaIndex (4, 6, 9), true, ((mkRat (117597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [51, 20, 207, 204, 236, 219, 184], ⟨areaIndex (6, 7, 9), true, ((mkRat (3657) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [53, 26, 16, 225, 235, 240], ⟨areaIndex (7, 8, 9), true, ((mkRat (102317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [55, 244, 187, 207, 5, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (7083) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [55, 244, 187, 207, 235, 42, 243], ⟨areaIndex (6, 7, 8), true, ((mkRat (18009) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [56, 224, 227, 207, 2, 213, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (14597) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [58, 245, 15, 187, 9, 209], ⟨areaIndex (0, 3, 6), true, ((mkRat (167199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [58, 245, 15, 187, 5, 241, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (125867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [59, 47, 16, 233, 249, 223, 32], ⟨areaIndex (2, 6, 9), true, ((mkRat (107567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 47, 16, 233, 209, 210, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (106951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [63, 224, 32, 253, 203, 231, 232], ⟨areaIndex (0, 1, 6), true, ((mkRat (35679) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [63, 224, 32, 253, 6, 9, 234], ⟨areaIndex (0, 4, 6), true, ((mkRat (98397) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 3, 8, true⟩, [63, 224, 32, 253, 63], ⟨areaIndex (3, 6, 8), false, ((mkRat (185897) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 248, 47, 46, 212, 237, 238], ⟨areaIndex (1, 2, 9), true, ((mkRat (26863) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 248, 47, 46, 251, 218, 197], ⟨areaIndex (1, 6, 9), true, ((mkRat (162783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [69, 248, 47, 46, 244, 40, 224], ⟨areaIndex (3, 6, 9), true, ((mkRat (2759) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 252, 256], ⟨areaIndex (0, 1, 3), true, ((mkRat (545631) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [245, 257, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (793137) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 227, 250], ⟨areaIndex (0, 7, 8), true, ((mkRat (53879) 100000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [26, 260, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (348783) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [219, 26, 248], ⟨areaIndex (1, 7, 8), true, ((mkRat (66399) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [253, 223, 244], ⟨areaIndex (2, 3, 4), true, ((mkRat (109571) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [223, 226, 245], ⟨areaIndex (2, 4, 7), true, ((mkRat (99001) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [47, 246, 49], ⟨areaIndex (4, 6, 8), true, ((mkRat (303597) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [46, 47, 248], ⟨areaIndex (4, 7, 8), true, ((mkRat (288317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 262, 54, 52, 55], ⟨areaIndex (0, 1, 2), true, ((mkRat (175793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [252, 2, 257, 262, 55], ⟨areaIndex (0, 1, 6), true, ((mkRat (71739) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 257, 6, 252, 55], ⟨areaIndex (0, 2, 6), true, ((mkRat (22727) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 263, 6, 209, 55], ⟨areaIndex (0, 2, 7), true, ((mkRat (135521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 209, 257, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (167281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [213, 275, 20, 9, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (61203) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 210, 5, 62], ⟨areaIndex (0, 3, 7), true, ((mkRat (151643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [242, 277, 42, 9, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (148669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 8⟩), [42, 20, 40, 239, 258], ⟨areaIndex (1, 3, 7), true, ((mkRat (124387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [267, 2, 213, 6, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (112837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [216, 2, 23, 9, 117], ⟨areaIndex (1, 3, 4), true, ((mkRat (178091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [46, 2, 23, 263, 117], ⟨areaIndex (1, 4, 7), true, ((mkRat (146791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [278, 233, 46, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (128019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [266, 16, 26, 264, 53], ⟨areaIndex (7, 8, 9), true, ((mkRat (103071) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 263, 40, 2, 279, 257, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (72553) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [282, 16, 46, 232, 23, 264, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (69443) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [9, 266, 278, 232, 277, 22, 58], ⟨areaIndex (1, 3, 8), true, ((mkRat (404727) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 286, 278, 225, 277, 23, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (187953) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 8), [262, 32, 287, 273, 232, 253, 56], ⟨areaIndex (1, 2, 6), true, ((mkRat (159897) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 32, 242, 273, 234, 253, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (191891) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [270, 275, 264, 276, 234, 40, 58], ⟨areaIndex (3, 6, 8), true, ((mkRat (31727) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [232, 46, 26, 263, 16, 282, 69], ⟨areaIndex (0, 1, 9), true, ((mkRat (250779) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 245, 267, 15, 6, 40, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (98237) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 269, 9, 32, 6, 291, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (66887) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 246, 9, 254, 6, 261, 62], ⟨areaIndex (0, 6, 9), true, ((mkRat (233667) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 284, 268, 16, 274, 47, 58], ⟨areaIndex (2, 8, 9), true, ((mkRat (102649) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 284, 278, 16, 277, 47, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (129253) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 275, 272], ⟨areaIndex (0, 1, 3), true, ((mkRat (547237) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 292, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (436779) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [283, 9, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (61171) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [47, 300, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (107671) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 294, 250], ⟨areaIndex (0, 7, 8), true, ((mkRat (270319) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [15, 295, 247], ⟨areaIndex (0, 7, 9), true, ((mkRat (472947) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [293, 289, 285], ⟨areaIndex (1, 2, 7), true, ((mkRat (10081) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [296, 259, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (410553) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [297, 288, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (205103) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [286, 26, 284], ⟨areaIndex (1, 7, 8), true, ((mkRat (334957) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [253, 290, 276], ⟨areaIndex (2, 3, 4), true, ((mkRat (110041) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [283, 297, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (5473) 15625))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [46, 47, 284], ⟨areaIndex (4, 7, 8), true, ((mkRat (289071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 20, 275, 272, 9, 281], ⟨areaIndex (3, 4, 6), true, ((mkRat (30617) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [51, 20, 275, 272, 263, 282, 278], ⟨areaIndex (4, 6, 7), true, ((mkRat (52443) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 20, 275, 272, 300, 23, 283], ⟨areaIndex (4, 6, 9), true, ((mkRat (29521) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [51, 20, 275, 272, 303, 286, 255], ⟨areaIndex (6, 7, 9), true, ((mkRat (29569) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [53, 26, 16, 292, 302, 307], ⟨areaIndex (7, 8, 9), true, ((mkRat (103641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [55, 311, 257, 275, 5, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (28417) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [55, 311, 257, 275, 302, 42, 310], ⟨areaIndex (6, 7, 8), true, ((mkRat (36307) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [56, 291, 294, 275, 2, 281, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (117041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [58, 312, 15, 257, 9, 277], ⟨areaIndex (0, 3, 6), true, ((mkRat (8373) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [58, 312, 15, 257, 5, 308, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (126221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [59, 47, 16, 300, 316, 290, 32], ⟨areaIndex (2, 6, 9), true, ((mkRat (53913) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 47, 16, 300, 277, 278, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (4287) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [63, 291, 32, 320, 271, 298, 299], ⟨areaIndex (0, 1, 6), true, ((mkRat (4532) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [63, 291, 32, 320, 6, 9, 301], ⟨areaIndex (0, 4, 6), true, ((mkRat (492151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 3, 8, true⟩, [63, 291, 32, 320, 63], ⟨areaIndex (3, 6, 8), false, ((mkRat (4643) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 315, 47, 46, 280, 304, 305], ⟨areaIndex (1, 2, 9), true, ((mkRat (27519) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 315, 47, 46, 318, 285, 265], ⟨areaIndex (1, 6, 9), true, ((mkRat (5139) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [69, 315, 47, 46, 311, 40, 291], ⟨areaIndex (3, 6, 9), true, ((mkRat (110969) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 319, 323], ⟨areaIndex (0, 1, 3), true, ((mkRat (137627) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [312, 324, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (794923) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 294, 317], ⟨areaIndex (0, 7, 8), true, ((mkRat (542083) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [296, 326, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (415801) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [26, 327, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (21903) 62500))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [286, 26, 315], ⟨areaIndex (1, 7, 8), true, ((mkRat (335527) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [320, 290, 311], ⟨areaIndex (2, 3, 4), true, ((mkRat (22029) 50000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [290, 293, 312], ⟨areaIndex (2, 4, 7), true, ((mkRat (4999) 10000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [47, 313, 49], ⟨areaIndex (4, 6, 8), true, ((mkRat (76021) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [46, 47, 315], ⟨areaIndex (4, 7, 8), true, ((mkRat (289641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 329, 54, 52, 55], ⟨areaIndex (0, 1, 2), true, ((mkRat (177759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 324, 6, 319, 55], ⟨areaIndex (0, 2, 6), true, ((mkRat (28439) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 330, 6, 277, 55], ⟨areaIndex (0, 2, 7), true, ((mkRat (135831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 277, 324, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (83743) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [281, 342, 20, 9, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (24501) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 278, 5, 62], ⟨areaIndex (0, 3, 7), true, ((mkRat (37961) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [309, 344, 42, 9, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (2332) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 8⟩), [42, 20, 40, 306, 325], ⟨areaIndex (1, 3, 7), true, ((mkRat (125991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [335, 2, 281, 6, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (22639) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [283, 2, 23, 9, 117], ⟨areaIndex (1, 3, 4), true, ((mkRat (35641) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [46, 2, 23, 330, 117], ⟨areaIndex (1, 4, 7), true, ((mkRat (147087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [345, 300, 46, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (12827) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [334, 16, 26, 331, 53], ⟨areaIndex (7, 8, 9), true, ((mkRat (103879) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [32, 329, 333, 5, 332, 342, 56], ⟨areaIndex (1, 2, 6), true, ((mkRat (40507) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 330, 40, 2, 346, 324, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (36523) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [349, 16, 46, 299, 23, 331, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (17453) 125000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 354, 345, 292, 344, 23, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (47301) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 32, 309, 340, 301, 320, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (192567) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [338, 342, 331, 343, 301, 40, 58], ⟨areaIndex (3, 6, 8), true, ((mkRat (7973) 50000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [299, 46, 26, 330, 16, 349, 69], ⟨areaIndex (0, 1, 9), true, ((mkRat (31449) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 312, 335, 15, 6, 40, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (19721) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 337, 9, 32, 6, 357, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (134053) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 313, 9, 321, 6, 328, 62], ⟨areaIndex (0, 6, 9), true, ((mkRat (117231) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 351, 336, 16, 341, 47, 58], ⟨areaIndex (2, 8, 9), true, ((mkRat (103479) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 351, 345, 16, 344, 47, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (26023) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 342, 323], ⟨areaIndex (0, 1, 3), true, ((mkRat (275267) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 358, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (54699) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [350, 9, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (48987) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [47, 366, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (86187) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 360, 317], ⟨areaIndex (0, 7, 8), true, ((mkRat (542641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [15, 361, 314], ⟨areaIndex (0, 7, 9), true, ((mkRat (475307) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [359, 352, 353], ⟨areaIndex (1, 2, 7), true, ((mkRat (16269) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [362, 326, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (416631) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [363, 355, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (412319) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [354, 26, 351], ⟨areaIndex (1, 7, 8), true, ((mkRat (336503) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [320, 356, 343], ⟨areaIndex (2, 3, 4), true, ((mkRat (441293) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [350, 363, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (70277) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [46, 47, 351], ⟨areaIndex (4, 7, 8), true, ((mkRat (289879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 20, 342, 323, 9, 348], ⟨areaIndex (3, 4, 6), true, ((mkRat (4901) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [51, 20, 342, 323, 330, 349, 345], ⟨areaIndex (4, 6, 7), true, ((mkRat (210303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 20, 342, 323, 366, 23, 350], ⟨areaIndex (4, 6, 9), true, ((mkRat (14787) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [51, 20, 342, 323, 369, 354, 322], ⟨areaIndex (6, 7, 9), true, ((mkRat (148371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [53, 26, 16, 358, 368, 373], ⟨areaIndex (7, 8, 9), true, ((mkRat (104061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [55, 377, 324, 342, 5, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (56883) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [55, 377, 324, 342, 368, 42, 376], ⟨areaIndex (6, 7, 8), true, ((mkRat (90993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [56, 357, 360, 342, 2, 348, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (29281) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [58, 378, 15, 324, 9, 344], ⟨areaIndex (0, 3, 6), true, ((mkRat (41897) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [58, 378, 15, 324, 5, 374, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (126329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [59, 47, 16, 366, 382, 356, 32], ⟨areaIndex (2, 6, 9), true, ((mkRat (53961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 47, 16, 366, 344, 345, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (13409) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [63, 357, 32, 386, 339, 364, 365], ⟨areaIndex (0, 1, 6), true, ((mkRat (11681) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [63, 357, 32, 386, 6, 9, 367], ⟨areaIndex (0, 4, 6), true, ((mkRat (49221) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 3, 8, true⟩, [63, 357, 32, 386, 63], ⟨areaIndex (3, 6, 8), false, ((mkRat (92833) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 381, 47, 46, 347, 370, 371], ⟨areaIndex (1, 2, 9), true, ((mkRat (1777) 8000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 381, 47, 46, 384, 353, 333], ⟨areaIndex (1, 6, 9), true, ((mkRat (32997) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [69, 381, 47, 46, 377, 40, 357], ⟨areaIndex (3, 6, 9), true, ((mkRat (22231) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 385, 389], ⟨areaIndex (0, 1, 3), true, ((mkRat (552613) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [378, 390, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (795513) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 360, 383], ⟨areaIndex (0, 7, 8), true, ((mkRat (135773) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [362, 392, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (104651) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [26, 393, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (70197) 200000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [354, 26, 381], ⟨areaIndex (1, 7, 8), true, ((mkRat (67337) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [386, 356, 377], ⟨areaIndex (2, 3, 4), true, ((mkRat (441421) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [356, 359, 378], ⟨areaIndex (2, 4, 7), true, ((mkRat (20059) 40000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [47, 379, 49], ⟨areaIndex (4, 6, 8), true, ((mkRat (38037) 125000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [46, 47, 381], ⟨areaIndex (4, 7, 8), true, ((mkRat (290061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 395, 54, 52, 55], ⟨areaIndex (0, 1, 2), true, ((mkRat (178607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 390, 6, 385, 55], ⟨areaIndex (0, 2, 6), true, ((mkRat (113813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 396, 6, 344, 55], ⟨areaIndex (0, 2, 7), true, ((mkRat (4249) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 344, 390, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (167597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [348, 408, 20, 9, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (61273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 345, 5, 62], ⟨areaIndex (0, 3, 7), true, ((mkRat (37981) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [375, 410, 42, 9, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (9341) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 8⟩), [42, 20, 40, 372, 391], ⟨areaIndex (1, 3, 7), true, ((mkRat (126557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [401, 2, 348, 6, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (2833) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [350, 2, 23, 9, 117], ⟨areaIndex (1, 3, 4), true, ((mkRat (178247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [46, 2, 23, 396, 117], ⟨areaIndex (1, 4, 7), true, ((mkRat (29437) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [411, 366, 46, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (128361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [400, 16, 26, 397, 53], ⟨areaIndex (7, 8, 9), true, ((mkRat (13017) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [32, 395, 399, 5, 398, 408, 56], ⟨areaIndex (1, 2, 6), true, ((mkRat (10177) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 396, 40, 2, 412, 390, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (146437) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [415, 16, 46, 365, 23, 397, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (139863) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 420, 411, 358, 410, 23, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (23703) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 32, 375, 406, 367, 386, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (48201) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [404, 408, 397, 409, 367, 40, 58], ⟨areaIndex (3, 6, 8), true, ((mkRat (7987) 50000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [365, 46, 26, 396, 16, 415, 69], ⟨areaIndex (0, 1, 9), true, ((mkRat (125933) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 378, 401, 15, 6, 40, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (49367) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 403, 9, 32, 6, 423, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (268301) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 379, 9, 387, 6, 394, 62], ⟨areaIndex (0, 6, 9), true, ((mkRat (234737) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 417, 402, 16, 407, 47, 58], ⟨areaIndex (2, 8, 9), true, ((mkRat (103749) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 417, 411, 16, 410, 47, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (130393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 408, 389], ⟨areaIndex (0, 1, 3), true, ((mkRat (276311) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 424, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (218933) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [416, 9, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (122513) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [47, 432, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (215513) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 426, 383], ⟨areaIndex (0, 7, 8), true, ((mkRat (543287) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [15, 427, 380], ⟨areaIndex (0, 7, 9), true, ((mkRat (119027) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [425, 418, 419], ⟨areaIndex (1, 2, 7), true, ((mkRat (408003) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [428, 392, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (209437) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [429, 421, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (413017) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [420, 26, 417], ⟨areaIndex (1, 7, 8), true, ((mkRat (336999) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [386, 422, 409], ⟨areaIndex (2, 3, 4), true, ((mkRat (441679) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [416, 429, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (175877) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [46, 47, 417], ⟨areaIndex (4, 7, 8), true, ((mkRat (36267) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 20, 408, 389, 9, 414], ⟨areaIndex (3, 4, 6), true, ((mkRat (122553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [51, 20, 408, 389, 396, 415, 411], ⟨areaIndex (4, 6, 7), true, ((mkRat (210487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 20, 408, 389, 432, 23, 416], ⟨areaIndex (4, 6, 9), true, ((mkRat (23681) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [51, 20, 408, 389, 435, 420, 388], ⟨areaIndex (6, 7, 9), true, ((mkRat (29713) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [53, 26, 16, 424, 434, 439], ⟨areaIndex (7, 8, 9), true, ((mkRat (26049) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [55, 443, 390, 408, 5, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (113817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [55, 443, 390, 408, 434, 42, 442], ⟨areaIndex (6, 7, 8), true, ((mkRat (2846) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [56, 423, 426, 408, 2, 414, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (117153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [58, 444, 15, 390, 9, 410], ⟨areaIndex (0, 3, 6), true, ((mkRat (83819) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [58, 444, 15, 390, 5, 440, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (63183) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [59, 47, 16, 432, 448, 422, 32], ⟨areaIndex (2, 6, 9), true, ((mkRat (107957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 47, 16, 432, 410, 411, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (107307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [63, 423, 32, 452, 405, 430, 431], ⟨areaIndex (0, 1, 6), true, ((mkRat (292961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [63, 423, 32, 452, 6, 9, 433], ⟨areaIndex (0, 4, 6), true, ((mkRat (61529) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 3, 8, true⟩, [63, 423, 32, 452, 63], ⟨areaIndex (3, 6, 8), false, ((mkRat (74259) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 447, 47, 46, 413, 436, 437], ⟨areaIndex (1, 2, 9), true, ((mkRat (222847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 447, 47, 46, 450, 419, 399], ⟨areaIndex (1, 6, 9), true, ((mkRat (41291) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [69, 447, 47, 46, 443, 40, 423], ⟨areaIndex (3, 6, 9), true, ((mkRat (5561) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 451, 455], ⟨areaIndex (0, 1, 3), true, ((mkRat (553599) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [444, 456, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (795719) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 426, 449], ⟨areaIndex (0, 7, 8), true, ((mkRat (108689) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [428, 458, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (104899) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [26, 459, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (87791) 250000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [420, 26, 447], ⟨areaIndex (1, 7, 8), true, ((mkRat (337059) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [452, 422, 443], ⟨areaIndex (2, 3, 4), true, ((mkRat (441723) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [422, 425, 444], ⟨areaIndex (2, 4, 7), true, ((mkRat (20081) 40000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [47, 445, 49], ⟨areaIndex (4, 6, 8), true, ((mkRat (60881) 200000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [46, 47, 447], ⟨areaIndex (4, 7, 8), true, ((mkRat (72549) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 461, 54, 52, 55], ⟨areaIndex (0, 1, 2), true, ((mkRat (35801) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 456, 6, 451, 55], ⟨areaIndex (0, 2, 6), true, ((mkRat (22767) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 462, 6, 410, 55], ⟨areaIndex (0, 2, 7), true, ((mkRat (136019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 410, 456, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (167641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [414, 474, 20, 9, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (122561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 411, 5, 62], ⟨areaIndex (0, 3, 7), true, ((mkRat (151953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [441, 476, 42, 9, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (74763) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 8⟩), [42, 20, 40, 438, 457], ⟨areaIndex (1, 3, 7), true, ((mkRat (15843) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [467, 2, 414, 6, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (56683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [416, 2, 23, 9, 117], ⟨areaIndex (1, 3, 4), true, ((mkRat (89131) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [46, 2, 23, 462, 117], ⟨areaIndex (1, 4, 7), true, ((mkRat (147219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [477, 432, 46, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (16049) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [466, 16, 26, 463, 53], ⟨areaIndex (7, 8, 9), true, ((mkRat (52111) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [32, 461, 465, 5, 464, 474, 56], ⟨areaIndex (1, 2, 6), true, ((mkRat (163141) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 462, 40, 2, 478, 456, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (18319) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [481, 16, 46, 431, 23, 463, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (27989) 200000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 486, 477, 424, 476, 23, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (189767) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 32, 441, 472, 433, 452, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (96443) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [470, 474, 463, 475, 433, 40, 58], ⟨areaIndex (3, 6, 8), true, ((mkRat (79919) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [431, 46, 26, 462, 16, 481, 69], ⟨areaIndex (0, 1, 9), true, ((mkRat (251959) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 444, 467, 15, 6, 40, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (4939) 50000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 469, 9, 32, 6, 489, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (2147) 8000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 445, 9, 453, 6, 460, 62], ⟨areaIndex (0, 6, 9), true, ((mkRat (5871) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 483, 468, 16, 473, 47, 58], ⟨areaIndex (2, 8, 9), true, ((mkRat (103841) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 483, 477, 16, 476, 47, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (130487) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 474, 455], ⟨areaIndex (0, 1, 3), true, ((mkRat (276801) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 490, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (437959) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [482, 9, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (245057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [47, 498, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (431057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 492, 449], ⟨areaIndex (0, 7, 8), true, ((mkRat (543519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [15, 493, 446], ⟨areaIndex (0, 7, 9), true, ((mkRat (95281) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [491, 484, 485], ⟨areaIndex (1, 2, 7), true, ((mkRat (408473) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [494, 458, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (52461) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [495, 487, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (206627) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [486, 26, 483], ⟨areaIndex (1, 7, 8), true, ((mkRat (337167) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [452, 488, 475], ⟨areaIndex (2, 3, 4), true, ((mkRat (441813) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [482, 495, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (351879) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [46, 47, 483], ⟨areaIndex (4, 7, 8), true, ((mkRat (145111) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 20, 474, 455, 9, 480], ⟨areaIndex (3, 4, 6), true, ((mkRat (30641) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [51, 20, 474, 455, 462, 481, 477], ⟨areaIndex (4, 6, 7), true, ((mkRat (4211) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 20, 474, 455, 498, 23, 482], ⟨areaIndex (4, 6, 9), true, ((mkRat (29613) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [51, 20, 474, 455, 501, 486, 454], ⟨areaIndex (6, 7, 9), true, ((mkRat (29727) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [53, 26, 16, 490, 500, 505], ⟨areaIndex (7, 8, 9), true, ((mkRat (104243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [55, 509, 456, 474, 5, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (28459) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [55, 509, 456, 474, 500, 42, 508], ⟨areaIndex (6, 7, 8), true, ((mkRat (182201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [56, 489, 492, 474, 2, 480, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (29291) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [58, 510, 15, 456, 9, 476], ⟨areaIndex (0, 3, 6), true, ((mkRat (20957) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [58, 510, 15, 456, 5, 506, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (126379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [59, 47, 16, 498, 514, 488, 32], ⟨areaIndex (2, 6, 9), true, ((mkRat (10797) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 47, 16, 498, 476, 477, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (2683) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [63, 489, 32, 518, 471, 496, 497], ⟨areaIndex (0, 1, 6), true, ((mkRat (18337) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [63, 489, 32, 518, 6, 9, 499], ⟨areaIndex (0, 4, 6), true, ((mkRat (492239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 3, 8, true⟩, [63, 489, 32, 518, 63], ⟨areaIndex (3, 6, 8), false, ((mkRat (185641) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 513, 47, 46, 479, 502, 503], ⟨areaIndex (1, 2, 9), true, ((mkRat (22311) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 513, 47, 46, 516, 485, 465], ⟨areaIndex (1, 6, 9), true, ((mkRat (6609) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [69, 513, 47, 46, 509, 40, 489], ⟨areaIndex (3, 6, 9), true, ((mkRat (55621) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 517, 521], ⟨areaIndex (0, 1, 3), true, ((mkRat (8657) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [510, 522, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (795789) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 492, 515], ⟨areaIndex (0, 7, 8), true, ((mkRat (67947) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [494, 524, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (419951) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [26, 525, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (14049) 40000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [486, 26, 513], ⟨areaIndex (1, 7, 8), true, ((mkRat (84297) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [518, 488, 509], ⟨areaIndex (2, 3, 4), true, ((mkRat (441829) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [488, 491, 510], ⟨areaIndex (2, 4, 7), true, ((mkRat (62777) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [47, 511, 49], ⟨areaIndex (4, 6, 8), true, ((mkRat (76113) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [46, 47, 513], ⟨areaIndex (4, 7, 8), true, ((mkRat (290243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 527, 54, 52, 55], ⟨areaIndex (0, 1, 2), true, ((mkRat (89593) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 522, 6, 517, 55], ⟨areaIndex (0, 2, 6), true, ((mkRat (113843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 528, 6, 476, 55], ⟨areaIndex (0, 2, 7), true, ((mkRat (68019) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 476, 522, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (167657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [480, 540, 20, 9, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (122567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 477, 5, 62], ⟨areaIndex (0, 3, 7), true, ((mkRat (151963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [507, 542, 42, 9, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (2991) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 8⟩), [42, 20, 40, 504, 523], ⟨areaIndex (1, 3, 7), true, ((mkRat (15851) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [533, 2, 480, 6, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (56691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [482, 2, 23, 9, 117], ⟨areaIndex (1, 3, 4), true, ((mkRat (178267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [46, 2, 23, 528, 117], ⟨areaIndex (1, 4, 7), true, ((mkRat (14723) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [543, 498, 46, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (128403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [532, 16, 26, 529, 53], ⟨areaIndex (7, 8, 9), true, ((mkRat (104253) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [32, 527, 531, 5, 530, 540, 56], ⟨areaIndex (1, 2, 6), true, ((mkRat (163261) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 528, 40, 2, 544, 522, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (146591) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [547, 16, 46, 497, 23, 529, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (69987) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 552, 543, 490, 542, 23, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (23727) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 32, 507, 538, 499, 518, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (96457) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [536, 540, 529, 541, 499, 40, 58], ⟨areaIndex (3, 6, 8), true, ((mkRat (159873) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [497, 46, 26, 528, 16, 547, 69], ⟨areaIndex (0, 1, 9), true, ((mkRat (251991) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 510, 533, 15, 6, 40, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (19759) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 535, 9, 32, 6, 555, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (134201) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 511, 9, 519, 6, 526, 62], ⟨areaIndex (0, 6, 9), true, ((mkRat (117439) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 549, 534, 16, 539, 47, 58], ⟨areaIndex (2, 8, 9), true, ((mkRat (51937) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 549, 543, 16, 542, 47, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (3263) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 540, 521], ⟨areaIndex (0, 1, 3), true, ((mkRat (554049) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 556, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (437991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [548, 9, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (61267) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [47, 564, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (107767) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 558, 515], ⟨areaIndex (0, 7, 8), true, ((mkRat (543603) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [15, 559, 512], ⟨areaIndex (0, 7, 9), true, ((mkRat (476513) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [557, 550, 551], ⟨areaIndex (1, 2, 7), true, ((mkRat (408647) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [560, 524, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (26249) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [561, 553, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (51667) 125000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [552, 26, 549], ⟨areaIndex (1, 7, 8), true, ((mkRat (337227) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [518, 554, 541], ⟨areaIndex (2, 3, 4), true, ((mkRat (22093) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [548, 561, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (351923) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [46, 47, 549], ⟨areaIndex (4, 7, 8), true, ((mkRat (290253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 20, 540, 521, 9, 546], ⟨areaIndex (3, 4, 6), true, ((mkRat (15321) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [51, 20, 540, 521, 528, 547, 543], ⟨areaIndex (4, 6, 7), true, ((mkRat (52643) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 20, 540, 521, 564, 23, 548], ⟨areaIndex (4, 6, 9), true, ((mkRat (14809) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [51, 20, 540, 521, 567, 552, 520], ⟨areaIndex (6, 7, 9), true, ((mkRat (7433) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 4, false⟩, [53, 26, 16, 556, 6, 545, 66], ⟨areaIndex (2, 4, 9), false, ((mkRat (97683) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [53, 26, 16, 556, 566, 571], ⟨areaIndex (7, 8, 9), true, ((mkRat (5213) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [55, 575, 522, 540, 566, 42, 574], ⟨areaIndex (6, 7, 8), true, ((mkRat (91111) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [56, 555, 558, 540, 2, 546, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (7323) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [58, 576, 15, 522, 9, 542], ⟨areaIndex (0, 3, 6), true, ((mkRat (83831) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [58, 576, 15, 522, 5, 572, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (126383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [59, 47, 16, 564, 538, 554, 32], ⟨areaIndex (2, 6, 9), true, ((mkRat (53987) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 47, 16, 564, 542, 543, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (26831) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [63, 555, 32, 584, 537, 562, 563], ⟨areaIndex (0, 1, 6), true, ((mkRat (18349) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [63, 555, 32, 584, 6, 9, 565], ⟨areaIndex (0, 4, 6), true, ((mkRat (246121) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 3, 8, true⟩, [63, 555, 32, 584, 63], ⟨areaIndex (3, 6, 8), false, ((mkRat (185639) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 580, 47, 46, 545, 568, 569], ⟨areaIndex (1, 2, 9), true, ((mkRat (111603) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 580, 47, 46, 582, 551, 531], ⟨areaIndex (1, 6, 9), true, ((mkRat (82623) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [69, 580, 47, 46, 575, 40, 555], ⟨areaIndex (3, 6, 9), true, ((mkRat (111251) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 583, 587], ⟨areaIndex (0, 1, 3), true, ((mkRat (277123) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [576, 588, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (397907) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 558, 581], ⟨areaIndex (0, 7, 8), true, ((mkRat (67953) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [560, 590, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (5251) 12500))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [26, 591, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (175623) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [552, 26, 580], ⟨areaIndex (1, 7, 8), true, ((mkRat (168617) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [584, 554, 575], ⟨areaIndex (2, 3, 4), true, ((mkRat (88373) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [554, 557, 576], ⟨areaIndex (2, 4, 7), true, ((mkRat (502281) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [47, 577, 49], ⟨areaIndex (4, 6, 8), true, ((mkRat (38059) 125000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [46, 47, 580], ⟨areaIndex (4, 7, 8), true, ((mkRat (14513) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 593, 54, 52, 55], ⟨areaIndex (0, 1, 2), true, ((mkRat (89633) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 588, 6, 583, 55], ⟨areaIndex (0, 2, 6), true, ((mkRat (56923) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 594, 6, 542, 55], ⟨areaIndex (0, 2, 7), true, ((mkRat (34011) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [546, 583, 20, 9, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (122569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 543, 5, 62], ⟨areaIndex (0, 3, 7), true, ((mkRat (75983) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [573, 607, 42, 9, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (74779) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 8⟩), [42, 20, 40, 570, 589], ⟨areaIndex (1, 3, 7), true, ((mkRat (12683) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [599, 2, 546, 6, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (113387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [548, 2, 23, 9, 117], ⟨areaIndex (1, 3, 4), true, ((mkRat (178269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [46, 2, 23, 594, 117], ⟨areaIndex (1, 4, 7), true, ((mkRat (29447) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [608, 564, 46, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (128407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [598, 16, 26, 595, 53], ⟨areaIndex (7, 8, 9), true, ((mkRat (13033) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [32, 593, 597, 5, 596, 583, 56], ⟨areaIndex (1, 2, 6), true, ((mkRat (40827) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 594, 40, 2, 609, 588, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (29321) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [612, 16, 46, 563, 23, 595, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (8749) 62500))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 32, 573, 604, 565, 584, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (192923) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [602, 583, 595, 606, 565, 40, 58], ⟨areaIndex (3, 6, 8), true, ((mkRat (79943) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [563, 46, 26, 594, 16, 612, 69], ⟨areaIndex (0, 1, 9), true, ((mkRat (126001) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 576, 599, 15, 6, 40, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (98801) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 601, 9, 32, 6, 619, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (67103) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 577, 9, 585, 6, 592, 62], ⟨areaIndex (0, 6, 9), true, ((mkRat (58723) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 614, 600, 16, 605, 47, 58], ⟨areaIndex (2, 8, 9), true, ((mkRat (20777) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 614, 608, 16, 607, 47, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (32633) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 620, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (219001) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [613, 9, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (15317) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [47, 627, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (13471) 31250))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 622, 581], ⟨areaIndex (0, 7, 8), true, ((mkRat (271817) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [15, 623, 578], ⟨areaIndex (0, 7, 9), true, ((mkRat (59569) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [621, 615, 616], ⟨areaIndex (1, 2, 7), true, ((mkRat (204357) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [624, 590, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (420091) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [617, 26, 614], ⟨areaIndex (1, 7, 8), true, ((mkRat (10539) 31250))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [584, 618, 606], ⟨areaIndex (2, 3, 4), true, ((mkRat (707) 1600))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [613, 625, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (351939) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [46, 47, 614], ⟨areaIndex (4, 7, 8), true, ((mkRat (36283) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [51, 20, 583, 587, 594, 612, 608], ⟨areaIndex (4, 6, 7), true, ((mkRat (10529) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 20, 583, 587, 627, 23, 613], ⟨areaIndex (4, 6, 9), true, ((mkRat (118481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [51, 20, 583, 587, 630, 617, 586], ⟨areaIndex (6, 7, 9), true, ((mkRat (148669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [53, 26, 16, 620, 629, 633], ⟨areaIndex (7, 8, 9), true, ((mkRat (104267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [55, 606, 588, 583, 629, 42, 636], ⟨areaIndex (6, 7, 8), true, ((mkRat (182229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [56, 619, 622, 583, 2, 611, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (117169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [58, 637, 15, 588, 9, 607], ⟨areaIndex (0, 3, 6), true, ((mkRat (10479) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [58, 637, 15, 588, 5, 634, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (25277) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [59, 47, 16, 627, 604, 618, 32], ⟨areaIndex (2, 6, 9), true, ((mkRat (13497) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [63, 619, 32, 644, 603, 593, 626], ⟨areaIndex (0, 1, 6), true, ((mkRat (293669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [63, 619, 32, 644, 6, 9, 628], ⟨areaIndex (0, 4, 6), true, ((mkRat (492243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [69, 640, 47, 46, 610, 631, 632], ⟨areaIndex (1, 2, 9), true, ((mkRat (223241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [69, 640, 47, 46, 642, 616, 597], ⟨areaIndex (1, 6, 9), true, ((mkRat (165253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [69, 640, 47, 46, 606, 40, 619], ⟨areaIndex (3, 6, 9), true, ((mkRat (55627) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 643, 646], ⟨areaIndex (0, 1, 3), true, ((mkRat (554333) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [637, 647, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (795823) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 622, 641], ⟨areaIndex (0, 7, 8), true, ((mkRat (543641) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [624, 648, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (210063) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [26, 649, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (351253) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [617, 26, 640], ⟨areaIndex (1, 7, 8), true, ((mkRat (337251) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [644, 618, 606], ⟨areaIndex (2, 3, 4), true, ((mkRat (441877) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [644, 32, 619], ⟨areaIndex (2, 3, 8), true, ((mkRat (379271) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [644, 645, 650], ⟨areaIndex (2, 3, 9), true, ((mkRat (69123) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [618, 621, 637], ⟨areaIndex (2, 4, 7), true, ((mkRat (15697) 31250))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [621, 645, 639], ⟨areaIndex (2, 7, 9), true, ((mkRat (177723) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [47, 638, 49], ⟨areaIndex (4, 6, 8), true, ((mkRat (304481) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [46, 47, 640], ⟨areaIndex (4, 7, 8), true, ((mkRat (290267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 651, 54, 52, 55], ⟨areaIndex (0, 1, 2), true, ((mkRat (179301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 647, 6, 643, 55], ⟨areaIndex (0, 2, 6), true, ((mkRat (113847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 652, 6, 607, 55], ⟨areaIndex (0, 2, 7), true, ((mkRat (68023) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 608, 5, 62], ⟨areaIndex (0, 3, 7), true, ((mkRat (151967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [635, 667, 42, 9, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (149561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [613, 2, 23, 9, 117], ⟨areaIndex (1, 3, 4), true, ((mkRat (17827) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [46, 2, 23, 652, 117], ⟨areaIndex (1, 4, 7), true, ((mkRat (36809) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [668, 627, 46, 9, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (16051) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [656, 16, 26, 653, 53], ⟨areaIndex (7, 8, 9), true, ((mkRat (26067) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [32, 651, 655, 5, 654, 643, 56], ⟨areaIndex (1, 2, 6), true, ((mkRat (81663) 500000))⟩⟩,
    ⟨.relation (.six 1 8 2 4 7 9), [660, 26, 46, 654, 661, 22, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (173291) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 32, 635, 665, 628, 644, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (192927) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [663, 643, 653, 606, 628, 40, 58], ⟨areaIndex (3, 6, 8), true, ((mkRat (15989) 100000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [626, 46, 26, 652, 16, 670, 69], ⟨areaIndex (0, 1, 9), true, ((mkRat (126003) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 662, 9, 32, 6, 676, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (4194) 15625))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 638, 9, 645, 6, 650, 62], ⟨areaIndex (0, 6, 9), true, ((mkRat (117449) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 672, 660, 16, 666, 47, 58], ⟨areaIndex (2, 8, 9), true, ((mkRat (10389) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 672, 668, 16, 667, 47, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (16317) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 677, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (219003) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [657, 54, 55], ⟨areaIndex (0, 2, 4), false, ((mkRat (750323) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [658, 54, 56], ⟨areaIndex (0, 2, 8), false, ((mkRat (154039) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [671, 9, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (245073) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [47, 685, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (431073) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 678, 641], ⟨areaIndex (0, 7, 8), true, ((mkRat (108729) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [15, 679, 639], ⟨areaIndex (0, 7, 9), true, ((mkRat (476567) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [644, 32, 676], ⟨areaIndex (2, 3, 8), true, ((mkRat (15171) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [671, 681, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (43993) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [46, 47, 672], ⟨areaIndex (4, 7, 8), true, ((mkRat (72567) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 20, 643, 646, 9, 669], ⟨areaIndex (3, 4, 6), true, ((mkRat (12257) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [51, 20, 643, 646, 652, 670, 668], ⟨areaIndex (4, 6, 7), true, ((mkRat (210583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 3, true⟩, [55, 692, 647, 643, 55], ⟨areaIndex (0, 3, 6), false, ((mkRat (74971) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [58, 693, 15, 647, 9, 667], ⟨areaIndex (0, 3, 6), true, ((mkRat (33533) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [58, 693, 15, 647, 58], ⟨areaIndex (0, 4, 6), false, ((mkRat (41767) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [63, 676, 32, 644, 664, 651, 682], ⟨areaIndex (0, 1, 6), true, ((mkRat (58741) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 2, true⟩, [66, 47, 680, 674, 683, 684], ⟨areaIndex (0, 2, 9), false, ((mkRat (667753) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 683 (0, 2, 4) true, [((mkRat (750323) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 651 (0, 1, 3) false, [((mkRat (-554333) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 687 (0, 7, 8) true, [((mkRat (-108729) 200000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 652 (0, 4, 7) false, [((mkRat (-795823) 1000000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 686 (0, 4, 8) false, [((mkRat (-431073) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 689 (2, 3, 8) true, [((mkRat (-15171) 40000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 42 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 691 (4, 7, 8) true, [((mkRat (-72567) 250000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 22 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 673 (1, 2, 6) true, [((mkRat (-81663) 500000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 665 (0, 2, 6) true, [((mkRat (-113847) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 40 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 662 (4, 6, 8) true, [((mkRat (-304481) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 697 (0, 1, 6) false, [((mkRat (-58741) 200000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 671 (3, 4, 9) false, [((mkRat (-141051) 125000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 659 (2, 3, 9) true, [((mkRat (-69123) 200000), []), (1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 681 (3, 8, 9) true, [((mkRat (-16317) 125000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 15 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 678 (0, 6, 8) true, [((mkRat (-4194) 15625), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 675 (2, 4, 6) false, [((mkRat (-192927) 1000000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 32 (2, 6, 8) true, [((mkRat (-93) 1000), []), (1, [1, 7]), (-1, [1, 11]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 695 (0, 3, 6) true, [((mkRat (-33533) 200000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 694 (0, 3, 6) true, [((mkRat (74971) 200000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 647 (0, 4, 6) false, [((mkRat (-492243) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 696 (0, 4, 6) false, [((mkRat (41767) 62500), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 117 (0, 4, 9) false, [((mkRat (561413) 1000000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.endpoint 688 (0, 7, 9) true, [((mkRat (-476567) 1000000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 49 (6, 8, 9) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.pentagon ⟨⟨(0, 2, 3, 9, 4), true, ((mkRat (3049) 10000), (mkRat (2939) 5000), (mkRat (3583) 10000)), ⟨.record 5, (mkRat (93) 1000)⟩, ⟨.record 659, (mkRat (69123) 200000)⟩, ⟨.record 671, (mkRat (16051) 125000)⟩, ⟨.record 6, (mkRat (199483) 500000)⟩, ⟨.record 698, (mkRat (667753) 1000000)⟩, ⟨.record 685, (mkRat (245073) 1000000)⟩, ⟨.record 579, (mkRat (97683) 200000)⟩⟩, false, ⟨.record 117, (mkRat (561413) 1000000)⟩⟩, [((mkRat (-250897) 250000), [1]), ((mkRat (1565001) 1000000), [1, 13])]⟩,
    ⟨.endpoint 690 (3, 4, 8) false, [((mkRat (-168993) 125000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 644 (2, 3, 6) true, [((mkRat (-25277) 200000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 692 (3, 4, 6) true, [((mkRat (87743) 100000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 47 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 20 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 680 (2, 8, 9) true, [((mkRat (-10389) 100000), []), (1, [1, 11]), (-1, [1, 13]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (5387) 10000), (mkRat (1313) 2000)), ⟨.record 42, (mkRat (93) 1000)⟩, ⟨.record 691, (mkRat (72567) 250000)⟩, ⟨.record 686, (mkRat (431073) 1000000)⟩, ⟨.record 667, (mkRat (151967) 1000000)⟩, ⟨.record 67, (mkRat (114092103123) 250000000000)⟩, ⟨.record 9, (mkRat (118469530919) 125000000000)⟩, ⟨.record 58, (mkRat (242963505639) 250000000000)⟩⟩, false, ⟨.record 55, (mkRat (24741688561) 25000000000)⟩⟩, [((mkRat (-225030001) 100000000), []), ((mkRat (225030001) 100000000), [2, 3]), ((mkRat (-24741688561) 25000000000), [2, 8]), ((mkRat (-225030001) 100000000), [3, 9]), ((mkRat (225030001) 100000000), [8]), ((mkRat (24741688561) 25000000000), [9])]⟩,
    ⟨.endpoint 46 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩],
    [⟨0, 2, true, ((mkRat (107037) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (750323) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (554333) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (688201) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (25749) 31250))⟩,
    ⟨5, 10, true, ((mkRat (248761) 500000))⟩,
    ⟨6, 3, true, ((mkRat (1509) 15625))⟩,
    ⟨7, 1, false, ((mkRat (329087) 500000))⟩,
    ⟨8, 9, true, ((mkRat (292119) 1000000))⟩,
    ⟨8, 10, false, ((mkRat (203971) 250000))⟩,
    ⟨9, 9, false, ((mkRat (596463) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (506627) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (699039) 1000000))⟩,
    ⟨10, 0, false, ((mkRat (956829) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (255497) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (86487) 500000))⟩,
    ⟨13, 6, false, ((mkRat (404991) 500000))⟩,
    ⟨14, 7, false, ((mkRat (576703) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (76739) 250000))⟩,
    ⟨16, 12, true, ((mkRat (92793) 250000))⟩,
    ⟨17, 13, true, ((mkRat (282127) 500000))⟩,
    ⟨18, 12, false, ((mkRat (379773) 500000))⟩,
    ⟨19, 7, true, ((mkRat (182667) 1000000))⟩,
    ⟨20, 6, true, ((mkRat (1128) 3125))⟩,
    ⟨21, 6, true, ((mkRat (417503) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (31977) 62500))⟩,
    ⟨23, 7, true, ((mkRat (55607) 250000))⟩,
    ⟨24, 7, false, ((mkRat (35229) 62500))⟩,
    ⟨25, 6, true, ((mkRat (128431) 250000))⟩,
    ⟨26, 6, false, ((mkRat (794603) 1000000))⟩,
    ⟨27, 12, false, ((mkRat (378281) 500000))⟩,
    ⟨28, 13, true, ((mkRat (584993) 1000000))⟩,
    ⟨29, 12, false, ((mkRat (729597) 1000000))⟩,
    ⟨30, 2, false, ((mkRat (46617) 200000))⟩,
    ⟨30, 3, false, ((mkRat (2241) 10000))⟩,
    ⟨31, 13, true, ((mkRat (641269) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (99749) 250000))⟩,
    ⟨0, 2, true, ((mkRat (1413) 10000))⟩,
    ⟨4, 8, true, ((mkRat (412017) 500000))⟩,
    ⟨6, 3, true, ((mkRat (24299) 250000))⟩,
    ⟨7, 1, false, ((mkRat (655403) 1000000))⟩,
    ⟨8, 9, true, ((mkRat (164899) 500000))⟩,
    ⟨8, 10, false, ((mkRat (397839) 500000))⟩,
    ⟨32, 10, true, ((mkRat (126763) 250000))⟩,
    ⟨32, 11, true, ((mkRat (362737) 500000))⟩,
    ⟨9, 9, false, ((mkRat (584431) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (530301) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (755301) 1000000))⟩,
    ⟨10, 0, false, ((mkRat (933233) 1000000))⟩,
    ⟨33, 7, true, ((mkRat (237263) 1000000))⟩,
    ⟨34, 7, false, ((mkRat (555759) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (79013) 100000))⟩,
    ⟨13, 9, true, ((mkRat (332549) 1000000))⟩,
    ⟨35, 13, false, ((mkRat (173371) 200000))⟩,
    ⟨16, 12, true, ((mkRat (386717) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (36451) 50000))⟩,
    ⟨19, 7, true, ((mkRat (131919) 500000))⟩,
    ⟨36, 7, false, ((mkRat (480551) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (526639) 1000000))⟩,
    ⟨26, 6, false, ((mkRat (193991) 250000))⟩,
    ⟨37, 12, false, ((mkRat (716719) 1000000))⟩,
    ⟨29, 12, false, ((mkRat (133503) 200000))⟩,
    ⟨30, 2, false, ((mkRat (116279) 500000))⟩,
    ⟨30, 3, false, ((mkRat (193141) 1000000))⟩,
    ⟨38, 8, true, ((mkRat (1341) 1600))⟩,
    ⟨0, 1, true, ((mkRat (3999) 10000))⟩,
    ⟨0, 2, true, ((mkRat (141897) 1000000))⟩,
    ⟨6, 3, true, ((mkRat (99653) 1000000))⟩,
    ⟨7, 1, false, ((mkRat (648127) 1000000))⟩,
    ⟨8, 9, true, ((mkRat (42487) 125000))⟩,
    ⟨8, 10, false, ((mkRat (789847) 1000000))⟩,
    ⟨9, 9, false, ((mkRat (7243) 12500))⟩,
    ⟨9, 10, true, ((mkRat (539383) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (194029) 250000))⟩,
    ⟨10, 0, false, ((mkRat (916611) 1000000))⟩,
    ⟨35, 13, false, ((mkRat (108157) 125000))⟩,
    ⟨16, 12, true, ((mkRat (24417) 62500))⟩,
    ⟨39, 12, true, ((mkRat (4891) 12500))⟩,
    ⟨19, 7, true, ((mkRat (136001) 500000))⟩,
    ⟨36, 7, false, ((mkRat (463363) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (530839) 1000000))⟩,
    ⟨26, 6, false, ((mkRat (757767) 1000000))⟩,
    ⟨29, 12, false, ((mkRat (328081) 500000))⟩,
    ⟨30, 2, false, ((mkRat (3601) 15625))⟩,
    ⟨30, 3, false, ((mkRat (9629) 50000))⟩,
    ⟨38, 8, true, ((mkRat (210317) 250000))⟩],
    [((mkRat (554333) 1000000), (mkRat (916611) 1000000)), ((mkRat (3999) 10000), (mkRat (648127) 1000000)), ((mkRat (141897) 1000000), (mkRat (3601) 15625)), ((mkRat (99653) 1000000), (mkRat (9629) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (530839) 1000000), (mkRat (757767) 1000000)), ((mkRat (136001) 500000), (mkRat (463363) 1000000)), ((mkRat (210317) 250000), 1), ((mkRat (42487) 125000), (mkRat (7243) 12500)), ((mkRat (539383) 1000000), (mkRat (789847) 1000000)), ((mkRat (194029) 250000), 1), ((mkRat (4891) 12500), (mkRat (328081) 500000)), ((mkRat (641269) 1000000), (mkRat (108157) 125000))]⟩⟩

def ppmp_node_rmpppmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1521312283) 15625000000)),
    .box (0, 3, 9) true ((mkRat (-7656988763) 15625000000)),
    .box (0, 4, 6) false ((mkRat (-22080227673) 50000000000)),
    .box (0, 4, 9) false ((mkRat (-1404056247) 6250000000)),
    .box (0, 7, 9) true ((mkRat (-39818144953) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-90097483823) 500000000000)),
    .box (1, 3, 9) true ((mkRat (85830023) 12500000000)),
    .box (1, 6, 7) true ((mkRat (85963132219) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-138011791319) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (15649101937) 500000000000)),
    .box (2, 4, 9) false ((mkRat (-35281169143) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (2728421117) 31250000000)),
    .box (2, 7, 9) true ((mkRat (-119199535529) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-1111213301) 200000000000)),
    .box (3, 6, 9) false ((mkRat (18679601461) 250000000000)),
    .box (4, 6, 7) true ((mkRat (36445635101) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (30393721523) 1000000000000)),
    .box (6, 8, 9) true ((mkRat (44039938053) 500000000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .support ⟨(6, 8, 9), [], 2, ((2, 6, 9), true)⟩ 0 2 true],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (2216777667) 10000000000))),
    (.floor (0, 1, 3) false, ((mkRat (554333) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (294261575387) 1000000000000))),
    (.floor (0, 1, 9) false, ((mkRat (2711242703) 12500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (3999) 10000))),
    (.floor (0, 2, 6) true, ((mkRat (543867999) 5000000000))),
    (.floor (0, 2, 7) true, ((mkRat (169905513) 1250000000))),
    (.floor (0, 3, 4) true, ((mkRat (746575971) 781250000))),
    (.floor (0, 3, 7) true, ((mkRat (13679) 125000))),
    (.floor (0, 3, 8) true, ((mkRat (9282573453) 15625000000))),
    (.floor (0, 4, 6) false, ((mkRat (22080227673) 50000000000))),
    (.floor (0, 4, 7) false, ((mkRat (456049653) 625000000))),
    (.floor (0, 4, 9) false, ((mkRat (1404056247) 6250000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (124690297083) 1000000000000))),
    (.floor (1, 2, 8) true, ((mkRat (387688818239) 1000000000000))),
    (.floor (1, 3, 4) true, ((mkRat (151765606991) 1000000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (416513752659) 1000000000000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (594080337597) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (916611) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (723982448517) 1000000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (648127) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (985859538259) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (923463170449) 1000000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (10121681773) 12500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (120766042989) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (178126178063) 250000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (102083234479) 125000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (19450727773) 25000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (615039421139) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (10457751947) 15625000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (580307780749) 1000000000000))),
    (.cap (2, 3, 9) true .box, ((mkRat (3257667033) 6250000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (345097) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (393940527421) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (296128770991) 500000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (28474988761) 62500000000))),
    (.cap (6, 7, 8) true .box, ((mkRat (170484091671) 500000000000)))], #[⟨.relation (.fan (0, 1, 7) 6), [23, 3, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (480261) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [26, 4, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (402899) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [42, 14, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (51331) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [53, 42, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (105301) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 10, 12, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (17751) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [19, 69, 20, 9, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (12047) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 33, 5, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (145707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [34, 71, 37, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (140259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [35, 2, 22, 9, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (23153) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 9⟩), [39, 2, 22, 12, 68], ⟨areaIndex (1, 4, 6), true, ((mkRat (9443) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [41, 2, 22, 13, 68], ⟨areaIndex (1, 4, 7), true, ((mkRat (29063) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [72, 12, 70, 13, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (18999) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [72, 67, 40, 9, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (16779) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [72, 14, 41, 9, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (124601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [37, 65, 25, 71, 54], ⟨areaIndex (1, 3, 7), true, ((mkRat (104469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 67, 40, 11, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (344343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [77, 16, 42, 11, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (1896) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 8), [30, 65, 24, 8, 18, 15, 54], ⟨areaIndex (1, 2, 6), true, ((mkRat (36319) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 9), [73, 16, 78, 66, 22, 11, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (172177) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [75, 16, 41, 66, 22, 80, 53], ⟨areaIndex (1, 7, 9), true, ((mkRat (116501) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [72, 3, 13, 20, 71, 74, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (62327) 500000))⟩⟩,
    ⟨.relation (.six 2 3 0 4 6 7), [12, 28, 76, 5, 15, 27, 52], ⟨areaIndex (2, 3, 6), true, ((mkRat (97233) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 30, 77, 7, 67, 86, 50], ⟨areaIndex (2, 4, 6), true, ((mkRat (179003) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [9, 31, 77, 8, 67, 28, 50], ⟨areaIndex (2, 4, 7), true, ((mkRat (379463) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [66, 78, 26, 9, 16, 73, 62], ⟨areaIndex (0, 1, 9), true, ((mkRat (52781) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [40, 69, 80, 70, 67, 36, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (4939) 40000))⟩⟩,
    ⟨.relation (.six 4 7 1 2 8 9), [18, 41, 32, 75, 26, 88, 63], ⟨areaIndex (1, 2, 9), true, ((mkRat (93129) 500000))⟩⟩,
    ⟨.relation (.six 4 7 1 6 8 9), [24, 41, 43, 75, 26, 76, 63], ⟨areaIndex (1, 6, 9), true, ((mkRat (117639) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 38, 9, 30, 6, 90, 57], ⟨areaIndex (0, 6, 8), true, ((mkRat (245327) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 6), [70, 80, 12, 37, 69, 40, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (30981) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 42, 27, 16, 6, 81, 49], ⟨areaIndex (2, 8, 9), true, ((mkRat (19457) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 89, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (89981) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [78, 9, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (270483) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [42, 97, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (456483) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 93, 94], ⟨areaIndex (0, 7, 8), true, ((mkRat (462251) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [29, 82, 85], ⟨areaIndex (1, 2, 7), true, ((mkRat (36293) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [81, 83, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (386521) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [26, 92, 43], ⟨areaIndex (1, 6, 8), true, ((mkRat (303639) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [84, 26, 44], ⟨areaIndex (1, 7, 8), true, ((mkRat (302501) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [29, 30, 94], ⟨areaIndex (2, 7, 8), true, ((mkRat (77481) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [78, 81, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (67789) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 20, 69, 3, 9, 73], ⟨areaIndex (3, 4, 6), true, ((mkRat (125653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [46, 20, 69, 3, 13, 75, 72], ⟨areaIndex (4, 6, 7), true, ((mkRat (40169) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 20, 69, 3, 97, 22, 78], ⟨areaIndex (4, 6, 9), true, ((mkRat (1893) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 2, true⟩, [47, 26, 16, 89, 45, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (557929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [47, 26, 16, 89, 2, 53], ⟨areaIndex (0, 4, 9), false, ((mkRat (129377) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [47, 26, 16, 89, 11, 101], ⟨areaIndex (3, 8, 9), true, ((mkRat (31491) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [47, 26, 16, 89, 99, 103], ⟨areaIndex (7, 8, 9), true, ((mkRat (98237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [49, 106, 12, 69, 11, 105], ⟨areaIndex (3, 6, 8), true, ((mkRat (62271) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [52, 107, 15, 12, 9, 71], ⟨areaIndex (0, 3, 6), true, ((mkRat (39647) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [52, 107, 15, 12, 5, 27, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (124141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [53, 42, 16, 97, 7, 87, 30], ⟨areaIndex (2, 6, 9), true, ((mkRat (26571) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [55, 95, 26, 91, 46, 5, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (400553) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 8), 9, 3, 6, true⟩, [56, 112, 26, 84, 20, 36, 113], ⟨areaIndex (3, 6, 9), true, ((mkRat (49487) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 7, 8, false⟩, [57, 106, 87, 115, 104, 37, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (5257) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [58, 113, 30, 115, 0, 1, 96], ⟨areaIndex (0, 1, 6), true, ((mkRat (80953) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [58, 113, 30, 115, 6, 9, 98], ⟨areaIndex (0, 4, 6), true, ((mkRat (501063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 3, 8, true⟩, [58, 113, 30, 115, 58], ⟨areaIndex (3, 6, 8), false, ((mkRat (363167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 1, 4, true⟩, [59, 118, 116, 115, 17, 73, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (117823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [63, 112, 42, 41, 17, 100, 18], ⟨areaIndex (1, 2, 9), true, ((mkRat (113503) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [63, 112, 42, 41, 73, 79, 101], ⟨areaIndex (1, 3, 9), true, ((mkRat (35891) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [63, 112, 42, 41, 123, 85, 102], ⟨areaIndex (1, 6, 9), true, ((mkRat (157147) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 114, 120], ⟨areaIndex (0, 1, 3), true, ((mkRat (2877) 5000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [107, 121, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (198727) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 93, 119], ⟨areaIndex (0, 7, 8), true, ((mkRat (506551) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [95, 124, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (417291) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [111, 125, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (398419) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [26, 126, 43], ⟨areaIndex (1, 6, 8), true, ((mkRat (343147) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [84, 26, 112], ⟨areaIndex (1, 7, 8), true, ((mkRat (153869) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [115, 87, 106], ⟨areaIndex (2, 3, 4), true, ((mkRat (428797) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [87, 29, 107], ⟨areaIndex (2, 4, 7), true, ((mkRat (29553) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [78, 111, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (68713) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 108, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (19197) 62500))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [41, 42, 112], ⟨areaIndex (4, 7, 8), true, ((mkRat (284237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 121, 6, 114, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (27899) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 71, 121, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (41889) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [73, 140, 20, 9, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (2044) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 72, 5, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (76137) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [136, 142, 37, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (15289) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 8⟩), [37, 20, 36, 131, 122], ⟨areaIndex (1, 3, 7), true, ((mkRat (62921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [78, 2, 22, 9, 110], ⟨areaIndex (1, 3, 4), true, ((mkRat (194123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [41, 2, 22, 128, 110], ⟨areaIndex (1, 4, 7), true, ((mkRat (159563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [143, 98, 138, 9, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (353383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [143, 97, 41, 9, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (16849) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [133, 16, 26, 129, 47], ⟨areaIndex (7, 8, 9), true, ((mkRat (523) 5000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [30, 127, 132, 5, 130, 140, 50], ⟨areaIndex (1, 2, 6), true, ((mkRat (168219) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 128, 36, 2, 144, 121, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (147719) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [146, 16, 41, 96, 22, 129, 53], ⟨areaIndex (1, 7, 9), true, ((mkRat (36417) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 30, 147, 139, 98, 115, 50], ⟨areaIndex (2, 4, 6), true, ((mkRat (200307) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [138, 140, 129, 141, 98, 36, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (5057) 31250))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [96, 41, 26, 128, 16, 146, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (28667) 100000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 107, 134, 15, 6, 36, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (607) 6250))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 137, 9, 30, 6, 154, 57], ⟨areaIndex (0, 6, 8), true, ((mkRat (272153) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 149, 135, 16, 8, 42, 52], ⟨areaIndex (2, 8, 9), true, ((mkRat (12737) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 149, 143, 16, 142, 42, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (132837) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 140, 120], ⟨areaIndex (0, 1, 3), true, ((mkRat (36523) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 155, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (47267) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [148, 9, 117], ⟨areaIndex (0, 4, 9), true, ((mkRat (289303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [42, 162, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (475303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 157, 119], ⟨areaIndex (0, 7, 8), true, ((mkRat (533377) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [156, 150, 151], ⟨areaIndex (1, 2, 7), true, ((mkRat (206529) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [158, 124, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (210951) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [152, 26, 149], ⟨areaIndex (1, 7, 8), true, ((mkRat (85817) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [115, 153, 141], ⟨areaIndex (2, 3, 4), true, ((mkRat (14227) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [148, 159, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (360629) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [41, 42, 149], ⟨areaIndex (4, 7, 8), true, ((mkRat (1453) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 20, 140, 120, 9, 145], ⟨areaIndex (3, 4, 6), true, ((mkRat (132443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [46, 20, 140, 120, 128, 146, 143], ⟨areaIndex (4, 6, 7), true, ((mkRat (219249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 20, 140, 120, 162, 22, 148], ⟨areaIndex (4, 6, 9), true, ((mkRat (399) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [47, 26, 16, 155, 164, 167], ⟨areaIndex (7, 8, 9), true, ((mkRat (11261) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [49, 171, 121, 140, 164, 37, 170], ⟨areaIndex (6, 7, 8), true, ((mkRat (37149) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [52, 172, 15, 121, 9, 142], ⟨areaIndex (0, 3, 6), true, ((mkRat (85481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [52, 172, 15, 121, 5, 168, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (127871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [55, 158, 26, 124, 46, 5, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (400533) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [58, 154, 30, 177, 0, 160, 161], ⟨areaIndex (0, 1, 6), true, ((mkRat (83777) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [58, 154, 30, 177, 6, 9, 163], ⟨areaIndex (0, 4, 6), true, ((mkRat (252787) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [63, 174, 42, 41, 17, 165, 166], ⟨areaIndex (1, 2, 9), true, ((mkRat (122111) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 176, 179], ⟨areaIndex (0, 1, 3), true, ((mkRat (59907) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [172, 180, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (817823) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 157, 175], ⟨areaIndex (0, 7, 8), true, ((mkRat (275449) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [152, 26, 174], ⟨areaIndex (1, 7, 8), true, ((mkRat (175639) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [177, 153, 171], ⟨areaIndex (2, 3, 4), true, ((mkRat (460621) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [153, 156, 172], ⟨areaIndex (2, 4, 7), true, ((mkRat (129169) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 173, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (3921) 12500))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [41, 42, 174], ⟨areaIndex (4, 7, 8), true, ((mkRat (29861) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 180, 6, 176, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (117041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 183, 6, 142, 49], ⟨areaIndex (0, 2, 7), true, ((mkRat (34729) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 142, 180, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (171673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [145, 192, 20, 9, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (26663) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 143, 5, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (154029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [169, 194, 37, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (156389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [148, 2, 22, 9, 110], ⟨areaIndex (1, 3, 4), true, ((mkRat (97977) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [41, 2, 22, 183, 110], ⟨areaIndex (1, 4, 7), true, ((mkRat (163681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [195, 163, 189, 9, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (372299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [195, 162, 41, 9, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (69409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [37, 151, 36, 185, 64], ⟨areaIndex (1, 3, 7), true, ((mkRat (68051) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [185, 16, 26, 184, 47], ⟨areaIndex (7, 8, 9), true, ((mkRat (11589) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 183, 36, 2, 200, 180, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (77859) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [197, 16, 41, 161, 22, 184, 53], ⟨areaIndex (1, 7, 9), true, ((mkRat (77483) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [9, 185, 195, 161, 194, 21, 52], ⟨areaIndex (1, 3, 8), true, ((mkRat (87759) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 8), [182, 30, 204, 190, 161, 177, 50], ⟨areaIndex (1, 2, 6), true, ((mkRat (90697) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 30, 198, 190, 163, 177, 50], ⟨areaIndex (2, 4, 6), true, ((mkRat (104619) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [189, 192, 184, 193, 163, 36, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (174831) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [161, 41, 26, 183, 16, 197, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (59367) 200000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 172, 186, 15, 6, 36, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (50929) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 188, 9, 30, 6, 207, 57], ⟨areaIndex (0, 6, 8), true, ((mkRat (280831) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 201, 187, 16, 191, 42, 52], ⟨areaIndex (2, 8, 9), true, ((mkRat (27769) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 201, 195, 16, 194, 42, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (14451) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 192, 179], ⟨areaIndex (0, 1, 3), true, ((mkRat (599781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 208, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (96567) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [199, 9, 178], ⟨areaIndex (0, 4, 9), true, ((mkRat (293369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [42, 215, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (479369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 210, 175], ⟨areaIndex (0, 7, 8), true, ((mkRat (69947) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [209, 205, 202], ⟨areaIndex (1, 2, 7), true, ((mkRat (43897) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [211, 181, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (224149) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [203, 26, 201], ⟨areaIndex (1, 7, 8), true, ((mkRat (22741) 62500))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [177, 206, 193], ⟨areaIndex (2, 3, 4), true, ((mkRat (58803) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [199, 212, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (47041) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [41, 42, 201], ⟨areaIndex (4, 7, 8), true, ((mkRat (30189) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 20, 192, 179, 9, 196], ⟨areaIndex (3, 4, 6), true, ((mkRat (66829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [46, 20, 192, 179, 183, 197, 195], ⟨areaIndex (4, 6, 7), true, ((mkRat (7027) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 20, 192, 179, 215, 22, 199], ⟨areaIndex (4, 6, 9), true, ((mkRat (813) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [47, 26, 16, 208, 217, 220], ⟨areaIndex (7, 8, 9), true, ((mkRat (5931) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [49, 224, 180, 192, 217, 37, 223], ⟨areaIndex (6, 7, 8), true, ((mkRat (192631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [52, 225, 15, 180, 9, 194], ⟨areaIndex (0, 3, 6), true, ((mkRat (172591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [52, 225, 15, 180, 5, 221, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (129331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [55, 211, 26, 181, 46, 5, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (160197) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [58, 207, 30, 230, 0, 213, 214], ⟨areaIndex (0, 1, 6), true, ((mkRat (13619) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [58, 207, 30, 230, 6, 9, 216], ⟨areaIndex (0, 4, 6), true, ((mkRat (50667) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [63, 227, 42, 41, 17, 218, 219], ⟨areaIndex (1, 2, 9), true, ((mkRat (2549) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 229, 232], ⟨areaIndex (0, 1, 3), true, ((mkRat (303033) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [225, 233, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (412267) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 210, 228], ⟨areaIndex (0, 7, 8), true, ((mkRat (283231) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [203, 26, 227], ⟨areaIndex (1, 7, 8), true, ((mkRat (183293) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [230, 206, 224], ⟨areaIndex (2, 3, 4), true, ((mkRat (472227) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [206, 209, 225], ⟨areaIndex (2, 4, 7), true, ((mkRat (13399) 25000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 226, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (3951) 12500))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [41, 42, 227], ⟨areaIndex (4, 7, 8), true, ((mkRat (15231) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 233, 6, 229, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (23561) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 236, 6, 194, 49], ⟨areaIndex (0, 2, 7), true, ((mkRat (140261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 194, 233, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (86383) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [196, 245, 20, 9, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (133891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 195, 5, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (30903) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [222, 247, 37, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (31841) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [199, 2, 22, 9, 110], ⟨areaIndex (1, 3, 4), true, ((mkRat (98339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [41, 2, 22, 236, 110], ⟨areaIndex (1, 4, 7), true, ((mkRat (164887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [248, 216, 242, 9, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (380299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [248, 215, 41, 9, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (140331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [37, 202, 36, 238, 64], ⟨areaIndex (1, 3, 7), true, ((mkRat (142459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [238, 16, 26, 237, 47], ⟨areaIndex (7, 8, 9), true, ((mkRat (23971) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 236, 36, 2, 253, 233, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (159769) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [250, 16, 41, 214, 22, 237, 53], ⟨areaIndex (1, 7, 9), true, ((mkRat (158481) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [9, 238, 248, 214, 247, 21, 52], ⟨areaIndex (1, 3, 8), true, ((mkRat (114259) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 8), [235, 30, 257, 243, 214, 230, 50], ⟨areaIndex (1, 2, 6), true, ((mkRat (2337) 12500))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 30, 251, 243, 216, 230, 50], ⟨areaIndex (2, 4, 6), true, ((mkRat (13243) 62500))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [242, 245, 237, 246, 216, 36, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (2239) 12500))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [214, 41, 26, 236, 16, 250, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (150263) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 225, 239, 15, 6, 36, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (103483) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 241, 9, 30, 6, 260, 57], ⟨areaIndex (0, 6, 8), true, ((mkRat (283727) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 254, 240, 16, 244, 42, 52], ⟨areaIndex (2, 8, 9), true, ((mkRat (114703) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 254, 248, 16, 247, 42, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (148749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 245, 232], ⟨areaIndex (0, 1, 3), true, ((mkRat (606241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 261, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (243263) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [252, 9, 231], ⟨areaIndex (0, 4, 9), true, ((mkRat (294963) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [42, 268, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (480963) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 263, 228], ⟨areaIndex (0, 7, 8), true, ((mkRat (284679) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [262, 258, 255], ⟨areaIndex (1, 2, 7), true, ((mkRat (112553) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [264, 234, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (462603) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [256, 26, 254], ⟨areaIndex (1, 7, 8), true, ((mkRat (46417) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [230, 259, 246], ⟨areaIndex (2, 3, 4), true, ((mkRat (47511) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [252, 265, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (1194) 3125))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [41, 42, 254], ⟨areaIndex (4, 7, 8), true, ((mkRat (61171) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 20, 245, 232, 9, 249], ⟨areaIndex (3, 4, 6), true, ((mkRat (33507) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [46, 20, 245, 232, 236, 250, 248], ⟨areaIndex (4, 6, 7), true, ((mkRat (11389) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 20, 245, 232, 268, 22, 252], ⟨areaIndex (4, 6, 9), true, ((mkRat (2048) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [47, 26, 16, 261, 270, 273], ⟨areaIndex (7, 8, 9), true, ((mkRat (120837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [49, 277, 233, 245, 270, 37, 276], ⟨areaIndex (6, 7, 8), true, ((mkRat (97531) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [52, 278, 15, 233, 9, 247], ⟨areaIndex (0, 3, 6), true, ((mkRat (173021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [52, 278, 15, 233, 5, 274, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (64891) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [55, 264, 26, 234, 46, 5, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (800953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [58, 260, 30, 283, 0, 266, 267], ⟨areaIndex (0, 1, 6), true, ((mkRat (342539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [58, 260, 30, 283, 6, 9, 269], ⟨areaIndex (0, 4, 6), true, ((mkRat (31693) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [63, 280, 42, 41, 17, 271, 272], ⟨areaIndex (1, 2, 9), true, ((mkRat (130057) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 282, 285], ⟨areaIndex (0, 1, 3), true, ((mkRat (7607) 12500))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [278, 286, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (206967) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 263, 281], ⟨areaIndex (0, 7, 8), true, ((mkRat (571789) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [256, 26, 280], ⟨areaIndex (1, 7, 8), true, ((mkRat (186159) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [283, 259, 277], ⟨areaIndex (2, 3, 4), true, ((mkRat (237849) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [259, 262, 278], ⟨areaIndex (2, 4, 7), true, ((mkRat (543151) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 279, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (19817) 62500))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [41, 42, 280], ⟨areaIndex (4, 7, 8), true, ((mkRat (306837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 286, 6, 282, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (118019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 289, 6, 247, 49], ⟨areaIndex (0, 2, 7), true, ((mkRat (35193) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 247, 286, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (173087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [249, 298, 20, 9, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (134097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 248, 5, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (77453) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [275, 300, 37, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (16033) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [252, 2, 22, 9, 110], ⟨areaIndex (1, 3, 4), true, ((mkRat (196949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [41, 2, 22, 289, 110], ⟨areaIndex (1, 4, 7), true, ((mkRat (82743) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [301, 269, 295, 9, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (76663) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [301, 268, 41, 9, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (140937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [37, 255, 36, 291, 64], ⟨areaIndex (1, 3, 7), true, ((mkRat (18141) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [291, 16, 26, 290, 47], ⟨areaIndex (7, 8, 9), true, ((mkRat (30319) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 289, 36, 2, 306, 286, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (161517) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [303, 16, 41, 267, 22, 290, 53], ⟨areaIndex (1, 7, 9), true, ((mkRat (159737) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [9, 291, 301, 267, 300, 21, 52], ⟨areaIndex (1, 3, 8), true, ((mkRat (231959) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 309, 301, 261, 300, 22, 52], ⟨areaIndex (1, 3, 9), true, ((mkRat (222783) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 8), [288, 30, 310, 296, 267, 283, 50], ⟨areaIndex (1, 2, 6), true, ((mkRat (188951) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 30, 304, 296, 269, 283, 50], ⟨areaIndex (2, 4, 6), true, ((mkRat (212819) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [295, 298, 290, 299, 269, 36, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (22579) 125000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [267, 41, 26, 289, 16, 303, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (151041) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 278, 292, 15, 6, 36, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (20817) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 294, 9, 30, 6, 314, 57], ⟨areaIndex (0, 6, 8), true, ((mkRat (284769) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 307, 293, 16, 297, 42, 52], ⟨areaIndex (2, 8, 9), true, ((mkRat (116033) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 307, 301, 16, 300, 42, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (150301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 298, 285], ⟨areaIndex (0, 1, 3), true, ((mkRat (304313) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 315, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (244041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [305, 9, 284], ⟨areaIndex (0, 4, 9), true, ((mkRat (295601) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [42, 322, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (481601) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 317, 281], ⟨areaIndex (0, 7, 8), true, ((mkRat (572831) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [316, 312, 308], ⟨areaIndex (1, 2, 7), true, ((mkRat (454553) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [318, 287, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (469147) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [319, 311, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (116521) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [309, 26, 307], ⟨areaIndex (1, 7, 8), true, ((mkRat (374013) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [283, 313, 299], ⟨areaIndex (2, 3, 4), true, ((mkRat (238349) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [305, 319, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (192119) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [41, 42, 307], ⟨areaIndex (4, 7, 8), true, ((mkRat (76819) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 20, 298, 285, 9, 302], ⟨areaIndex (3, 4, 6), true, ((mkRat (33537) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [46, 20, 298, 285, 289, 303, 301], ⟨areaIndex (4, 6, 7), true, ((mkRat (28629) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 20, 298, 285, 322, 22, 305], ⟨areaIndex (4, 6, 9), true, ((mkRat (13147) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [47, 26, 16, 315, 324, 328], ⟨areaIndex (7, 8, 9), true, ((mkRat (121627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [49, 332, 286, 298, 324, 37, 331], ⟨areaIndex (6, 7, 8), true, ((mkRat (195911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [52, 333, 15, 286, 9, 300], ⟨areaIndex (0, 3, 6), true, ((mkRat (173293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [52, 333, 15, 286, 5, 329, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (64967) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [55, 318, 26, 287, 46, 5, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (800941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [58, 314, 30, 338, 0, 320, 321], ⟨areaIndex (0, 1, 6), true, ((mkRat (343339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [58, 314, 30, 338, 6, 9, 323], ⟨areaIndex (0, 4, 6), true, ((mkRat (126813) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [63, 335, 42, 41, 17, 325, 326], ⟨areaIndex (1, 2, 9), true, ((mkRat (4099) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [63, 335, 42, 41, 302, 306, 327], ⟨areaIndex (1, 3, 9), true, ((mkRat (224477) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 337, 340], ⟨areaIndex (0, 1, 3), true, ((mkRat (19051) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [333, 341, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (207321) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 317, 336], ⟨areaIndex (0, 7, 8), true, ((mkRat (7171) 12500))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [319, 343, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (233889) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [309, 26, 335], ⟨areaIndex (1, 7, 8), true, ((mkRat (93591) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [338, 313, 332], ⟨areaIndex (2, 3, 4), true, ((mkRat (476901) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [313, 316, 333], ⟨areaIndex (2, 4, 7), true, ((mkRat (34121) 62500))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 334, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (31747) 100000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [41, 42, 335], ⟨areaIndex (4, 7, 8), true, ((mkRat (307627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 341, 6, 337, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (1846) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 345, 6, 300, 49], ⟨areaIndex (0, 2, 7), true, ((mkRat (28213) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 300, 341, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (173319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [302, 355, 20, 9, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (67099) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 301, 5, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (155063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [330, 357, 37, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (160757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [349, 2, 302, 6, 49], ⟨areaIndex (1, 2, 4), true, ((mkRat (124877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [305, 2, 22, 9, 110], ⟨areaIndex (1, 3, 4), true, ((mkRat (98529) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [41, 2, 22, 345, 110], ⟨areaIndex (1, 4, 7), true, ((mkRat (165741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [358, 323, 352, 9, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (76883) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [358, 322, 41, 9, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (70587) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [37, 308, 36, 348, 64], ⟨areaIndex (1, 3, 7), true, ((mkRat (146163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [348, 16, 26, 346, 47], ⟨areaIndex (7, 8, 9), true, ((mkRat (60891) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 345, 36, 2, 364, 341, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (162207) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [361, 16, 41, 321, 22, 346, 53], ⟨areaIndex (1, 7, 9), true, ((mkRat (8011) 50000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 8), [344, 30, 347, 353, 321, 338, 50], ⟨areaIndex (1, 2, 6), true, ((mkRat (94957) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 30, 362, 353, 323, 338, 50], ⟨areaIndex (2, 4, 6), true, ((mkRat (213181) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [352, 355, 346, 356, 323, 36, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (181231) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [321, 41, 26, 345, 16, 361, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (302741) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 333, 349, 15, 6, 36, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (104317) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 351, 9, 30, 6, 370, 57], ⟨areaIndex (0, 6, 8), true, ((mkRat (142591) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 365, 350, 16, 354, 42, 52], ⟨areaIndex (2, 8, 9), true, ((mkRat (116539) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 365, 358, 16, 357, 42, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (75429) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 355, 340], ⟨areaIndex (0, 1, 3), true, ((mkRat (304829) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 371, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (488741) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [363, 9, 339], ⟨areaIndex (0, 4, 9), true, ((mkRat (5917) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [42, 378, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (9637) 20000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 373, 336], ⟨areaIndex (0, 7, 8), true, ((mkRat (574093) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [372, 368, 366], ⟨areaIndex (1, 2, 7), true, ((mkRat (228219) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [374, 342, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (151) 320))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [375, 343, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (93667) 200000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [367, 26, 365], ⟨areaIndex (1, 7, 8), true, ((mkRat (187501) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [338, 369, 356], ⟨areaIndex (2, 3, 4), true, ((mkRat (477313) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [363, 375, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (48129) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [41, 42, 365], ⟨areaIndex (4, 7, 8), true, ((mkRat (153891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 20, 355, 340, 9, 360], ⟨areaIndex (3, 4, 6), true, ((mkRat (67109) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [46, 20, 355, 340, 345, 361, 358], ⟨areaIndex (4, 6, 7), true, ((mkRat (28691) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 20, 355, 340, 378, 22, 363], ⟨areaIndex (4, 6, 9), true, ((mkRat (65813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [47, 26, 16, 371, 380, 384], ⟨areaIndex (7, 8, 9), true, ((mkRat (121917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [49, 388, 341, 355, 380, 37, 387], ⟨areaIndex (6, 7, 8), true, ((mkRat (196257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [52, 389, 15, 341, 9, 357], ⟨areaIndex (0, 3, 6), true, ((mkRat (173401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [52, 389, 15, 341, 5, 385, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (64997) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [55, 374, 26, 342, 46, 5, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (800937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [58, 370, 30, 394, 0, 376, 377], ⟨areaIndex (0, 1, 6), true, ((mkRat (343679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [58, 370, 30, 394, 6, 9, 379], ⟨areaIndex (0, 4, 6), true, ((mkRat (126829) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [63, 391, 42, 41, 359, 381, 382], ⟨areaIndex (1, 2, 9), true, ((mkRat (65847) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [63, 391, 42, 41, 360, 364, 383], ⟨areaIndex (1, 3, 9), true, ((mkRat (112773) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 393, 396], ⟨areaIndex (0, 1, 3), true, ((mkRat (3813) 6250))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [389, 397, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (207461) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 373, 392], ⟨areaIndex (0, 7, 8), true, ((mkRat (574439) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [375, 399, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (117351) 250000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [367, 26, 391], ⟨areaIndex (1, 7, 8), true, ((mkRat (375137) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [394, 369, 388], ⟨areaIndex (2, 3, 4), true, ((mkRat (477393) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [369, 372, 389], ⟨areaIndex (2, 4, 7), true, ((mkRat (273513) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 390, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (158813) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [41, 42, 391], ⟨areaIndex (4, 7, 8), true, ((mkRat (307917) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 397, 6, 393, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (59097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 401, 6, 357, 49], ⟨areaIndex (0, 2, 7), true, ((mkRat (141181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 357, 397, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (43353) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [360, 411, 20, 9, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (67119) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 358, 5, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (77561) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [386, 413, 37, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (32183) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [405, 2, 360, 6, 49], ⟨areaIndex (1, 2, 4), true, ((mkRat (15621) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [363, 2, 22, 9, 110], ⟨areaIndex (1, 3, 4), true, ((mkRat (197101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [41, 2, 22, 401, 110], ⟨areaIndex (1, 4, 7), true, ((mkRat (165841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [414, 378, 41, 9, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (141263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [37, 366, 36, 404, 64], ⟨areaIndex (1, 3, 7), true, ((mkRat (73281) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [404, 16, 26, 402, 47], ⟨areaIndex (7, 8, 9), true, ((mkRat (60989) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 401, 36, 2, 419, 397, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (6499) 40000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [417, 16, 41, 377, 22, 402, 53], ⟨areaIndex (1, 7, 9), true, ((mkRat (80209) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 8), [400, 30, 403, 409, 377, 394, 50], ⟨areaIndex (1, 2, 6), true, ((mkRat (190317) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 30, 386, 409, 379, 394, 50], ⟨areaIndex (2, 4, 6), true, ((mkRat (213347) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [408, 411, 402, 412, 379, 36, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (90733) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [377, 41, 26, 401, 16, 417, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (30301) 100000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 389, 405, 15, 6, 36, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (10441) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 407, 9, 30, 6, 425, 57], ⟨areaIndex (0, 6, 8), true, ((mkRat (8917) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 420, 406, 16, 410, 42, 52], ⟨areaIndex (2, 8, 9), true, ((mkRat (1824) 15625))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 420, 414, 16, 413, 42, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (4721) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 411, 396], ⟨areaIndex (0, 1, 3), true, ((mkRat (610091) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 426, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (48901) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [418, 9, 395], ⟨areaIndex (0, 4, 9), true, ((mkRat (295943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [42, 433, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (481943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 428, 392], ⟨areaIndex (0, 7, 8), true, ((mkRat (574601) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [427, 423, 421], ⟨areaIndex (1, 2, 7), true, ((mkRat (228601) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [429, 398, 26], ⟨areaIndex (1, 2, 8), true, ((mkRat (118281) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [422, 26, 420], ⟨areaIndex (1, 7, 8), true, ((mkRat (93849) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [394, 424, 412], ⟨areaIndex (2, 3, 4), true, ((mkRat (477579) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [418, 430, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (77067) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [41, 42, 420], ⟨areaIndex (4, 7, 8), true, ((mkRat (153989) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 20, 411, 396, 9, 416], ⟨areaIndex (3, 4, 6), true, ((mkRat (67123) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [46, 20, 411, 396, 401, 417, 414], ⟨areaIndex (4, 6, 7), true, ((mkRat (57429) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 20, 411, 396, 433, 22, 418], ⟨areaIndex (4, 6, 9), true, ((mkRat (65843) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [47, 26, 16, 426, 435, 438], ⟨areaIndex (7, 8, 9), true, ((mkRat (7627) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [49, 442, 397, 411, 435, 37, 441], ⟨areaIndex (6, 7, 8), true, ((mkRat (98197) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [52, 443, 15, 397, 9, 413], ⟨areaIndex (0, 3, 6), true, ((mkRat (173443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [52, 443, 15, 397, 5, 439, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (130019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [55, 429, 26, 398, 46, 5, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (160187) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [58, 425, 30, 448, 0, 431, 432], ⟨areaIndex (0, 1, 6), true, ((mkRat (343821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [58, 425, 30, 448, 6, 9, 434], ⟨areaIndex (0, 4, 6), true, ((mkRat (507341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [63, 445, 42, 41, 415, 436, 437], ⟨areaIndex (1, 2, 9), true, ((mkRat (263853) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [443, 451, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (830057) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 428, 446], ⟨areaIndex (0, 7, 8), true, ((mkRat (287369) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [422, 26, 445], ⟨areaIndex (1, 7, 8), true, ((mkRat (7509) 20000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [424, 427, 443], ⟨areaIndex (2, 4, 7), true, ((mkRat (547473) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 444, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (158843) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [41, 42, 445], ⟨areaIndex (4, 7, 8), true, ((mkRat (4813) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 451, 6, 447, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (59107) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 453, 6, 413, 49], ⟨areaIndex (0, 2, 7), true, ((mkRat (5649) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 413, 451, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (173447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [416, 461, 20, 9, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (67127) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 414, 5, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (19393) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [440, 463, 37, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (6439) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [418, 2, 22, 9, 110], ⟨areaIndex (1, 3, 4), true, ((mkRat (197117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [41, 2, 22, 453, 110], ⟨areaIndex (1, 4, 7), true, ((mkRat (4147) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [464, 433, 41, 9, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (141297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [455, 16, 26, 454, 47], ⟨areaIndex (7, 8, 9), true, ((mkRat (122057) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [466, 16, 41, 432, 22, 454, 53], ⟨areaIndex (1, 7, 9), true, ((mkRat (160497) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 30, 440, 459, 434, 448, 50], ⟨areaIndex (2, 4, 6), true, ((mkRat (10671) 50000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [458, 461, 454, 462, 434, 36, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (90779) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [432, 41, 26, 453, 16, 466, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (303117) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 457, 9, 30, 6, 471, 57], ⟨areaIndex (0, 6, 8), true, ((mkRat (285407) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 468, 456, 16, 460, 42, 52], ⟨areaIndex (2, 8, 9), true, ((mkRat (7301) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 468, 464, 16, 463, 42, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (75579) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 461, 450], ⟨areaIndex (0, 1, 3), true, ((mkRat (152567) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 472, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (489117) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [467, 9, 449], ⟨areaIndex (0, 4, 9), true, ((mkRat (295979) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [42, 478, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (481979) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 473, 446], ⟨areaIndex (0, 7, 8), true, ((mkRat (574801) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [469, 26, 468], ⟨areaIndex (1, 7, 8), true, ((mkRat (187777) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [448, 470, 462], ⟨areaIndex (2, 3, 4), true, ((mkRat (477693) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [467, 475, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (77091) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [41, 42, 468], ⟨areaIndex (4, 7, 8), true, ((mkRat (308057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 20, 461, 450, 9, 465], ⟨areaIndex (3, 4, 6), true, ((mkRat (134257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [46, 20, 461, 450, 453, 466, 464], ⟨areaIndex (4, 6, 7), true, ((mkRat (57447) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 20, 461, 450, 478, 22, 467], ⟨areaIndex (4, 6, 9), true, ((mkRat (13171) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [47, 26, 16, 472, 480, 481], ⟨areaIndex (7, 8, 9), true, ((mkRat (61039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [49, 485, 451, 461, 480, 37, 484], ⟨areaIndex (6, 7, 8), true, ((mkRat (6139) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [52, 486, 15, 451, 9, 463], ⟨areaIndex (0, 3, 6), true, ((mkRat (86729) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [52, 486, 15, 451, 5, 482, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (13003) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [55, 474, 26, 452, 46, 5, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (400467) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [58, 471, 30, 491, 0, 476, 477], ⟨areaIndex (0, 1, 6), true, ((mkRat (171939) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [58, 471, 30, 491, 6, 9, 479], ⟨areaIndex (0, 4, 6), true, ((mkRat (10147) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [486, 494, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (415069) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 473, 489], ⟨areaIndex (0, 7, 8), true, ((mkRat (114971) 200000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [469, 26, 488], ⟨areaIndex (1, 7, 8), true, ((mkRat (15023) 40000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 487, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (31771) 100000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [41, 42, 488], ⟨areaIndex (4, 7, 8), true, ((mkRat (154039) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 494, 6, 490, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (118221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 463, 494, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (8673) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [465, 501, 20, 9, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (6713) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 464, 5, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (9697) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [483, 503, 37, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (80499) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [467, 2, 22, 9, 110], ⟨areaIndex (1, 3, 4), true, ((mkRat (197123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [41, 2, 22, 495, 110], ⟨areaIndex (1, 4, 7), true, ((mkRat (82947) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [504, 478, 41, 9, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (14131) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [497, 16, 26, 496, 47], ⟨areaIndex (7, 8, 9), true, ((mkRat (15261) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [506, 16, 41, 477, 22, 496, 53], ⟨areaIndex (1, 7, 9), true, ((mkRat (10033) 62500))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 30, 483, 500, 479, 491, 50], ⟨areaIndex (2, 4, 6), true, ((mkRat (213449) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [499, 501, 496, 502, 479, 36, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (90797) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [477, 41, 26, 495, 16, 506, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (151579) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 498, 9, 30, 6, 511, 57], ⟨areaIndex (0, 6, 8), true, ((mkRat (35679) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 508, 504, 16, 503, 42, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (18899) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 501, 493], ⟨areaIndex (0, 1, 3), true, ((mkRat (305169) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 512, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (244579) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [507, 9, 492], ⟨areaIndex (0, 4, 9), true, ((mkRat (295993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [42, 517, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (481993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 513, 489], ⟨areaIndex (0, 7, 8), true, ((mkRat (3593) 6250))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [509, 26, 508], ⟨areaIndex (1, 7, 8), true, ((mkRat (5869) 15625))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [491, 510, 502], ⟨areaIndex (2, 3, 4), true, ((mkRat (477739) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [507, 514, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (192751) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [41, 42, 508], ⟨areaIndex (4, 7, 8), true, ((mkRat (38511) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 20, 501, 493, 9, 505], ⟨areaIndex (3, 4, 6), true, ((mkRat (134261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [46, 20, 501, 493, 495, 506, 504], ⟨areaIndex (4, 6, 7), true, ((mkRat (45963) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [47, 26, 16, 512, 519, 520], ⟨areaIndex (7, 8, 9), true, ((mkRat (122097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [49, 524, 494, 501, 519, 37, 523], ⟨areaIndex (6, 7, 8), true, ((mkRat (196469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [52, 525, 15, 494, 9, 503], ⟨areaIndex (0, 3, 6), true, ((mkRat (21683) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [52, 525, 15, 494, 5, 521, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (26007) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [53, 42, 16, 517, 500, 510, 30], ⟨areaIndex (2, 6, 9), true, ((mkRat (112013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [58, 511, 30, 529, 0, 515, 516], ⟨areaIndex (0, 1, 6), true, ((mkRat (343901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [58, 511, 30, 529, 6, 9, 518], ⟨areaIndex (0, 4, 6), true, ((mkRat (253677) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 526, 42, 41, 524, 36, 511], ⟨areaIndex (3, 6, 9), true, ((mkRat (122141) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [20, 528, 531], ⟨areaIndex (0, 1, 3), true, ((mkRat (122073) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [525, 532, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (830169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 513, 527], ⟨areaIndex (0, 7, 8), true, ((mkRat (574901) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [509, 26, 526], ⟨areaIndex (1, 7, 8), true, ((mkRat (601) 1600))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [529, 510, 524], ⟨areaIndex (2, 3, 4), true, ((mkRat (95549) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [529, 530, 533], ⟨areaIndex (2, 3, 9), true, ((mkRat (364189) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [41, 42, 526], ⟨areaIndex (4, 7, 8), true, ((mkRat (308097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [505, 528, 20, 9, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (67131) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 504, 5, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (31031) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [522, 542, 37, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (10063) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [538, 2, 505, 6, 49], ⟨areaIndex (1, 2, 4), true, ((mkRat (125027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [41, 2, 22, 535, 110], ⟨areaIndex (1, 4, 7), true, ((mkRat (1659) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [543, 517, 41, 9, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (35329) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [537, 16, 26, 536, 47], ⟨areaIndex (7, 8, 9), true, ((mkRat (1221) 10000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [540, 528, 536, 541, 518, 36, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (181607) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [516, 41, 26, 535, 16, 545, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (151587) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [26, 549, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (244587) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [546, 9, 492], ⟨areaIndex (0, 4, 9), true, ((mkRat (295999) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [42, 551, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (481999) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [529, 30, 548], ⟨areaIndex (2, 3, 8), true, ((mkRat (202321) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [41, 42, 547], ⟨areaIndex (4, 7, 8), true, ((mkRat (3081) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [46, 20, 528, 531, 535, 545, 543], ⟨areaIndex (4, 6, 7), true, ((mkRat (229827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 4, false⟩, [47, 26, 16, 549, 6, 544, 60], ⟨areaIndex (2, 4, 9), false, ((mkRat (89089) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [52, 555, 15, 532, 52], ⟨areaIndex (0, 4, 6), false, ((mkRat (321651) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 534 (0, 1, 3) false, [((mkRat (-122073) 200000), []), (1, [0])]⟩,
    ⟨.endpoint 535 (0, 4, 7) false, [((mkRat (-830169) 1000000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 552 (0, 4, 8) false, [((mkRat (-481999) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 550 (0, 1, 8) false, [((mkRat (-244587) 500000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 553 (2, 3, 8) true, [((mkRat (-202321) 500000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 37 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 554 (4, 7, 8) true, [((mkRat (-3081) 10000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 21 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 42 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 546 (3, 4, 9) false, [((mkRat (-285329) 250000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 41 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 15 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 20 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 30 (2, 6, 8) true, [((mkRat (-93) 1000), []), (1, [1, 7]), (-1, [1, 11]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 557 (0, 4, 6) false, [((mkRat (321651) 500000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 43 (6, 8, 9) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.pentagon ⟨⟨(0, 2, 3, 9, 4), true, ((mkRat (3049) 10000), (mkRat (3017) 5000), (mkRat (3759) 10000)), ⟨.record 5, (mkRat (93) 1000)⟩, ⟨.record 539, (mkRat (364189) 1000000)⟩, ⟨.record 546, (mkRat (35329) 250000)⟩, ⟨.record 6, (mkRat (3999) 10000)⟩, ⟨.record 109, (mkRat (557929) 1000000)⟩, ⟨.record 551, (mkRat (295999) 1000000)⟩, ⟨.record 556, (mkRat (89089) 200000)⟩⟩, false, ⟨.record 110, (mkRat (129377) 250000)⟩⟩, [((mkRat (-28291541) 25000000), [1]), ((mkRat (41229241) 25000000), [1, 13])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (111) 200), (mkRat (3471) 5000)), ⟨.record 37, (mkRat (93) 1000)⟩, ⟨.record 554, (mkRat (3081) 10000)⟩, ⟨.record 552, (mkRat (481999) 1000000)⟩, ⟨.record 542, (mkRat (31031) 200000)⟩, ⟨.record 61, (mkRat (393940527421) 1000000000000)⟩, ⟨.record 9, (mkRat (746575971) 781250000)⟩, ⟨.record 52, (mkRat (120766042989) 125000000000)⟩⟩, false, ⟨.record 49, (mkRat (985859538259) 1000000000000)⟩⟩, [((mkRat (-241522681) 100000000), []), ((mkRat (241522681) 100000000), [2, 3]), ((mkRat (-985859538259) 1000000000000), [2, 8]), ((mkRat (-241522681) 100000000), [3, 9]), ((mkRat (241522681) 100000000), [8]), ((mkRat (985859538259) 1000000000000), [9])]⟩,
    ⟨.endpoint 16 (0, 8, 9) true, [((mkRat (-93) 1000), []), (1, [10, 13]), (-1, [11, 12])]⟩],
    [⟨0, 1, true, ((mkRat (403533) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (14349) 100000))⟩,
    ⟨1, 0, true, ((mkRat (122073) 200000))⟩,
    ⟨2, 8, true, ((mkRat (21601) 25000))⟩,
    ⟨3, 10, true, ((mkRat (559341) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (619327) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (5073) 50000))⟩,
    ⟨6, 1, false, ((mkRat (121229) 200000))⟩,
    ⟨7, 9, true, ((mkRat (354537) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (786673) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (550359) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (578791) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (164809) 200000))⟩,
    ⟨9, 0, false, ((mkRat (900497) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (216069) 250000))⟩,
    ⟨11, 12, true, ((mkRat (204417) 500000))⟩,
    ⟨12, 13, true, ((mkRat (652443) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (140601) 500000))⟩,
    ⟨14, 7, false, ((mkRat (225909) 500000))⟩,
    ⟨15, 6, true, ((mkRat (109163) 200000))⟩,
    ⟨16, 6, false, ((mkRat (365157) 500000))⟩,
    ⟨17, 12, false, ((mkRat (646649) 1000000))⟩,
    ⟨18, 2, false, ((mkRat (57229) 250000))⟩,
    ⟨18, 3, false, ((mkRat (95539) 500000))⟩,
    ⟨19, 13, true, ((mkRat (3431) 5000))⟩,
    ⟨20, 8, true, ((mkRat (433719) 500000))⟩,
    ⟨0, 1, true, ((mkRat (203131) 500000))⟩,
    ⟨0, 2, true, ((mkRat (38357) 250000))⟩,
    ⟨4, 0, true, ((mkRat (310913) 500000))⟩,
    ⟨5, 3, true, ((mkRat (25819) 250000))⟩,
    ⟨6, 1, false, ((mkRat (600277) 1000000))⟩,
    ⟨7, 8, true, ((mkRat (889369) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (374221) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (765703) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (534893) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (297811) 500000))⟩,
    ⟨8, 11, true, ((mkRat (172921) 200000))⟩,
    ⟨9, 0, false, ((mkRat (441589) 500000))⟩,
    ⟨10, 13, false, ((mkRat (107451) 125000))⟩,
    ⟨11, 12, true, ((mkRat (13091) 31250))⟩,
    ⟨12, 12, true, ((mkRat (53531) 125000))⟩,
    ⟨13, 7, true, ((mkRat (59451) 200000))⟩,
    ⟨14, 7, false, ((mkRat (27067) 62500))⟩,
    ⟨15, 6, true, ((mkRat (11111) 20000))⟩,
    ⟨16, 6, false, ((mkRat (726053) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (156361) 250000))⟩,
    ⟨18, 2, false, ((mkRat (45471) 200000))⟩,
    ⟨18, 3, false, ((mkRat (90791) 500000))⟩,
    ⟨0, 1, true, ((mkRat (409051) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (9683) 62500))⟩,
    ⟨4, 0, true, ((mkRat (79857) 125000))⟩,
    ⟨5, 3, true, ((mkRat (105301) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (59531) 100000))⟩,
    ⟨7, 8, true, ((mkRat (914539) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (38491) 100000))⟩,
    ⟨7, 10, false, ((mkRat (755241) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (525957) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (606203) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (443359) 500000))⟩,
    ⟨9, 0, false, ((mkRat (13676) 15625))⟩,
    ⟨10, 13, false, ((mkRat (85691) 100000))⟩,
    ⟨12, 12, true, ((mkRat (444753) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (719569) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (76709) 250000))⟩,
    ⟨21, 12, false, ((mkRat (156243) 250000))⟩,
    ⟨14, 7, false, ((mkRat (422319) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (35159) 62500))⟩,
    ⟨16, 6, false, ((mkRat (179997) 250000))⟩,
    ⟨17, 12, false, ((mkRat (613797) 1000000))⟩,
    ⟨18, 2, false, ((mkRat (112803) 500000))⟩,
    ⟨18, 3, false, ((mkRat (18013) 100000))⟩],
    [((mkRat (79857) 125000), (mkRat (13676) 15625)), ((mkRat (409051) 1000000), (mkRat (59531) 100000)), ((mkRat (9683) 62500), (mkRat (112803) 500000)), ((mkRat (105301) 1000000), (mkRat (18013) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35159) 62500), (mkRat (179997) 250000)), ((mkRat (76709) 250000), (mkRat (422319) 1000000)), ((mkRat (914539) 1000000), 1), ((mkRat (38491) 100000), (mkRat (525957) 1000000)), ((mkRat (606203) 1000000), (mkRat (755241) 1000000)), ((mkRat (443359) 500000), 1), ((mkRat (444753) 1000000), (mkRat (613797) 1000000)), ((mkRat (719569) 1000000), (mkRat (85691) 100000))]⟩⟩

def ppmp_node_rmpppmmmpEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-18050298409) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-290546357009) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-48647167853) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-2903978017) 10000000000)),
    .box (0, 7, 9) true ((mkRat (-167621542481) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-148294749671) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-66621172237) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-3038691759) 200000000000)),
    .box (1, 6, 8) true ((mkRat (-270698659939) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-3574004637) 40000000000)),
    .box (1, 7, 9) true ((mkRat (339663829) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-7409682871) 50000000000)),
    .box (2, 6, 7) false ((mkRat (8437575741) 1000000000000)),
    .box (2, 6, 9) true ((mkRat (35884924413) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-109991962621) 500000000000)),
    .box (2, 8, 9) true ((mkRat (1965047891) 31250000000)),
    .box (3, 6, 8) false ((mkRat (-99612207853) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (-1927641023) 200000000000)),
    .box (4, 6, 7) true ((mkRat (-11174198781) 125000000000)),
    .box (4, 6, 9) true ((mkRat (-294952093) 200000000000)),
    .box (6, 7, 9) true ((mkRat (-9506803727) 200000000000)),
    .box (6, 8, 9) true ((mkRat (3501444889) 200000000000))], ⟨[(.floor (0, 1, 2) false, ((mkRat (32665585707) 125000000000))),
    (.floor (0, 1, 3) false, ((mkRat (79857) 125000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (2807692263) 7812500000))),
    (.floor (0, 1, 9) false, ((mkRat (35516640321) 125000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (409051) 1000000))),
    (.floor (0, 2, 6) true, ((mkRat (31377893159) 250000000000))),
    (.floor (0, 2, 7) true, ((mkRat (15744782041) 100000000000))),
    (.floor (0, 2, 8) true, ((mkRat (181356442309) 500000000000))),
    (.floor (0, 2, 9) true, ((mkRat (294340419019) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (47968079561) 50000000000))),
    (.floor (0, 3, 7) true, ((mkRat (19913) 125000))),
    (.floor (0, 3, 8) true, ((mkRat (358165549477) 500000000000))),
    (.floor (0, 4, 6) false, ((mkRat (48647167853) 100000000000))),
    (.floor (0, 4, 7) false, ((mkRat (81979836559) 100000000000))),
    (.floor (0, 4, 9) false, ((mkRat (2903978017) 10000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (3579739) 25000000))),
    (.floor (1, 2, 8) true, ((mkRat (48866462273) 100000000000))),
    (.floor (1, 2, 9) true, ((mkRat (148294749671) 500000000000))),
    (.floor (1, 3, 4) true, ((mkRat (96572818529) 500000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (202639314287) 500000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (1465665647) 3125000000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (13676) 15625))),
    (.cap (0, 1, 4) false .box, ((mkRat (61586447) 390625000))),
    (.cap (0, 1, 7) false .box, ((mkRat (13676) 15625))),
    (.cap (0, 1, 8) false .box, ((mkRat (2582168979) 3906250000))),
    (.cap (0, 2, 3) true .box, ((mkRat (6715275393) 50000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (61480370417) 62500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (56630136351) 62500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (49250331701) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (95946859209) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (330934353941) 500000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (76666640327) 100000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (304760372721) 500000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (5744467553) 7812500000))),
    (.cap (1, 7, 8) true .box, ((mkRat (276467215493) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (263790729) 400000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (8756322421) 15625000000))),
    (.cap (2, 3, 9) true .box, ((mkRat (250429434067) 500000000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (804786287) 1562500000))),
    (.cap (3, 4, 8) false .box, ((mkRat (1716394049) 3125000000))),
    (.cap (3, 6, 8) false .box, ((mkRat (16625048333) 50000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (146110107113) 1000000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (1998857973) 5000000000))),
    (.cap (6, 7, 8) true .box, ((mkRat (149910059009) 500000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [28, 4, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (470133) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [45, 28, 18], ⟨areaIndex (0, 1, 9), false, ((mkRat (118759) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [40, 16, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (476397) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [51, 40, 18], ⟨areaIndex (0, 4, 9), false, ((mkRat (475869) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [63, 39, 40], ⟨areaIndex (7, 8, 9), false, ((mkRat (53443) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 17, 12, 14, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (543) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 70, 23, 11, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (140279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [33, 12, 36, 11, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (147521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 8⟩), [36, 23, 35, 24, 61], ⟨areaIndex (1, 3, 7), true, ((mkRat (139367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 2, 26, 11, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (41133) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [39, 2, 26, 15, 68], ⟨areaIndex (1, 4, 7), true, ((mkRat (178389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [72, 14, 71, 15, 47], ⟨areaIndex (4, 6, 7), true, ((mkRat (94931) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [72, 67, 38, 11, 50], ⟨areaIndex (3, 4, 8), true, ((mkRat (44027) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [72, 16, 39, 11, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (137639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [39, 67, 40, 15, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (301537) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 15, 38, 12, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (157417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [20, 18, 28, 9, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (59889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [24, 18, 28, 13, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (157797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [36, 67, 38, 13, 60], ⟨areaIndex (0, 7, 8), true, ((mkRat (222269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [38, 18, 40, 83, 51], ⟨areaIndex (7, 8, 9), true, ((mkRat (20333) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [31, 1, 27, 5, 20, 70, 48], ⟨areaIndex (1, 2, 6), true, ((mkRat (2349) 12500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [23, 15, 35, 2, 73, 14, 47], ⟨areaIndex (1, 6, 7), true, ((mkRat (7761) 50000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 9), [74, 18, 78, 65, 26, 13, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (227317) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [75, 18, 39, 65, 26, 83, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (153587) 1000000))⟩⟩,
    ⟨.relation (.six 2 3 0 4 6 7), [14, 30, 76, 5, 17, 29, 50], ⟨areaIndex (2, 3, 6), true, ((mkRat (13877) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [11, 31, 77, 7, 67, 89, 48], ⟨areaIndex (2, 4, 6), true, ((mkRat (205627) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [65, 78, 28, 11, 18, 74, 66], ⟨areaIndex (3, 4, 8), true, ((mkRat (364301) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [7, 91, 31, 11, 9, 71, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (281777) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [15, 82, 39, 13, 79, 36, 60], ⟨areaIndex (0, 7, 9), true, ((mkRat (203937) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [65, 39, 28, 15, 18, 75, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (341579) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [65, 39, 28, 15, 18, 75, 66], ⟨areaIndex (4, 7, 8), true, ((mkRat (287459) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 1 6 8 9), [27, 39, 41, 75, 28, 76, 63], ⟨areaIndex (1, 6, 9), true, ((mkRat (150571) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [12, 40, 36, 79, 13, 39, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (35699) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 76, 29, 17, 6, 35, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (25241) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 6), [71, 83, 14, 36, 70, 95, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (80081) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 6), [71, 93, 14, 37, 70, 39, 47], ⟨areaIndex (6, 7, 9), true, ((mkRat (15073) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 94, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (527579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [97, 11, 49], ⟨areaIndex (0, 4, 9), true, ((mkRat (39269) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [97, 11, 68], ⟨areaIndex (0, 3, 9), true, ((mkRat (39143) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 102, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (62519) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 92, 99], ⟨areaIndex (0, 7, 8), true, ((mkRat (534939) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [98, 85, 86], ⟨areaIndex (1, 2, 7), true, ((mkRat (55513) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [81, 21, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (509367) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [82, 87, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (239057) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [28, 96, 41], ⟨areaIndex (1, 6, 8), true, ((mkRat (336571) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [88, 28, 84], ⟨areaIndex (1, 7, 8), true, ((mkRat (87063) 250000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [98, 32, 100], ⟨areaIndex (2, 7, 9), true, ((mkRat (78637) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [97, 82, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (393593) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [39, 40, 84], ⟨areaIndex (4, 7, 8), true, ((mkRat (57533) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 23, 70, 3, 11, 74], ⟨areaIndex (3, 4, 6), true, ((mkRat (35691) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [42, 23, 70, 3, 15, 75, 80], ⟨areaIndex (4, 6, 7), true, ((mkRat (5799) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 23, 70, 3, 102, 26, 97], ⟨areaIndex (4, 6, 9), true, ((mkRat (8559) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [45, 28, 18, 94, 42, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (12098) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [45, 28, 18, 94, 2, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (462551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [45, 28, 18, 94, 9, 107], ⟨areaIndex (2, 8, 9), true, ((mkRat (122691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [45, 28, 18, 94, 13, 108], ⟨areaIndex (3, 8, 9), true, ((mkRat (42011) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [45, 28, 18, 94, 105, 110], ⟨areaIndex (7, 8, 9), true, ((mkRat (62127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [47, 114, 14, 70, 13, 112], ⟨areaIndex (3, 6, 8), true, ((mkRat (173487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [47, 114, 14, 70, 103, 97], ⟨areaIndex (3, 6, 9), true, ((mkRat (116117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [47, 114, 14, 70, 105, 36, 113], ⟨areaIndex (6, 7, 8), true, ((mkRat (7661) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [50, 115, 17, 14, 5, 29, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (64723) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [51, 40, 18, 102, 7, 90, 31], ⟨areaIndex (2, 6, 9), true, ((mkRat (113393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 40, 18, 102, 12, 80, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (111367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [53, 125, 23, 85, 88, 111, 127], ⟨areaIndex (6, 7, 9), true, ((mkRat (75667) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [57, 122, 31, 125, 0, 1, 101], ⟨areaIndex (0, 1, 6), true, ((mkRat (385477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [57, 122, 31, 125, 6, 11, 104], ⟨areaIndex (0, 4, 6), true, ((mkRat (260709) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 9, true⟩, [57, 122, 31, 125, 10, 103, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (243829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 1, 4, true⟩, [58, 123, 126, 125, 19, 74, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (65071) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [63, 121, 40, 39, 19, 106, 107], ⟨areaIndex (1, 2, 9), true, ((mkRat (298377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [63, 121, 40, 39, 74, 73, 108], ⟨areaIndex (1, 3, 9), true, ((mkRat (29847) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [63, 121, 40, 39, 132, 86, 109], ⟨areaIndex (1, 6, 9), true, ((mkRat (91999) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 121, 40, 39, 114, 35, 122], ⟨areaIndex (3, 6, 9), true, ((mkRat (127191) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [86, 129, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (633697) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [115, 130, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (423189) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [17, 92, 124], ⟨areaIndex (0, 7, 8), true, ((mkRat (283151) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 131, 128], ⟨areaIndex (0, 7, 9), true, ((mkRat (488163) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [119, 133, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (128517) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [120, 134, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (24991) 50000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [28, 135, 41], ⟨areaIndex (1, 6, 8), true, ((mkRat (184999) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [88, 28, 121], ⟨areaIndex (1, 7, 8), true, ((mkRat (370841) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [125, 90, 114], ⟨areaIndex (2, 3, 4), true, ((mkRat (477837) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [90, 98, 115], ⟨areaIndex (2, 4, 7), true, ((mkRat (538551) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [98, 31, 124], ⟨areaIndex (2, 7, 8), true, ((mkRat (385489) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [97, 120, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (1262) 3125))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [40, 116, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (5046) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 17, 12, 130, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (89781) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [74, 150, 23, 11, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (2252) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [148, 12, 36, 11, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (16947) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 8⟩), [36, 23, 35, 142, 61], ⟨areaIndex (1, 3, 7), true, ((mkRat (16581) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [97, 2, 26, 11, 118], ⟨areaIndex (1, 3, 4), true, ((mkRat (110799) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [39, 2, 26, 138, 118], ⟨areaIndex (1, 4, 7), true, ((mkRat (18887) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [152, 102, 39, 11, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (148477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [141, 18, 28, 9, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (15419) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [142, 18, 28, 13, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (85549) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [144, 18, 28, 139, 45], ⟨areaIndex (7, 8, 9), true, ((mkRat (26369) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 8), [31, 137, 143, 8, 141, 17, 52], ⟨areaIndex (1, 2, 6), true, ((mkRat (107607) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [155, 18, 39, 101, 26, 139, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (2253) 12500))⟩⟩,
    ⟨.relation (.six 1 8 0 4 7 9), [138, 28, 39, 101, 140, 25, 118], ⟨areaIndex (1, 7, 8), true, ((mkRat (74879) 200000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [11, 161, 152, 94, 12, 26, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (255993) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [11, 31, 148, 7, 104, 125, 48], ⟨areaIndex (2, 4, 6), true, ((mkRat (112931) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 6 7), [23, 147, 35, 141, 153, 31, 57], ⟨areaIndex (1, 6, 7), true, ((mkRat (176799) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 7 8), [162, 150, 139, 23, 101, 35, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (48259) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [101, 39, 28, 138, 18, 155, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (90891) 250000))⟩⟩,
    ⟨.relation (.six 4 7 1 2 8 9), [141, 39, 157, 155, 28, 146, 63], ⟨areaIndex (1, 2, 9), true, ((mkRat (6063) 20000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 115, 145, 17, 6, 35, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (52889) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 149, 11, 31, 6, 166, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (60113) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 116, 11, 126, 6, 136, 56], ⟨areaIndex (0, 6, 9), true, ((mkRat (6579) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 40, 145, 18, 6, 158, 47], ⟨areaIndex (2, 8, 9), true, ((mkRat (31279) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [23, 150, 129], ⟨areaIndex (0, 1, 3), true, ((mkRat (658039) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 167, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (137391) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [152, 11, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (84681) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [156, 11, 117], ⟨areaIndex (0, 4, 9), true, ((mkRat (166783) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [156, 11, 118], ⟨areaIndex (0, 3, 9), true, ((mkRat (645287) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 176, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (259783) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 170, 124], ⟨areaIndex (0, 7, 8), true, ((mkRat (58509) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [169, 160, 165], ⟨areaIndex (1, 2, 7), true, ((mkRat (497791) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [172, 168, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (260633) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [158, 163, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (520091) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [161, 28, 159], ⟨areaIndex (1, 7, 8), true, ((mkRat (81017) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [125, 164, 151], ⟨areaIndex (2, 3, 4), true, ((mkRat (124859) 250000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [169, 126, 128], ⟨areaIndex (2, 7, 9), true, ((mkRat (74101) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 23, 150, 129, 11, 154], ⟨areaIndex (3, 4, 6), true, ((mkRat (36849) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [42, 23, 150, 129, 138, 155, 152], ⟨areaIndex (4, 6, 7), true, ((mkRat (245373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 23, 150, 129, 176, 26, 156], ⟨areaIndex (4, 6, 9), true, ((mkRat (142993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 8, false⟩, [42, 23, 150, 129, 179, 183, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (209311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [45, 28, 18, 167, 13, 182], ⟨areaIndex (3, 8, 9), true, ((mkRat (3479) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 6, 8, false⟩, [45, 28, 18, 167, 170, 143], ⟨areaIndex (6, 8, 9), true, ((mkRat (4717) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [45, 28, 18, 167, 179, 183], ⟨areaIndex (7, 8, 9), true, ((mkRat (69653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [117, 136, 171, 150, 2, 154, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (136707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 187, 17, 130, 11, 175], ⟨areaIndex (0, 3, 6), true, ((mkRat (46257) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [50, 187, 17, 130, 5, 184, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (26479) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [51, 40, 18, 176, 7, 164, 31], ⟨areaIndex (2, 6, 9), true, ((mkRat (29059) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 40, 18, 176, 175, 152, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (57237) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [53, 195, 23, 160, 161, 185, 197], ⟨areaIndex (6, 7, 9), true, ((mkRat (10489) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [57, 166, 31, 195, 0, 173, 174], ⟨areaIndex (0, 1, 6), true, ((mkRat (49407) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [57, 166, 31, 195, 6, 11, 178], ⟨areaIndex (0, 4, 6), true, ((mkRat (131621) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [63, 192, 40, 39, 19, 180, 181], ⟨areaIndex (1, 2, 9), true, ((mkRat (156817) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [63, 192, 40, 39, 154, 153, 182], ⟨areaIndex (1, 3, 9), true, ((mkRat (267667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [63, 192, 40, 39, 193, 165, 143], ⟨areaIndex (1, 6, 9), true, ((mkRat (12519) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 192, 40, 39, 186, 35, 166], ⟨areaIndex (3, 6, 9), true, ((mkRat (67613) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [165, 199, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (133011) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [187, 200, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (864857) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [17, 170, 189], ⟨areaIndex (0, 7, 8), true, ((mkRat (150719) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [172, 201, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (2127) 4000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [28, 203, 191], ⟨areaIndex (1, 6, 8), true, ((mkRat (96911) 250000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [161, 28, 192], ⟨areaIndex (1, 7, 8), true, ((mkRat (206273) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [195, 164, 186], ⟨areaIndex (2, 3, 4), true, ((mkRat (505653) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [164, 169, 187], ⟨areaIndex (2, 4, 7), true, ((mkRat (577013) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [156, 190, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (415427) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [40, 188, 191], ⟨areaIndex (4, 6, 8), true, ((mkRat (330333) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 40, 192], ⟨areaIndex (4, 7, 8), true, ((mkRat (162653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 200, 6, 194, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (31679) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 17, 175, 200, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (92961) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [213, 175, 36, 11, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (88059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [156, 2, 26, 11, 118], ⟨areaIndex (1, 3, 4), true, ((mkRat (11137) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [39, 2, 26, 206, 118], ⟨areaIndex (1, 4, 7), true, ((mkRat (38517) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [218, 178, 215, 11, 50], ⟨areaIndex (3, 4, 8), true, ((mkRat (2629) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [218, 176, 39, 11, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (77109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [36, 165, 35, 210, 64], ⟨areaIndex (1, 3, 7), true, ((mkRat (91403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 6, 8⟩), [36, 187, 35, 215, 64], ⟨areaIndex (3, 4, 7), true, ((mkRat (22127) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [208, 18, 28, 9, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (1573) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 9⟩), [28, 170, 209, 18, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (96823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [210, 18, 28, 207, 45], ⟨areaIndex (7, 8, 9), true, ((mkRat (71429) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [202, 18, 28, 177, 66], ⟨areaIndex (3, 8, 9), true, ((mkRat (178733) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [23, 206, 35, 2, 223, 200, 47], ⟨areaIndex (1, 6, 7), true, ((mkRat (94199) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 8), [31, 205, 209, 8, 208, 17, 52], ⟨areaIndex (1, 2, 6), true, ((mkRat (112393) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [220, 18, 39, 174, 26, 207, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (188991) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [11, 31, 221, 216, 178, 195, 48], ⟨areaIndex (2, 4, 6), true, ((mkRat (233213) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 7 8), [210, 217, 207, 23, 174, 35, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (210083) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [174, 39, 28, 206, 18, 220, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (186921) 500000))⟩⟩,
    ⟨.relation (.six 4 7 1 2 8 9), [208, 39, 225, 220, 28, 212, 63], ⟨areaIndex (1, 2, 9), true, ((mkRat (79639) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 187, 211, 17, 6, 35, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (27419) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 214, 11, 31, 6, 233, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (312181) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 188, 11, 196, 6, 204, 56], ⟨areaIndex (0, 6, 9), true, ((mkRat (273133) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 227, 212, 18, 8, 40, 50], ⟨areaIndex (2, 8, 9), true, ((mkRat (26419) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [23, 217, 199], ⟨areaIndex (0, 1, 3), true, ((mkRat (337089) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 234, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (279921) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [224, 11, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (44227) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [222, 11, 117], ⟨areaIndex (0, 4, 9), true, ((mkRat (339307) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 243, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (525307) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 237, 189], ⟨areaIndex (0, 7, 8), true, ((mkRat (153623) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [236, 230, 229], ⟨areaIndex (1, 2, 7), true, ((mkRat (26143) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [239, 235, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (543651) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [28, 203, 226], ⟨areaIndex (1, 6, 8), true, ((mkRat (390127) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [231, 28, 227], ⟨areaIndex (1, 7, 8), true, ((mkRat (424849) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [195, 31, 233], ⟨areaIndex (2, 3, 8), true, ((mkRat (217739) 500000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [236, 196, 198], ⟨areaIndex (2, 7, 9), true, ((mkRat (49217) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [222, 228, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (425951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 23, 217, 199, 11, 219], ⟨areaIndex (3, 4, 6), true, ((mkRat (149249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [42, 23, 217, 199, 206, 220, 224], ⟨areaIndex (4, 6, 7), true, ((mkRat (7919) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 23, 217, 199, 243, 26, 222], ⟨areaIndex (4, 6, 9), true, ((mkRat (2294) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 8, false⟩, [42, 23, 217, 199, 245, 249, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (218901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [45, 28, 18, 234, 242, 223, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (117439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 6, 8, false⟩, [45, 28, 18, 234, 237, 248], ⟨areaIndex (6, 8, 9), true, ((mkRat (49403) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [45, 28, 18, 234, 245, 249], ⟨areaIndex (7, 8, 9), true, ((mkRat (146223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [47, 253, 200, 217, 5, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (127087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [117, 204, 238, 217, 2, 219, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (138767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 254, 17, 200, 11, 242], ⟨areaIndex (0, 3, 6), true, ((mkRat (190063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [51, 40, 18, 243, 260, 232, 31], ⟨areaIndex (2, 6, 9), true, ((mkRat (117491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 2, 3, false⟩, [52, 256, 237, 17, 5, 30, 250], ⟨areaIndex (2, 3, 6), true, ((mkRat (8409) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [53, 264, 23, 230, 231, 251, 257], ⟨areaIndex (6, 7, 9), true, ((mkRat (17539) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [54, 239, 28, 235, 42, 5, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (387091) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [57, 233, 31, 264, 0, 240, 241], ⟨areaIndex (0, 1, 6), true, ((mkRat (401507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [57, 233, 31, 264, 6, 11, 244], ⟨areaIndex (0, 4, 6), true, ((mkRat (528287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [63, 259, 40, 39, 19, 246, 247], ⟨areaIndex (1, 2, 9), true, ((mkRat (324673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [63, 259, 40, 39, 261, 229, 248], ⟨areaIndex (1, 6, 9), true, ((mkRat (208787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 259, 40, 39, 253, 35, 233], ⟨areaIndex (3, 6, 9), true, ((mkRat (140811) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [23, 262, 267], ⟨areaIndex (0, 1, 3), true, ((mkRat (68457) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [254, 268, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (174939) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [17, 237, 256], ⟨areaIndex (0, 7, 8), true, ((mkRat (312041) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [239, 269, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (68721) 125000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [28, 270, 258], ⟨areaIndex (1, 6, 8), true, ((mkRat (400593) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [231, 28, 259], ⟨areaIndex (1, 7, 8), true, ((mkRat (214107) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [264, 232, 253], ⟨areaIndex (2, 3, 4), true, ((mkRat (258503) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [232, 236, 254], ⟨areaIndex (2, 4, 7), true, ((mkRat (596297) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [40, 255, 258], ⟨areaIndex (4, 6, 8), true, ((mkRat (169311) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 40, 259], ⟨areaIndex (4, 7, 8), true, ((mkRat (332223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 272, 46, 43, 47], ⟨areaIndex (0, 1, 2), true, ((mkRat (131571) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 268, 6, 262, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (6449) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 17, 242, 268, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (38079) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [252, 242, 36, 11, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (181633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [222, 2, 26, 11, 118], ⟨areaIndex (1, 3, 4), true, ((mkRat (44779) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [39, 2, 26, 273, 118], ⟨areaIndex (1, 4, 7), true, ((mkRat (194563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [285, 244, 281, 11, 50], ⟨areaIndex (3, 4, 8), true, ((mkRat (431629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [285, 243, 39, 11, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (78611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 273, 281, 242, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (45691) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [36, 229, 35, 277, 64], ⟨areaIndex (1, 3, 7), true, ((mkRat (5977) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 9⟩), [28, 237, 276, 18, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (100279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [277, 18, 28, 274, 45], ⟨areaIndex (7, 8, 9), true, ((mkRat (29609) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [23, 273, 35, 2, 291, 268, 47], ⟨areaIndex (1, 6, 7), true, ((mkRat (97103) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [287, 18, 39, 241, 26, 274, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (48423) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [11, 31, 288, 283, 244, 264, 48], ⟨areaIndex (2, 4, 6), true, ((mkRat (237913) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 7 8), [277, 284, 274, 23, 241, 35, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (43789) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [241, 39, 28, 273, 18, 287, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (189491) 500000))⟩⟩,
    ⟨.relation (.six 4 7 1 2 8 9), [275, 39, 239, 287, 28, 279, 63], ⟨areaIndex (1, 2, 9), true, ((mkRat (330901) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 254, 278, 17, 6, 35, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (111509) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 280, 11, 31, 6, 297, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (159423) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 255, 11, 263, 6, 271, 56], ⟨areaIndex (0, 6, 9), true, ((mkRat (139481) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 293, 279, 18, 8, 40, 50], ⟨areaIndex (2, 8, 9), true, ((mkRat (5447) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [11, 293, 290, 18, 242, 40, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (182891) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [23, 284, 267], ⟨areaIndex (0, 1, 3), true, ((mkRat (342451) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 298, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (282491) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [290, 11, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (2854) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [289, 11, 266], ⟨areaIndex (0, 4, 9), true, ((mkRat (342401) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 308, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (528401) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 301, 256], ⟨areaIndex (0, 7, 8), true, ((mkRat (630747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 302, 265], ⟨areaIndex (0, 7, 9), true, ((mkRat (68419) 125000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [28, 270, 292], ⟨areaIndex (1, 6, 8), true, ((mkRat (201033) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [295, 28, 293], ⟨areaIndex (1, 7, 8), true, ((mkRat (434737) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [264, 31, 297], ⟨areaIndex (2, 3, 8), true, ((mkRat (446489) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [289, 304, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (433113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 23, 284, 267, 11, 286], ⟨areaIndex (3, 4, 6), true, ((mkRat (150639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [42, 23, 284, 267, 273, 287, 290], ⟨areaIndex (4, 6, 7), true, ((mkRat (5177) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 23, 284, 267, 308, 26, 289], ⟨areaIndex (4, 6, 9), true, ((mkRat (931) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 8, false⟩, [42, 23, 284, 267, 310, 313, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (8979) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [42, 23, 284, 267, 311, 295, 257], ⟨areaIndex (6, 7, 9), true, ((mkRat (89853) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [45, 28, 18, 298, 307, 291, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (59719) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 6, 8, false⟩, [45, 28, 18, 298, 301, 312], ⟨areaIndex (6, 8, 9), true, ((mkRat (101423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [45, 28, 18, 298, 310, 313], ⟨areaIndex (7, 8, 9), true, ((mkRat (149901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [47, 316, 268, 284, 5, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (64559) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [266, 271, 302, 284, 2, 286, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (28033) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 317, 17, 268, 11, 307], ⟨areaIndex (0, 3, 6), true, ((mkRat (4839) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [51, 40, 18, 308, 324, 296, 31], ⟨areaIndex (2, 6, 9), true, ((mkRat (29609) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 2, 3, false⟩, [52, 319, 301, 17, 5, 30, 314], ⟨areaIndex (2, 3, 6), true, ((mkRat (135879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [54, 303, 28, 299, 42, 5, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (774011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [57, 297, 31, 328, 282, 305, 306], ⟨areaIndex (0, 1, 6), true, ((mkRat (406319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [57, 297, 31, 328, 6, 11, 309], ⟨areaIndex (0, 4, 6), true, ((mkRat (264657) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [63, 323, 40, 39, 325, 294, 312], ⟨areaIndex (1, 6, 9), true, ((mkRat (213663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 323, 40, 39, 316, 35, 297], ⟨areaIndex (3, 6, 9), true, ((mkRat (143911) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [23, 326, 330], ⟨areaIndex (0, 1, 3), true, ((mkRat (692879) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [317, 331, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (220291) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [17, 301, 319], ⟨areaIndex (0, 7, 8), true, ((mkRat (636321) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [28, 332, 322], ⟨areaIndex (1, 6, 8), true, ((mkRat (204043) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [295, 28, 323], ⟨areaIndex (1, 7, 8), true, ((mkRat (436593) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [328, 296, 316], ⟨areaIndex (2, 3, 4), true, ((mkRat (524431) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [296, 300, 317], ⟨areaIndex (2, 4, 7), true, ((mkRat (38017) 62500))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [40, 318, 322], ⟨areaIndex (4, 6, 8), true, ((mkRat (343383) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 40, 323], ⟨areaIndex (4, 7, 8), true, ((mkRat (335901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 334, 46, 43, 47], ⟨areaIndex (0, 1, 2), true, ((mkRat (266597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 331, 6, 326, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (130531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 335, 6, 307, 47], ⟨areaIndex (0, 2, 7), true, ((mkRat (79631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 17, 307, 331, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (48439) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [315, 307, 36, 11, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (185779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [289, 2, 26, 11, 118], ⟨areaIndex (1, 3, 4), true, ((mkRat (224499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [39, 2, 26, 335, 118], ⟨areaIndex (1, 4, 7), true, ((mkRat (24483) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [347, 308, 39, 11, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (159287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 335, 342, 307, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (46729) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [36, 294, 35, 338, 64], ⟨areaIndex (1, 3, 7), true, ((mkRat (39133) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 9⟩), [28, 301, 337, 18, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (10227) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [338, 18, 28, 336, 45], ⟨areaIndex (7, 8, 9), true, ((mkRat (75473) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [23, 335, 35, 2, 352, 331, 47], ⟨areaIndex (1, 6, 7), true, ((mkRat (39477) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [349, 18, 39, 306, 26, 336, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (196317) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 2 4 7), [6, 356, 340, 298, 345, 26, 50], ⟨areaIndex (1, 2, 9), true, ((mkRat (67879) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 8), [335, 31, 342, 344, 309, 300, 52], ⟨areaIndex (2, 4, 6), true, ((mkRat (60233) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 7 8), [338, 346, 336, 23, 306, 35, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (22429) 100000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [306, 39, 28, 335, 18, 349, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (76397) 200000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 317, 339, 17, 6, 35, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (4509) 40000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 341, 11, 31, 6, 359, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (322833) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 318, 11, 327, 6, 333, 56], ⟨areaIndex (0, 6, 9), true, ((mkRat (141281) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 354, 340, 18, 345, 40, 50], ⟨areaIndex (2, 8, 9), true, ((mkRat (34687) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [11, 354, 351, 18, 307, 40, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (186751) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [23, 346, 330], ⟨areaIndex (0, 1, 3), true, ((mkRat (27723) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 360, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (113597) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [351, 11, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (23351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [350, 11, 329], ⟨areaIndex (0, 4, 9), true, ((mkRat (344637) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 369, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (530637) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 362, 319], ⟨areaIndex (0, 7, 8), true, ((mkRat (160077) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 363, 320], ⟨areaIndex (0, 7, 9), true, ((mkRat (138817) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [364, 357, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (571143) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [28, 332, 353], ⟨areaIndex (1, 6, 8), true, ((mkRat (408933) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [356, 28, 354], ⟨areaIndex (1, 7, 8), true, ((mkRat (440263) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [328, 31, 359], ⟨areaIndex (2, 3, 8), true, ((mkRat (453169) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [350, 365, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (219519) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 23, 346, 330, 11, 348], ⟨areaIndex (3, 4, 6), true, ((mkRat (9477) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [42, 23, 346, 330, 335, 349, 351], ⟨areaIndex (4, 6, 7), true, ((mkRat (262663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 23, 346, 330, 369, 26, 350], ⟨areaIndex (4, 6, 9), true, ((mkRat (150509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 8, false⟩, [42, 23, 346, 330, 371, 375, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (114013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [42, 23, 346, 330, 372, 356, 321], ⟨areaIndex (6, 7, 9), true, ((mkRat (36553) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [45, 28, 18, 360, 368, 352, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (120641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 6, 8, false⟩, [45, 28, 18, 360, 362, 374], ⟨areaIndex (6, 8, 9), true, ((mkRat (2059) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [45, 28, 18, 360, 371, 375], ⟨areaIndex (7, 8, 9), true, ((mkRat (152023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [47, 378, 331, 346, 5, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (130613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [329, 333, 363, 346, 2, 348, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (28201) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 379, 17, 331, 11, 368], ⟨areaIndex (0, 3, 6), true, ((mkRat (98023) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [51, 40, 18, 369, 386, 358, 31], ⟨areaIndex (2, 6, 9), true, ((mkRat (119071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 2, 3, false⟩, [52, 381, 362, 17, 5, 30, 376], ⟨areaIndex (2, 3, 6), true, ((mkRat (13669) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [54, 364, 28, 357, 42, 5, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (773903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [57, 359, 31, 390, 343, 366, 367], ⟨areaIndex (0, 1, 6), true, ((mkRat (102721) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [57, 359, 31, 390, 6, 11, 370], ⟨areaIndex (0, 4, 6), true, ((mkRat (33127) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [63, 385, 40, 39, 387, 355, 374], ⟨areaIndex (1, 6, 9), true, ((mkRat (216449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 385, 40, 39, 378, 35, 359], ⟨areaIndex (3, 6, 9), true, ((mkRat (72919) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [23, 388, 392], ⟨areaIndex (0, 1, 3), true, ((mkRat (69993) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [355, 392, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (701269) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [379, 393, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (177139) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [17, 362, 381], ⟨areaIndex (0, 7, 8), true, ((mkRat (643859) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [28, 394, 384], ⟨areaIndex (1, 6, 8), true, ((mkRat (412399) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [356, 28, 385], ⟨areaIndex (1, 7, 8), true, ((mkRat (22067) 50000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [390, 358, 378], ⟨areaIndex (2, 3, 4), true, ((mkRat (264627) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [358, 361, 379], ⟨areaIndex (2, 4, 7), true, ((mkRat (1926) 3125))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [361, 31, 381], ⟨areaIndex (2, 7, 8), true, ((mkRat (433751) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [40, 380, 384], ⟨areaIndex (4, 6, 8), true, ((mkRat (346459) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 40, 385], ⟨areaIndex (4, 7, 8), true, ((mkRat (338023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 396, 46, 43, 47], ⟨areaIndex (0, 1, 2), true, ((mkRat (269529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 393, 6, 388, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (131633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 398, 6, 368, 47], ⟨areaIndex (0, 2, 7), true, ((mkRat (161417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 17, 368, 393, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (98093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [377, 368, 36, 11, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (37797) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [350, 2, 26, 11, 118], ⟨areaIndex (1, 3, 4), true, ((mkRat (112457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [39, 2, 26, 398, 118], ⟨areaIndex (1, 4, 7), true, ((mkRat (7871) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [411, 369, 39, 11, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (20109) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 398, 406, 368, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (94901) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [36, 355, 35, 401, 64], ⟨areaIndex (1, 3, 7), true, ((mkRat (198123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 9⟩), [28, 362, 400, 18, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (51719) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [401, 18, 28, 399, 45], ⟨areaIndex (7, 8, 9), true, ((mkRat (76337) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [413, 18, 39, 367, 26, 399, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (98963) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 2 4 7), [6, 419, 403, 360, 409, 26, 50], ⟨areaIndex (1, 2, 9), true, ((mkRat (172699) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 7 8), [397, 31, 401, 408, 367, 361, 52], ⟨areaIndex (1, 2, 6), true, ((mkRat (48871) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 8), [398, 31, 406, 408, 370, 361, 52], ⟨areaIndex (2, 4, 6), true, ((mkRat (30437) 125000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 6 7), [23, 404, 35, 373, 416, 31, 57], ⟨areaIndex (1, 6, 7), true, ((mkRat (99821) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 7 8), [401, 410, 399, 23, 367, 35, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (113843) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [367, 39, 28, 398, 18, 413, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (7679) 20000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 379, 402, 17, 6, 35, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (56771) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 405, 11, 31, 6, 424, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (325373) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 380, 11, 389, 6, 395, 56], ⟨areaIndex (0, 6, 9), true, ((mkRat (284899) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 418, 403, 18, 409, 40, 50], ⟨areaIndex (2, 8, 9), true, ((mkRat (70237) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [11, 418, 415, 18, 368, 40, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (189161) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [23, 410, 392], ⟨areaIndex (0, 1, 3), true, ((mkRat (70007) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 425, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (11399) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [415, 11, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (94847) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [414, 11, 391], ⟨areaIndex (0, 4, 9), true, ((mkRat (34633) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 434, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (53233) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 427, 381], ⟨areaIndex (0, 7, 8), true, ((mkRat (646399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 428, 382], ⟨areaIndex (0, 7, 9), true, ((mkRat (70083) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [429, 420, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (72359) 125000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [28, 394, 417], ⟨areaIndex (1, 6, 8), true, ((mkRat (412887) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [419, 28, 418], ⟨areaIndex (1, 7, 8), true, ((mkRat (1109) 2500))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [390, 31, 424], ⟨areaIndex (2, 3, 8), true, ((mkRat (14293) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [414, 430, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (443033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 23, 410, 392, 11, 412], ⟨areaIndex (3, 4, 6), true, ((mkRat (152349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [42, 23, 410, 392, 398, 413, 415], ⟨areaIndex (4, 6, 7), true, ((mkRat (132653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 23, 410, 392, 434, 26, 414], ⟨areaIndex (4, 6, 9), true, ((mkRat (151779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 8, false⟩, [42, 23, 410, 392, 436, 440, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (46077) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [42, 23, 410, 392, 437, 419, 383], ⟨areaIndex (6, 7, 9), true, ((mkRat (92359) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 6, false⟩, [45, 28, 18, 425, 408, 421, 31], ⟨areaIndex (2, 6, 9), true, ((mkRat (119729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [45, 28, 18, 425, 433, 416, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (121393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 6, 8, false⟩, [45, 28, 18, 425, 427, 439], ⟨areaIndex (6, 8, 9), true, ((mkRat (12983) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [45, 28, 18, 425, 436, 440], ⟨areaIndex (7, 8, 9), true, ((mkRat (3067) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [391, 395, 428, 410, 2, 412, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (141561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 444, 17, 393, 11, 433], ⟨areaIndex (0, 3, 6), true, ((mkRat (9889) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 2, 3, false⟩, [52, 446, 427, 17, 5, 30, 441], ⟨areaIndex (2, 3, 6), true, ((mkRat (343) 2500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [54, 429, 28, 420, 42, 5, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (773831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [57, 424, 31, 454, 407, 431, 432], ⟨areaIndex (0, 1, 6), true, ((mkRat (414527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [57, 424, 31, 454, 6, 11, 435], ⟨areaIndex (0, 4, 6), true, ((mkRat (530557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [63, 451, 40, 39, 452, 423, 439], ⟨areaIndex (1, 6, 9), true, ((mkRat (218191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 451, 40, 39, 443, 35, 424], ⟨areaIndex (3, 6, 9), true, ((mkRat (73549) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [23, 453, 456], ⟨areaIndex (0, 1, 3), true, ((mkRat (705307) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [423, 456, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (707169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [444, 457, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (888863) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [17, 427, 446], ⟨areaIndex (0, 7, 8), true, ((mkRat (324379) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [28, 458, 450], ⟨areaIndex (1, 6, 8), true, ((mkRat (83011) 200000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [419, 28, 451], ⟨areaIndex (1, 7, 8), true, ((mkRat (111069) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [454, 422, 443], ⟨areaIndex (2, 3, 4), true, ((mkRat (106609) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [422, 426, 444], ⟨areaIndex (2, 4, 7), true, ((mkRat (77793) 125000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [426, 31, 446], ⟨areaIndex (2, 7, 8), true, ((mkRat (436927) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [40, 445, 450], ⟨areaIndex (4, 6, 8), true, ((mkRat (348643) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 40, 451], ⟨areaIndex (4, 7, 8), true, ((mkRat (6787) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 460, 46, 43, 47], ⟨areaIndex (0, 1, 2), true, ((mkRat (54353) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 457, 6, 453, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (132403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 462, 6, 433, 47], ⟨areaIndex (0, 2, 7), true, ((mkRat (40729) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 17, 433, 457, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (49471) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [442, 433, 36, 11, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (9561) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [414, 2, 26, 11, 118], ⟨areaIndex (1, 3, 4), true, ((mkRat (14077) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [39, 2, 26, 462, 118], ⟨areaIndex (1, 4, 7), true, ((mkRat (49353) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [475, 434, 39, 11, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (40503) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 462, 470, 433, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (191787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [36, 423, 35, 465, 64], ⟨areaIndex (1, 3, 7), true, ((mkRat (99867) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 9⟩), [28, 427, 464, 18, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (104169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [465, 18, 28, 463, 45], ⟨areaIndex (7, 8, 9), true, ((mkRat (153777) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [477, 18, 39, 432, 26, 463, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (9949) 50000))⟩⟩,
    ⟨.relation (.six 1 9 0 2 4 7), [6, 483, 467, 425, 473, 26, 50], ⟨areaIndex (1, 2, 9), true, ((mkRat (69933) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 7 8), [461, 31, 465, 472, 432, 426, 52], ⟨areaIndex (1, 2, 6), true, ((mkRat (246917) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 8), [462, 31, 470, 472, 435, 426, 52], ⟨areaIndex (2, 4, 6), true, ((mkRat (49053) 200000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 6 7), [23, 468, 35, 438, 480, 31, 57], ⟨areaIndex (1, 6, 7), true, ((mkRat (201719) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 7 8), [465, 474, 463, 23, 432, 35, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (14371) 62500))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [432, 39, 28, 462, 18, 477, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (96323) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 444, 466, 17, 6, 35, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (2283) 20000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 469, 11, 31, 6, 488, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (327077) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 445, 11, 448, 6, 459, 56], ⟨areaIndex (0, 6, 9), true, ((mkRat (286817) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 482, 467, 18, 473, 40, 50], ⟨areaIndex (2, 8, 9), true, ((mkRat (70837) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [11, 482, 479, 18, 433, 40, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (11921) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [23, 474, 456], ⟨areaIndex (0, 1, 3), true, ((mkRat (705411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 489, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (142823) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [479, 11, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (191679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [478, 11, 455], ⟨areaIndex (0, 4, 9), true, ((mkRat (173771) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 498, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (266771) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 491, 446], ⟨areaIndex (0, 7, 8), true, ((mkRat (325231) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 492, 447], ⟨areaIndex (0, 7, 9), true, ((mkRat (112907) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [493, 484, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (584339) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [28, 458, 481], ⟨areaIndex (1, 6, 8), true, ((mkRat (1298) 3125))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [483, 28, 482], ⟨areaIndex (1, 7, 8), true, ((mkRat (445757) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [454, 31, 488], ⟨areaIndex (2, 3, 8), true, ((mkRat (57517) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [478, 494, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (111437) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 23, 474, 456, 11, 476], ⟨areaIndex (3, 4, 6), true, ((mkRat (152857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [42, 23, 474, 456, 462, 477, 479], ⟨areaIndex (4, 6, 7), true, ((mkRat (2137) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 23, 474, 456, 498, 26, 478], ⟨areaIndex (4, 6, 9), true, ((mkRat (15273) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 8, false⟩, [42, 23, 474, 456, 500, 504, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (46397) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [42, 23, 474, 456, 501, 483, 449], ⟨areaIndex (6, 7, 9), true, ((mkRat (186019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 6, false⟩, [45, 28, 18, 489, 472, 485, 31], ⟨areaIndex (2, 6, 9), true, ((mkRat (120197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [45, 28, 18, 489, 497, 480, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (121899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 6, 8, false⟩, [45, 28, 18, 489, 491, 503], ⟨areaIndex (6, 8, 9), true, ((mkRat (26113) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [45, 28, 18, 489, 500, 504], ⟨areaIndex (7, 8, 9), true, ((mkRat (6169) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [455, 459, 492, 474, 2, 476, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (142011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 508, 17, 457, 11, 497], ⟨areaIndex (0, 3, 6), true, ((mkRat (99491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 2, 3, false⟩, [52, 510, 491, 17, 5, 30, 505], ⟨areaIndex (2, 3, 6), true, ((mkRat (27507) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [54, 493, 28, 484, 42, 5, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (38689) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 1, true⟩, [57, 488, 31, 518, 471, 495, 496], ⟨areaIndex (0, 1, 6), true, ((mkRat (417239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [57, 488, 31, 518, 6, 11, 499], ⟨areaIndex (0, 4, 6), true, ((mkRat (33183) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [63, 515, 40, 39, 516, 487, 503], ⟨areaIndex (1, 6, 9), true, ((mkRat (21949) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 515, 40, 39, 507, 35, 488], ⟨areaIndex (3, 6, 9), true, ((mkRat (147947) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [23, 517, 520], ⟨areaIndex (0, 1, 3), true, ((mkRat (709221) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [487, 520, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (355979) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [508, 521, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (891053) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [17, 491, 510], ⟨areaIndex (0, 7, 8), true, ((mkRat (326031) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [28, 522, 514], ⟨areaIndex (1, 6, 8), true, ((mkRat (208471) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [483, 28, 515], ⟨areaIndex (1, 7, 8), true, ((mkRat (89241) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [518, 486, 507], ⟨areaIndex (2, 3, 4), true, ((mkRat (535657) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [486, 490, 508], ⟨areaIndex (2, 4, 7), true, ((mkRat (31327) 50000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [490, 31, 510], ⟨areaIndex (2, 7, 8), true, ((mkRat (87827) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [40, 509, 514], ⟨areaIndex (4, 6, 8), true, ((mkRat (175091) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 40, 515], ⟨areaIndex (4, 7, 8), true, ((mkRat (13609) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 524, 46, 43, 47], ⟨areaIndex (0, 1, 2), true, ((mkRat (17087) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 521, 6, 517, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (66469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 526, 6, 497, 47], ⟨areaIndex (0, 2, 7), true, ((mkRat (163949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 17, 497, 521, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (12441) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [506, 497, 36, 11, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (38553) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [478, 2, 26, 11, 118], ⟨areaIndex (1, 3, 4), true, ((mkRat (112731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [39, 2, 26, 526, 118], ⟨areaIndex (1, 4, 7), true, ((mkRat (49463) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [539, 498, 39, 11, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (162813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 526, 534, 497, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (3863) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [36, 487, 35, 529, 64], ⟨areaIndex (1, 3, 7), true, ((mkRat (12561) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 9⟩), [28, 491, 528, 18, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (52337) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [529, 18, 28, 527, 45], ⟨areaIndex (7, 8, 9), true, ((mkRat (154513) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [541, 18, 39, 496, 26, 527, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (39939) 200000))⟩⟩,
    ⟨.relation (.six 1 9 0 2 4 7), [6, 547, 531, 489, 537, 26, 50], ⟨areaIndex (1, 2, 9), true, ((mkRat (2821) 8000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 7 8), [525, 31, 529, 536, 496, 490, 52], ⟨areaIndex (1, 2, 6), true, ((mkRat (124397) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 8), [526, 31, 534, 536, 499, 490, 52], ⟨areaIndex (2, 4, 6), true, ((mkRat (123261) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 6 7), [23, 532, 35, 502, 544, 31, 57], ⟨areaIndex (1, 6, 7), true, ((mkRat (203199) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 7 8), [529, 538, 527, 23, 496, 35, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (231463) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [496, 39, 28, 526, 18, 541, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (48277) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 508, 530, 17, 6, 35, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (114569) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 533, 11, 31, 6, 552, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (328241) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 509, 11, 512, 6, 523, 56], ⟨areaIndex (0, 6, 9), true, ((mkRat (144079) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [6, 546, 531, 18, 537, 40, 50], ⟨areaIndex (2, 8, 9), true, ((mkRat (71247) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [11, 546, 543, 18, 497, 40, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (47949) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [551, 520, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (356719) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 553, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (71527) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [543, 11, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (96521) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [542, 11, 519], ⟨areaIndex (0, 4, 9), true, ((mkRat (174197) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 562, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (267197) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 555, 510], ⟨areaIndex (0, 7, 8), true, ((mkRat (326613) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 556, 511], ⟨areaIndex (0, 7, 9), true, ((mkRat (567177) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [557, 548, 28], ⟨areaIndex (1, 2, 8), true, ((mkRat (588119) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [28, 522, 545], ⟨areaIndex (1, 6, 8), true, ((mkRat (104291) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [547, 28, 546], ⟨areaIndex (1, 7, 8), true, ((mkRat (55901) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [518, 31, 552], ⟨areaIndex (2, 3, 8), true, ((mkRat (230999) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [542, 558, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (447609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 23, 538, 520, 11, 540], ⟨areaIndex (3, 4, 6), true, ((mkRat (153211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [42, 23, 538, 520, 526, 541, 543], ⟨areaIndex (4, 6, 7), true, ((mkRat (134187) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 23, 538, 520, 562, 26, 542], ⟨areaIndex (4, 6, 9), true, ((mkRat (19177) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 8, false⟩, [42, 23, 538, 520, 564, 568, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (233081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [42, 23, 538, 520, 565, 547, 513], ⟨areaIndex (6, 7, 9), true, ((mkRat (23363) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 6, false⟩, [45, 28, 18, 553, 536, 549, 31], ⟨areaIndex (2, 6, 9), true, ((mkRat (120537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [45, 28, 18, 553, 561, 544, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (24453) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 6, 8, false⟩, [45, 28, 18, 553, 555, 567], ⟨areaIndex (6, 8, 9), true, ((mkRat (104869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [45, 28, 18, 553, 564, 568], ⟨areaIndex (7, 8, 9), true, ((mkRat (77409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [519, 523, 556, 538, 2, 540, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (142329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [50, 572, 17, 521, 11, 561], ⟨areaIndex (0, 3, 6), true, ((mkRat (19981) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 2, 3, false⟩, [52, 574, 555, 17, 5, 30, 569], ⟨areaIndex (2, 3, 6), true, ((mkRat (137761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [54, 557, 28, 548, 42, 5, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (386873) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [57, 552, 31, 582, 6, 11, 563], ⟨areaIndex (0, 4, 6), true, ((mkRat (132797) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 1, true⟩, [59, 574, 31, 554, 535, 559, 560], ⟨areaIndex (0, 1, 6), true, ((mkRat (104829) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [63, 579, 40, 39, 580, 551, 567], ⟨areaIndex (1, 6, 9), true, ((mkRat (8817) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 579, 40, 39, 571, 35, 552], ⟨areaIndex (3, 6, 9), true, ((mkRat (9283) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [23, 581, 585], ⟨areaIndex (0, 1, 3), true, ((mkRat (356063) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [572, 584, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (446281) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [17, 555, 574], ⟨areaIndex (0, 7, 8), true, ((mkRat (327161) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [28, 586, 578], ⟨areaIndex (1, 6, 8), true, ((mkRat (209147) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [547, 28, 579], ⟨areaIndex (1, 7, 8), true, ((mkRat (447513) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [582, 550, 571], ⟨areaIndex (2, 3, 4), true, ((mkRat (268747) 500000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [554, 31, 574], ⟨areaIndex (2, 7, 8), true, ((mkRat (8813) 20000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [40, 573, 578], ⟨areaIndex (4, 6, 8), true, ((mkRat (70257) 200000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 40, 579], ⟨areaIndex (4, 7, 8), true, ((mkRat (170409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 588, 46, 43, 47], ⟨areaIndex (0, 1, 2), true, ((mkRat (1373) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 17, 561, 584, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (99931) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [570, 561, 36, 11, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (24229) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [542, 2, 26, 11, 118], ⟨areaIndex (1, 3, 4), true, ((mkRat (225623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [39, 2, 26, 589, 118], ⟨areaIndex (1, 4, 7), true, ((mkRat (49539) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [599, 562, 39, 11, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (40843) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 589, 596, 561, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (194087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [36, 551, 35, 592, 64], ⟨areaIndex (1, 3, 7), true, ((mkRat (201841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 9⟩), [28, 555, 591, 18, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (26257) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [592, 18, 28, 590, 45], ⟨areaIndex (7, 8, 9), true, ((mkRat (31003) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [601, 18, 39, 560, 26, 590, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (40037) 200000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 6 7), [23, 594, 35, 566, 604, 31, 57], ⟨areaIndex (1, 6, 7), true, ((mkRat (204221) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 7 8), [592, 598, 590, 23, 560, 35, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (232511) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [560, 39, 28, 589, 18, 601, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (386853) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 572, 593, 17, 6, 35, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (114861) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 595, 11, 31, 6, 609, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (329047) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 573, 11, 576, 6, 587, 56], ⟨areaIndex (0, 6, 9), true, ((mkRat (28911) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [608, 585, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (716537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 610, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (572853) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [603, 11, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (193979) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [602, 11, 583], ⟨areaIndex (0, 4, 9), true, ((mkRat (348987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [40, 617, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (534987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 612, 574], ⟨areaIndex (0, 7, 8), true, ((mkRat (81891) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 613, 575], ⟨areaIndex (0, 7, 9), true, ((mkRat (284507) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [28, 586, 605], ⟨areaIndex (1, 6, 8), true, ((mkRat (418453) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [607, 28, 606], ⟨areaIndex (1, 7, 8), true, ((mkRat (2241) 5000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [582, 31, 609], ⟨areaIndex (2, 3, 8), true, ((mkRat (57909) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [42, 23, 598, 585, 589, 601, 603], ⟨areaIndex (4, 6, 7), true, ((mkRat (269231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 23, 598, 585, 617, 26, 602], ⟨areaIndex (4, 6, 9), true, ((mkRat (19239) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 8, false⟩, [42, 23, 598, 585, 619, 622, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (58459) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [42, 23, 598, 585, 620, 607, 577], ⟨areaIndex (6, 7, 9), true, ((mkRat (93763) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 6, 8, false⟩, [45, 28, 18, 610, 612, 621], ⟨areaIndex (6, 8, 9), true, ((mkRat (26291) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [45, 28, 18, 610, 619, 622], ⟨areaIndex (7, 8, 9), true, ((mkRat (6209) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [50, 624, 17, 584, 618, 52], ⟨areaIndex (0, 6, 8), false, ((mkRat (42537) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 4, true⟩, [50, 624, 17, 584, 47, 603], ⟨areaIndex (3, 4, 6), false, ((mkRat (59073) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 2, 3, false⟩, [52, 626, 612, 17, 5, 30, 623], ⟨areaIndex (2, 3, 6), true, ((mkRat (27583) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [57, 609, 31, 632, 6, 11, 618], ⟨areaIndex (0, 4, 6), true, ((mkRat (66421) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 1, true⟩, [59, 626, 31, 611, 597, 614, 615], ⟨areaIndex (0, 1, 6), true, ((mkRat (420907) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [624, 633, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (893599) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [17, 612, 626], ⟨areaIndex (0, 7, 8), true, ((mkRat (655883) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [17, 613, 627], ⟨areaIndex (0, 7, 9), true, ((mkRat (142409) 250000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [607, 28, 629], ⟨areaIndex (1, 7, 8), true, ((mkRat (44841) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [40, 625, 628], ⟨areaIndex (4, 6, 8), true, ((mkRat (88019) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 40, 629], ⟨areaIndex (4, 7, 8), true, ((mkRat (13649) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 17, 616, 633, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (100209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [631, 42, 600, 641, 11], ⟨areaIndex (1, 3, 6), false, ((mkRat (33689) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [39, 2, 26, 635, 118], ⟨areaIndex (1, 4, 7), true, ((mkRat (49591) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 635, 640, 616, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (48683) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [638, 18, 28, 636, 45], ⟨areaIndex (7, 8, 9), true, ((mkRat (155361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [45, 69, 28, 636, 638], ⟨areaIndex (0, 8, 9), false, ((mkRat (44777) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [643, 18, 39, 615, 26, 636, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (200523) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 4 7 9), [118, 55, 635, 28, 39, 615, 637], ⟨areaIndex (1, 4, 8), false, ((mkRat (104787) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 7 8), [638, 641, 636, 23, 615, 35, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (116617) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [66, 63, 615, 39, 18, 643, 635], ⟨areaIndex (1, 8, 9), false, ((mkRat (26451) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [615, 39, 28, 635, 18, 643, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (38729) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 639, 11, 31, 6, 649, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (329607) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [56, 630, 5, 639, 6, 649, 11], ⟨areaIndex (2, 6, 8), false, ((mkRat (158829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 652, 626], ⟨areaIndex (0, 7, 8), true, ((mkRat (656443) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [647, 28, 645], ⟨areaIndex (1, 7, 8), true, ((mkRat (112221) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [42, 23, 641, 634, 635, 643, 644], ⟨areaIndex (4, 6, 7), true, ((mkRat (13491) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 8, false⟩, [42, 23, 641, 634, 654, 655, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (117179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 4, false⟩, [45, 28, 18, 651, 43, 648], ⟨areaIndex (1, 4, 9), false, ((mkRat (86393) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 4, 7, true⟩, [45, 28, 18, 651, 635, 643, 63], ⟨areaIndex (4, 7, 9), false, ((mkRat (133659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 7, true⟩, [50, 656, 17, 633, 50], ⟨areaIndex (0, 6, 7), false, ((mkRat (158281) 1000000))⟩⟩]⟩, .lift ⟨[.rectangle 1 2 true false,
    .rectangle 2 8 false false,
    .rectangle 1 11 false false,
    .rectangle 2 10 true false,
    .rectangle 1 7 true false,
    .rectangle 2 6 false true,
    .rectangle 3 9 true false,
    .rectangle 3 13 true true,
    .rectangle 8 11 false true,
    .rectangle 9 10 true true,
    .rectangle 9 10 false false,
    .rectangle 8 13 false true,
    .rectangle 9 12 true true,
    .rectangle 10 13 false false,
    .rectangle 11 12 false true,
    .rectangle 6 11 true false,
    .rectangle 7 10 false false,
    .rectangle 0 3 false true,
    .rectangle 0 10 false true,
    .rectangle 0 12 false false,
    .rectangle 0 6 false false,
    .identity [(1, [.coordinate 1, .coordinate 7]), (-1, [.coordinate 1, .coordinate 11]), (1, [.coordinate 6, .coordinate 11]), (-1, [.coordinate 7, .coordinate 10]), (-1, [.area (2, 6, 8) true])],
    .identity [(-1, [.coordinate 2, .coordinate 8]), (1, [.coordinate 2, .coordinate 10]), (1, [.coordinate 8, .coordinate 11]), (1, [.coordinate 9]), (-1, [.coordinate 9, .coordinate 10]), (-1, [.coordinate 11]), (-1, [.area (3, 7, 8) true])],
    .identity [(1, [.coordinate 3, .coordinate 9]), (-1, [.coordinate 3, .coordinate 13]), (-1, [.coordinate 8]), (1, [.coordinate 8, .coordinate 13]), (-1, [.coordinate 9, .coordinate 12]), (1, [.coordinate 12]), (-1, [.area (4, 7, 9) true])],
    .identity [(1, [.coordinate 0]), (-1, [.coordinate 0, .coordinate 6]), (1, [.coordinate 2, .coordinate 6]), (-1, [.coordinate 7]), (-1, [.area (1, 3, 6) false])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.coordinate 0, .coordinate 12]), (-1, [.coordinate 3, .coordinate 13]), (1, [.coordinate 12]), (-1, [.area (1, 4, 9) false])],
    .identity [(1, [.coordinate 0, .coordinate 10]), (-1, [.coordinate 0, .coordinate 12]), (-1, [.coordinate 10, .coordinate 13]), (1, [.coordinate 11, .coordinate 12]), (-1, [.area (1, 8, 9) false])],
    .identity [(1, [.coordinate 1, .coordinate 2]), (-1, [.area (0, 2, 3) true])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.area (0, 1, 4) false])],
    .identity [(1, [.coordinate 10, .coordinate 13]), (-1, [.coordinate 11, .coordinate 12]), (-1, [.area (0, 8, 9) true])],
    .identity [(-1, [.coordinate 6, .coordinate 9]), (1, [.coordinate 7, .coordinate 8]), (-1, [.area (0, 6, 7) false])],
    .identity [(1, [.coordinate 6, .coordinate 9]), (-1, [.coordinate 6, .coordinate 11]), (-1, [.coordinate 7, .coordinate 8]), (1, [.coordinate 7, .coordinate 10]), (1, [.coordinate 8, .coordinate 11]), (-1, [.coordinate 9, .coordinate 10]), (-1, [.area (6, 7, 8) true])]], [47, 89, 18, 89, 18, 5, 47, 50, 74, 36, 68, 47, 47, 55, 55, 3, 3, 13, 97, 100, 5, 18, 89, 47, 5, 3, 97, 47, 10, 41, 15, 15], [((mkRat (-871351744439) 31250000000), []), ((mkRat (47741) 250000), [0]), ((mkRat (25653) 125000), [1]), ((mkRat (127283) 500000), [2]), ((mkRat (119961) 1000000), [3]), ((mkRat (-24829) 100000), [6]), ((mkRat (19439) 200000), [7]), ((mkRat (32357941) 1000000), [8]), (30, [8, 11]), ((mkRat (-6697) 50000), [9]), ((mkRat (670357) 1000000), [10]), (-1, [10, 13]), ((mkRat (433467) 1000000), [11]), (1, [11, 12]), ((mkRat (-61717) 100000), [12]), ((mkRat (39339) 200000), [13]), (-10, [28]), (-47, [37]), (-15, [81]), (-41, [103]), (-5, [150]), (-3, [163]), (-97, [203]), (-18, [282]), (-89, [392]), (-47, [493]), (-15, [692])], [2, 5, 17, 18, 23, 26, 28, 31, 36, 39, 43, 46, 62, 64, 642, 646, 650, 653, 657, 658, 659, 660]⟩⟩

def ppmp_node_rmpppmmmpStage0Input : Box := [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]

def ppmp_node_rmpppmmmpStage0Facts0 : List SFact := (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmpppmmmpStage0SignData1 : List SignStep := (ppmp_node_rmpppmmmpStage0.signs.drop 0).take 8
def ppmp_node_rmpppmmmpStage0Facts1 : List SFact := ppmp_node_rmpppmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmmmpStage0Facts0
theorem ppmp_node_rmpppmmmpStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts0 ppmp_node_rmpppmmmpStage0SignData1 = some ppmp_node_rmpppmmmpStage0Facts1 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0SignData2 : List SignStep := (ppmp_node_rmpppmmmpStage0.signs.drop 8).take 8
def ppmp_node_rmpppmmmpStage0Facts2 : List SFact := ppmp_node_rmpppmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmmmpStage0Facts1
theorem ppmp_node_rmpppmmmpStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts1 ppmp_node_rmpppmmmpStage0SignData2 = some ppmp_node_rmpppmmmpStage0Facts2 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0SignData3 : List SignStep := (ppmp_node_rmpppmmmpStage0.signs.drop 16).take 6
def ppmp_node_rmpppmmmpStage0Facts3 : List SFact := ppmp_node_rmpppmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmmmpStage0Facts2
theorem ppmp_node_rmpppmmmpStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts2 ppmp_node_rmpppmmmpStage0SignData3 = some ppmp_node_rmpppmmmpStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts0 ppmp_node_rmpppmmmpStage0.signs = some ppmp_node_rmpppmmmpStage0Facts3 := by
  let chunks := ppmp_node_rmpppmmmpStage0SignData1 ++ (ppmp_node_rmpppmmmpStage0SignData2 ++ (ppmp_node_rmpppmmmpStage0SignData3))
  have hSteps : chunks = ppmp_node_rmpppmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts0 steps = some ppmp_node_rmpppmmmpStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmpppmmmpStage0Signs1_checked (replaySigns_compose ppmp_node_rmpppmmmpStage0Signs2_checked (ppmp_node_rmpppmmmpStage0Signs3_checked)))

theorem ppmp_node_rmpppmmmpStage0Seeds0_checked :
    (listSlice ppmp_node_rmpppmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Seeds1_checked :
    (listSlice ppmp_node_rmpppmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Seeds2_checked :
    (listSlice ppmp_node_rmpppmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Seeds3_checked :
    (listSlice ppmp_node_rmpppmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Seeds4_checked :
    (listSlice ppmp_node_rmpppmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Seeds5_checked :
    (listSlice ppmp_node_rmpppmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Seeds6_checked :
    (listSlice ppmp_node_rmpppmmmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Seeds7_checked :
    (listSlice ppmp_node_rmpppmmmpStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Seeds8_checked :
    (listSlice ppmp_node_rmpppmmmpStage0.area.seeds (64,6)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Seeds_checked : ppmp_node_rmpppmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmmmpStage0Seeds0_checked, ppmp_node_rmpppmmmpStage0Seeds1_checked, ppmp_node_rmpppmmmpStage0Seeds2_checked, ppmp_node_rmpppmmmpStage0Seeds3_checked, ppmp_node_rmpppmmmpStage0Seeds4_checked, ppmp_node_rmpppmmmpStage0Seeds5_checked, ppmp_node_rmpppmmmpStage0Seeds6_checked, ppmp_node_rmpppmmmpStage0Seeds7_checked, ppmp_node_rmpppmmmpStage0Seeds8_checked]

def ppmp_node_rmpppmmmpStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (82753328237) 500000000000))⟩,
    ⟨13, true, ((mkRat (414839) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (6756482793) 20000000000))⟩,
    ⟨19, true, ((mkRat (38405379781) 250000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (199483) 500000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (58149095017) 500000000000))⟩,
    ⟨34, true, ((mkRat (118469530919) 125000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (246417757039) 500000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (169287955257) 250000000000))⟩,
    ⟨49, true, ((mkRat (21895899871) 125000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (5387772597) 50000000000))⟩,
    ⟨128, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (3359585887) 31250000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨279, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (481483) 500000))⟩,
    ⟨14, false, ((mkRat (26977973973) 125000000000))⟩,
    ⟨18, false, ((mkRat (392847276013) 500000000000))⟩,
    ⟨23, false, ((mkRat (101266152207) 500000000000))⟩,
    ⟨34, false, ((mkRat (24741688561) 25000000000))⟩,
    ⟨38, false, ((mkRat (94693299193) 100000000000))⟩,
    ⟨39, false, ((mkRat (20777262121) 25000000000))⟩,
    ⟨47, false, ((mkRat (242963505639) 250000000000))⟩,
    ⟨48, false, ((mkRat (93745092693) 125000000000))⟩,
    ⟨78, false, ((mkRat (855443605407) 1000000000000))⟩,
    ⟨178, false, ((mkRat (34289773137) 50000000000))⟩,
    ⟨234, false, ((mkRat (33576318791) 50000000000))⟩,
    ⟨238, false, ((mkRat (59066034359) 100000000000))⟩,
    ⟨239, false, ((mkRat (66251186839) 125000000000))⟩,
    ⟨247, false, ((mkRat (78615518873) 100000000000))⟩,
    ⟨248, false, ((mkRat (143871) 200000))⟩,
    ⟨347, false, ((mkRat (114092103123) 250000000000))⟩,
    ⟨348, false, ((mkRat (12847536429) 20000000000))⟩,
    ⟨478, false, ((mkRat (101932747371) 200000000000))⟩,
    ⟨18, true, ((mkRat (339621) 1000000))⟩,
    ⟨48, true, ((mkRat (361167) 1000000))⟩,
    ⟨49, false, ((mkRat (563961) 1000000))⟩,
    ⟨36, true, ((mkRat (99593) 1000000))⟩,
    ⟨346, true, ((mkRat (102649) 1000000))⟩,
    ⟨37, true, ((mkRat (72067) 500000))⟩,
    ⟨234, true, ((mkRat (328571) 1000000))⟩,
    ⟨347, true, ((mkRat (135547) 1000000))⟩,
    ⟨134, true, ((mkRat (1373) 8000))⟩,
    ⟨147, true, ((mkRat (127001) 1000000))⟩,
    ⟨348, true, ((mkRat (161227) 500000))⟩,
    ⟨349, true, ((mkRat (921) 8000))⟩,
    ⟨49, true, ((mkRat (100969) 500000))⟩,
    ⟨246, true, ((mkRat (5993) 40000))⟩,
    ⟨46, true, ((mkRat (271741) 1000000))⟩,
    ⟨126, true, ((mkRat (26247) 250000))⟩,
    ⟨139, true, ((mkRat (134531) 1000000))⟩,
    ⟨167, true, ((mkRat (26097) 250000))⟩,
    ⟨138, true, ((mkRat (166621) 500000))⟩,
    ⟨16, true, ((mkRat (163789) 1000000))⟩,
    ⟨36, true, ((mkRat (56767) 500000))⟩,
    ⟨126, true, ((mkRat (4273) 40000))⟩,
    ⟨246, true, ((mkRat (8011) 50000))⟩,
    ⟨247, true, ((mkRat (44609) 125000))⟩,
    ⟨368, true, ((mkRat (107579) 1000000))⟩,
    ⟨19, true, ((mkRat (55731) 250000))⟩,
    ⟨678, true, ((mkRat (26519) 250000))⟩,
    ⟨467, true, ((mkRat (58821) 500000))⟩,
    ⟨129, true, ((mkRat (139203) 1000000))⟩,
    ⟨169, true, ((mkRat (1911) 20000))⟩,
    ⟨68, true, ((mkRat (14613) 62500))⟩,
    ⟨69, true, ((mkRat (199387) 1000000))⟩,
    ⟨389, true, ((mkRat (117457) 1000000))⟩,
    ⟨18, true, ((mkRat (102231) 250000))⟩,
    ⟨49, true, ((mkRat (23179) 100000))⟩,
    ⟨48, true, ((mkRat (41779) 100000))⟩,
    ⟨79, true, ((mkRat (385387) 1000000))⟩,
    ⟨127, true, ((mkRat (304213) 1000000))⟩,
    ⟨128, true, ((mkRat (325203) 1000000))⟩,
    ⟨138, true, ((mkRat (86247) 250000))⟩,
    ⟨168, true, ((mkRat (5631) 20000))⟩,
    ⟨234, true, ((mkRat (355869) 1000000))⟩,
    ⟨278, true, ((mkRat (73019) 250000))⟩,
    ⟨348, true, ((mkRat (162791) 500000))⟩,
    ⟨346, true, ((mkRat (22353) 200000))⟩,
    ⟨467, true, ((mkRat (90793) 500000))⟩,
    ⟨469, true, ((mkRat (110167) 1000000))⟩,
    ⟨49, false, ((mkRat (561413) 1000000))⟩,
    ⟨379, true, ((mkRat (24763) 250000))⟩,
    ⟨679, true, ((mkRat (127681) 1000000))⟩,
    ⟨46, true, ((mkRat (142051) 500000))⟩,
    ⟨146, true, ((mkRat (112413) 1000000))⟩,
    ⟨36, true, ((mkRat (33207) 250000))⟩,
    ⟨236, true, ((mkRat (59077) 500000))⟩,
    ⟨269, true, ((mkRat (20267) 200000))⟩,
    ⟨379, true, ((mkRat (104617) 1000000))⟩,
    ⟨678, true, ((mkRat (158859) 1000000))⟩,
    ⟨16, true, ((mkRat (15841) 62500))⟩,
    ⟨46, true, ((mkRat (489139) 1000000))⟩,
    ⟨368, false, ((mkRat (379507) 1000000))⟩,
    ⟨129, true, ((mkRat (91641) 500000))⟩,
    ⟨139, true, ((mkRat (9583) 62500))⟩,
    ⟨169, true, ((mkRat (138179) 1000000))⟩,
    ⟨369, true, ((mkRat (24771) 250000))⟩,
    ⟨13, true, ((mkRat (119821) 250000))⟩,
    ⟨47, true, ((mkRat (30549) 40000))⟩,
    ⟨78, true, ((mkRat (485667) 1000000))⟩,
    ⟨128, true, ((mkRat (184641) 500000))⟩,
    ⟨138, true, ((mkRat (72757) 200000))⟩,
    ⟨168, true, ((mkRat (324179) 1000000))⟩,
    ⟨468, true, ((mkRat (296167) 1000000))⟩,
    ⟨27, true, ((mkRat (8117) 62500))⟩,
    ⟨26, true, ((mkRat (103543) 1000000))⟩,
    ⟨36, true, ((mkRat (163237) 1000000))⟩,
    ⟨346, true, ((mkRat (7539) 62500))⟩,
    ⟨37, true, ((mkRat (150027) 1000000))⟩,
    ⟨347, true, ((mkRat (18083) 125000))⟩,
    ⟨137, true, ((mkRat (111937) 1000000))⟩,
    ⟨134, true, ((mkRat (176069) 1000000))⟩,
    ⟨147, true, ((mkRat (141919) 1000000))⟩,
    ⟨348, true, ((mkRat (334271) 1000000))⟩,
    ⟨349, true, ((mkRat (31299) 250000))⟩,
    ⟨789, true, ((mkRat (94823) 1000000))⟩,
    ⟨126, true, ((mkRat (17821) 125000))⟩,
    ⟨167, true, ((mkRat (135831) 1000000))⟩,
    ⟨179, true, ((mkRat (128533) 1000000))⟩,
    ⟨139, true, ((mkRat (34577) 200000))⟩,
    ⟨246, true, ((mkRat (181761) 1000000))⟩,
    ⟨19, true, ((mkRat (121199) 500000))⟩,
    ⟨368, true, ((mkRat (147121) 1000000))⟩,
    ⟨68, true, ((mkRat (129839) 500000))⟩,
    ⟨69, true, ((mkRat (217143) 1000000))⟩,
    ⟨389, true, ((mkRat (120671) 1000000))⟩,
    ⟨13, true, ((mkRat (509693) 1000000))⟩,
    ⟨18, true, ((mkRat (214199) 500000))⟩,
    ⟨49, true, ((mkRat (241861) 1000000))⟩,
    ⟨48, true, ((mkRat (427861) 1000000))⟩,
    ⟨78, true, ((mkRat (511537) 1000000))⟩,
    ⟨79, true, ((mkRat (6841) 15625))⟩,
    ⟨127, true, ((mkRat (371399) 1000000))⟩,
    ⟨138, true, ((mkRat (96639) 250000))⟩,
    ⟨234, true, ((mkRat (420539) 1000000))⟩,
    ⟨348, true, ((mkRat (338867) 1000000))⟩,
    ⟨478, true, ((mkRat (280823) 1000000))⟩,
    ⟨346, true, ((mkRat (121377) 1000000))⟩,
    ⟨467, true, ((mkRat (202693) 1000000))⟩,
    ⟨469, true, ((mkRat (2317) 20000))⟩,
    ⟨26, true, ((mkRat (11177) 100000))⟩,
    ⟨678, true, ((mkRat (17531) 100000))⟩,
    ⟨679, true, ((mkRat (17629) 125000))⟩,
    ⟨146, true, ((mkRat (5789) 50000))⟩,
    ⟨36, true, ((mkRat (166203) 1000000))⟩,
    ⟨236, true, ((mkRat (124343) 1000000))⟩,
    ⟨269, true, ((mkRat (53167) 500000))⟩,
    ⟨379, true, ((mkRat (53239) 500000))⟩,
    ⟨789, true, ((mkRat (98257) 1000000))⟩,
    ⟨16, true, ((mkRat (275041) 1000000))⟩,
    ⟨46, true, ((mkRat (7679) 15625))⟩,
    ⟨368, false, ((mkRat (186659) 500000))⟩,
    ⟨129, true, ((mkRat (3181) 15625))⟩,
    ⟨139, true, ((mkRat (174411) 1000000))⟩,
    ⟨169, true, ((mkRat (78733) 500000))⟩,
    ⟨369, true, ((mkRat (54173) 500000))⟩,
    ⟨13, true, ((mkRat (133561) 250000))⟩,
    ⟨47, true, ((mkRat (787149) 1000000))⟩,
    ⟨78, true, ((mkRat (131997) 250000))⟩,
    ⟨138, true, ((mkRat (194041) 500000))⟩,
    ⟨168, true, ((mkRat (171733) 500000))⟩,
    ⟨178, true, ((mkRat (31979) 100000))⟩,
    ⟨234, true, ((mkRat (427481) 1000000))⟩,
    ⟨247, true, ((mkRat (238727) 500000))⟩,
    ⟨468, true, ((mkRat (6037) 20000))⟩,
    ⟨478, true, ((mkRat (284257) 1000000))⟩,
    ⟨12, true, ((mkRat (85601) 500000))⟩,
    ⟨16, true, ((mkRat (70229) 250000))⟩,
    ⟨26, true, ((mkRat (3537) 31250))⟩,
    ⟨27, true, ((mkRat (134449) 1000000))⟩,
    ⟨36, true, ((mkRat (166561) 1000000))⟩,
    ⟨346, true, ((mkRat (24397) 200000))⟩,
    ⟨37, true, ((mkRat (151289) 1000000))⟩,
    ⟨347, true, ((mkRat (7361) 50000))⟩,
    ⟨137, true, ((mkRat (23969) 200000))⟩,
    ⟨124, true, ((mkRat (111149) 1000000))⟩,
    ⟨134, true, ((mkRat (88869) 500000))⟩,
    ⟨147, true, ((mkRat (145799) 1000000))⟩,
    ⟨348, true, ((mkRat (171011) 500000))⟩,
    ⟨349, true, ((mkRat (127331) 1000000))⟩,
    ⟨789, true, ((mkRat (100723) 1000000))⟩,
    ⟨167, true, ((mkRat (142221) 1000000))⟩,
    ⟨179, true, ((mkRat (68339) 500000))⟩,
    ⟨138, true, ((mkRat (391233) 1000000))⟩,
    ⟨139, true, ((mkRat (36897) 200000))⟩,
    ⟨126, true, ((mkRat (31097) 200000))⟩,
    ⟨246, true, ((mkRat (2971) 15625))⟩,
    ⟨368, true, ((mkRat (38983) 250000))⟩,
    ⟨19, true, ((mkRat (248409) 1000000))⟩,
    ⟨267, true, ((mkRat (96709) 1000000))⟩,
    ⟨68, true, ((mkRat (2657) 10000))⟩,
    ⟨69, true, ((mkRat (28811) 125000))⟩,
    ⟨289, true, ((mkRat (99903) 1000000))⟩,
    ⟨389, true, ((mkRat (12679) 100000))⟩,
    ⟨13, true, ((mkRat (540477) 1000000))⟩,
    ⟨18, true, ((mkRat (434409) 1000000))⟩,
    ⟨49, true, ((mkRat (60999) 250000))⟩,
    ⟨48, true, ((mkRat (107499) 250000))⟩,
    ⟨78, true, ((mkRat (53401) 100000))⟩,
    ⟨79, true, ((mkRat (11613) 25000))⟩,
    ⟨127, true, ((mkRat (78883) 200000))⟩,
    ⟨128, true, ((mkRat (396487) 1000000))⟩,
    ⟨138, true, ((mkRat (16171) 40000))⟩,
    ⟨178, true, ((mkRat (330401) 1000000))⟩,
    ⟨234, true, ((mkRat (54559) 125000))⟩,
    ⟨348, true, ((mkRat (347121) 1000000))⟩,
    ⟨478, true, ((mkRat (286723) 1000000))⟩,
    ⟨346, true, ((mkRat (122273) 1000000))⟩,
    ⟨467, true, ((mkRat (26019) 125000))⟩,
    ⟨469, true, ((mkRat (117597) 1000000))⟩,
    ⟨679, true, ((mkRat (3657) 25000))⟩,
    ⟨789, true, ((mkRat (102317) 1000000))⟩,
    ⟨26, true, ((mkRat (7083) 62500))⟩,
    ⟨678, true, ((mkRat (18009) 100000))⟩,
    ⟨146, true, ((mkRat (14597) 125000))⟩,
    ⟨36, true, ((mkRat (167199) 1000000))⟩,
    ⟨236, true, ((mkRat (125867) 1000000))⟩,
    ⟨269, true, ((mkRat (107567) 1000000))⟩,
    ⟨379, true, ((mkRat (106951) 1000000))⟩,
    ⟨16, true, ((mkRat (35679) 125000))⟩,
    ⟨46, true, ((mkRat (98397) 200000))⟩,
    ⟨368, false, ((mkRat (185897) 500000))⟩,
    ⟨129, true, ((mkRat (26863) 125000))⟩,
    ⟨169, true, ((mkRat (162783) 1000000))⟩,
    ⟨369, true, ((mkRat (2759) 25000))⟩,
    ⟨13, true, ((mkRat (545631) 1000000))⟩,
    ⟨47, true, ((mkRat (793137) 1000000))⟩,
    ⟨78, true, ((mkRat (53879) 100000))⟩,
    ⟨168, true, ((mkRat (348783) 1000000))⟩,
    ⟨178, true, ((mkRat (66399) 200000))⟩,
    ⟨234, true, ((mkRat (109571) 250000))⟩,
    ⟨247, true, ((mkRat (99001) 200000))⟩,
    ⟨468, true, ((mkRat (303597) 1000000))⟩,
    ⟨478, true, ((mkRat (288317) 1000000))⟩,
    ⟨12, true, ((mkRat (175793) 1000000))⟩,
    ⟨16, true, ((mkRat (71739) 250000))⟩,
    ⟨26, true, ((mkRat (22727) 200000))⟩,
    ⟨27, true, ((mkRat (135521) 1000000))⟩,
    ⟨36, true, ((mkRat (167281) 1000000))⟩,
    ⟨346, true, ((mkRat (61203) 500000))⟩,
    ⟨37, true, ((mkRat (151643) 1000000))⟩,
    ⟨347, true, ((mkRat (148669) 1000000))⟩,
    ⟨137, true, ((mkRat (124387) 1000000))⟩,
    ⟨124, true, ((mkRat (112837) 1000000))⟩,
    ⟨134, true, ((mkRat (178091) 1000000))⟩,
    ⟨147, true, ((mkRat (146791) 1000000))⟩,
    ⟨349, true, ((mkRat (128019) 1000000))⟩,
    ⟨789, true, ((mkRat (103071) 1000000))⟩,
    ⟨167, true, ((mkRat (72553) 500000))⟩,
    ⟨179, true, ((mkRat (69443) 500000))⟩,
    ⟨138, true, ((mkRat (404727) 1000000))⟩,
    ⟨139, true, ((mkRat (187953) 1000000))⟩,
    ⟨126, true, ((mkRat (159897) 1000000))⟩,
    ⟨246, true, ((mkRat (191891) 1000000))⟩,
    ⟨368, true, ((mkRat (31727) 200000))⟩,
    ⟨19, true, ((mkRat (250779) 1000000))⟩,
    ⟨267, true, ((mkRat (98237) 1000000))⟩,
    ⟨68, true, ((mkRat (66887) 250000))⟩,
    ⟨69, true, ((mkRat (233667) 1000000))⟩,
    ⟨289, true, ((mkRat (102649) 1000000))⟩,
    ⟨389, true, ((mkRat (129253) 1000000))⟩,
    ⟨13, true, ((mkRat (547237) 1000000))⟩,
    ⟨18, true, ((mkRat (436779) 1000000))⟩,
    ⟨49, true, ((mkRat (61171) 250000))⟩,
    ⟨48, true, ((mkRat (107671) 250000))⟩,
    ⟨78, true, ((mkRat (270319) 500000))⟩,
    ⟨79, true, ((mkRat (472947) 1000000))⟩,
    ⟨127, true, ((mkRat (10081) 25000))⟩,
    ⟨128, true, ((mkRat (410553) 1000000))⟩,
    ⟨138, true, ((mkRat (205103) 500000))⟩,
    ⟨178, true, ((mkRat (334957) 1000000))⟩,
    ⟨234, true, ((mkRat (110041) 250000))⟩,
    ⟨348, true, ((mkRat (5473) 15625))⟩,
    ⟨478, true, ((mkRat (289071) 1000000))⟩,
    ⟨346, true, ((mkRat (30617) 250000))⟩,
    ⟨467, true, ((mkRat (52443) 250000))⟩,
    ⟨469, true, ((mkRat (29521) 250000))⟩,
    ⟨679, true, ((mkRat (29569) 200000))⟩,
    ⟨789, true, ((mkRat (103641) 1000000))⟩,
    ⟨26, true, ((mkRat (28417) 250000))⟩,
    ⟨678, true, ((mkRat (36307) 200000))⟩,
    ⟨146, true, ((mkRat (117041) 1000000))⟩,
    ⟨36, true, ((mkRat (8373) 50000))⟩,
    ⟨236, true, ((mkRat (126221) 1000000))⟩,
    ⟨269, true, ((mkRat (53913) 500000))⟩,
    ⟨379, true, ((mkRat (4287) 40000))⟩,
    ⟨16, true, ((mkRat (4532) 15625))⟩,
    ⟨46, true, ((mkRat (492151) 1000000))⟩,
    ⟨368, false, ((mkRat (4643) 12500))⟩,
    ⟨129, true, ((mkRat (27519) 125000))⟩,
    ⟨169, true, ((mkRat (5139) 31250))⟩,
    ⟨369, true, ((mkRat (110969) 1000000))⟩,
    ⟨13, true, ((mkRat (137627) 250000))⟩,
    ⟨47, true, ((mkRat (794923) 1000000))⟩,
    ⟨78, true, ((mkRat (542083) 1000000))⟩,
    ⟨128, true, ((mkRat (415801) 1000000))⟩,
    ⟨168, true, ((mkRat (21903) 62500))⟩,
    ⟨178, true, ((mkRat (335527) 1000000))⟩,
    ⟨234, true, ((mkRat (22029) 50000))⟩,
    ⟨247, true, ((mkRat (4999) 10000))⟩,
    ⟨468, true, ((mkRat (76021) 250000))⟩,
    ⟨478, true, ((mkRat (289641) 1000000))⟩,
    ⟨12, true, ((mkRat (177759) 1000000))⟩,
    ⟨26, true, ((mkRat (28439) 250000))⟩,
    ⟨27, true, ((mkRat (135831) 1000000))⟩,
    ⟨36, true, ((mkRat (83743) 500000))⟩,
    ⟨346, true, ((mkRat (24501) 200000))⟩,
    ⟨37, true, ((mkRat (37961) 250000))⟩,
    ⟨347, true, ((mkRat (2332) 15625))⟩,
    ⟨137, true, ((mkRat (125991) 1000000))⟩,
    ⟨124, true, ((mkRat (22639) 200000))⟩,
    ⟨134, true, ((mkRat (35641) 200000))⟩,
    ⟨147, true, ((mkRat (147087) 1000000))⟩,
    ⟨349, true, ((mkRat (12827) 100000))⟩,
    ⟨789, true, ((mkRat (103879) 1000000))⟩,
    ⟨126, true, ((mkRat (40507) 250000))⟩,
    ⟨167, true, ((mkRat (36523) 250000))⟩,
    ⟨179, true, ((mkRat (17453) 125000))⟩,
    ⟨139, true, ((mkRat (47301) 250000))⟩,
    ⟨246, true, ((mkRat (192567) 1000000))⟩,
    ⟨368, true, ((mkRat (7973) 50000))⟩,
    ⟨19, true, ((mkRat (31449) 125000))⟩,
    ⟨267, true, ((mkRat (19721) 200000))⟩,
    ⟨68, true, ((mkRat (134053) 500000))⟩,
    ⟨69, true, ((mkRat (117231) 500000))⟩,
    ⟨289, true, ((mkRat (103479) 1000000))⟩,
    ⟨389, true, ((mkRat (26023) 200000))⟩,
    ⟨13, true, ((mkRat (275267) 500000))⟩,
    ⟨18, true, ((mkRat (54699) 125000))⟩,
    ⟨49, true, ((mkRat (48987) 200000))⟩,
    ⟨48, true, ((mkRat (86187) 200000))⟩,
    ⟨78, true, ((mkRat (542641) 1000000))⟩,
    ⟨79, true, ((mkRat (475307) 1000000))⟩,
    ⟨127, true, ((mkRat (16269) 40000))⟩,
    ⟨128, true, ((mkRat (416631) 1000000))⟩,
    ⟨138, true, ((mkRat (412319) 1000000))⟩,
    ⟨178, true, ((mkRat (336503) 1000000))⟩,
    ⟨234, true, ((mkRat (441293) 1000000))⟩,
    ⟨348, true, ((mkRat (70277) 200000))⟩,
    ⟨478, true, ((mkRat (289879) 1000000))⟩,
    ⟨346, true, ((mkRat (4901) 40000))⟩,
    ⟨467, true, ((mkRat (210303) 1000000))⟩,
    ⟨469, true, ((mkRat (14787) 125000))⟩,
    ⟨679, true, ((mkRat (148371) 1000000))⟩,
    ⟨789, true, ((mkRat (104061) 1000000))⟩,
    ⟨26, true, ((mkRat (56883) 500000))⟩,
    ⟨678, true, ((mkRat (90993) 500000))⟩,
    ⟨146, true, ((mkRat (29281) 250000))⟩,
    ⟨36, true, ((mkRat (41897) 250000))⟩,
    ⟨236, true, ((mkRat (126329) 1000000))⟩,
    ⟨269, true, ((mkRat (53961) 500000))⟩,
    ⟨379, true, ((mkRat (13409) 125000))⟩,
    ⟨16, true, ((mkRat (11681) 40000))⟩,
    ⟨46, true, ((mkRat (49221) 100000))⟩,
    ⟨368, false, ((mkRat (92833) 250000))⟩,
    ⟨129, true, ((mkRat (1777) 8000))⟩,
    ⟨169, true, ((mkRat (32997) 200000))⟩,
    ⟨369, true, ((mkRat (22231) 200000))⟩,
    ⟨13, true, ((mkRat (552613) 1000000))⟩,
    ⟨47, true, ((mkRat (795513) 1000000))⟩,
    ⟨78, true, ((mkRat (135773) 250000))⟩,
    ⟨128, true, ((mkRat (104651) 250000))⟩,
    ⟨168, true, ((mkRat (70197) 200000))⟩,
    ⟨178, true, ((mkRat (67337) 200000))⟩,
    ⟨234, true, ((mkRat (441421) 1000000))⟩,
    ⟨247, true, ((mkRat (20059) 40000))⟩,
    ⟨468, true, ((mkRat (38037) 125000))⟩,
    ⟨478, true, ((mkRat (290061) 1000000))⟩,
    ⟨12, true, ((mkRat (178607) 1000000))⟩,
    ⟨26, true, ((mkRat (113813) 1000000))⟩,
    ⟨27, true, ((mkRat (4249) 31250))⟩,
    ⟨36, true, ((mkRat (167597) 1000000))⟩,
    ⟨346, true, ((mkRat (61273) 500000))⟩,
    ⟨37, true, ((mkRat (37981) 250000))⟩,
    ⟨347, true, ((mkRat (9341) 62500))⟩,
    ⟨137, true, ((mkRat (126557) 1000000))⟩,
    ⟨124, true, ((mkRat (2833) 25000))⟩,
    ⟨134, true, ((mkRat (178247) 1000000))⟩,
    ⟨147, true, ((mkRat (29437) 200000))⟩,
    ⟨349, true, ((mkRat (128361) 1000000))⟩,
    ⟨789, true, ((mkRat (13017) 125000))⟩,
    ⟨126, true, ((mkRat (10177) 62500))⟩,
    ⟨167, true, ((mkRat (146437) 1000000))⟩,
    ⟨179, true, ((mkRat (139863) 1000000))⟩,
    ⟨139, true, ((mkRat (23703) 125000))⟩,
    ⟨246, true, ((mkRat (48201) 250000))⟩,
    ⟨368, true, ((mkRat (7987) 50000))⟩,
    ⟨19, true, ((mkRat (125933) 500000))⟩,
    ⟨267, true, ((mkRat (49367) 500000))⟩,
    ⟨68, true, ((mkRat (268301) 1000000))⟩,
    ⟨69, true, ((mkRat (234737) 1000000))⟩,
    ⟨289, true, ((mkRat (103749) 1000000))⟩,
    ⟨389, true, ((mkRat (130393) 1000000))⟩,
    ⟨13, true, ((mkRat (276311) 500000))⟩,
    ⟨18, true, ((mkRat (218933) 500000))⟩,
    ⟨49, true, ((mkRat (122513) 500000))⟩,
    ⟨48, true, ((mkRat (215513) 500000))⟩,
    ⟨78, true, ((mkRat (543287) 1000000))⟩,
    ⟨79, true, ((mkRat (119027) 250000))⟩,
    ⟨127, true, ((mkRat (408003) 1000000))⟩,
    ⟨128, true, ((mkRat (209437) 500000))⟩,
    ⟨138, true, ((mkRat (413017) 1000000))⟩,
    ⟨178, true, ((mkRat (336999) 1000000))⟩,
    ⟨234, true, ((mkRat (441679) 1000000))⟩,
    ⟨348, true, ((mkRat (175877) 500000))⟩,
    ⟨478, true, ((mkRat (36267) 125000))⟩,
    ⟨346, true, ((mkRat (122553) 1000000))⟩,
    ⟨467, true, ((mkRat (210487) 1000000))⟩,
    ⟨469, true, ((mkRat (23681) 200000))⟩,
    ⟨679, true, ((mkRat (29713) 200000))⟩,
    ⟨789, true, ((mkRat (26049) 250000))⟩,
    ⟨26, true, ((mkRat (113817) 1000000))⟩,
    ⟨678, true, ((mkRat (2846) 15625))⟩,
    ⟨146, true, ((mkRat (117153) 1000000))⟩,
    ⟨36, true, ((mkRat (83819) 500000))⟩,
    ⟨236, true, ((mkRat (63183) 500000))⟩,
    ⟨269, true, ((mkRat (107957) 1000000))⟩,
    ⟨379, true, ((mkRat (107307) 1000000))⟩,
    ⟨16, true, ((mkRat (292961) 1000000))⟩,
    ⟨46, true, ((mkRat (61529) 125000))⟩,
    ⟨368, false, ((mkRat (74259) 200000))⟩,
    ⟨129, true, ((mkRat (222847) 1000000))⟩,
    ⟨169, true, ((mkRat (41291) 250000))⟩,
    ⟨369, true, ((mkRat (5561) 50000))⟩,
    ⟨13, true, ((mkRat (553599) 1000000))⟩,
    ⟨47, true, ((mkRat (795719) 1000000))⟩,
    ⟨78, true, ((mkRat (108689) 200000))⟩,
    ⟨128, true, ((mkRat (104899) 250000))⟩,
    ⟨168, true, ((mkRat (87791) 250000))⟩,
    ⟨178, true, ((mkRat (337059) 1000000))⟩,
    ⟨234, true, ((mkRat (441723) 1000000))⟩,
    ⟨247, true, ((mkRat (20081) 40000))⟩,
    ⟨468, true, ((mkRat (60881) 200000))⟩,
    ⟨478, true, ((mkRat (72549) 250000))⟩,
    ⟨12, true, ((mkRat (35801) 200000))⟩,
    ⟨26, true, ((mkRat (22767) 200000))⟩,
    ⟨27, true, ((mkRat (136019) 1000000))⟩,
    ⟨36, true, ((mkRat (167641) 1000000))⟩,
    ⟨346, true, ((mkRat (122561) 1000000))⟩,
    ⟨37, true, ((mkRat (151953) 1000000))⟩,
    ⟨347, true, ((mkRat (74763) 500000))⟩,
    ⟨137, true, ((mkRat (15843) 125000))⟩,
    ⟨124, true, ((mkRat (56683) 500000))⟩,
    ⟨134, true, ((mkRat (89131) 500000))⟩,
    ⟨147, true, ((mkRat (147219) 1000000))⟩,
    ⟨349, true, ((mkRat (16049) 125000))⟩,
    ⟨789, true, ((mkRat (52111) 500000))⟩,
    ⟨126, true, ((mkRat (163141) 1000000))⟩,
    ⟨167, true, ((mkRat (18319) 125000))⟩,
    ⟨179, true, ((mkRat (27989) 200000))⟩,
    ⟨139, true, ((mkRat (189767) 1000000))⟩,
    ⟨246, true, ((mkRat (96443) 500000))⟩,
    ⟨368, true, ((mkRat (79919) 500000))⟩,
    ⟨19, true, ((mkRat (251959) 1000000))⟩,
    ⟨267, true, ((mkRat (4939) 50000))⟩,
    ⟨68, true, ((mkRat (2147) 8000))⟩,
    ⟨69, true, ((mkRat (5871) 25000))⟩,
    ⟨289, true, ((mkRat (103841) 1000000))⟩,
    ⟨389, true, ((mkRat (130487) 1000000))⟩,
    ⟨13, true, ((mkRat (276801) 500000))⟩,
    ⟨18, true, ((mkRat (437959) 1000000))⟩,
    ⟨49, true, ((mkRat (245057) 1000000))⟩,
    ⟨48, true, ((mkRat (431057) 1000000))⟩,
    ⟨78, true, ((mkRat (543519) 1000000))⟩,
    ⟨79, true, ((mkRat (95281) 200000))⟩,
    ⟨127, true, ((mkRat (408473) 1000000))⟩,
    ⟨128, true, ((mkRat (52461) 125000))⟩,
    ⟨138, true, ((mkRat (206627) 500000))⟩,
    ⟨178, true, ((mkRat (337167) 1000000))⟩,
    ⟨234, true, ((mkRat (441813) 1000000))⟩,
    ⟨348, true, ((mkRat (351879) 1000000))⟩,
    ⟨478, true, ((mkRat (145111) 500000))⟩,
    ⟨346, true, ((mkRat (30641) 250000))⟩,
    ⟨467, true, ((mkRat (4211) 20000))⟩,
    ⟨469, true, ((mkRat (29613) 250000))⟩,
    ⟨679, true, ((mkRat (29727) 200000))⟩,
    ⟨789, true, ((mkRat (104243) 1000000))⟩,
    ⟨26, true, ((mkRat (28459) 250000))⟩,
    ⟨678, true, ((mkRat (182201) 1000000))⟩,
    ⟨146, true, ((mkRat (29291) 250000))⟩,
    ⟨36, true, ((mkRat (20957) 125000))⟩,
    ⟨236, true, ((mkRat (126379) 1000000))⟩,
    ⟨269, true, ((mkRat (10797) 100000))⟩,
    ⟨379, true, ((mkRat (2683) 25000))⟩,
    ⟨16, true, ((mkRat (18337) 62500))⟩,
    ⟨46, true, ((mkRat (492239) 1000000))⟩,
    ⟨368, false, ((mkRat (185641) 500000))⟩,
    ⟨129, true, ((mkRat (22311) 100000))⟩,
    ⟨169, true, ((mkRat (6609) 40000))⟩,
    ⟨369, true, ((mkRat (55621) 500000))⟩,
    ⟨13, true, ((mkRat (8657) 15625))⟩,
    ⟨47, true, ((mkRat (795789) 1000000))⟩,
    ⟨78, true, ((mkRat (67947) 125000))⟩,
    ⟨128, true, ((mkRat (419951) 1000000))⟩,
    ⟨168, true, ((mkRat (14049) 40000))⟩,
    ⟨178, true, ((mkRat (84297) 250000))⟩,
    ⟨234, true, ((mkRat (441829) 1000000))⟩,
    ⟨247, true, ((mkRat (62777) 125000))⟩,
    ⟨468, true, ((mkRat (76113) 250000))⟩,
    ⟨478, true, ((mkRat (290243) 1000000))⟩,
    ⟨12, true, ((mkRat (89593) 500000))⟩,
    ⟨26, true, ((mkRat (113843) 1000000))⟩,
    ⟨27, true, ((mkRat (68019) 500000))⟩,
    ⟨36, true, ((mkRat (167657) 1000000))⟩,
    ⟨346, true, ((mkRat (122567) 1000000))⟩,
    ⟨37, true, ((mkRat (151963) 1000000))⟩,
    ⟨347, true, ((mkRat (2991) 20000))⟩,
    ⟨137, true, ((mkRat (15851) 125000))⟩,
    ⟨124, true, ((mkRat (56691) 500000))⟩,
    ⟨134, true, ((mkRat (178267) 1000000))⟩,
    ⟨147, true, ((mkRat (14723) 100000))⟩,
    ⟨349, true, ((mkRat (128403) 1000000))⟩,
    ⟨789, true, ((mkRat (104253) 1000000))⟩,
    ⟨126, true, ((mkRat (163261) 1000000))⟩,
    ⟨167, true, ((mkRat (146591) 1000000))⟩,
    ⟨179, true, ((mkRat (69987) 500000))⟩,
    ⟨139, true, ((mkRat (23727) 125000))⟩,
    ⟨246, true, ((mkRat (96457) 500000))⟩,
    ⟨368, true, ((mkRat (159873) 1000000))⟩,
    ⟨19, true, ((mkRat (251991) 1000000))⟩,
    ⟨267, true, ((mkRat (19759) 200000))⟩,
    ⟨68, true, ((mkRat (134201) 500000))⟩,
    ⟨69, true, ((mkRat (117439) 500000))⟩,
    ⟨289, true, ((mkRat (51937) 500000))⟩,
    ⟨389, true, ((mkRat (3263) 25000))⟩,
    ⟨13, true, ((mkRat (554049) 1000000))⟩,
    ⟨18, true, ((mkRat (437991) 1000000))⟩,
    ⟨49, true, ((mkRat (61267) 250000))⟩,
    ⟨48, true, ((mkRat (107767) 250000))⟩,
    ⟨78, true, ((mkRat (543603) 1000000))⟩,
    ⟨79, true, ((mkRat (476513) 1000000))⟩,
    ⟨127, true, ((mkRat (408647) 1000000))⟩,
    ⟨128, true, ((mkRat (26249) 62500))⟩,
    ⟨138, true, ((mkRat (51667) 125000))⟩,
    ⟨178, true, ((mkRat (337227) 1000000))⟩,
    ⟨234, true, ((mkRat (22093) 50000))⟩,
    ⟨348, true, ((mkRat (351923) 1000000))⟩,
    ⟨478, true, ((mkRat (290253) 1000000))⟩,
    ⟨346, true, ((mkRat (15321) 125000))⟩,
    ⟨467, true, ((mkRat (52643) 250000))⟩,
    ⟨469, true, ((mkRat (14809) 125000))⟩,
    ⟨679, true, ((mkRat (7433) 50000))⟩,
    ⟨249, false, ((mkRat (97683) 200000))⟩,
    ⟨789, true, ((mkRat (5213) 50000))⟩,
    ⟨678, true, ((mkRat (91111) 500000))⟩,
    ⟨146, true, ((mkRat (7323) 62500))⟩,
    ⟨36, true, ((mkRat (83831) 500000))⟩,
    ⟨236, true, ((mkRat (126383) 1000000))⟩,
    ⟨269, true, ((mkRat (53987) 500000))⟩,
    ⟨379, true, ((mkRat (26831) 250000))⟩,
    ⟨16, true, ((mkRat (18349) 62500))⟩,
    ⟨46, true, ((mkRat (246121) 500000))⟩,
    ⟨368, false, ((mkRat (185639) 500000))⟩,
    ⟨129, true, ((mkRat (111603) 500000))⟩,
    ⟨169, true, ((mkRat (82623) 500000))⟩,
    ⟨369, true, ((mkRat (111251) 1000000))⟩,
    ⟨13, true, ((mkRat (277123) 500000))⟩,
    ⟨47, true, ((mkRat (397907) 500000))⟩,
    ⟨78, true, ((mkRat (67953) 125000))⟩,
    ⟨128, true, ((mkRat (5251) 12500))⟩,
    ⟨168, true, ((mkRat (175623) 500000))⟩,
    ⟨178, true, ((mkRat (168617) 500000))⟩,
    ⟨234, true, ((mkRat (88373) 200000))⟩,
    ⟨247, true, ((mkRat (502281) 1000000))⟩,
    ⟨468, true, ((mkRat (38059) 125000))⟩,
    ⟨478, true, ((mkRat (14513) 50000))⟩,
    ⟨12, true, ((mkRat (89633) 500000))⟩,
    ⟨26, true, ((mkRat (56923) 500000))⟩,
    ⟨27, true, ((mkRat (34011) 250000))⟩,
    ⟨346, true, ((mkRat (122569) 1000000))⟩,
    ⟨37, true, ((mkRat (75983) 500000))⟩,
    ⟨347, true, ((mkRat (74779) 500000))⟩,
    ⟨137, true, ((mkRat (12683) 100000))⟩,
    ⟨124, true, ((mkRat (113387) 1000000))⟩,
    ⟨134, true, ((mkRat (178269) 1000000))⟩,
    ⟨147, true, ((mkRat (29447) 200000))⟩,
    ⟨349, true, ((mkRat (128407) 1000000))⟩,
    ⟨789, true, ((mkRat (13033) 125000))⟩,
    ⟨126, true, ((mkRat (40827) 250000))⟩,
    ⟨167, true, ((mkRat (29321) 200000))⟩,
    ⟨179, true, ((mkRat (8749) 62500))⟩,
    ⟨246, true, ((mkRat (192923) 1000000))⟩,
    ⟨368, true, ((mkRat (79943) 500000))⟩,
    ⟨19, true, ((mkRat (126001) 500000))⟩,
    ⟨267, true, ((mkRat (98801) 1000000))⟩,
    ⟨68, true, ((mkRat (67103) 250000))⟩,
    ⟨69, true, ((mkRat (58723) 250000))⟩,
    ⟨289, true, ((mkRat (20777) 200000))⟩,
    ⟨389, true, ((mkRat (32633) 250000))⟩,
    ⟨18, true, ((mkRat (219001) 500000))⟩,
    ⟨49, true, ((mkRat (15317) 62500))⟩,
    ⟨48, true, ((mkRat (13471) 31250))⟩,
    ⟨78, true, ((mkRat (271817) 500000))⟩,
    ⟨79, true, ((mkRat (59569) 125000))⟩,
    ⟨127, true, ((mkRat (204357) 500000))⟩,
    ⟨128, true, ((mkRat (420091) 1000000))⟩,
    ⟨178, true, ((mkRat (10539) 31250))⟩,
    ⟨234, true, ((mkRat (707) 1600))⟩,
    ⟨348, true, ((mkRat (351939) 1000000))⟩,
    ⟨478, true, ((mkRat (36283) 125000))⟩,
    ⟨467, true, ((mkRat (10529) 50000))⟩,
    ⟨469, true, ((mkRat (118481) 1000000))⟩,
    ⟨679, true, ((mkRat (148669) 1000000))⟩,
    ⟨789, true, ((mkRat (104267) 1000000))⟩,
    ⟨678, true, ((mkRat (182229) 1000000))⟩,
    ⟨146, true, ((mkRat (117169) 1000000))⟩,
    ⟨36, true, ((mkRat (10479) 62500))⟩,
    ⟨236, true, ((mkRat (25277) 200000))⟩,
    ⟨269, true, ((mkRat (13497) 125000))⟩,
    ⟨16, true, ((mkRat (293669) 1000000))⟩,
    ⟨46, true, ((mkRat (492243) 1000000))⟩,
    ⟨129, true, ((mkRat (223241) 1000000))⟩,
    ⟨169, true, ((mkRat (165253) 1000000))⟩,
    ⟨369, true, ((mkRat (55627) 500000))⟩,
    ⟨13, true, ((mkRat (554333) 1000000))⟩,
    ⟨47, true, ((mkRat (795823) 1000000))⟩,
    ⟨78, true, ((mkRat (543641) 1000000))⟩,
    ⟨128, true, ((mkRat (210063) 500000))⟩,
    ⟨168, true, ((mkRat (351253) 1000000))⟩,
    ⟨178, true, ((mkRat (337251) 1000000))⟩,
    ⟨234, true, ((mkRat (441877) 1000000))⟩,
    ⟨238, true, ((mkRat (379271) 1000000))⟩,
    ⟨239, true, ((mkRat (69123) 200000))⟩,
    ⟨247, true, ((mkRat (15697) 31250))⟩,
    ⟨279, true, ((mkRat (177723) 500000))⟩,
    ⟨468, true, ((mkRat (304481) 1000000))⟩,
    ⟨478, true, ((mkRat (290267) 1000000))⟩,
    ⟨12, true, ((mkRat (179301) 1000000))⟩,
    ⟨26, true, ((mkRat (113847) 1000000))⟩,
    ⟨27, true, ((mkRat (68023) 500000))⟩,
    ⟨37, true, ((mkRat (151967) 1000000))⟩,
    ⟨347, true, ((mkRat (149561) 1000000))⟩,
    ⟨134, true, ((mkRat (17827) 100000))⟩,
    ⟨147, true, ((mkRat (36809) 250000))⟩,
    ⟨349, true, ((mkRat (16051) 125000))⟩,
    ⟨789, true, ((mkRat (26067) 250000))⟩,
    ⟨126, true, ((mkRat (81663) 500000))⟩,
    ⟨249, true, ((mkRat (173291) 1000000))⟩,
    ⟨246, true, ((mkRat (192927) 1000000))⟩,
    ⟨368, true, ((mkRat (15989) 100000))⟩,
    ⟨19, true, ((mkRat (126003) 500000))⟩,
    ⟨68, true, ((mkRat (4194) 15625))⟩,
    ⟨69, true, ((mkRat (117449) 500000))⟩,
    ⟨289, true, ((mkRat (10389) 100000))⟩,
    ⟨389, true, ((mkRat (16317) 125000))⟩,
    ⟨18, true, ((mkRat (219003) 500000))⟩,
    ⟨24, false, ((mkRat (750323) 1000000))⟩,
    ⟨28, false, ((mkRat (154039) 200000))⟩,
    ⟨49, true, ((mkRat (245073) 1000000))⟩,
    ⟨48, true, ((mkRat (431073) 1000000))⟩,
    ⟨78, true, ((mkRat (108729) 200000))⟩,
    ⟨79, true, ((mkRat (476567) 1000000))⟩,
    ⟨238, true, ((mkRat (15171) 40000))⟩,
    ⟨348, true, ((mkRat (43993) 125000))⟩,
    ⟨478, true, ((mkRat (72567) 250000))⟩,
    ⟨346, true, ((mkRat (12257) 100000))⟩,
    ⟨467, true, ((mkRat (210583) 1000000))⟩,
    ⟨36, false, ((mkRat (74971) 200000))⟩,
    ⟨36, true, ((mkRat (33533) 200000))⟩,
    ⟨46, false, ((mkRat (41767) 62500))⟩,
    ⟨16, true, ((mkRat (58741) 200000))⟩,
    ⟨29, false, ((mkRat (667753) 1000000))⟩]
theorem ppmp_node_rmpppmmmpStage0Records_eq : ppmp_node_rmpppmmmpStage0Records = ppmp_node_rmpppmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpppmmmpStage0Area0_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area1_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area2_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area3_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area4_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area5_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area6_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area7_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area8_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area9_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area10_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area11_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area12_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area13_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area14_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area15_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area16_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area17_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area18_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area19_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area20_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area21_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area22_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area23_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area24_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area25_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area26_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (312,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area27_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (324,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area28_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (336,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area29_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (348,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area30_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (360,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area31_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (372,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area32_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (384,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area33_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (396,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area34_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (408,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area35_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (420,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area36_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (432,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area37_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (444,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area38_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (456,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area39_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (468,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area40_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (480,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area41_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (492,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area42_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (504,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area43_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (516,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area44_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (528,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area45_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (540,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area46_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (552,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area47_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (564,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area48_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (576,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area49_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (588,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area50_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (600,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area51_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (612,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area52_checked :
    ppmp_node_rmpppmmmpStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records (624,5) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Area_checked :
    ppmp_node_rmpppmmmpStage0.area.check .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpppmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 5)] ppmp_node_rmpppmmmpStage0Records_eq (by decide +kernel) ppmp_node_rmpppmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmmmpStage0Area0_checked, ppmp_node_rmpppmmmpStage0Area1_checked, ppmp_node_rmpppmmmpStage0Area2_checked, ppmp_node_rmpppmmmpStage0Area3_checked, ppmp_node_rmpppmmmpStage0Area4_checked, ppmp_node_rmpppmmmpStage0Area5_checked, ppmp_node_rmpppmmmpStage0Area6_checked, ppmp_node_rmpppmmmpStage0Area7_checked, ppmp_node_rmpppmmmpStage0Area8_checked, ppmp_node_rmpppmmmpStage0Area9_checked, ppmp_node_rmpppmmmpStage0Area10_checked, ppmp_node_rmpppmmmpStage0Area11_checked, ppmp_node_rmpppmmmpStage0Area12_checked, ppmp_node_rmpppmmmpStage0Area13_checked, ppmp_node_rmpppmmmpStage0Area14_checked, ppmp_node_rmpppmmmpStage0Area15_checked, ppmp_node_rmpppmmmpStage0Area16_checked, ppmp_node_rmpppmmmpStage0Area17_checked, ppmp_node_rmpppmmmpStage0Area18_checked, ppmp_node_rmpppmmmpStage0Area19_checked, ppmp_node_rmpppmmmpStage0Area20_checked, ppmp_node_rmpppmmmpStage0Area21_checked, ppmp_node_rmpppmmmpStage0Area22_checked, ppmp_node_rmpppmmmpStage0Area23_checked, ppmp_node_rmpppmmmpStage0Area24_checked, ppmp_node_rmpppmmmpStage0Area25_checked, ppmp_node_rmpppmmmpStage0Area26_checked, ppmp_node_rmpppmmmpStage0Area27_checked, ppmp_node_rmpppmmmpStage0Area28_checked, ppmp_node_rmpppmmmpStage0Area29_checked, ppmp_node_rmpppmmmpStage0Area30_checked, ppmp_node_rmpppmmmpStage0Area31_checked, ppmp_node_rmpppmmmpStage0Area32_checked, ppmp_node_rmpppmmmpStage0Area33_checked, ppmp_node_rmpppmmmpStage0Area34_checked, ppmp_node_rmpppmmmpStage0Area35_checked, ppmp_node_rmpppmmmpStage0Area36_checked, ppmp_node_rmpppmmmpStage0Area37_checked, ppmp_node_rmpppmmmpStage0Area38_checked, ppmp_node_rmpppmmmpStage0Area39_checked, ppmp_node_rmpppmmmpStage0Area40_checked, ppmp_node_rmpppmmmpStage0Area41_checked, ppmp_node_rmpppmmmpStage0Area42_checked, ppmp_node_rmpppmmmpStage0Area43_checked, ppmp_node_rmpppmmmpStage0Area44_checked, ppmp_node_rmpppmmmpStage0Area45_checked, ppmp_node_rmpppmmmpStage0Area46_checked, ppmp_node_rmpppmmmpStage0Area47_checked, ppmp_node_rmpppmmmpStage0Area48_checked, ppmp_node_rmpppmmmpStage0Area49_checked, ppmp_node_rmpppmmmpStage0Area50_checked, ppmp_node_rmpppmmmpStage0Area51_checked, ppmp_node_rmpppmmmpStage0Area52_checked]

theorem ppmp_node_rmpppmmmpStage0Factors0_checked :
    (listSlice ppmp_node_rmpppmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Factors1_checked :
    (listSlice ppmp_node_rmpppmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Factors2_checked :
    (listSlice ppmp_node_rmpppmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Factors3_checked :
    (listSlice ppmp_node_rmpppmmmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Factors4_checked :
    (listSlice ppmp_node_rmpppmmmpStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Factors_checked : ppmp_node_rmpppmmmpStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmmmpStage0Factors0_checked, ppmp_node_rmpppmmmpStage0Factors1_checked, ppmp_node_rmpppmmmpStage0Factors2_checked, ppmp_node_rmpppmmmpStage0Factors3_checked, ppmp_node_rmpppmmmpStage0Factors4_checked]

def ppmp_node_rmpppmmmpStage0CutData1 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmpppmmmpStage0CutBox1 : Box := [((mkRat (554333) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (750323) 1000000)), ((mkRat (107037) 1000000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (25749) 31250), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (688201) 1000000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmmmpStage0Cut1_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0CutData1 = some ppmp_node_rmpppmmmpStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData2 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmpppmmmpStage0CutBox2 : Box := [((mkRat (554333) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (329087) 500000)), ((mkRat (107037) 1000000), (mkRat (116551) 500000)), ((mkRat (1509) 15625), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (25749) 31250), 1), ((mkRat (292119) 1000000), (mkRat (612153) 1000000)), ((mkRat (248761) 500000), (mkRat (203971) 250000)), ((mkRat (688201) 1000000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmmmpStage0Cut2_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox1 ppmp_node_rmpppmmmpStage0CutData2 = some ppmp_node_rmpppmmmpStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData3 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmpppmmmpStage0CutBox3 : Box := [((mkRat (554333) 1000000), (mkRat (956829) 1000000)), ((mkRat (199483) 500000), (mkRat (329087) 500000)), ((mkRat (107037) 1000000), (mkRat (116551) 500000)), ((mkRat (1509) 15625), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (255497) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (25749) 31250), 1), ((mkRat (292119) 1000000), (mkRat (596463) 1000000)), ((mkRat (506627) 1000000), (mkRat (203971) 250000)), ((mkRat (699039) 1000000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmmmpStage0Cut3_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox2 ppmp_node_rmpppmmmpStage0CutData3 = some ppmp_node_rmpppmmmpStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData4 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmpppmmmpStage0CutBox4 : Box := [((mkRat (554333) 1000000), (mkRat (956829) 1000000)), ((mkRat (199483) 500000), (mkRat (329087) 500000)), ((mkRat (107037) 1000000), (mkRat (116551) 500000)), ((mkRat (1509) 15625), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (76739) 250000), (mkRat (404991) 500000)), ((mkRat (86487) 500000), (mkRat (576703) 1000000)), ((mkRat (25749) 31250), 1), ((mkRat (292119) 1000000), (mkRat (596463) 1000000)), ((mkRat (506627) 1000000), (mkRat (203971) 250000)), ((mkRat (699039) 1000000), 1), ((mkRat (92793) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmmmpStage0Cut4_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox3 ppmp_node_rmpppmmmpStage0CutData4 = some ppmp_node_rmpppmmmpStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData5 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmpppmmmpStage0CutBox5 : Box := [((mkRat (554333) 1000000), (mkRat (956829) 1000000)), ((mkRat (199483) 500000), (mkRat (329087) 500000)), ((mkRat (107037) 1000000), (mkRat (116551) 500000)), ((mkRat (1509) 15625), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (417503) 1000000), (mkRat (404991) 500000)), ((mkRat (182667) 1000000), (mkRat (576703) 1000000)), ((mkRat (25749) 31250), 1), ((mkRat (292119) 1000000), (mkRat (596463) 1000000)), ((mkRat (506627) 1000000), (mkRat (203971) 250000)), ((mkRat (699039) 1000000), 1), ((mkRat (92793) 250000), (mkRat (379773) 500000)), ((mkRat (282127) 500000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmmmpStage0Cut5_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox4 ppmp_node_rmpppmmmpStage0CutData5 = some ppmp_node_rmpppmmmpStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData6 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rmpppmmmpStage0CutBox6 : Box := [((mkRat (554333) 1000000), (mkRat (956829) 1000000)), ((mkRat (199483) 500000), (mkRat (329087) 500000)), ((mkRat (107037) 1000000), (mkRat (116551) 500000)), ((mkRat (1509) 15625), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (128431) 250000), (mkRat (794603) 1000000)), ((mkRat (55607) 250000), (mkRat (35229) 62500)), ((mkRat (25749) 31250), 1), ((mkRat (292119) 1000000), (mkRat (596463) 1000000)), ((mkRat (506627) 1000000), (mkRat (203971) 250000)), ((mkRat (699039) 1000000), 1), ((mkRat (92793) 250000), (mkRat (379773) 500000)), ((mkRat (282127) 500000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmmmpStage0Cut6_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox5 ppmp_node_rmpppmmmpStage0CutData6 = some ppmp_node_rmpppmmmpStage0CutBox6 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData7 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rmpppmmmpStage0CutBox7 : Box := [((mkRat (554333) 1000000), (mkRat (956829) 1000000)), ((mkRat (199483) 500000), (mkRat (329087) 500000)), ((mkRat (107037) 1000000), (mkRat (46617) 200000)), ((mkRat (1509) 15625), (mkRat (2241) 10000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (128431) 250000), (mkRat (794603) 1000000)), ((mkRat (55607) 250000), (mkRat (35229) 62500)), ((mkRat (25749) 31250), 1), ((mkRat (292119) 1000000), (mkRat (596463) 1000000)), ((mkRat (506627) 1000000), (mkRat (203971) 250000)), ((mkRat (699039) 1000000), 1), ((mkRat (92793) 250000), (mkRat (729597) 1000000)), ((mkRat (584993) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmmmpStage0Cut7_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox6 ppmp_node_rmpppmmmpStage0CutData7 = some ppmp_node_rmpppmmmpStage0CutBox7 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData8 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rmpppmmmpStage0CutBox8 : Box := [((mkRat (554333) 1000000), (mkRat (956829) 1000000)), ((mkRat (99749) 250000), (mkRat (329087) 500000)), ((mkRat (1413) 10000), (mkRat (46617) 200000)), ((mkRat (24299) 250000), (mkRat (2241) 10000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (128431) 250000), (mkRat (794603) 1000000)), ((mkRat (55607) 250000), (mkRat (35229) 62500)), ((mkRat (412017) 500000), 1), ((mkRat (292119) 1000000), (mkRat (596463) 1000000)), ((mkRat (506627) 1000000), (mkRat (203971) 250000)), ((mkRat (699039) 1000000), 1), ((mkRat (92793) 250000), (mkRat (729597) 1000000)), ((mkRat (641269) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmmmpStage0Cut8_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox7 ppmp_node_rmpppmmmpStage0CutData8 = some ppmp_node_rmpppmmmpStage0CutBox8 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData9 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rmpppmmmpStage0CutBox9 : Box := [((mkRat (554333) 1000000), (mkRat (956829) 1000000)), ((mkRat (99749) 250000), (mkRat (655403) 1000000)), ((mkRat (1413) 10000), (mkRat (46617) 200000)), ((mkRat (24299) 250000), (mkRat (2241) 10000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (128431) 250000), (mkRat (794603) 1000000)), ((mkRat (55607) 250000), (mkRat (35229) 62500)), ((mkRat (412017) 500000), 1), ((mkRat (164899) 500000), (mkRat (596463) 1000000)), ((mkRat (126763) 250000), (mkRat (397839) 500000)), ((mkRat (362737) 500000), 1), ((mkRat (92793) 250000), (mkRat (729597) 1000000)), ((mkRat (641269) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmmmpStage0Cut9_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox8 ppmp_node_rmpppmmmpStage0CutData9 = some ppmp_node_rmpppmmmpStage0CutBox9 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData10 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rmpppmmmpStage0CutBox10 : Box := [((mkRat (554333) 1000000), (mkRat (933233) 1000000)), ((mkRat (99749) 250000), (mkRat (655403) 1000000)), ((mkRat (1413) 10000), (mkRat (46617) 200000)), ((mkRat (24299) 250000), (mkRat (2241) 10000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (128431) 250000), (mkRat (794603) 1000000)), ((mkRat (237263) 1000000), (mkRat (35229) 62500)), ((mkRat (412017) 500000), 1), ((mkRat (164899) 500000), (mkRat (584431) 1000000)), ((mkRat (530301) 1000000), (mkRat (397839) 500000)), ((mkRat (755301) 1000000), 1), ((mkRat (92793) 250000), (mkRat (729597) 1000000)), ((mkRat (641269) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmmmpStage0Cut10_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox9 ppmp_node_rmpppmmmpStage0CutData10 = some ppmp_node_rmpppmmmpStage0CutBox10 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData11 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rmpppmmmpStage0CutBox11 : Box := [((mkRat (554333) 1000000), (mkRat (933233) 1000000)), ((mkRat (99749) 250000), (mkRat (655403) 1000000)), ((mkRat (1413) 10000), (mkRat (46617) 200000)), ((mkRat (24299) 250000), (mkRat (2241) 10000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (128431) 250000), (mkRat (79013) 100000)), ((mkRat (237263) 1000000), (mkRat (555759) 1000000)), ((mkRat (412017) 500000), 1), ((mkRat (332549) 1000000), (mkRat (584431) 1000000)), ((mkRat (530301) 1000000), (mkRat (397839) 500000)), ((mkRat (755301) 1000000), 1), ((mkRat (386717) 1000000), (mkRat (729597) 1000000)), ((mkRat (641269) 1000000), (mkRat (173371) 200000))]
theorem ppmp_node_rmpppmmmpStage0Cut11_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox10 ppmp_node_rmpppmmmpStage0CutData11 = some ppmp_node_rmpppmmmpStage0CutBox11 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData12 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rmpppmmmpStage0CutBox12 : Box := [((mkRat (554333) 1000000), (mkRat (933233) 1000000)), ((mkRat (99749) 250000), (mkRat (655403) 1000000)), ((mkRat (1413) 10000), (mkRat (46617) 200000)), ((mkRat (24299) 250000), (mkRat (2241) 10000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (526639) 1000000), (mkRat (193991) 250000)), ((mkRat (131919) 500000), (mkRat (480551) 1000000)), ((mkRat (412017) 500000), 1), ((mkRat (332549) 1000000), (mkRat (584431) 1000000)), ((mkRat (530301) 1000000), (mkRat (397839) 500000)), ((mkRat (755301) 1000000), 1), ((mkRat (386717) 1000000), (mkRat (36451) 50000)), ((mkRat (641269) 1000000), (mkRat (173371) 200000))]
theorem ppmp_node_rmpppmmmpStage0Cut12_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox11 ppmp_node_rmpppmmmpStage0CutData12 = some ppmp_node_rmpppmmmpStage0CutBox12 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData13 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rmpppmmmpStage0CutBox13 : Box := [((mkRat (554333) 1000000), (mkRat (933233) 1000000)), ((mkRat (99749) 250000), (mkRat (655403) 1000000)), ((mkRat (1413) 10000), (mkRat (116279) 500000)), ((mkRat (24299) 250000), (mkRat (193141) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (526639) 1000000), (mkRat (193991) 250000)), ((mkRat (131919) 500000), (mkRat (480551) 1000000)), ((mkRat (1341) 1600), 1), ((mkRat (332549) 1000000), (mkRat (584431) 1000000)), ((mkRat (530301) 1000000), (mkRat (397839) 500000)), ((mkRat (755301) 1000000), 1), ((mkRat (386717) 1000000), (mkRat (133503) 200000)), ((mkRat (641269) 1000000), (mkRat (173371) 200000))]
theorem ppmp_node_rmpppmmmpStage0Cut13_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox12 ppmp_node_rmpppmmmpStage0CutData13 = some ppmp_node_rmpppmmmpStage0CutBox13 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData14 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 65).take 5
def ppmp_node_rmpppmmmpStage0CutBox14 : Box := [((mkRat (554333) 1000000), (mkRat (933233) 1000000)), ((mkRat (3999) 10000), (mkRat (648127) 1000000)), ((mkRat (141897) 1000000), (mkRat (116279) 500000)), ((mkRat (99653) 1000000), (mkRat (193141) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (526639) 1000000), (mkRat (193991) 250000)), ((mkRat (131919) 500000), (mkRat (480551) 1000000)), ((mkRat (1341) 1600), 1), ((mkRat (42487) 125000), (mkRat (584431) 1000000)), ((mkRat (530301) 1000000), (mkRat (397839) 500000)), ((mkRat (755301) 1000000), 1), ((mkRat (386717) 1000000), (mkRat (133503) 200000)), ((mkRat (641269) 1000000), (mkRat (173371) 200000))]
theorem ppmp_node_rmpppmmmpStage0Cut14_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox13 ppmp_node_rmpppmmmpStage0CutData14 = some ppmp_node_rmpppmmmpStage0CutBox14 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData15 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 70).take 5
def ppmp_node_rmpppmmmpStage0CutBox15 : Box := [((mkRat (554333) 1000000), (mkRat (916611) 1000000)), ((mkRat (3999) 10000), (mkRat (648127) 1000000)), ((mkRat (141897) 1000000), (mkRat (116279) 500000)), ((mkRat (99653) 1000000), (mkRat (193141) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (526639) 1000000), (mkRat (193991) 250000)), ((mkRat (131919) 500000), (mkRat (480551) 1000000)), ((mkRat (1341) 1600), 1), ((mkRat (42487) 125000), (mkRat (7243) 12500)), ((mkRat (539383) 1000000), (mkRat (789847) 1000000)), ((mkRat (194029) 250000), 1), ((mkRat (386717) 1000000), (mkRat (133503) 200000)), ((mkRat (641269) 1000000), (mkRat (173371) 200000))]
theorem ppmp_node_rmpppmmmpStage0Cut15_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox14 ppmp_node_rmpppmmmpStage0CutData15 = some ppmp_node_rmpppmmmpStage0CutBox15 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData16 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 75).take 5
def ppmp_node_rmpppmmmpStage0CutBox16 : Box := [((mkRat (554333) 1000000), (mkRat (916611) 1000000)), ((mkRat (3999) 10000), (mkRat (648127) 1000000)), ((mkRat (141897) 1000000), (mkRat (116279) 500000)), ((mkRat (99653) 1000000), (mkRat (193141) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (526639) 1000000), (mkRat (193991) 250000)), ((mkRat (136001) 500000), (mkRat (463363) 1000000)), ((mkRat (1341) 1600), 1), ((mkRat (42487) 125000), (mkRat (7243) 12500)), ((mkRat (539383) 1000000), (mkRat (789847) 1000000)), ((mkRat (194029) 250000), 1), ((mkRat (4891) 12500), (mkRat (133503) 200000)), ((mkRat (641269) 1000000), (mkRat (108157) 125000))]
theorem ppmp_node_rmpppmmmpStage0Cut16_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox15 ppmp_node_rmpppmmmpStage0CutData16 = some ppmp_node_rmpppmmmpStage0CutBox16 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData17 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 80).take 5
def ppmp_node_rmpppmmmpStage0CutBox17 : Box := [((mkRat (554333) 1000000), (mkRat (916611) 1000000)), ((mkRat (3999) 10000), (mkRat (648127) 1000000)), ((mkRat (141897) 1000000), (mkRat (3601) 15625)), ((mkRat (99653) 1000000), (mkRat (9629) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (530839) 1000000), (mkRat (757767) 1000000)), ((mkRat (136001) 500000), (mkRat (463363) 1000000)), ((mkRat (1341) 1600), 1), ((mkRat (42487) 125000), (mkRat (7243) 12500)), ((mkRat (539383) 1000000), (mkRat (789847) 1000000)), ((mkRat (194029) 250000), 1), ((mkRat (4891) 12500), (mkRat (328081) 500000)), ((mkRat (641269) 1000000), (mkRat (108157) 125000))]
theorem ppmp_node_rmpppmmmpStage0Cut17_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox16 ppmp_node_rmpppmmmpStage0CutData17 = some ppmp_node_rmpppmmmpStage0CutBox17 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage0CutData18 : List Cut := (ppmp_node_rmpppmmmpStage0.coordinate.updates.drop 85).take 1
def ppmp_node_rmpppmmmpStage0CutBox18 : Box := [((mkRat (554333) 1000000), (mkRat (916611) 1000000)), ((mkRat (3999) 10000), (mkRat (648127) 1000000)), ((mkRat (141897) 1000000), (mkRat (3601) 15625)), ((mkRat (99653) 1000000), (mkRat (9629) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (530839) 1000000), (mkRat (757767) 1000000)), ((mkRat (136001) 500000), (mkRat (463363) 1000000)), ((mkRat (210317) 250000), 1), ((mkRat (42487) 125000), (mkRat (7243) 12500)), ((mkRat (539383) 1000000), (mkRat (789847) 1000000)), ((mkRat (194029) 250000), 1), ((mkRat (4891) 12500), (mkRat (328081) 500000)), ((mkRat (641269) 1000000), (mkRat (108157) 125000))]
theorem ppmp_node_rmpppmmmpStage0Cut18_checked : fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0CutBox17 ppmp_node_rmpppmmmpStage0CutData18 = some ppmp_node_rmpppmmmpStage0CutBox18 := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0.coordinate.updates = some ppmp_node_rmpppmmmpStage0.coordinate.final := by
  let chunks := ppmp_node_rmpppmmmpStage0CutData1 ++ (ppmp_node_rmpppmmmpStage0CutData2 ++ (ppmp_node_rmpppmmmpStage0CutData3 ++ (ppmp_node_rmpppmmmpStage0CutData4 ++ (ppmp_node_rmpppmmmpStage0CutData5 ++ (ppmp_node_rmpppmmmpStage0CutData6 ++ (ppmp_node_rmpppmmmpStage0CutData7 ++ (ppmp_node_rmpppmmmpStage0CutData8 ++ (ppmp_node_rmpppmmmpStage0CutData9 ++ (ppmp_node_rmpppmmmpStage0CutData10 ++ (ppmp_node_rmpppmmmpStage0CutData11 ++ (ppmp_node_rmpppmmmpStage0CutData12 ++ (ppmp_node_rmpppmmmpStage0CutData13 ++ (ppmp_node_rmpppmmmpStage0CutData14 ++ (ppmp_node_rmpppmmmpStage0CutData15 ++ (ppmp_node_rmpppmmmpStage0CutData16 ++ (ppmp_node_rmpppmmmpStage0CutData17 ++ (ppmp_node_rmpppmmmpStage0CutData18)))))))))))))))))
  have hUpdates : chunks = ppmp_node_rmpppmmmpStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmpppmmmpStage0CutBox18 = ppmp_node_rmpppmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0Input updates = some ppmp_node_rmpppmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut5_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut6_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut7_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut8_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut9_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut10_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut11_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut12_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut13_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut14_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut15_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut16_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage0Cut17_checked (ppmp_node_rmpppmmmpStage0Cut18_checked)))))))))))))))))))

theorem ppmp_node_rmpppmmmpStage0Coordinate_checked :
    ppmp_node_rmpppmmmpStage0.coordinate.check .ppmp ppmp_node_rmpppmmmpStage0Input ppmp_node_rmpppmmmpStage0Facts3 ppmp_node_rmpppmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmpppmmmpStage0Factors_checked ppmp_node_rmpppmmmpStage0Cuts_checked

theorem ppmp_node_rmpppmmmpStage0_checked : ppmp_node_rmpppmmmpStage0.check .ppmp ppmp_node_rmpppmmmpStage0Input (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmpppmmmpStage0Signs_checked ppmp_node_rmpppmmmpStage0Area_checked (ppmp_node_rmpppmmmpStage0Records_eq ▸ ppmp_node_rmpppmmmpStage0Coordinate_checked)

def ppmp_node_rmpppmmmpStage1Input : Box := [((mkRat (554333) 1000000), (mkRat (916611) 1000000)), ((mkRat (3999) 10000), (mkRat (648127) 1000000)), ((mkRat (141897) 1000000), (mkRat (3601) 15625)), ((mkRat (99653) 1000000), (mkRat (9629) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (530839) 1000000), (mkRat (757767) 1000000)), ((mkRat (136001) 500000), (mkRat (463363) 1000000)), ((mkRat (210317) 250000), 1), ((mkRat (42487) 125000), (mkRat (7243) 12500)), ((mkRat (539383) 1000000), (mkRat (789847) 1000000)), ((mkRat (194029) 250000), 1), ((mkRat (4891) 12500), (mkRat (328081) 500000)), ((mkRat (641269) 1000000), (mkRat (108157) 125000))]

def ppmp_node_rmpppmmmpStage1Facts0 : List SFact := (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmpppmmmpStage1SignData1 : List SignStep := (ppmp_node_rmpppmmmpStage1.signs.drop 0).take 8
def ppmp_node_rmpppmmmpStage1Facts1 : List SFact := ppmp_node_rmpppmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmmmpStage1Facts0
theorem ppmp_node_rmpppmmmpStage1Signs1_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts0 ppmp_node_rmpppmmmpStage1SignData1 = some ppmp_node_rmpppmmmpStage1Facts1 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1SignData2 : List SignStep := (ppmp_node_rmpppmmmpStage1.signs.drop 8).take 8
def ppmp_node_rmpppmmmpStage1Facts2 : List SFact := ppmp_node_rmpppmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmmmpStage1Facts1
theorem ppmp_node_rmpppmmmpStage1Signs2_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts1 ppmp_node_rmpppmmmpStage1SignData2 = some ppmp_node_rmpppmmmpStage1Facts2 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1SignData3 : List SignStep := (ppmp_node_rmpppmmmpStage1.signs.drop 16).take 6
def ppmp_node_rmpppmmmpStage1Facts3 : List SFact := ppmp_node_rmpppmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmmmpStage1Facts2
theorem ppmp_node_rmpppmmmpStage1Signs3_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts2 ppmp_node_rmpppmmmpStage1SignData3 = some ppmp_node_rmpppmmmpStage1Facts3 := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Signs_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts0 ppmp_node_rmpppmmmpStage1.signs = some ppmp_node_rmpppmmmpStage1Facts3 := by
  let chunks := ppmp_node_rmpppmmmpStage1SignData1 ++ (ppmp_node_rmpppmmmpStage1SignData2 ++ (ppmp_node_rmpppmmmpStage1SignData3))
  have hSteps : chunks = ppmp_node_rmpppmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts0 steps = some ppmp_node_rmpppmmmpStage1Facts3)
    hSteps (replaySigns_compose ppmp_node_rmpppmmmpStage1Signs1_checked (replaySigns_compose ppmp_node_rmpppmmmpStage1Signs2_checked (ppmp_node_rmpppmmmpStage1Signs3_checked)))

theorem ppmp_node_rmpppmmmpStage1Seeds0_checked :
    (listSlice ppmp_node_rmpppmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Seeds1_checked :
    (listSlice ppmp_node_rmpppmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Seeds2_checked :
    (listSlice ppmp_node_rmpppmmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Seeds3_checked :
    (listSlice ppmp_node_rmpppmmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Seeds4_checked :
    (listSlice ppmp_node_rmpppmmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Seeds5_checked :
    (listSlice ppmp_node_rmpppmmmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Seeds6_checked :
    (listSlice ppmp_node_rmpppmmmpStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Seeds7_checked :
    (listSlice ppmp_node_rmpppmmmpStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Seeds8_checked :
    (listSlice ppmp_node_rmpppmmmpStage1.area.seeds (64,1)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Seeds_checked : ppmp_node_rmpppmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmmmpStage1Seeds0_checked, ppmp_node_rmpppmmmpStage1Seeds1_checked, ppmp_node_rmpppmmmpStage1Seeds2_checked, ppmp_node_rmpppmmmpStage1Seeds3_checked, ppmp_node_rmpppmmmpStage1Seeds4_checked, ppmp_node_rmpppmmmpStage1Seeds5_checked, ppmp_node_rmpppmmmpStage1Seeds6_checked, ppmp_node_rmpppmmmpStage1Seeds7_checked, ppmp_node_rmpppmmmpStage1Seeds8_checked]

def ppmp_node_rmpppmmmpStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (2216777667) 10000000000))⟩,
    ⟨13, true, ((mkRat (554333) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (294261575387) 1000000000000))⟩,
    ⟨19, true, ((mkRat (2711242703) 12500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (3999) 10000))⟩,
    ⟨26, true, ((mkRat (543867999) 5000000000))⟩,
    ⟨27, true, ((mkRat (169905513) 1250000000))⟩,
    ⟨34, true, ((mkRat (746575971) 781250000))⟩,
    ⟨37, true, ((mkRat (13679) 125000))⟩,
    ⟨38, true, ((mkRat (9282573453) 15625000000))⟩,
    ⟨46, true, ((mkRat (22080227673) 50000000000))⟩,
    ⟨47, true, ((mkRat (456049653) 625000000))⟩,
    ⟨49, true, ((mkRat (1404056247) 6250000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (124690297083) 1000000000000))⟩,
    ⟨128, true, ((mkRat (387688818239) 1000000000000))⟩,
    ⟨134, true, ((mkRat (151765606991) 1000000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (416513752659) 1000000000000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (594080337597) 1000000000000))⟩,
    ⟨13, false, ((mkRat (916611) 1000000))⟩,
    ⟨18, false, ((mkRat (723982448517) 1000000000000))⟩,
    ⟨28, false, ((mkRat (648127) 1000000))⟩,
    ⟨34, false, ((mkRat (985859538259) 1000000000000))⟩,
    ⟨38, false, ((mkRat (923463170449) 1000000000000))⟩,
    ⟨39, false, ((mkRat (10121681773) 12500000000))⟩,
    ⟨47, false, ((mkRat (120766042989) 125000000000))⟩,
    ⟨48, false, ((mkRat (178126178063) 250000000000))⟩,
    ⟨78, false, ((mkRat (102083234479) 125000000000))⟩,
    ⟨128, false, ((mkRat (19450727773) 25000000000))⟩,
    ⟨178, false, ((mkRat (615039421139) 1000000000000))⟩,
    ⟨234, false, ((mkRat (10457751947) 15625000000))⟩,
    ⟨238, false, ((mkRat (580307780749) 1000000000000))⟩,
    ⟨239, false, ((mkRat (3257667033) 6250000000))⟩,
    ⟨248, false, ((mkRat (345097) 500000))⟩,
    ⟨347, false, ((mkRat (393940527421) 1000000000000))⟩,
    ⟨348, false, ((mkRat (296128770991) 500000000000))⟩,
    ⟨478, false, ((mkRat (28474988761) 62500000000))⟩,
    ⟨678, false, ((mkRat (170484091671) 500000000000))⟩,
    ⟨17, true, ((mkRat (480261) 1000000))⟩,
    ⟨18, true, ((mkRat (402899) 1000000))⟩,
    ⟨48, true, ((mkRat (51331) 125000))⟩,
    ⟨49, false, ((mkRat (105301) 200000))⟩,
    ⟨36, true, ((mkRat (17751) 125000))⟩,
    ⟨346, true, ((mkRat (12047) 100000))⟩,
    ⟨37, true, ((mkRat (145707) 1000000))⟩,
    ⟨347, true, ((mkRat (140259) 1000000))⟩,
    ⟨134, true, ((mkRat (23153) 125000))⟩,
    ⟨146, true, ((mkRat (9443) 100000))⟩,
    ⟨147, true, ((mkRat (29063) 200000))⟩,
    ⟨467, true, ((mkRat (18999) 125000))⟩,
    ⟨348, true, ((mkRat (16779) 50000))⟩,
    ⟨349, true, ((mkRat (124601) 1000000))⟩,
    ⟨137, true, ((mkRat (104469) 1000000))⟩,
    ⟨78, true, ((mkRat (344343) 1000000))⟩,
    ⟨389, true, ((mkRat (1896) 15625))⟩,
    ⟨126, true, ((mkRat (36319) 250000))⟩,
    ⟨139, true, ((mkRat (172177) 1000000))⟩,
    ⟨179, true, ((mkRat (116501) 1000000))⟩,
    ⟨167, true, ((mkRat (62327) 500000))⟩,
    ⟨236, true, ((mkRat (97233) 1000000))⟩,
    ⟨246, true, ((mkRat (179003) 1000000))⟩,
    ⟨247, true, ((mkRat (379463) 1000000))⟩,
    ⟨19, true, ((mkRat (52781) 200000))⟩,
    ⟨368, true, ((mkRat (4939) 40000))⟩,
    ⟨129, true, ((mkRat (93129) 500000))⟩,
    ⟨169, true, ((mkRat (117639) 1000000))⟩,
    ⟨68, true, ((mkRat (245327) 1000000))⟩,
    ⟨678, true, ((mkRat (30981) 250000))⟩,
    ⟨289, true, ((mkRat (19457) 200000))⟩,
    ⟨18, true, ((mkRat (89981) 200000))⟩,
    ⟨49, true, ((mkRat (270483) 1000000))⟩,
    ⟨48, true, ((mkRat (456483) 1000000))⟩,
    ⟨78, true, ((mkRat (462251) 1000000))⟩,
    ⟨127, true, ((mkRat (36293) 100000))⟩,
    ⟨138, true, ((mkRat (386521) 1000000))⟩,
    ⟨168, true, ((mkRat (303639) 1000000))⟩,
    ⟨178, true, ((mkRat (302501) 1000000))⟩,
    ⟨278, true, ((mkRat (77481) 250000))⟩,
    ⟨348, true, ((mkRat (67789) 200000))⟩,
    ⟨346, true, ((mkRat (125653) 1000000))⟩,
    ⟨467, true, ((mkRat (40169) 200000))⟩,
    ⟨469, true, ((mkRat (1893) 15625))⟩,
    ⟨29, false, ((mkRat (557929) 1000000))⟩,
    ⟨49, false, ((mkRat (129377) 250000))⟩,
    ⟨389, true, ((mkRat (31491) 250000))⟩,
    ⟨789, true, ((mkRat (98237) 1000000))⟩,
    ⟨368, true, ((mkRat (62271) 500000))⟩,
    ⟨36, true, ((mkRat (39647) 250000))⟩,
    ⟨236, true, ((mkRat (124141) 1000000))⟩,
    ⟨269, true, ((mkRat (26571) 250000))⟩,
    ⟨39, false, ((mkRat (400553) 500000))⟩,
    ⟨369, true, ((mkRat (49487) 500000))⟩,
    ⟨678, true, ((mkRat (5257) 31250))⟩,
    ⟨16, true, ((mkRat (80953) 250000))⟩,
    ⟨46, true, ((mkRat (501063) 1000000))⟩,
    ⟨368, false, ((mkRat (363167) 1000000))⟩,
    ⟨146, true, ((mkRat (117823) 1000000))⟩,
    ⟨129, true, ((mkRat (113503) 500000))⟩,
    ⟨139, true, ((mkRat (35891) 200000))⟩,
    ⟨169, true, ((mkRat (157147) 1000000))⟩,
    ⟨13, true, ((mkRat (2877) 5000))⟩,
    ⟨47, true, ((mkRat (198727) 250000))⟩,
    ⟨78, true, ((mkRat (506551) 1000000))⟩,
    ⟨128, true, ((mkRat (417291) 1000000))⟩,
    ⟨138, true, ((mkRat (398419) 1000000))⟩,
    ⟨168, true, ((mkRat (343147) 1000000))⟩,
    ⟨178, true, ((mkRat (153869) 500000))⟩,
    ⟨234, true, ((mkRat (428797) 1000000))⟩,
    ⟨247, true, ((mkRat (29553) 62500))⟩,
    ⟨348, true, ((mkRat (68713) 200000))⟩,
    ⟨468, true, ((mkRat (19197) 62500))⟩,
    ⟨478, true, ((mkRat (284237) 1000000))⟩,
    ⟨26, true, ((mkRat (27899) 250000))⟩,
    ⟨36, true, ((mkRat (41889) 250000))⟩,
    ⟨346, true, ((mkRat (2044) 15625))⟩,
    ⟨37, true, ((mkRat (76137) 500000))⟩,
    ⟨347, true, ((mkRat (15289) 100000))⟩,
    ⟨137, true, ((mkRat (62921) 500000))⟩,
    ⟨134, true, ((mkRat (194123) 1000000))⟩,
    ⟨147, true, ((mkRat (159563) 1000000))⟩,
    ⟨348, true, ((mkRat (353383) 1000000))⟩,
    ⟨349, true, ((mkRat (16849) 125000))⟩,
    ⟨789, true, ((mkRat (523) 5000))⟩,
    ⟨126, true, ((mkRat (168219) 1000000))⟩,
    ⟨167, true, ((mkRat (147719) 1000000))⟩,
    ⟨179, true, ((mkRat (36417) 250000))⟩,
    ⟨246, true, ((mkRat (200307) 1000000))⟩,
    ⟨368, true, ((mkRat (5057) 31250))⟩,
    ⟨19, true, ((mkRat (28667) 100000))⟩,
    ⟨267, true, ((mkRat (607) 6250))⟩,
    ⟨68, true, ((mkRat (272153) 1000000))⟩,
    ⟨289, true, ((mkRat (12737) 125000))⟩,
    ⟨389, true, ((mkRat (132837) 1000000))⟩,
    ⟨13, true, ((mkRat (36523) 62500))⟩,
    ⟨18, true, ((mkRat (47267) 100000))⟩,
    ⟨49, true, ((mkRat (289303) 1000000))⟩,
    ⟨48, true, ((mkRat (475303) 1000000))⟩,
    ⟨78, true, ((mkRat (533377) 1000000))⟩,
    ⟨127, true, ((mkRat (206529) 500000))⟩,
    ⟨128, true, ((mkRat (210951) 500000))⟩,
    ⟨178, true, ((mkRat (85817) 250000))⟩,
    ⟨234, true, ((mkRat (14227) 31250))⟩,
    ⟨348, true, ((mkRat (360629) 1000000))⟩,
    ⟨478, true, ((mkRat (1453) 5000))⟩,
    ⟨346, true, ((mkRat (132443) 1000000))⟩,
    ⟨467, true, ((mkRat (219249) 1000000))⟩,
    ⟨469, true, ((mkRat (399) 3125))⟩,
    ⟨789, true, ((mkRat (11261) 100000))⟩,
    ⟨678, true, ((mkRat (37149) 200000))⟩,
    ⟨36, true, ((mkRat (85481) 500000))⟩,
    ⟨236, true, ((mkRat (127871) 1000000))⟩,
    ⟨39, false, ((mkRat (400533) 500000))⟩,
    ⟨16, true, ((mkRat (83777) 250000))⟩,
    ⟨46, true, ((mkRat (252787) 500000))⟩,
    ⟨129, true, ((mkRat (122111) 500000))⟩,
    ⟨13, true, ((mkRat (59907) 100000))⟩,
    ⟨47, true, ((mkRat (817823) 1000000))⟩,
    ⟨78, true, ((mkRat (275449) 500000))⟩,
    ⟨178, true, ((mkRat (175639) 500000))⟩,
    ⟨234, true, ((mkRat (460621) 1000000))⟩,
    ⟨247, true, ((mkRat (129169) 250000))⟩,
    ⟨468, true, ((mkRat (3921) 12500))⟩,
    ⟨478, true, ((mkRat (29861) 100000))⟩,
    ⟨26, true, ((mkRat (117041) 1000000))⟩,
    ⟨27, true, ((mkRat (34729) 250000))⟩,
    ⟨36, true, ((mkRat (171673) 1000000))⟩,
    ⟨346, true, ((mkRat (26663) 200000))⟩,
    ⟨37, true, ((mkRat (154029) 1000000))⟩,
    ⟨347, true, ((mkRat (156389) 1000000))⟩,
    ⟨134, true, ((mkRat (97977) 500000))⟩,
    ⟨147, true, ((mkRat (163681) 1000000))⟩,
    ⟨348, true, ((mkRat (372299) 1000000))⟩,
    ⟨349, true, ((mkRat (69409) 500000))⟩,
    ⟨137, true, ((mkRat (68051) 500000))⟩,
    ⟨789, true, ((mkRat (11589) 100000))⟩,
    ⟨167, true, ((mkRat (77859) 500000))⟩,
    ⟨179, true, ((mkRat (77483) 500000))⟩,
    ⟨138, true, ((mkRat (87759) 200000))⟩,
    ⟨126, true, ((mkRat (90697) 500000))⟩,
    ⟨246, true, ((mkRat (104619) 500000))⟩,
    ⟨368, true, ((mkRat (174831) 1000000))⟩,
    ⟨19, true, ((mkRat (59367) 200000))⟩,
    ⟨267, true, ((mkRat (50929) 500000))⟩,
    ⟨68, true, ((mkRat (280831) 1000000))⟩,
    ⟨289, true, ((mkRat (27769) 250000))⟩,
    ⟨389, true, ((mkRat (14451) 100000))⟩,
    ⟨13, true, ((mkRat (599781) 1000000))⟩,
    ⟨18, true, ((mkRat (96567) 200000))⟩,
    ⟨49, true, ((mkRat (293369) 1000000))⟩,
    ⟨48, true, ((mkRat (479369) 1000000))⟩,
    ⟨78, true, ((mkRat (69947) 125000))⟩,
    ⟨127, true, ((mkRat (43897) 100000))⟩,
    ⟨128, true, ((mkRat (224149) 500000))⟩,
    ⟨178, true, ((mkRat (22741) 62500))⟩,
    ⟨234, true, ((mkRat (58803) 125000))⟩,
    ⟨348, true, ((mkRat (47041) 125000))⟩,
    ⟨478, true, ((mkRat (30189) 100000))⟩,
    ⟨346, true, ((mkRat (66829) 500000))⟩,
    ⟨467, true, ((mkRat (7027) 31250))⟩,
    ⟨469, true, ((mkRat (813) 6250))⟩,
    ⟨789, true, ((mkRat (5931) 50000))⟩,
    ⟨678, true, ((mkRat (192631) 1000000))⟩,
    ⟨36, true, ((mkRat (172591) 1000000))⟩,
    ⟨236, true, ((mkRat (129331) 1000000))⟩,
    ⟨39, false, ((mkRat (160197) 200000))⟩,
    ⟨16, true, ((mkRat (13619) 40000))⟩,
    ⟨46, true, ((mkRat (50667) 100000))⟩,
    ⟨129, true, ((mkRat (2549) 10000))⟩,
    ⟨13, true, ((mkRat (303033) 500000))⟩,
    ⟨47, true, ((mkRat (412267) 500000))⟩,
    ⟨78, true, ((mkRat (283231) 500000))⟩,
    ⟨178, true, ((mkRat (183293) 500000))⟩,
    ⟨234, true, ((mkRat (472227) 1000000))⟩,
    ⟨247, true, ((mkRat (13399) 25000))⟩,
    ⟨468, true, ((mkRat (3951) 12500))⟩,
    ⟨478, true, ((mkRat (15231) 50000))⟩,
    ⟨26, true, ((mkRat (23561) 200000))⟩,
    ⟨27, true, ((mkRat (140261) 1000000))⟩,
    ⟨36, true, ((mkRat (86383) 500000))⟩,
    ⟨346, true, ((mkRat (133891) 1000000))⟩,
    ⟨37, true, ((mkRat (30903) 200000))⟩,
    ⟨347, true, ((mkRat (31841) 200000))⟩,
    ⟨134, true, ((mkRat (98339) 500000))⟩,
    ⟨147, true, ((mkRat (164887) 1000000))⟩,
    ⟨348, true, ((mkRat (380299) 1000000))⟩,
    ⟨349, true, ((mkRat (140331) 1000000))⟩,
    ⟨137, true, ((mkRat (142459) 1000000))⟩,
    ⟨789, true, ((mkRat (23971) 200000))⟩,
    ⟨167, true, ((mkRat (159769) 1000000))⟩,
    ⟨179, true, ((mkRat (158481) 1000000))⟩,
    ⟨138, true, ((mkRat (114259) 250000))⟩,
    ⟨126, true, ((mkRat (2337) 12500))⟩,
    ⟨246, true, ((mkRat (13243) 62500))⟩,
    ⟨368, true, ((mkRat (2239) 12500))⟩,
    ⟨19, true, ((mkRat (150263) 500000))⟩,
    ⟨267, true, ((mkRat (103483) 1000000))⟩,
    ⟨68, true, ((mkRat (283727) 1000000))⟩,
    ⟨289, true, ((mkRat (114703) 1000000))⟩,
    ⟨389, true, ((mkRat (148749) 1000000))⟩,
    ⟨13, true, ((mkRat (606241) 1000000))⟩,
    ⟨18, true, ((mkRat (243263) 500000))⟩,
    ⟨49, true, ((mkRat (294963) 1000000))⟩,
    ⟨48, true, ((mkRat (480963) 1000000))⟩,
    ⟨78, true, ((mkRat (284679) 500000))⟩,
    ⟨127, true, ((mkRat (112553) 250000))⟩,
    ⟨128, true, ((mkRat (462603) 1000000))⟩,
    ⟨178, true, ((mkRat (46417) 125000))⟩,
    ⟨234, true, ((mkRat (47511) 100000))⟩,
    ⟨348, true, ((mkRat (1194) 3125))⟩,
    ⟨478, true, ((mkRat (61171) 200000))⟩,
    ⟨346, true, ((mkRat (33507) 250000))⟩,
    ⟨467, true, ((mkRat (11389) 50000))⟩,
    ⟨469, true, ((mkRat (2048) 15625))⟩,
    ⟨789, true, ((mkRat (120837) 1000000))⟩,
    ⟨678, true, ((mkRat (97531) 500000))⟩,
    ⟨36, true, ((mkRat (173021) 1000000))⟩,
    ⟨236, true, ((mkRat (64891) 500000))⟩,
    ⟨39, false, ((mkRat (800953) 1000000))⟩,
    ⟨16, true, ((mkRat (342539) 1000000))⟩,
    ⟨46, true, ((mkRat (31693) 62500))⟩,
    ⟨129, true, ((mkRat (130057) 500000))⟩,
    ⟨13, true, ((mkRat (7607) 12500))⟩,
    ⟨47, true, ((mkRat (206967) 250000))⟩,
    ⟨78, true, ((mkRat (571789) 1000000))⟩,
    ⟨178, true, ((mkRat (186159) 500000))⟩,
    ⟨234, true, ((mkRat (237849) 500000))⟩,
    ⟨247, true, ((mkRat (543151) 1000000))⟩,
    ⟨468, true, ((mkRat (19817) 62500))⟩,
    ⟨478, true, ((mkRat (306837) 1000000))⟩,
    ⟨26, true, ((mkRat (118019) 1000000))⟩,
    ⟨27, true, ((mkRat (35193) 250000))⟩,
    ⟨36, true, ((mkRat (173087) 1000000))⟩,
    ⟨346, true, ((mkRat (134097) 1000000))⟩,
    ⟨37, true, ((mkRat (77453) 500000))⟩,
    ⟨347, true, ((mkRat (16033) 100000))⟩,
    ⟨134, true, ((mkRat (196949) 1000000))⟩,
    ⟨147, true, ((mkRat (82743) 500000))⟩,
    ⟨348, true, ((mkRat (76663) 200000))⟩,
    ⟨349, true, ((mkRat (140937) 1000000))⟩,
    ⟨137, true, ((mkRat (18141) 125000))⟩,
    ⟨789, true, ((mkRat (30319) 250000))⟩,
    ⟨167, true, ((mkRat (161517) 1000000))⟩,
    ⟨179, true, ((mkRat (159737) 1000000))⟩,
    ⟨138, true, ((mkRat (231959) 500000))⟩,
    ⟨139, true, ((mkRat (222783) 1000000))⟩,
    ⟨126, true, ((mkRat (188951) 1000000))⟩,
    ⟨246, true, ((mkRat (212819) 1000000))⟩,
    ⟨368, true, ((mkRat (22579) 125000))⟩,
    ⟨19, true, ((mkRat (151041) 500000))⟩,
    ⟨267, true, ((mkRat (20817) 200000))⟩,
    ⟨68, true, ((mkRat (284769) 1000000))⟩,
    ⟨289, true, ((mkRat (116033) 1000000))⟩,
    ⟨389, true, ((mkRat (150301) 1000000))⟩,
    ⟨13, true, ((mkRat (304313) 500000))⟩,
    ⟨18, true, ((mkRat (244041) 500000))⟩,
    ⟨49, true, ((mkRat (295601) 1000000))⟩,
    ⟨48, true, ((mkRat (481601) 1000000))⟩,
    ⟨78, true, ((mkRat (572831) 1000000))⟩,
    ⟨127, true, ((mkRat (454553) 1000000))⟩,
    ⟨128, true, ((mkRat (469147) 1000000))⟩,
    ⟨138, true, ((mkRat (116521) 250000))⟩,
    ⟨178, true, ((mkRat (374013) 1000000))⟩,
    ⟨234, true, ((mkRat (238349) 500000))⟩,
    ⟨348, true, ((mkRat (192119) 500000))⟩,
    ⟨478, true, ((mkRat (76819) 250000))⟩,
    ⟨346, true, ((mkRat (33537) 250000))⟩,
    ⟨467, true, ((mkRat (28629) 125000))⟩,
    ⟨469, true, ((mkRat (13147) 100000))⟩,
    ⟨789, true, ((mkRat (121627) 1000000))⟩,
    ⟨678, true, ((mkRat (195911) 1000000))⟩,
    ⟨36, true, ((mkRat (173293) 1000000))⟩,
    ⟨236, true, ((mkRat (64967) 500000))⟩,
    ⟨39, false, ((mkRat (800941) 1000000))⟩,
    ⟨16, true, ((mkRat (343339) 1000000))⟩,
    ⟨46, true, ((mkRat (126813) 250000))⟩,
    ⟨129, true, ((mkRat (4099) 15625))⟩,
    ⟨139, true, ((mkRat (224477) 1000000))⟩,
    ⟨13, true, ((mkRat (19051) 31250))⟩,
    ⟨47, true, ((mkRat (207321) 250000))⟩,
    ⟨78, true, ((mkRat (7171) 12500))⟩,
    ⟨138, true, ((mkRat (233889) 500000))⟩,
    ⟨178, true, ((mkRat (93591) 250000))⟩,
    ⟨234, true, ((mkRat (476901) 1000000))⟩,
    ⟨247, true, ((mkRat (34121) 62500))⟩,
    ⟨468, true, ((mkRat (31747) 100000))⟩,
    ⟨478, true, ((mkRat (307627) 1000000))⟩,
    ⟨26, true, ((mkRat (1846) 15625))⟩,
    ⟨27, true, ((mkRat (28213) 200000))⟩,
    ⟨36, true, ((mkRat (173319) 1000000))⟩,
    ⟨346, true, ((mkRat (67099) 500000))⟩,
    ⟨37, true, ((mkRat (155063) 1000000))⟩,
    ⟨347, true, ((mkRat (160757) 1000000))⟩,
    ⟨124, true, ((mkRat (124877) 1000000))⟩,
    ⟨134, true, ((mkRat (98529) 500000))⟩,
    ⟨147, true, ((mkRat (165741) 1000000))⟩,
    ⟨348, true, ((mkRat (76883) 200000))⟩,
    ⟨349, true, ((mkRat (70587) 500000))⟩,
    ⟨137, true, ((mkRat (146163) 1000000))⟩,
    ⟨789, true, ((mkRat (60891) 500000))⟩,
    ⟨167, true, ((mkRat (162207) 1000000))⟩,
    ⟨179, true, ((mkRat (8011) 50000))⟩,
    ⟨126, true, ((mkRat (94957) 500000))⟩,
    ⟨246, true, ((mkRat (213181) 1000000))⟩,
    ⟨368, true, ((mkRat (181231) 1000000))⟩,
    ⟨19, true, ((mkRat (302741) 1000000))⟩,
    ⟨267, true, ((mkRat (104317) 1000000))⟩,
    ⟨68, true, ((mkRat (142591) 500000))⟩,
    ⟨289, true, ((mkRat (116539) 1000000))⟩,
    ⟨389, true, ((mkRat (75429) 500000))⟩,
    ⟨13, true, ((mkRat (304829) 500000))⟩,
    ⟨18, true, ((mkRat (488741) 1000000))⟩,
    ⟨49, true, ((mkRat (5917) 20000))⟩,
    ⟨48, true, ((mkRat (9637) 20000))⟩,
    ⟨78, true, ((mkRat (574093) 1000000))⟩,
    ⟨127, true, ((mkRat (228219) 500000))⟩,
    ⟨128, true, ((mkRat (151) 320))⟩,
    ⟨138, true, ((mkRat (93667) 200000))⟩,
    ⟨178, true, ((mkRat (187501) 500000))⟩,
    ⟨234, true, ((mkRat (477313) 1000000))⟩,
    ⟨348, true, ((mkRat (48129) 125000))⟩,
    ⟨478, true, ((mkRat (153891) 500000))⟩,
    ⟨346, true, ((mkRat (67109) 500000))⟩,
    ⟨467, true, ((mkRat (28691) 125000))⟩,
    ⟨469, true, ((mkRat (65813) 500000))⟩,
    ⟨789, true, ((mkRat (121917) 1000000))⟩,
    ⟨678, true, ((mkRat (196257) 1000000))⟩,
    ⟨36, true, ((mkRat (173401) 1000000))⟩,
    ⟨236, true, ((mkRat (64997) 500000))⟩,
    ⟨39, false, ((mkRat (800937) 1000000))⟩,
    ⟨16, true, ((mkRat (343679) 1000000))⟩,
    ⟨46, true, ((mkRat (126829) 250000))⟩,
    ⟨129, true, ((mkRat (65847) 250000))⟩,
    ⟨139, true, ((mkRat (112773) 500000))⟩,
    ⟨13, true, ((mkRat (3813) 6250))⟩,
    ⟨47, true, ((mkRat (207461) 250000))⟩,
    ⟨78, true, ((mkRat (574439) 1000000))⟩,
    ⟨138, true, ((mkRat (117351) 250000))⟩,
    ⟨178, true, ((mkRat (375137) 1000000))⟩,
    ⟨234, true, ((mkRat (477393) 1000000))⟩,
    ⟨247, true, ((mkRat (273513) 500000))⟩,
    ⟨468, true, ((mkRat (158813) 500000))⟩,
    ⟨478, true, ((mkRat (307917) 1000000))⟩,
    ⟨26, true, ((mkRat (59097) 500000))⟩,
    ⟨27, true, ((mkRat (141181) 1000000))⟩,
    ⟨36, true, ((mkRat (43353) 250000))⟩,
    ⟨346, true, ((mkRat (67119) 500000))⟩,
    ⟨37, true, ((mkRat (77561) 500000))⟩,
    ⟨347, true, ((mkRat (32183) 200000))⟩,
    ⟨124, true, ((mkRat (15621) 125000))⟩,
    ⟨134, true, ((mkRat (197101) 1000000))⟩,
    ⟨147, true, ((mkRat (165841) 1000000))⟩,
    ⟨349, true, ((mkRat (141263) 1000000))⟩,
    ⟨137, true, ((mkRat (73281) 500000))⟩,
    ⟨789, true, ((mkRat (60989) 500000))⟩,
    ⟨167, true, ((mkRat (6499) 40000))⟩,
    ⟨179, true, ((mkRat (80209) 500000))⟩,
    ⟨126, true, ((mkRat (190317) 1000000))⟩,
    ⟨246, true, ((mkRat (213347) 1000000))⟩,
    ⟨368, true, ((mkRat (90733) 500000))⟩,
    ⟨19, true, ((mkRat (30301) 100000))⟩,
    ⟨267, true, ((mkRat (10441) 100000))⟩,
    ⟨68, true, ((mkRat (8917) 31250))⟩,
    ⟨289, true, ((mkRat (1824) 15625))⟩,
    ⟨389, true, ((mkRat (4721) 31250))⟩,
    ⟨13, true, ((mkRat (610091) 1000000))⟩,
    ⟨18, true, ((mkRat (48901) 100000))⟩,
    ⟨49, true, ((mkRat (295943) 1000000))⟩,
    ⟨48, true, ((mkRat (481943) 1000000))⟩,
    ⟨78, true, ((mkRat (574601) 1000000))⟩,
    ⟨127, true, ((mkRat (228601) 500000))⟩,
    ⟨128, true, ((mkRat (118281) 250000))⟩,
    ⟨178, true, ((mkRat (93849) 250000))⟩,
    ⟨234, true, ((mkRat (477579) 1000000))⟩,
    ⟨348, true, ((mkRat (77067) 200000))⟩,
    ⟨478, true, ((mkRat (153989) 500000))⟩,
    ⟨346, true, ((mkRat (67123) 500000))⟩,
    ⟨467, true, ((mkRat (57429) 250000))⟩,
    ⟨469, true, ((mkRat (65843) 500000))⟩,
    ⟨789, true, ((mkRat (7627) 62500))⟩,
    ⟨678, true, ((mkRat (98197) 500000))⟩,
    ⟨36, true, ((mkRat (173443) 1000000))⟩,
    ⟨236, true, ((mkRat (130019) 1000000))⟩,
    ⟨39, false, ((mkRat (160187) 200000))⟩,
    ⟨16, true, ((mkRat (343821) 1000000))⟩,
    ⟨46, true, ((mkRat (507341) 1000000))⟩,
    ⟨129, true, ((mkRat (263853) 1000000))⟩,
    ⟨47, true, ((mkRat (830057) 1000000))⟩,
    ⟨78, true, ((mkRat (287369) 500000))⟩,
    ⟨178, true, ((mkRat (7509) 20000))⟩,
    ⟨247, true, ((mkRat (547473) 1000000))⟩,
    ⟨468, true, ((mkRat (158843) 500000))⟩,
    ⟨478, true, ((mkRat (4813) 15625))⟩,
    ⟨26, true, ((mkRat (59107) 500000))⟩,
    ⟨27, true, ((mkRat (5649) 40000))⟩,
    ⟨36, true, ((mkRat (173447) 1000000))⟩,
    ⟨346, true, ((mkRat (67127) 500000))⟩,
    ⟨37, true, ((mkRat (19393) 125000))⟩,
    ⟨347, true, ((mkRat (6439) 40000))⟩,
    ⟨134, true, ((mkRat (197117) 1000000))⟩,
    ⟨147, true, ((mkRat (4147) 25000))⟩,
    ⟨349, true, ((mkRat (141297) 1000000))⟩,
    ⟨789, true, ((mkRat (122057) 1000000))⟩,
    ⟨179, true, ((mkRat (160497) 1000000))⟩,
    ⟨246, true, ((mkRat (10671) 50000))⟩,
    ⟨368, true, ((mkRat (90779) 500000))⟩,
    ⟨19, true, ((mkRat (303117) 1000000))⟩,
    ⟨68, true, ((mkRat (285407) 1000000))⟩,
    ⟨289, true, ((mkRat (7301) 62500))⟩,
    ⟨389, true, ((mkRat (75579) 500000))⟩,
    ⟨13, true, ((mkRat (152567) 250000))⟩,
    ⟨18, true, ((mkRat (489117) 1000000))⟩,
    ⟨49, true, ((mkRat (295979) 1000000))⟩,
    ⟨48, true, ((mkRat (481979) 1000000))⟩,
    ⟨78, true, ((mkRat (574801) 1000000))⟩,
    ⟨178, true, ((mkRat (187777) 500000))⟩,
    ⟨234, true, ((mkRat (477693) 1000000))⟩,
    ⟨348, true, ((mkRat (77091) 200000))⟩,
    ⟨478, true, ((mkRat (308057) 1000000))⟩,
    ⟨346, true, ((mkRat (134257) 1000000))⟩,
    ⟨467, true, ((mkRat (57447) 250000))⟩,
    ⟨469, true, ((mkRat (13171) 100000))⟩,
    ⟨789, true, ((mkRat (61039) 500000))⟩,
    ⟨678, true, ((mkRat (6139) 31250))⟩,
    ⟨36, true, ((mkRat (86729) 500000))⟩,
    ⟨236, true, ((mkRat (13003) 100000))⟩,
    ⟨39, false, ((mkRat (400467) 500000))⟩,
    ⟨16, true, ((mkRat (171939) 500000))⟩,
    ⟨46, true, ((mkRat (10147) 20000))⟩,
    ⟨47, true, ((mkRat (415069) 500000))⟩,
    ⟨78, true, ((mkRat (114971) 200000))⟩,
    ⟨178, true, ((mkRat (15023) 40000))⟩,
    ⟨468, true, ((mkRat (31771) 100000))⟩,
    ⟨478, true, ((mkRat (154039) 500000))⟩,
    ⟨26, true, ((mkRat (118221) 1000000))⟩,
    ⟨36, true, ((mkRat (8673) 50000))⟩,
    ⟨346, true, ((mkRat (6713) 50000))⟩,
    ⟨37, true, ((mkRat (9697) 62500))⟩,
    ⟨347, true, ((mkRat (80499) 500000))⟩,
    ⟨134, true, ((mkRat (197123) 1000000))⟩,
    ⟨147, true, ((mkRat (82947) 500000))⟩,
    ⟨349, true, ((mkRat (14131) 100000))⟩,
    ⟨789, true, ((mkRat (15261) 125000))⟩,
    ⟨179, true, ((mkRat (10033) 62500))⟩,
    ⟨246, true, ((mkRat (213449) 1000000))⟩,
    ⟨368, true, ((mkRat (90797) 500000))⟩,
    ⟨19, true, ((mkRat (151579) 500000))⟩,
    ⟨68, true, ((mkRat (35679) 125000))⟩,
    ⟨389, true, ((mkRat (18899) 125000))⟩,
    ⟨13, true, ((mkRat (305169) 500000))⟩,
    ⟨18, true, ((mkRat (244579) 500000))⟩,
    ⟨49, true, ((mkRat (295993) 1000000))⟩,
    ⟨48, true, ((mkRat (481993) 1000000))⟩,
    ⟨78, true, ((mkRat (3593) 6250))⟩,
    ⟨178, true, ((mkRat (5869) 15625))⟩,
    ⟨234, true, ((mkRat (477739) 1000000))⟩,
    ⟨348, true, ((mkRat (192751) 500000))⟩,
    ⟨478, true, ((mkRat (38511) 125000))⟩,
    ⟨346, true, ((mkRat (134261) 1000000))⟩,
    ⟨467, true, ((mkRat (45963) 200000))⟩,
    ⟨789, true, ((mkRat (122097) 1000000))⟩,
    ⟨678, true, ((mkRat (196469) 1000000))⟩,
    ⟨36, true, ((mkRat (21683) 125000))⟩,
    ⟨236, true, ((mkRat (26007) 200000))⟩,
    ⟨269, true, ((mkRat (112013) 1000000))⟩,
    ⟨16, true, ((mkRat (343901) 1000000))⟩,
    ⟨46, true, ((mkRat (253677) 500000))⟩,
    ⟨369, true, ((mkRat (122141) 1000000))⟩,
    ⟨13, true, ((mkRat (122073) 200000))⟩,
    ⟨47, true, ((mkRat (830169) 1000000))⟩,
    ⟨78, true, ((mkRat (574901) 1000000))⟩,
    ⟨178, true, ((mkRat (601) 1600))⟩,
    ⟨234, true, ((mkRat (95549) 200000))⟩,
    ⟨239, true, ((mkRat (364189) 1000000))⟩,
    ⟨478, true, ((mkRat (308097) 1000000))⟩,
    ⟨346, true, ((mkRat (67131) 500000))⟩,
    ⟨37, true, ((mkRat (31031) 200000))⟩,
    ⟨347, true, ((mkRat (10063) 62500))⟩,
    ⟨124, true, ((mkRat (125027) 1000000))⟩,
    ⟨147, true, ((mkRat (1659) 10000))⟩,
    ⟨349, true, ((mkRat (35329) 250000))⟩,
    ⟨789, true, ((mkRat (1221) 10000))⟩,
    ⟨368, true, ((mkRat (181607) 1000000))⟩,
    ⟨19, true, ((mkRat (151587) 500000))⟩,
    ⟨18, true, ((mkRat (244587) 500000))⟩,
    ⟨49, true, ((mkRat (295999) 1000000))⟩,
    ⟨48, true, ((mkRat (481999) 1000000))⟩,
    ⟨238, true, ((mkRat (202321) 500000))⟩,
    ⟨478, true, ((mkRat (3081) 10000))⟩,
    ⟨467, true, ((mkRat (229827) 1000000))⟩,
    ⟨249, false, ((mkRat (89089) 200000))⟩,
    ⟨46, false, ((mkRat (321651) 500000))⟩]
theorem ppmp_node_rmpppmmmpStage1Records_eq : ppmp_node_rmpppmmmpStage1Records = ppmp_node_rmpppmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpppmmmpStage1Area0_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area1_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area2_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area3_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area4_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area5_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area6_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area7_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area8_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area9_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area10_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area11_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area12_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area13_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area14_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area15_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area16_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area17_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area18_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area19_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area20_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area21_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area22_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area23_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area24_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area25_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area26_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (312,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area27_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (324,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area28_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (336,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area29_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (348,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area30_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (360,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area31_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (372,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area32_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (384,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area33_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (396,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area34_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (408,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area35_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (420,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area36_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (432,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area37_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (444,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area38_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (456,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area39_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (468,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area40_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (480,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area41_checked :
    ppmp_node_rmpppmmmpStage1.area.checkSlice .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records (492,1) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Area_checked :
    ppmp_node_rmpppmmmpStage1.area.check .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpppmmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 1)] ppmp_node_rmpppmmmpStage1Records_eq (by decide +kernel) ppmp_node_rmpppmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmmmpStage1Area0_checked, ppmp_node_rmpppmmmpStage1Area1_checked, ppmp_node_rmpppmmmpStage1Area2_checked, ppmp_node_rmpppmmmpStage1Area3_checked, ppmp_node_rmpppmmmpStage1Area4_checked, ppmp_node_rmpppmmmpStage1Area5_checked, ppmp_node_rmpppmmmpStage1Area6_checked, ppmp_node_rmpppmmmpStage1Area7_checked, ppmp_node_rmpppmmmpStage1Area8_checked, ppmp_node_rmpppmmmpStage1Area9_checked, ppmp_node_rmpppmmmpStage1Area10_checked, ppmp_node_rmpppmmmpStage1Area11_checked, ppmp_node_rmpppmmmpStage1Area12_checked, ppmp_node_rmpppmmmpStage1Area13_checked, ppmp_node_rmpppmmmpStage1Area14_checked, ppmp_node_rmpppmmmpStage1Area15_checked, ppmp_node_rmpppmmmpStage1Area16_checked, ppmp_node_rmpppmmmpStage1Area17_checked, ppmp_node_rmpppmmmpStage1Area18_checked, ppmp_node_rmpppmmmpStage1Area19_checked, ppmp_node_rmpppmmmpStage1Area20_checked, ppmp_node_rmpppmmmpStage1Area21_checked, ppmp_node_rmpppmmmpStage1Area22_checked, ppmp_node_rmpppmmmpStage1Area23_checked, ppmp_node_rmpppmmmpStage1Area24_checked, ppmp_node_rmpppmmmpStage1Area25_checked, ppmp_node_rmpppmmmpStage1Area26_checked, ppmp_node_rmpppmmmpStage1Area27_checked, ppmp_node_rmpppmmmpStage1Area28_checked, ppmp_node_rmpppmmmpStage1Area29_checked, ppmp_node_rmpppmmmpStage1Area30_checked, ppmp_node_rmpppmmmpStage1Area31_checked, ppmp_node_rmpppmmmpStage1Area32_checked, ppmp_node_rmpppmmmpStage1Area33_checked, ppmp_node_rmpppmmmpStage1Area34_checked, ppmp_node_rmpppmmmpStage1Area35_checked, ppmp_node_rmpppmmmpStage1Area36_checked, ppmp_node_rmpppmmmpStage1Area37_checked, ppmp_node_rmpppmmmpStage1Area38_checked, ppmp_node_rmpppmmmpStage1Area39_checked, ppmp_node_rmpppmmmpStage1Area40_checked, ppmp_node_rmpppmmmpStage1Area41_checked]

theorem ppmp_node_rmpppmmmpStage1Factors0_checked :
    (listSlice ppmp_node_rmpppmmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Factors1_checked :
    (listSlice ppmp_node_rmpppmmmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Factors2_checked :
    (listSlice ppmp_node_rmpppmmmpStage1.coordinate.factors (16,6)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Factors_checked : ppmp_node_rmpppmmmpStage1.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmmmpStage1Factors0_checked, ppmp_node_rmpppmmmpStage1Factors1_checked, ppmp_node_rmpppmmmpStage1Factors2_checked]

def ppmp_node_rmpppmmmpStage1CutData1 : List Cut := (ppmp_node_rmpppmmmpStage1.coordinate.updates.drop 0).take 5
def ppmp_node_rmpppmmmpStage1CutBox1 : Box := [((mkRat (122073) 200000), (mkRat (916611) 1000000)), ((mkRat (403533) 1000000), (mkRat (648127) 1000000)), ((mkRat (14349) 100000), (mkRat (3601) 15625)), ((mkRat (99653) 1000000), (mkRat (9629) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (530839) 1000000), (mkRat (757767) 1000000)), ((mkRat (136001) 500000), (mkRat (463363) 1000000)), ((mkRat (21601) 25000), 1), ((mkRat (42487) 125000), (mkRat (7243) 12500)), ((mkRat (559341) 1000000), (mkRat (789847) 1000000)), ((mkRat (194029) 250000), 1), ((mkRat (4891) 12500), (mkRat (328081) 500000)), ((mkRat (641269) 1000000), (mkRat (108157) 125000))]
theorem ppmp_node_rmpppmmmpStage1Cut1_checked : fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1CutData1 = some ppmp_node_rmpppmmmpStage1CutBox1 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1CutData2 : List Cut := (ppmp_node_rmpppmmmpStage1.coordinate.updates.drop 5).take 5
def ppmp_node_rmpppmmmpStage1CutBox2 : Box := [((mkRat (619327) 1000000), (mkRat (916611) 1000000)), ((mkRat (403533) 1000000), (mkRat (121229) 200000)), ((mkRat (14349) 100000), (mkRat (3601) 15625)), ((mkRat (5073) 50000), (mkRat (9629) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (530839) 1000000), (mkRat (757767) 1000000)), ((mkRat (136001) 500000), (mkRat (463363) 1000000)), ((mkRat (21601) 25000), 1), ((mkRat (354537) 1000000), (mkRat (7243) 12500)), ((mkRat (559341) 1000000), (mkRat (786673) 1000000)), ((mkRat (194029) 250000), 1), ((mkRat (4891) 12500), (mkRat (328081) 500000)), ((mkRat (641269) 1000000), (mkRat (108157) 125000))]
theorem ppmp_node_rmpppmmmpStage1Cut2_checked : fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1CutBox1 ppmp_node_rmpppmmmpStage1CutData2 = some ppmp_node_rmpppmmmpStage1CutBox2 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1CutData3 : List Cut := (ppmp_node_rmpppmmmpStage1.coordinate.updates.drop 10).take 5
def ppmp_node_rmpppmmmpStage1CutBox3 : Box := [((mkRat (619327) 1000000), (mkRat (900497) 1000000)), ((mkRat (403533) 1000000), (mkRat (121229) 200000)), ((mkRat (14349) 100000), (mkRat (3601) 15625)), ((mkRat (5073) 50000), (mkRat (9629) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (530839) 1000000), (mkRat (757767) 1000000)), ((mkRat (136001) 500000), (mkRat (463363) 1000000)), ((mkRat (21601) 25000), 1), ((mkRat (354537) 1000000), (mkRat (550359) 1000000)), ((mkRat (578791) 1000000), (mkRat (786673) 1000000)), ((mkRat (164809) 200000), 1), ((mkRat (4891) 12500), (mkRat (328081) 500000)), ((mkRat (641269) 1000000), (mkRat (216069) 250000))]
theorem ppmp_node_rmpppmmmpStage1Cut3_checked : fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1CutBox2 ppmp_node_rmpppmmmpStage1CutData3 = some ppmp_node_rmpppmmmpStage1CutBox3 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1CutData4 : List Cut := (ppmp_node_rmpppmmmpStage1.coordinate.updates.drop 15).take 5
def ppmp_node_rmpppmmmpStage1CutBox4 : Box := [((mkRat (619327) 1000000), (mkRat (900497) 1000000)), ((mkRat (403533) 1000000), (mkRat (121229) 200000)), ((mkRat (14349) 100000), (mkRat (3601) 15625)), ((mkRat (5073) 50000), (mkRat (9629) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (109163) 200000), (mkRat (757767) 1000000)), ((mkRat (140601) 500000), (mkRat (225909) 500000)), ((mkRat (21601) 25000), 1), ((mkRat (354537) 1000000), (mkRat (550359) 1000000)), ((mkRat (578791) 1000000), (mkRat (786673) 1000000)), ((mkRat (164809) 200000), 1), ((mkRat (204417) 500000), (mkRat (328081) 500000)), ((mkRat (652443) 1000000), (mkRat (216069) 250000))]
theorem ppmp_node_rmpppmmmpStage1Cut4_checked : fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1CutBox3 ppmp_node_rmpppmmmpStage1CutData4 = some ppmp_node_rmpppmmmpStage1CutBox4 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1CutData5 : List Cut := (ppmp_node_rmpppmmmpStage1.coordinate.updates.drop 20).take 5
def ppmp_node_rmpppmmmpStage1CutBox5 : Box := [((mkRat (619327) 1000000), (mkRat (900497) 1000000)), ((mkRat (403533) 1000000), (mkRat (121229) 200000)), ((mkRat (14349) 100000), (mkRat (57229) 250000)), ((mkRat (5073) 50000), (mkRat (95539) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (109163) 200000), (mkRat (365157) 500000)), ((mkRat (140601) 500000), (mkRat (225909) 500000)), ((mkRat (21601) 25000), 1), ((mkRat (354537) 1000000), (mkRat (550359) 1000000)), ((mkRat (578791) 1000000), (mkRat (786673) 1000000)), ((mkRat (164809) 200000), 1), ((mkRat (204417) 500000), (mkRat (646649) 1000000)), ((mkRat (3431) 5000), (mkRat (216069) 250000))]
theorem ppmp_node_rmpppmmmpStage1Cut5_checked : fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1CutBox4 ppmp_node_rmpppmmmpStage1CutData5 = some ppmp_node_rmpppmmmpStage1CutBox5 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1CutData6 : List Cut := (ppmp_node_rmpppmmmpStage1.coordinate.updates.drop 25).take 5
def ppmp_node_rmpppmmmpStage1CutBox6 : Box := [((mkRat (310913) 500000), (mkRat (900497) 1000000)), ((mkRat (203131) 500000), (mkRat (121229) 200000)), ((mkRat (38357) 250000), (mkRat (57229) 250000)), ((mkRat (25819) 250000), (mkRat (95539) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (109163) 200000), (mkRat (365157) 500000)), ((mkRat (140601) 500000), (mkRat (225909) 500000)), ((mkRat (433719) 500000), 1), ((mkRat (354537) 1000000), (mkRat (550359) 1000000)), ((mkRat (578791) 1000000), (mkRat (786673) 1000000)), ((mkRat (164809) 200000), 1), ((mkRat (204417) 500000), (mkRat (646649) 1000000)), ((mkRat (3431) 5000), (mkRat (216069) 250000))]
theorem ppmp_node_rmpppmmmpStage1Cut6_checked : fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1CutBox5 ppmp_node_rmpppmmmpStage1CutData6 = some ppmp_node_rmpppmmmpStage1CutBox6 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1CutData7 : List Cut := (ppmp_node_rmpppmmmpStage1.coordinate.updates.drop 30).take 5
def ppmp_node_rmpppmmmpStage1CutBox7 : Box := [((mkRat (310913) 500000), (mkRat (900497) 1000000)), ((mkRat (203131) 500000), (mkRat (600277) 1000000)), ((mkRat (38357) 250000), (mkRat (57229) 250000)), ((mkRat (25819) 250000), (mkRat (95539) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (109163) 200000), (mkRat (365157) 500000)), ((mkRat (140601) 500000), (mkRat (225909) 500000)), ((mkRat (889369) 1000000), 1), ((mkRat (374221) 1000000), (mkRat (534893) 1000000)), ((mkRat (578791) 1000000), (mkRat (765703) 1000000)), ((mkRat (164809) 200000), 1), ((mkRat (204417) 500000), (mkRat (646649) 1000000)), ((mkRat (3431) 5000), (mkRat (216069) 250000))]
theorem ppmp_node_rmpppmmmpStage1Cut7_checked : fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1CutBox6 ppmp_node_rmpppmmmpStage1CutData7 = some ppmp_node_rmpppmmmpStage1CutBox7 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1CutData8 : List Cut := (ppmp_node_rmpppmmmpStage1.coordinate.updates.drop 35).take 5
def ppmp_node_rmpppmmmpStage1CutBox8 : Box := [((mkRat (310913) 500000), (mkRat (441589) 500000)), ((mkRat (203131) 500000), (mkRat (600277) 1000000)), ((mkRat (38357) 250000), (mkRat (57229) 250000)), ((mkRat (25819) 250000), (mkRat (95539) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (109163) 200000), (mkRat (365157) 500000)), ((mkRat (140601) 500000), (mkRat (225909) 500000)), ((mkRat (889369) 1000000), 1), ((mkRat (374221) 1000000), (mkRat (534893) 1000000)), ((mkRat (297811) 500000), (mkRat (765703) 1000000)), ((mkRat (172921) 200000), 1), ((mkRat (13091) 31250), (mkRat (646649) 1000000)), ((mkRat (3431) 5000), (mkRat (107451) 125000))]
theorem ppmp_node_rmpppmmmpStage1Cut8_checked : fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1CutBox7 ppmp_node_rmpppmmmpStage1CutData8 = some ppmp_node_rmpppmmmpStage1CutBox8 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1CutData9 : List Cut := (ppmp_node_rmpppmmmpStage1.coordinate.updates.drop 40).take 5
def ppmp_node_rmpppmmmpStage1CutBox9 : Box := [((mkRat (310913) 500000), (mkRat (441589) 500000)), ((mkRat (203131) 500000), (mkRat (600277) 1000000)), ((mkRat (38357) 250000), (mkRat (57229) 250000)), ((mkRat (25819) 250000), (mkRat (95539) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (11111) 20000), (mkRat (726053) 1000000)), ((mkRat (59451) 200000), (mkRat (27067) 62500)), ((mkRat (889369) 1000000), 1), ((mkRat (374221) 1000000), (mkRat (534893) 1000000)), ((mkRat (297811) 500000), (mkRat (765703) 1000000)), ((mkRat (172921) 200000), 1), ((mkRat (53531) 125000), (mkRat (646649) 1000000)), ((mkRat (3431) 5000), (mkRat (107451) 125000))]
theorem ppmp_node_rmpppmmmpStage1Cut9_checked : fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1CutBox8 ppmp_node_rmpppmmmpStage1CutData9 = some ppmp_node_rmpppmmmpStage1CutBox9 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1CutData10 : List Cut := (ppmp_node_rmpppmmmpStage1.coordinate.updates.drop 45).take 5
def ppmp_node_rmpppmmmpStage1CutBox10 : Box := [((mkRat (310913) 500000), (mkRat (441589) 500000)), ((mkRat (409051) 1000000), (mkRat (600277) 1000000)), ((mkRat (9683) 62500), (mkRat (45471) 200000)), ((mkRat (25819) 250000), (mkRat (90791) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (11111) 20000), (mkRat (726053) 1000000)), ((mkRat (59451) 200000), (mkRat (27067) 62500)), ((mkRat (889369) 1000000), 1), ((mkRat (374221) 1000000), (mkRat (534893) 1000000)), ((mkRat (297811) 500000), (mkRat (765703) 1000000)), ((mkRat (172921) 200000), 1), ((mkRat (53531) 125000), (mkRat (156361) 250000)), ((mkRat (3431) 5000), (mkRat (107451) 125000))]
theorem ppmp_node_rmpppmmmpStage1Cut10_checked : fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1CutBox9 ppmp_node_rmpppmmmpStage1CutData10 = some ppmp_node_rmpppmmmpStage1CutBox10 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1CutData11 : List Cut := (ppmp_node_rmpppmmmpStage1.coordinate.updates.drop 50).take 5
def ppmp_node_rmpppmmmpStage1CutBox11 : Box := [((mkRat (79857) 125000), (mkRat (441589) 500000)), ((mkRat (409051) 1000000), (mkRat (59531) 100000)), ((mkRat (9683) 62500), (mkRat (45471) 200000)), ((mkRat (105301) 1000000), (mkRat (90791) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (11111) 20000), (mkRat (726053) 1000000)), ((mkRat (59451) 200000), (mkRat (27067) 62500)), ((mkRat (914539) 1000000), 1), ((mkRat (38491) 100000), (mkRat (534893) 1000000)), ((mkRat (297811) 500000), (mkRat (765703) 1000000)), ((mkRat (172921) 200000), 1), ((mkRat (53531) 125000), (mkRat (156361) 250000)), ((mkRat (3431) 5000), (mkRat (107451) 125000))]
theorem ppmp_node_rmpppmmmpStage1Cut11_checked : fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1CutBox10 ppmp_node_rmpppmmmpStage1CutData11 = some ppmp_node_rmpppmmmpStage1CutBox11 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1CutData12 : List Cut := (ppmp_node_rmpppmmmpStage1.coordinate.updates.drop 55).take 5
def ppmp_node_rmpppmmmpStage1CutBox12 : Box := [((mkRat (79857) 125000), (mkRat (13676) 15625)), ((mkRat (409051) 1000000), (mkRat (59531) 100000)), ((mkRat (9683) 62500), (mkRat (45471) 200000)), ((mkRat (105301) 1000000), (mkRat (90791) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (11111) 20000), (mkRat (726053) 1000000)), ((mkRat (59451) 200000), (mkRat (27067) 62500)), ((mkRat (914539) 1000000), 1), ((mkRat (38491) 100000), (mkRat (525957) 1000000)), ((mkRat (606203) 1000000), (mkRat (755241) 1000000)), ((mkRat (443359) 500000), 1), ((mkRat (53531) 125000), (mkRat (156361) 250000)), ((mkRat (3431) 5000), (mkRat (107451) 125000))]
theorem ppmp_node_rmpppmmmpStage1Cut12_checked : fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1CutBox11 ppmp_node_rmpppmmmpStage1CutData12 = some ppmp_node_rmpppmmmpStage1CutBox12 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1CutData13 : List Cut := (ppmp_node_rmpppmmmpStage1.coordinate.updates.drop 60).take 5
def ppmp_node_rmpppmmmpStage1CutBox13 : Box := [((mkRat (79857) 125000), (mkRat (13676) 15625)), ((mkRat (409051) 1000000), (mkRat (59531) 100000)), ((mkRat (9683) 62500), (mkRat (45471) 200000)), ((mkRat (105301) 1000000), (mkRat (90791) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (11111) 20000), (mkRat (726053) 1000000)), ((mkRat (76709) 250000), (mkRat (27067) 62500)), ((mkRat (914539) 1000000), 1), ((mkRat (38491) 100000), (mkRat (525957) 1000000)), ((mkRat (606203) 1000000), (mkRat (755241) 1000000)), ((mkRat (443359) 500000), 1), ((mkRat (444753) 1000000), (mkRat (156243) 250000)), ((mkRat (719569) 1000000), (mkRat (85691) 100000))]
theorem ppmp_node_rmpppmmmpStage1Cut13_checked : fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1CutBox12 ppmp_node_rmpppmmmpStage1CutData13 = some ppmp_node_rmpppmmmpStage1CutBox13 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1CutData14 : List Cut := (ppmp_node_rmpppmmmpStage1.coordinate.updates.drop 65).take 5
def ppmp_node_rmpppmmmpStage1CutBox14 : Box := [((mkRat (79857) 125000), (mkRat (13676) 15625)), ((mkRat (409051) 1000000), (mkRat (59531) 100000)), ((mkRat (9683) 62500), (mkRat (112803) 500000)), ((mkRat (105301) 1000000), (mkRat (90791) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35159) 62500), (mkRat (179997) 250000)), ((mkRat (76709) 250000), (mkRat (422319) 1000000)), ((mkRat (914539) 1000000), 1), ((mkRat (38491) 100000), (mkRat (525957) 1000000)), ((mkRat (606203) 1000000), (mkRat (755241) 1000000)), ((mkRat (443359) 500000), 1), ((mkRat (444753) 1000000), (mkRat (613797) 1000000)), ((mkRat (719569) 1000000), (mkRat (85691) 100000))]
theorem ppmp_node_rmpppmmmpStage1Cut14_checked : fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1CutBox13 ppmp_node_rmpppmmmpStage1CutData14 = some ppmp_node_rmpppmmmpStage1CutBox14 := by
  decide +kernel

def ppmp_node_rmpppmmmpStage1CutData15 : List Cut := (ppmp_node_rmpppmmmpStage1.coordinate.updates.drop 70).take 1
def ppmp_node_rmpppmmmpStage1CutBox15 : Box := [((mkRat (79857) 125000), (mkRat (13676) 15625)), ((mkRat (409051) 1000000), (mkRat (59531) 100000)), ((mkRat (9683) 62500), (mkRat (112803) 500000)), ((mkRat (105301) 1000000), (mkRat (18013) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35159) 62500), (mkRat (179997) 250000)), ((mkRat (76709) 250000), (mkRat (422319) 1000000)), ((mkRat (914539) 1000000), 1), ((mkRat (38491) 100000), (mkRat (525957) 1000000)), ((mkRat (606203) 1000000), (mkRat (755241) 1000000)), ((mkRat (443359) 500000), 1), ((mkRat (444753) 1000000), (mkRat (613797) 1000000)), ((mkRat (719569) 1000000), (mkRat (85691) 100000))]
theorem ppmp_node_rmpppmmmpStage1Cut15_checked : fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1CutBox14 ppmp_node_rmpppmmmpStage1CutData15 = some ppmp_node_rmpppmmmpStage1CutBox15 := by
  decide +kernel

theorem ppmp_node_rmpppmmmpStage1Cuts_checked :
    fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1.coordinate.updates = some ppmp_node_rmpppmmmpStage1.coordinate.final := by
  let chunks := ppmp_node_rmpppmmmpStage1CutData1 ++ (ppmp_node_rmpppmmmpStage1CutData2 ++ (ppmp_node_rmpppmmmpStage1CutData3 ++ (ppmp_node_rmpppmmmpStage1CutData4 ++ (ppmp_node_rmpppmmmpStage1CutData5 ++ (ppmp_node_rmpppmmmpStage1CutData6 ++ (ppmp_node_rmpppmmmpStage1CutData7 ++ (ppmp_node_rmpppmmmpStage1CutData8 ++ (ppmp_node_rmpppmmmpStage1CutData9 ++ (ppmp_node_rmpppmmmpStage1CutData10 ++ (ppmp_node_rmpppmmmpStage1CutData11 ++ (ppmp_node_rmpppmmmpStage1CutData12 ++ (ppmp_node_rmpppmmmpStage1CutData13 ++ (ppmp_node_rmpppmmmpStage1CutData14 ++ (ppmp_node_rmpppmmmpStage1CutData15))))))))))))))
  have hUpdates : chunks = ppmp_node_rmpppmmmpStage1.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmpppmmmpStage1CutBox15 = ppmp_node_rmpppmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1Input updates = some ppmp_node_rmpppmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmpppmmmpStage1Cut1_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage1Cut2_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage1Cut3_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage1Cut4_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage1Cut5_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage1Cut6_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage1Cut7_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage1Cut8_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage1Cut9_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage1Cut10_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage1Cut11_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage1Cut12_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage1Cut13_checked (fastRefineBox_compose ppmp_node_rmpppmmmpStage1Cut14_checked (ppmp_node_rmpppmmmpStage1Cut15_checked))))))))))))))))

theorem ppmp_node_rmpppmmmpStage1Coordinate_checked :
    ppmp_node_rmpppmmmpStage1.coordinate.check .ppmp ppmp_node_rmpppmmmpStage1Input ppmp_node_rmpppmmmpStage1Facts3 ppmp_node_rmpppmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmpppmmmpStage1Factors_checked ppmp_node_rmpppmmmpStage1Cuts_checked

theorem ppmp_node_rmpppmmmpStage1_checked : ppmp_node_rmpppmmmpStage1.check .ppmp ppmp_node_rmpppmmmpStage1Input (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmpppmmmpStage1Signs_checked ppmp_node_rmpppmmmpStage1Area_checked (ppmp_node_rmpppmmmpStage1Records_eq ▸ ppmp_node_rmpppmmmpStage1Coordinate_checked)

def ppmp_node_rmpppmmmpEndInput : Box := [((mkRat (79857) 125000), (mkRat (13676) 15625)), ((mkRat (409051) 1000000), (mkRat (59531) 100000)), ((mkRat (9683) 62500), (mkRat (112803) 500000)), ((mkRat (105301) 1000000), (mkRat (18013) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (35159) 62500), (mkRat (179997) 250000)), ((mkRat (76709) 250000), (mkRat (422319) 1000000)), ((mkRat (914539) 1000000), 1), ((mkRat (38491) 100000), (mkRat (525957) 1000000)), ((mkRat (606203) 1000000), (mkRat (755241) 1000000)), ((mkRat (443359) 500000), 1), ((mkRat (444753) 1000000), (mkRat (613797) 1000000)), ((mkRat (719569) 1000000), (mkRat (85691) 100000))]

def ppmp_node_rmpppmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmpppmmmpEndSignData1 : List SignStep := (ppmp_node_rmpppmmmpEnd.signs.drop 0).take 8
def ppmp_node_rmpppmmmpEndFacts1 : List SFact := ppmp_node_rmpppmmmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmmmpEndFacts0
theorem ppmp_node_rmpppmmmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts0 ppmp_node_rmpppmmmpEndSignData1 = some ppmp_node_rmpppmmmpEndFacts1 := by
  decide +kernel

def ppmp_node_rmpppmmmpEndSignData2 : List SignStep := (ppmp_node_rmpppmmmpEnd.signs.drop 8).take 8
def ppmp_node_rmpppmmmpEndFacts2 : List SFact := ppmp_node_rmpppmmmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmmmpEndFacts1
theorem ppmp_node_rmpppmmmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts1 ppmp_node_rmpppmmmpEndSignData2 = some ppmp_node_rmpppmmmpEndFacts2 := by
  decide +kernel

def ppmp_node_rmpppmmmpEndSignData3 : List SignStep := (ppmp_node_rmpppmmmpEnd.signs.drop 16).take 6
def ppmp_node_rmpppmmmpEndFacts3 : List SFact := ppmp_node_rmpppmmmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmmmpEndFacts2
theorem ppmp_node_rmpppmmmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts2 ppmp_node_rmpppmmmpEndSignData3 = some ppmp_node_rmpppmmmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts0 ppmp_node_rmpppmmmpEnd.signs = some ppmp_node_rmpppmmmpEndFacts3 := by
  let chunks := ppmp_node_rmpppmmmpEndSignData1 ++ (ppmp_node_rmpppmmmpEndSignData2 ++ (ppmp_node_rmpppmmmpEndSignData3))
  have hSteps : chunks = ppmp_node_rmpppmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts0 steps = some ppmp_node_rmpppmmmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmpppmmmpEndSigns1_checked (replaySigns_compose ppmp_node_rmpppmmmpEndSigns2_checked (ppmp_node_rmpppmmmpEndSigns3_checked)))

theorem ppmp_node_rmpppmmmpEndSeeds0_checked :
    (listSlice ppmp_node_rmpppmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndSeeds1_checked :
    (listSlice ppmp_node_rmpppmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndSeeds2_checked :
    (listSlice ppmp_node_rmpppmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndSeeds3_checked :
    (listSlice ppmp_node_rmpppmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndSeeds4_checked :
    (listSlice ppmp_node_rmpppmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndSeeds5_checked :
    (listSlice ppmp_node_rmpppmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndSeeds6_checked :
    (listSlice ppmp_node_rmpppmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndSeeds7_checked :
    (listSlice ppmp_node_rmpppmmmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndSeeds8_checked :
    (listSlice ppmp_node_rmpppmmmpEnd.area.seeds (64,1)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndSeeds_checked : ppmp_node_rmpppmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmmmpEndSeeds0_checked, ppmp_node_rmpppmmmpEndSeeds1_checked, ppmp_node_rmpppmmmpEndSeeds2_checked, ppmp_node_rmpppmmmpEndSeeds3_checked, ppmp_node_rmpppmmmpEndSeeds4_checked, ppmp_node_rmpppmmmpEndSeeds5_checked, ppmp_node_rmpppmmmpEndSeeds6_checked, ppmp_node_rmpppmmmpEndSeeds7_checked, ppmp_node_rmpppmmmpEndSeeds8_checked]

def ppmp_node_rmpppmmmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (32665585707) 125000000000))⟩,
    ⟨13, true, ((mkRat (79857) 125000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (2807692263) 7812500000))⟩,
    ⟨19, true, ((mkRat (35516640321) 125000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (409051) 1000000))⟩,
    ⟨26, true, ((mkRat (31377893159) 250000000000))⟩,
    ⟨27, true, ((mkRat (15744782041) 100000000000))⟩,
    ⟨28, true, ((mkRat (181356442309) 500000000000))⟩,
    ⟨29, true, ((mkRat (294340419019) 1000000000000))⟩,
    ⟨34, true, ((mkRat (47968079561) 50000000000))⟩,
    ⟨37, true, ((mkRat (19913) 125000))⟩,
    ⟨38, true, ((mkRat (358165549477) 500000000000))⟩,
    ⟨46, true, ((mkRat (48647167853) 100000000000))⟩,
    ⟨47, true, ((mkRat (81979836559) 100000000000))⟩,
    ⟨49, true, ((mkRat (2903978017) 10000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (3579739) 25000000))⟩,
    ⟨128, true, ((mkRat (48866462273) 100000000000))⟩,
    ⟨129, true, ((mkRat (148294749671) 500000000000))⟩,
    ⟨134, true, ((mkRat (96572818529) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (202639314287) 500000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (1465665647) 3125000000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (13676) 15625))⟩,
    ⟨14, false, ((mkRat (61586447) 390625000))⟩,
    ⟨17, false, ((mkRat (13676) 15625))⟩,
    ⟨18, false, ((mkRat (2582168979) 3906250000))⟩,
    ⟨23, false, ((mkRat (6715275393) 50000000000))⟩,
    ⟨34, false, ((mkRat (61480370417) 62500000000))⟩,
    ⟨38, false, ((mkRat (56630136351) 62500000000))⟩,
    ⟨39, false, ((mkRat (49250331701) 62500000000))⟩,
    ⟨47, false, ((mkRat (95946859209) 100000000000))⟩,
    ⟨48, false, ((mkRat (330934353941) 500000000000))⟩,
    ⟨78, false, ((mkRat (76666640327) 100000000000))⟩,
    ⟨123, false, ((mkRat (304760372721) 500000000000))⟩,
    ⟨128, false, ((mkRat (5744467553) 7812500000))⟩,
    ⟨178, false, ((mkRat (276467215493) 500000000000))⟩,
    ⟨234, false, ((mkRat (263790729) 400000000))⟩,
    ⟨238, false, ((mkRat (8756322421) 15625000000))⟩,
    ⟨239, false, ((mkRat (250429434067) 500000000000))⟩,
    ⟨278, false, ((mkRat (804786287) 1562500000))⟩,
    ⟨348, false, ((mkRat (1716394049) 3125000000))⟩,
    ⟨368, false, ((mkRat (16625048333) 50000000000))⟩,
    ⟨378, false, ((mkRat (146110107113) 1000000000000))⟩,
    ⟨478, false, ((mkRat (1998857973) 5000000000))⟩,
    ⟨678, false, ((mkRat (149910059009) 500000000000))⟩,
    ⟨18, true, ((mkRat (470133) 1000000))⟩,
    ⟨19, false, ((mkRat (118759) 250000))⟩,
    ⟨48, true, ((mkRat (476397) 1000000))⟩,
    ⟨49, false, ((mkRat (475869) 1000000))⟩,
    ⟨789, false, ((mkRat (53443) 250000))⟩,
    ⟨36, true, ((mkRat (543) 3125))⟩,
    ⟨346, true, ((mkRat (140279) 1000000))⟩,
    ⟨347, true, ((mkRat (147521) 1000000))⟩,
    ⟨137, true, ((mkRat (139367) 1000000))⟩,
    ⟨134, true, ((mkRat (41133) 200000))⟩,
    ⟨147, true, ((mkRat (178389) 1000000))⟩,
    ⟨467, true, ((mkRat (94931) 500000))⟩,
    ⟨348, true, ((mkRat (44027) 125000))⟩,
    ⟨349, true, ((mkRat (137639) 1000000))⟩,
    ⟨49, true, ((mkRat (301537) 1000000))⟩,
    ⟨347, true, ((mkRat (157417) 1000000))⟩,
    ⟨289, true, ((mkRat (59889) 500000))⟩,
    ⟨389, true, ((mkRat (157797) 1000000))⟩,
    ⟨78, true, ((mkRat (222269) 500000))⟩,
    ⟨789, true, ((mkRat (20333) 200000))⟩,
    ⟨126, true, ((mkRat (2349) 12500))⟩,
    ⟨167, true, ((mkRat (7761) 50000))⟩,
    ⟨139, true, ((mkRat (227317) 1000000))⟩,
    ⟨179, true, ((mkRat (153587) 1000000))⟩,
    ⟨236, true, ((mkRat (13877) 125000))⟩,
    ⟨246, true, ((mkRat (205627) 1000000))⟩,
    ⟨348, true, ((mkRat (364301) 1000000))⟩,
    ⟨68, true, ((mkRat (281777) 1000000))⟩,
    ⟨79, true, ((mkRat (203937) 500000))⟩,
    ⟨19, true, ((mkRat (341579) 1000000))⟩,
    ⟨478, true, ((mkRat (287459) 1000000))⟩,
    ⟨169, true, ((mkRat (150571) 1000000))⟩,
    ⟨349, true, ((mkRat (35699) 250000))⟩,
    ⟨267, true, ((mkRat (25241) 250000))⟩,
    ⟨678, true, ((mkRat (80081) 500000))⟩,
    ⟨679, true, ((mkRat (15073) 125000))⟩,
    ⟨18, true, ((mkRat (527579) 1000000))⟩,
    ⟨49, true, ((mkRat (39269) 125000))⟩,
    ⟨39, true, ((mkRat (39143) 62500))⟩,
    ⟨48, true, ((mkRat (62519) 125000))⟩,
    ⟨78, true, ((mkRat (534939) 1000000))⟩,
    ⟨127, true, ((mkRat (55513) 125000))⟩,
    ⟨128, true, ((mkRat (509367) 1000000))⟩,
    ⟨138, true, ((mkRat (239057) 500000))⟩,
    ⟨168, true, ((mkRat (336571) 1000000))⟩,
    ⟨178, true, ((mkRat (87063) 250000))⟩,
    ⟨279, true, ((mkRat (78637) 250000))⟩,
    ⟨348, true, ((mkRat (393593) 1000000))⟩,
    ⟨478, true, ((mkRat (57533) 200000))⟩,
    ⟨346, true, ((mkRat (35691) 250000))⟩,
    ⟨467, true, ((mkRat (5799) 25000))⟩,
    ⟨469, true, ((mkRat (8559) 62500))⟩,
    ⟨39, false, ((mkRat (12098) 15625))⟩,
    ⟨49, false, ((mkRat (462551) 1000000))⟩,
    ⟨289, true, ((mkRat (122691) 1000000))⟩,
    ⟨389, true, ((mkRat (42011) 250000))⟩,
    ⟨789, true, ((mkRat (62127) 500000))⟩,
    ⟨368, true, ((mkRat (173487) 1000000))⟩,
    ⟨369, true, ((mkRat (116117) 1000000))⟩,
    ⟨678, true, ((mkRat (7661) 40000))⟩,
    ⟨236, true, ((mkRat (64723) 500000))⟩,
    ⟨269, true, ((mkRat (113393) 1000000))⟩,
    ⟨379, true, ((mkRat (111367) 1000000))⟩,
    ⟨679, true, ((mkRat (75667) 500000))⟩,
    ⟨16, true, ((mkRat (385477) 1000000))⟩,
    ⟨46, true, ((mkRat (260709) 500000))⟩,
    ⟨69, true, ((mkRat (243829) 1000000))⟩,
    ⟨146, true, ((mkRat (65071) 500000))⟩,
    ⟨129, true, ((mkRat (298377) 1000000))⟩,
    ⟨139, true, ((mkRat (29847) 125000))⟩,
    ⟨169, true, ((mkRat (91999) 500000))⟩,
    ⟨369, true, ((mkRat (127191) 1000000))⟩,
    ⟨17, true, ((mkRat (633697) 1000000))⟩,
    ⟨47, true, ((mkRat (423189) 500000))⟩,
    ⟨78, true, ((mkRat (283151) 500000))⟩,
    ⟨79, true, ((mkRat (488163) 1000000))⟩,
    ⟨128, true, ((mkRat (128517) 250000))⟩,
    ⟨138, true, ((mkRat (24991) 50000))⟩,
    ⟨168, true, ((mkRat (184999) 500000))⟩,
    ⟨178, true, ((mkRat (370841) 1000000))⟩,
    ⟨234, true, ((mkRat (477837) 1000000))⟩,
    ⟨247, true, ((mkRat (538551) 1000000))⟩,
    ⟨278, true, ((mkRat (385489) 1000000))⟩,
    ⟨348, true, ((mkRat (1262) 3125))⟩,
    ⟨468, true, ((mkRat (5046) 15625))⟩,
    ⟨36, true, ((mkRat (89781) 500000))⟩,
    ⟨346, true, ((mkRat (2252) 15625))⟩,
    ⟨347, true, ((mkRat (16947) 100000))⟩,
    ⟨137, true, ((mkRat (16581) 100000))⟩,
    ⟨134, true, ((mkRat (110799) 500000))⟩,
    ⟨147, true, ((mkRat (18887) 100000))⟩,
    ⟨349, true, ((mkRat (148477) 1000000))⟩,
    ⟨289, true, ((mkRat (15419) 125000))⟩,
    ⟨389, true, ((mkRat (85549) 500000))⟩,
    ⟨789, true, ((mkRat (26369) 200000))⟩,
    ⟨126, true, ((mkRat (107607) 500000))⟩,
    ⟨179, true, ((mkRat (2253) 12500))⟩,
    ⟨178, true, ((mkRat (74879) 200000))⟩,
    ⟨139, true, ((mkRat (255993) 1000000))⟩,
    ⟨246, true, ((mkRat (112931) 500000))⟩,
    ⟨167, true, ((mkRat (176799) 1000000))⟩,
    ⟨368, true, ((mkRat (48259) 250000))⟩,
    ⟨19, true, ((mkRat (90891) 250000))⟩,
    ⟨129, true, ((mkRat (6063) 20000))⟩,
    ⟨267, true, ((mkRat (52889) 500000))⟩,
    ⟨68, true, ((mkRat (60113) 200000))⟩,
    ⟨69, true, ((mkRat (6579) 25000))⟩,
    ⟨289, true, ((mkRat (31279) 250000))⟩,
    ⟨13, true, ((mkRat (658039) 1000000))⟩,
    ⟨18, true, ((mkRat (137391) 250000))⟩,
    ⟨37, true, ((mkRat (84681) 500000))⟩,
    ⟨49, true, ((mkRat (166783) 500000))⟩,
    ⟨39, true, ((mkRat (645287) 1000000))⟩,
    ⟨48, true, ((mkRat (259783) 500000))⟩,
    ⟨78, true, ((mkRat (58509) 100000))⟩,
    ⟨127, true, ((mkRat (497791) 1000000))⟩,
    ⟨128, true, ((mkRat (260633) 500000))⟩,
    ⟨138, true, ((mkRat (520091) 1000000))⟩,
    ⟨178, true, ((mkRat (81017) 200000))⟩,
    ⟨234, true, ((mkRat (124859) 250000))⟩,
    ⟨279, true, ((mkRat (74101) 200000))⟩,
    ⟨346, true, ((mkRat (36849) 250000))⟩,
    ⟨467, true, ((mkRat (245373) 1000000))⟩,
    ⟨469, true, ((mkRat (142993) 1000000))⟩,
    ⟨678, true, ((mkRat (209311) 1000000))⟩,
    ⟨389, true, ((mkRat (3479) 20000))⟩,
    ⟨689, true, ((mkRat (4717) 50000))⟩,
    ⟨789, true, ((mkRat (69653) 500000))⟩,
    ⟨146, true, ((mkRat (136707) 1000000))⟩,
    ⟨36, true, ((mkRat (46257) 250000))⟩,
    ⟨236, true, ((mkRat (26479) 200000))⟩,
    ⟨269, true, ((mkRat (29059) 250000))⟩,
    ⟨379, true, ((mkRat (57237) 500000))⟩,
    ⟨679, true, ((mkRat (10489) 62500))⟩,
    ⟨16, true, ((mkRat (49407) 125000))⟩,
    ⟨46, true, ((mkRat (131621) 250000))⟩,
    ⟨129, true, ((mkRat (156817) 500000))⟩,
    ⟨139, true, ((mkRat (267667) 1000000))⟩,
    ⟨169, true, ((mkRat (12519) 62500))⟩,
    ⟨369, true, ((mkRat (67613) 500000))⟩,
    ⟨17, true, ((mkRat (133011) 200000))⟩,
    ⟨47, true, ((mkRat (864857) 1000000))⟩,
    ⟨78, true, ((mkRat (150719) 250000))⟩,
    ⟨128, true, ((mkRat (2127) 4000))⟩,
    ⟨168, true, ((mkRat (96911) 250000))⟩,
    ⟨178, true, ((mkRat (206273) 500000))⟩,
    ⟨234, true, ((mkRat (505653) 1000000))⟩,
    ⟨247, true, ((mkRat (577013) 1000000))⟩,
    ⟨348, true, ((mkRat (415427) 1000000))⟩,
    ⟨468, true, ((mkRat (330333) 1000000))⟩,
    ⟨478, true, ((mkRat (162653) 500000))⟩,
    ⟨26, true, ((mkRat (31679) 250000))⟩,
    ⟨36, true, ((mkRat (92961) 500000))⟩,
    ⟨347, true, ((mkRat (88059) 500000))⟩,
    ⟨134, true, ((mkRat (11137) 50000))⟩,
    ⟨147, true, ((mkRat (38517) 200000))⟩,
    ⟨348, true, ((mkRat (2629) 6250))⟩,
    ⟨349, true, ((mkRat (77109) 500000))⟩,
    ⟨137, true, ((mkRat (91403) 500000))⟩,
    ⟨347, true, ((mkRat (22127) 125000))⟩,
    ⟨289, true, ((mkRat (1573) 12500))⟩,
    ⟨689, true, ((mkRat (96823) 1000000))⟩,
    ⟨789, true, ((mkRat (71429) 500000))⟩,
    ⟨389, true, ((mkRat (178733) 1000000))⟩,
    ⟨167, true, ((mkRat (94199) 500000))⟩,
    ⟨126, true, ((mkRat (112393) 500000))⟩,
    ⟨179, true, ((mkRat (188991) 1000000))⟩,
    ⟨246, true, ((mkRat (233213) 1000000))⟩,
    ⟨368, true, ((mkRat (210083) 1000000))⟩,
    ⟨19, true, ((mkRat (186921) 500000))⟩,
    ⟨129, true, ((mkRat (79639) 250000))⟩,
    ⟨267, true, ((mkRat (27419) 250000))⟩,
    ⟨68, true, ((mkRat (312181) 1000000))⟩,
    ⟨69, true, ((mkRat (273133) 1000000))⟩,
    ⟨289, true, ((mkRat (26419) 200000))⟩,
    ⟨13, true, ((mkRat (337089) 500000))⟩,
    ⟨18, true, ((mkRat (279921) 500000))⟩,
    ⟨37, true, ((mkRat (44227) 250000))⟩,
    ⟨49, true, ((mkRat (339307) 1000000))⟩,
    ⟨48, true, ((mkRat (525307) 1000000))⟩,
    ⟨78, true, ((mkRat (153623) 250000))⟩,
    ⟨127, true, ((mkRat (26143) 50000))⟩,
    ⟨128, true, ((mkRat (543651) 1000000))⟩,
    ⟨168, true, ((mkRat (390127) 1000000))⟩,
    ⟨178, true, ((mkRat (424849) 1000000))⟩,
    ⟨238, true, ((mkRat (217739) 500000))⟩,
    ⟨279, true, ((mkRat (49217) 125000))⟩,
    ⟨348, true, ((mkRat (425951) 1000000))⟩,
    ⟨346, true, ((mkRat (149249) 1000000))⟩,
    ⟨467, true, ((mkRat (7919) 31250))⟩,
    ⟨469, true, ((mkRat (2294) 15625))⟩,
    ⟨678, true, ((mkRat (218901) 1000000))⟩,
    ⟨379, true, ((mkRat (117439) 1000000))⟩,
    ⟨689, true, ((mkRat (49403) 500000))⟩,
    ⟨789, true, ((mkRat (146223) 1000000))⟩,
    ⟨26, true, ((mkRat (127087) 1000000))⟩,
    ⟨146, true, ((mkRat (138767) 1000000))⟩,
    ⟨36, true, ((mkRat (190063) 1000000))⟩,
    ⟨269, true, ((mkRat (117491) 1000000))⟩,
    ⟨236, true, ((mkRat (8409) 62500))⟩,
    ⟨679, true, ((mkRat (17539) 100000))⟩,
    ⟨39, false, ((mkRat (387091) 500000))⟩,
    ⟨16, true, ((mkRat (401507) 1000000))⟩,
    ⟨46, true, ((mkRat (528287) 1000000))⟩,
    ⟨129, true, ((mkRat (324673) 1000000))⟩,
    ⟨169, true, ((mkRat (208787) 1000000))⟩,
    ⟨369, true, ((mkRat (140811) 1000000))⟩,
    ⟨13, true, ((mkRat (68457) 100000))⟩,
    ⟨47, true, ((mkRat (174939) 200000))⟩,
    ⟨78, true, ((mkRat (312041) 500000))⟩,
    ⟨128, true, ((mkRat (68721) 125000))⟩,
    ⟨168, true, ((mkRat (400593) 1000000))⟩,
    ⟨178, true, ((mkRat (214107) 500000))⟩,
    ⟨234, true, ((mkRat (258503) 500000))⟩,
    ⟨247, true, ((mkRat (596297) 1000000))⟩,
    ⟨468, true, ((mkRat (169311) 500000))⟩,
    ⟨478, true, ((mkRat (332223) 1000000))⟩,
    ⟨12, true, ((mkRat (131571) 500000))⟩,
    ⟨26, true, ((mkRat (6449) 50000))⟩,
    ⟨36, true, ((mkRat (38079) 200000))⟩,
    ⟨347, true, ((mkRat (181633) 1000000))⟩,
    ⟨134, true, ((mkRat (44779) 200000))⟩,
    ⟨147, true, ((mkRat (194563) 1000000))⟩,
    ⟨348, true, ((mkRat (431629) 1000000))⟩,
    ⟨349, true, ((mkRat (78611) 500000))⟩,
    ⟨347, true, ((mkRat (45691) 250000))⟩,
    ⟨137, true, ((mkRat (5977) 31250))⟩,
    ⟨689, true, ((mkRat (100279) 1000000))⟩,
    ⟨789, true, ((mkRat (29609) 200000))⟩,
    ⟨167, true, ((mkRat (97103) 500000))⟩,
    ⟨179, true, ((mkRat (48423) 250000))⟩,
    ⟨246, true, ((mkRat (237913) 1000000))⟩,
    ⟨368, true, ((mkRat (43789) 200000))⟩,
    ⟨19, true, ((mkRat (189491) 500000))⟩,
    ⟨129, true, ((mkRat (330901) 1000000))⟩,
    ⟨267, true, ((mkRat (111509) 1000000))⟩,
    ⟨68, true, ((mkRat (159423) 500000))⟩,
    ⟨69, true, ((mkRat (139481) 500000))⟩,
    ⟨289, true, ((mkRat (5447) 40000))⟩,
    ⟨389, true, ((mkRat (182891) 1000000))⟩,
    ⟨13, true, ((mkRat (342451) 500000))⟩,
    ⟨18, true, ((mkRat (282491) 500000))⟩,
    ⟨37, true, ((mkRat (2854) 15625))⟩,
    ⟨49, true, ((mkRat (342401) 1000000))⟩,
    ⟨48, true, ((mkRat (528401) 1000000))⟩,
    ⟨78, true, ((mkRat (630747) 1000000))⟩,
    ⟨79, true, ((mkRat (68419) 125000))⟩,
    ⟨168, true, ((mkRat (201033) 500000))⟩,
    ⟨178, true, ((mkRat (434737) 1000000))⟩,
    ⟨238, true, ((mkRat (446489) 1000000))⟩,
    ⟨348, true, ((mkRat (433113) 1000000))⟩,
    ⟨346, true, ((mkRat (150639) 1000000))⟩,
    ⟨467, true, ((mkRat (5177) 20000))⟩,
    ⟨469, true, ((mkRat (931) 6250))⟩,
    ⟨678, true, ((mkRat (8979) 40000))⟩,
    ⟨679, true, ((mkRat (89853) 500000))⟩,
    ⟨379, true, ((mkRat (59719) 500000))⟩,
    ⟨689, true, ((mkRat (101423) 1000000))⟩,
    ⟨789, true, ((mkRat (149901) 1000000))⟩,
    ⟨26, true, ((mkRat (64559) 500000))⟩,
    ⟨146, true, ((mkRat (28033) 200000))⟩,
    ⟨36, true, ((mkRat (4839) 25000))⟩,
    ⟨269, true, ((mkRat (29609) 250000))⟩,
    ⟨236, true, ((mkRat (135879) 1000000))⟩,
    ⟨39, false, ((mkRat (774011) 1000000))⟩,
    ⟨16, true, ((mkRat (406319) 1000000))⟩,
    ⟨46, true, ((mkRat (264657) 500000))⟩,
    ⟨169, true, ((mkRat (213663) 1000000))⟩,
    ⟨369, true, ((mkRat (143911) 1000000))⟩,
    ⟨13, true, ((mkRat (692879) 1000000))⟩,
    ⟨47, true, ((mkRat (220291) 250000))⟩,
    ⟨78, true, ((mkRat (636321) 1000000))⟩,
    ⟨168, true, ((mkRat (204043) 500000))⟩,
    ⟨178, true, ((mkRat (436593) 1000000))⟩,
    ⟨234, true, ((mkRat (524431) 1000000))⟩,
    ⟨247, true, ((mkRat (38017) 62500))⟩,
    ⟨468, true, ((mkRat (343383) 1000000))⟩,
    ⟨478, true, ((mkRat (335901) 1000000))⟩,
    ⟨12, true, ((mkRat (266597) 1000000))⟩,
    ⟨26, true, ((mkRat (130531) 1000000))⟩,
    ⟨27, true, ((mkRat (79631) 500000))⟩,
    ⟨36, true, ((mkRat (48439) 250000))⟩,
    ⟨347, true, ((mkRat (185779) 1000000))⟩,
    ⟨134, true, ((mkRat (224499) 1000000))⟩,
    ⟨147, true, ((mkRat (24483) 125000))⟩,
    ⟨349, true, ((mkRat (159287) 1000000))⟩,
    ⟨347, true, ((mkRat (46729) 250000))⟩,
    ⟨137, true, ((mkRat (39133) 200000))⟩,
    ⟨689, true, ((mkRat (10227) 100000))⟩,
    ⟨789, true, ((mkRat (75473) 500000))⟩,
    ⟨167, true, ((mkRat (39477) 200000))⟩,
    ⟨179, true, ((mkRat (196317) 1000000))⟩,
    ⟨129, true, ((mkRat (67879) 200000))⟩,
    ⟨246, true, ((mkRat (60233) 250000))⟩,
    ⟨368, true, ((mkRat (22429) 100000))⟩,
    ⟨19, true, ((mkRat (76397) 200000))⟩,
    ⟨267, true, ((mkRat (4509) 40000))⟩,
    ⟨68, true, ((mkRat (322833) 1000000))⟩,
    ⟨69, true, ((mkRat (141281) 500000))⟩,
    ⟨289, true, ((mkRat (34687) 250000))⟩,
    ⟨389, true, ((mkRat (186751) 1000000))⟩,
    ⟨13, true, ((mkRat (27723) 40000))⟩,
    ⟨18, true, ((mkRat (113597) 200000))⟩,
    ⟨37, true, ((mkRat (23351) 125000))⟩,
    ⟨49, true, ((mkRat (344637) 1000000))⟩,
    ⟨48, true, ((mkRat (530637) 1000000))⟩,
    ⟨78, true, ((mkRat (160077) 250000))⟩,
    ⟨79, true, ((mkRat (138817) 250000))⟩,
    ⟨128, true, ((mkRat (571143) 1000000))⟩,
    ⟨168, true, ((mkRat (408933) 1000000))⟩,
    ⟨178, true, ((mkRat (440263) 1000000))⟩,
    ⟨238, true, ((mkRat (453169) 1000000))⟩,
    ⟨348, true, ((mkRat (219519) 500000))⟩,
    ⟨346, true, ((mkRat (9477) 62500))⟩,
    ⟨467, true, ((mkRat (262663) 1000000))⟩,
    ⟨469, true, ((mkRat (150509) 1000000))⟩,
    ⟨678, true, ((mkRat (114013) 500000))⟩,
    ⟨679, true, ((mkRat (36553) 200000))⟩,
    ⟨379, true, ((mkRat (120641) 1000000))⟩,
    ⟨689, true, ((mkRat (2059) 20000))⟩,
    ⟨789, true, ((mkRat (152023) 1000000))⟩,
    ⟨26, true, ((mkRat (130613) 1000000))⟩,
    ⟨146, true, ((mkRat (28201) 200000))⟩,
    ⟨36, true, ((mkRat (98023) 500000))⟩,
    ⟨269, true, ((mkRat (119071) 1000000))⟩,
    ⟨236, true, ((mkRat (13669) 100000))⟩,
    ⟨39, false, ((mkRat (773903) 1000000))⟩,
    ⟨16, true, ((mkRat (102721) 250000))⟩,
    ⟨46, true, ((mkRat (33127) 62500))⟩,
    ⟨169, true, ((mkRat (216449) 1000000))⟩,
    ⟨369, true, ((mkRat (72919) 500000))⟩,
    ⟨13, true, ((mkRat (69993) 100000))⟩,
    ⟨17, true, ((mkRat (701269) 1000000))⟩,
    ⟨47, true, ((mkRat (177139) 200000))⟩,
    ⟨78, true, ((mkRat (643859) 1000000))⟩,
    ⟨168, true, ((mkRat (412399) 1000000))⟩,
    ⟨178, true, ((mkRat (22067) 50000))⟩,
    ⟨234, true, ((mkRat (264627) 500000))⟩,
    ⟨247, true, ((mkRat (1926) 3125))⟩,
    ⟨278, true, ((mkRat (433751) 1000000))⟩,
    ⟨468, true, ((mkRat (346459) 1000000))⟩,
    ⟨478, true, ((mkRat (338023) 1000000))⟩,
    ⟨12, true, ((mkRat (269529) 1000000))⟩,
    ⟨26, true, ((mkRat (131633) 1000000))⟩,
    ⟨27, true, ((mkRat (161417) 1000000))⟩,
    ⟨36, true, ((mkRat (98093) 500000))⟩,
    ⟨347, true, ((mkRat (37797) 200000))⟩,
    ⟨134, true, ((mkRat (112457) 500000))⟩,
    ⟨147, true, ((mkRat (7871) 40000))⟩,
    ⟨349, true, ((mkRat (20109) 125000))⟩,
    ⟨347, true, ((mkRat (94901) 500000))⟩,
    ⟨137, true, ((mkRat (198123) 1000000))⟩,
    ⟨689, true, ((mkRat (51719) 500000))⟩,
    ⟨789, true, ((mkRat (76337) 500000))⟩,
    ⟨179, true, ((mkRat (98963) 500000))⟩,
    ⟨129, true, ((mkRat (172699) 500000))⟩,
    ⟨126, true, ((mkRat (48871) 200000))⟩,
    ⟨246, true, ((mkRat (30437) 125000))⟩,
    ⟨167, true, ((mkRat (99821) 500000))⟩,
    ⟨368, true, ((mkRat (113843) 500000))⟩,
    ⟨19, true, ((mkRat (7679) 20000))⟩,
    ⟨267, true, ((mkRat (56771) 500000))⟩,
    ⟨68, true, ((mkRat (325373) 1000000))⟩,
    ⟨69, true, ((mkRat (284899) 1000000))⟩,
    ⟨289, true, ((mkRat (70237) 500000))⟩,
    ⟨389, true, ((mkRat (189161) 1000000))⟩,
    ⟨13, true, ((mkRat (70007) 100000))⟩,
    ⟨18, true, ((mkRat (11399) 20000))⟩,
    ⟨37, true, ((mkRat (94847) 500000))⟩,
    ⟨49, true, ((mkRat (34633) 100000))⟩,
    ⟨48, true, ((mkRat (53233) 100000))⟩,
    ⟨78, true, ((mkRat (646399) 1000000))⟩,
    ⟨79, true, ((mkRat (70083) 125000))⟩,
    ⟨128, true, ((mkRat (72359) 125000))⟩,
    ⟨168, true, ((mkRat (412887) 1000000))⟩,
    ⟨178, true, ((mkRat (1109) 2500))⟩,
    ⟨238, true, ((mkRat (14293) 31250))⟩,
    ⟨348, true, ((mkRat (443033) 1000000))⟩,
    ⟨346, true, ((mkRat (152349) 1000000))⟩,
    ⟨467, true, ((mkRat (132653) 500000))⟩,
    ⟨469, true, ((mkRat (151779) 1000000))⟩,
    ⟨678, true, ((mkRat (46077) 200000))⟩,
    ⟨679, true, ((mkRat (92359) 500000))⟩,
    ⟨269, true, ((mkRat (119729) 1000000))⟩,
    ⟨379, true, ((mkRat (121393) 1000000))⟩,
    ⟨689, true, ((mkRat (12983) 125000))⟩,
    ⟨789, true, ((mkRat (3067) 20000))⟩,
    ⟨146, true, ((mkRat (141561) 1000000))⟩,
    ⟨36, true, ((mkRat (9889) 50000))⟩,
    ⟨236, true, ((mkRat (343) 2500))⟩,
    ⟨39, false, ((mkRat (773831) 1000000))⟩,
    ⟨16, true, ((mkRat (414527) 1000000))⟩,
    ⟨46, true, ((mkRat (530557) 1000000))⟩,
    ⟨169, true, ((mkRat (218191) 1000000))⟩,
    ⟨369, true, ((mkRat (73549) 500000))⟩,
    ⟨13, true, ((mkRat (705307) 1000000))⟩,
    ⟨17, true, ((mkRat (707169) 1000000))⟩,
    ⟨47, true, ((mkRat (888863) 1000000))⟩,
    ⟨78, true, ((mkRat (324379) 500000))⟩,
    ⟨168, true, ((mkRat (83011) 200000))⟩,
    ⟨178, true, ((mkRat (111069) 250000))⟩,
    ⟨234, true, ((mkRat (106609) 200000))⟩,
    ⟨247, true, ((mkRat (77793) 125000))⟩,
    ⟨278, true, ((mkRat (436927) 1000000))⟩,
    ⟨468, true, ((mkRat (348643) 1000000))⟩,
    ⟨478, true, ((mkRat (6787) 20000))⟩,
    ⟨12, true, ((mkRat (54353) 200000))⟩,
    ⟨26, true, ((mkRat (132403) 1000000))⟩,
    ⟨27, true, ((mkRat (40729) 250000))⟩,
    ⟨36, true, ((mkRat (49471) 250000))⟩,
    ⟨347, true, ((mkRat (9561) 50000))⟩,
    ⟨134, true, ((mkRat (14077) 62500))⟩,
    ⟨147, true, ((mkRat (49353) 250000))⟩,
    ⟨349, true, ((mkRat (40503) 250000))⟩,
    ⟨347, true, ((mkRat (191787) 1000000))⟩,
    ⟨137, true, ((mkRat (99867) 500000))⟩,
    ⟨689, true, ((mkRat (104169) 1000000))⟩,
    ⟨789, true, ((mkRat (153777) 1000000))⟩,
    ⟨179, true, ((mkRat (9949) 50000))⟩,
    ⟨129, true, ((mkRat (69933) 200000))⟩,
    ⟨126, true, ((mkRat (246917) 1000000))⟩,
    ⟨246, true, ((mkRat (49053) 200000))⟩,
    ⟨167, true, ((mkRat (201719) 1000000))⟩,
    ⟨368, true, ((mkRat (14371) 62500))⟩,
    ⟨19, true, ((mkRat (96323) 250000))⟩,
    ⟨267, true, ((mkRat (2283) 20000))⟩,
    ⟨68, true, ((mkRat (327077) 1000000))⟩,
    ⟨69, true, ((mkRat (286817) 1000000))⟩,
    ⟨289, true, ((mkRat (70837) 500000))⟩,
    ⟨389, true, ((mkRat (11921) 62500))⟩,
    ⟨13, true, ((mkRat (705411) 1000000))⟩,
    ⟨18, true, ((mkRat (142823) 250000))⟩,
    ⟨37, true, ((mkRat (191679) 1000000))⟩,
    ⟨49, true, ((mkRat (173771) 500000))⟩,
    ⟨48, true, ((mkRat (266771) 500000))⟩,
    ⟨78, true, ((mkRat (325231) 500000))⟩,
    ⟨79, true, ((mkRat (112907) 200000))⟩,
    ⟨128, true, ((mkRat (584339) 1000000))⟩,
    ⟨168, true, ((mkRat (1298) 3125))⟩,
    ⟨178, true, ((mkRat (445757) 1000000))⟩,
    ⟨238, true, ((mkRat (57517) 125000))⟩,
    ⟨348, true, ((mkRat (111437) 250000))⟩,
    ⟨346, true, ((mkRat (152857) 1000000))⟩,
    ⟨467, true, ((mkRat (2137) 8000))⟩,
    ⟨469, true, ((mkRat (15273) 100000))⟩,
    ⟨678, true, ((mkRat (46397) 200000))⟩,
    ⟨679, true, ((mkRat (186019) 1000000))⟩,
    ⟨269, true, ((mkRat (120197) 1000000))⟩,
    ⟨379, true, ((mkRat (121899) 1000000))⟩,
    ⟨689, true, ((mkRat (26113) 250000))⟩,
    ⟨789, true, ((mkRat (6169) 40000))⟩,
    ⟨146, true, ((mkRat (142011) 1000000))⟩,
    ⟨36, true, ((mkRat (99491) 500000))⟩,
    ⟨236, true, ((mkRat (27507) 200000))⟩,
    ⟨39, false, ((mkRat (38689) 50000))⟩,
    ⟨16, true, ((mkRat (417239) 1000000))⟩,
    ⟨46, true, ((mkRat (33183) 62500))⟩,
    ⟨169, true, ((mkRat (21949) 100000))⟩,
    ⟨369, true, ((mkRat (147947) 1000000))⟩,
    ⟨13, true, ((mkRat (709221) 1000000))⟩,
    ⟨17, true, ((mkRat (355979) 500000))⟩,
    ⟨47, true, ((mkRat (891053) 1000000))⟩,
    ⟨78, true, ((mkRat (326031) 500000))⟩,
    ⟨168, true, ((mkRat (208471) 500000))⟩,
    ⟨178, true, ((mkRat (89241) 200000))⟩,
    ⟨234, true, ((mkRat (535657) 1000000))⟩,
    ⟨247, true, ((mkRat (31327) 50000))⟩,
    ⟨278, true, ((mkRat (87827) 200000))⟩,
    ⟨468, true, ((mkRat (175091) 500000))⟩,
    ⟨478, true, ((mkRat (13609) 40000))⟩,
    ⟨12, true, ((mkRat (17087) 62500))⟩,
    ⟨26, true, ((mkRat (66469) 500000))⟩,
    ⟨27, true, ((mkRat (163949) 1000000))⟩,
    ⟨36, true, ((mkRat (12441) 62500))⟩,
    ⟨347, true, ((mkRat (38553) 200000))⟩,
    ⟨134, true, ((mkRat (112731) 500000))⟩,
    ⟨147, true, ((mkRat (49463) 250000))⟩,
    ⟨349, true, ((mkRat (162813) 1000000))⟩,
    ⟨347, true, ((mkRat (3863) 20000))⟩,
    ⟨137, true, ((mkRat (12561) 62500))⟩,
    ⟨689, true, ((mkRat (52337) 500000))⟩,
    ⟨789, true, ((mkRat (154513) 1000000))⟩,
    ⟨179, true, ((mkRat (39939) 200000))⟩,
    ⟨129, true, ((mkRat (2821) 8000))⟩,
    ⟨126, true, ((mkRat (124397) 500000))⟩,
    ⟨246, true, ((mkRat (123261) 500000))⟩,
    ⟨167, true, ((mkRat (203199) 1000000))⟩,
    ⟨368, true, ((mkRat (231463) 1000000))⟩,
    ⟨19, true, ((mkRat (48277) 125000))⟩,
    ⟨267, true, ((mkRat (114569) 1000000))⟩,
    ⟨68, true, ((mkRat (328241) 1000000))⟩,
    ⟨69, true, ((mkRat (144079) 500000))⟩,
    ⟨289, true, ((mkRat (71247) 500000))⟩,
    ⟨389, true, ((mkRat (47949) 250000))⟩,
    ⟨17, true, ((mkRat (356719) 500000))⟩,
    ⟨18, true, ((mkRat (71527) 125000))⟩,
    ⟨37, true, ((mkRat (96521) 500000))⟩,
    ⟨49, true, ((mkRat (174197) 500000))⟩,
    ⟨48, true, ((mkRat (267197) 500000))⟩,
    ⟨78, true, ((mkRat (326613) 500000))⟩,
    ⟨79, true, ((mkRat (567177) 1000000))⟩,
    ⟨128, true, ((mkRat (588119) 1000000))⟩,
    ⟨168, true, ((mkRat (104291) 250000))⟩,
    ⟨178, true, ((mkRat (55901) 125000))⟩,
    ⟨238, true, ((mkRat (230999) 500000))⟩,
    ⟨348, true, ((mkRat (447609) 1000000))⟩,
    ⟨346, true, ((mkRat (153211) 1000000))⟩,
    ⟨467, true, ((mkRat (134187) 500000))⟩,
    ⟨469, true, ((mkRat (19177) 125000))⟩,
    ⟨678, true, ((mkRat (233081) 1000000))⟩,
    ⟨679, true, ((mkRat (23363) 125000))⟩,
    ⟨269, true, ((mkRat (120537) 1000000))⟩,
    ⟨379, true, ((mkRat (24453) 200000))⟩,
    ⟨689, true, ((mkRat (104869) 1000000))⟩,
    ⟨789, true, ((mkRat (77409) 500000))⟩,
    ⟨146, true, ((mkRat (142329) 1000000))⟩,
    ⟨36, true, ((mkRat (19981) 100000))⟩,
    ⟨236, true, ((mkRat (137761) 1000000))⟩,
    ⟨39, false, ((mkRat (386873) 500000))⟩,
    ⟨46, true, ((mkRat (132797) 250000))⟩,
    ⟨16, true, ((mkRat (104829) 250000))⟩,
    ⟨169, true, ((mkRat (8817) 40000))⟩,
    ⟨369, true, ((mkRat (9283) 62500))⟩,
    ⟨13, true, ((mkRat (356063) 500000))⟩,
    ⟨47, true, ((mkRat (446281) 500000))⟩,
    ⟨78, true, ((mkRat (327161) 500000))⟩,
    ⟨168, true, ((mkRat (209147) 500000))⟩,
    ⟨178, true, ((mkRat (447513) 1000000))⟩,
    ⟨234, true, ((mkRat (268747) 500000))⟩,
    ⟨278, true, ((mkRat (8813) 20000))⟩,
    ⟨468, true, ((mkRat (70257) 200000))⟩,
    ⟨478, true, ((mkRat (170409) 500000))⟩,
    ⟨12, true, ((mkRat (1373) 5000))⟩,
    ⟨36, true, ((mkRat (99931) 500000))⟩,
    ⟨347, true, ((mkRat (24229) 125000))⟩,
    ⟨134, true, ((mkRat (225623) 1000000))⟩,
    ⟨147, true, ((mkRat (49539) 250000))⟩,
    ⟨349, true, ((mkRat (40843) 250000))⟩,
    ⟨347, true, ((mkRat (194087) 1000000))⟩,
    ⟨137, true, ((mkRat (201841) 1000000))⟩,
    ⟨689, true, ((mkRat (26257) 250000))⟩,
    ⟨789, true, ((mkRat (31003) 200000))⟩,
    ⟨179, true, ((mkRat (40037) 200000))⟩,
    ⟨167, true, ((mkRat (204221) 1000000))⟩,
    ⟨368, true, ((mkRat (232511) 1000000))⟩,
    ⟨19, true, ((mkRat (386853) 1000000))⟩,
    ⟨267, true, ((mkRat (114861) 1000000))⟩,
    ⟨68, true, ((mkRat (329047) 1000000))⟩,
    ⟨69, true, ((mkRat (28911) 100000))⟩,
    ⟨17, true, ((mkRat (716537) 1000000))⟩,
    ⟨18, true, ((mkRat (572853) 1000000))⟩,
    ⟨37, true, ((mkRat (193979) 1000000))⟩,
    ⟨49, true, ((mkRat (348987) 1000000))⟩,
    ⟨48, true, ((mkRat (534987) 1000000))⟩,
    ⟨78, true, ((mkRat (81891) 125000))⟩,
    ⟨79, true, ((mkRat (284507) 500000))⟩,
    ⟨168, true, ((mkRat (418453) 1000000))⟩,
    ⟨178, true, ((mkRat (2241) 5000))⟩,
    ⟨238, true, ((mkRat (57909) 125000))⟩,
    ⟨467, true, ((mkRat (269231) 1000000))⟩,
    ⟨469, true, ((mkRat (19239) 125000))⟩,
    ⟨678, true, ((mkRat (58459) 250000))⟩,
    ⟨679, true, ((mkRat (93763) 500000))⟩,
    ⟨689, true, ((mkRat (26291) 250000))⟩,
    ⟨789, true, ((mkRat (6209) 40000))⟩,
    ⟨68, false, ((mkRat (42537) 100000))⟩,
    ⟨346, false, ((mkRat (59073) 250000))⟩,
    ⟨236, true, ((mkRat (27583) 200000))⟩,
    ⟨46, true, ((mkRat (66421) 125000))⟩,
    ⟨16, true, ((mkRat (420907) 1000000))⟩,
    ⟨47, true, ((mkRat (893599) 1000000))⟩,
    ⟨78, true, ((mkRat (655883) 1000000))⟩,
    ⟨79, true, ((mkRat (142409) 250000))⟩,
    ⟨178, true, ((mkRat (44841) 100000))⟩,
    ⟨468, true, ((mkRat (88019) 250000))⟩,
    ⟨478, true, ((mkRat (13649) 40000))⟩,
    ⟨36, true, ((mkRat (100209) 500000))⟩,
    ⟨136, false, ((mkRat (33689) 200000))⟩,
    ⟨147, true, ((mkRat (49591) 250000))⟩,
    ⟨347, true, ((mkRat (48683) 250000))⟩,
    ⟨789, true, ((mkRat (155361) 1000000))⟩,
    ⟨89, false, ((mkRat (44777) 250000))⟩,
    ⟨179, true, ((mkRat (200523) 1000000))⟩,
    ⟨148, false, ((mkRat (104787) 500000))⟩,
    ⟨368, true, ((mkRat (116617) 500000))⟩,
    ⟨189, false, ((mkRat (26451) 200000))⟩,
    ⟨19, true, ((mkRat (38729) 100000))⟩,
    ⟨68, true, ((mkRat (329607) 1000000))⟩,
    ⟨268, false, ((mkRat (158829) 1000000))⟩,
    ⟨78, true, ((mkRat (656443) 1000000))⟩,
    ⟨178, true, ((mkRat (112221) 250000))⟩,
    ⟨467, true, ((mkRat (13491) 50000))⟩,
    ⟨678, true, ((mkRat (117179) 500000))⟩,
    ⟨149, false, ((mkRat (86393) 500000))⟩,
    ⟨479, false, ((mkRat (133659) 1000000))⟩,
    ⟨67, false, ((mkRat (158281) 1000000))⟩]
theorem ppmp_node_rmpppmmmpEndRecords_eq : ppmp_node_rmpppmmmpEndRecords = ppmp_node_rmpppmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpppmmmpEndArea0_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea1_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea2_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea3_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea4_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea5_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea6_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea7_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea8_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea9_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea10_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea11_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea12_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea13_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea14_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea15_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea16_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea17_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea18_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea19_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea20_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea21_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea22_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea23_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea24_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea25_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea26_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (312,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea27_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (324,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea28_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (336,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea29_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (348,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea30_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (360,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea31_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (372,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea32_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (384,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea33_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (396,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea34_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (408,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea35_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (420,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea36_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (432,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea37_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (444,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea38_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (456,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea39_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (468,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea40_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (480,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea41_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (492,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea42_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (504,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea43_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (516,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea44_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (528,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea45_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (540,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea46_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (552,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea47_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (564,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea48_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (576,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea49_checked :
    ppmp_node_rmpppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 ppmp_node_rmpppmmmpEndRecords (588,8) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmpEndArea_checked :
    ppmp_node_rmpppmmmpEnd.area.check .ppmp ppmp_node_rmpppmmmpEndInput ppmp_node_rmpppmmmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpppmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 8)] ppmp_node_rmpppmmmpEndRecords_eq (by decide +kernel) ppmp_node_rmpppmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmmmpEndArea0_checked, ppmp_node_rmpppmmmpEndArea1_checked, ppmp_node_rmpppmmmpEndArea2_checked, ppmp_node_rmpppmmmpEndArea3_checked, ppmp_node_rmpppmmmpEndArea4_checked, ppmp_node_rmpppmmmpEndArea5_checked, ppmp_node_rmpppmmmpEndArea6_checked, ppmp_node_rmpppmmmpEndArea7_checked, ppmp_node_rmpppmmmpEndArea8_checked, ppmp_node_rmpppmmmpEndArea9_checked, ppmp_node_rmpppmmmpEndArea10_checked, ppmp_node_rmpppmmmpEndArea11_checked, ppmp_node_rmpppmmmpEndArea12_checked, ppmp_node_rmpppmmmpEndArea13_checked, ppmp_node_rmpppmmmpEndArea14_checked, ppmp_node_rmpppmmmpEndArea15_checked, ppmp_node_rmpppmmmpEndArea16_checked, ppmp_node_rmpppmmmpEndArea17_checked, ppmp_node_rmpppmmmpEndArea18_checked, ppmp_node_rmpppmmmpEndArea19_checked, ppmp_node_rmpppmmmpEndArea20_checked, ppmp_node_rmpppmmmpEndArea21_checked, ppmp_node_rmpppmmmpEndArea22_checked, ppmp_node_rmpppmmmpEndArea23_checked, ppmp_node_rmpppmmmpEndArea24_checked, ppmp_node_rmpppmmmpEndArea25_checked, ppmp_node_rmpppmmmpEndArea26_checked, ppmp_node_rmpppmmmpEndArea27_checked, ppmp_node_rmpppmmmpEndArea28_checked, ppmp_node_rmpppmmmpEndArea29_checked, ppmp_node_rmpppmmmpEndArea30_checked, ppmp_node_rmpppmmmpEndArea31_checked, ppmp_node_rmpppmmmpEndArea32_checked, ppmp_node_rmpppmmmpEndArea33_checked, ppmp_node_rmpppmmmpEndArea34_checked, ppmp_node_rmpppmmmpEndArea35_checked, ppmp_node_rmpppmmmpEndArea36_checked, ppmp_node_rmpppmmmpEndArea37_checked, ppmp_node_rmpppmmmpEndArea38_checked, ppmp_node_rmpppmmmpEndArea39_checked, ppmp_node_rmpppmmmpEndArea40_checked, ppmp_node_rmpppmmmpEndArea41_checked, ppmp_node_rmpppmmmpEndArea42_checked, ppmp_node_rmpppmmmpEndArea43_checked, ppmp_node_rmpppmmmpEndArea44_checked, ppmp_node_rmpppmmmpEndArea45_checked, ppmp_node_rmpppmmmpEndArea46_checked, ppmp_node_rmpppmmmpEndArea47_checked, ppmp_node_rmpppmmmpEndArea48_checked, ppmp_node_rmpppmmmpEndArea49_checked]

theorem ppmp_node_rmpppmmmpEnd_checked : ppmp_node_rmpppmmmpEnd.check .ppmp ppmp_node_rmpppmmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply WeightedLeaf.check_of_parts ppmp_node_rmpppmmmpEndSigns_checked ppmp_node_rmpppmmmpEndArea_checked
  rw [← ppmp_node_rmpppmmmpEndRecords_eq]
  decide +kernel

def ppmp_node_rmpppmmmp : Branch :=
  .refine ppmp_node_rmpppmmmpStage0 (.refine ppmp_node_rmpppmmmpStage1 (.weighted ppmp_node_rmpppmmmpEnd))

theorem ppmp_node_rmpppmmmp_checked : ppmp_node_rmpppmmmp.check .ppmp [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))] (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmpppmmmpStage0.check .ppmp ppmp_node_rmpppmmmpStage0Input (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) && (ppmp_node_rmpppmmmpStage1.check .ppmp ppmp_node_rmpppmmmpStage1Input (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) && (ppmp_node_rmpppmmmpEnd.check .ppmp ppmp_node_rmpppmmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))))) = true
  rw [ppmp_node_rmpppmmmpStage0_checked, ppmp_node_rmpppmmmpStage1_checked, ppmp_node_rmpppmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
