module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmpmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmpppmpmpEnd : AreaLeaf :=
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
    .support ⟨(6, 8, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (82753328237) 500000000000))),
    (.floor (0, 1, 3) false, ((mkRat (414839) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (205721563973) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (199483) 500000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 7) true, ((mkRat (58149095017) 500000000000))),
    (.floor (0, 2, 8) true, ((mkRat (68126037779) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (118469530919) 125000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (246417757039) 500000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (169287955257) 250000000000))),
    (.floor (0, 4, 9) false, ((mkRat (21895899871) 125000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (481483) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (26977973973) 125000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (481483) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (24741688561) 25000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (94693299193) 100000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (20777262121) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (242963505639) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93745092693) 125000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (163538216699) 250000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (451544232699) 1000000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (34289773137) 50000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33576318791) 50000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (59066034359) 100000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (78615518873) 100000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (143871) 200000))),
    (.cap (3, 4, 8) false .box, ((mkRat (12847536429) 20000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (101932747371) 200000000000)))], #[⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 10, 12, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (99593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 9, 30, 4, 51], ⟨areaIndex (0, 3, 7), true, ((mkRat (72067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 9, 32, 4, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (328571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [31, 58, 35, 9, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (135547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [26, 2, 20, 5, 47], ⟨areaIndex (1, 2, 4), true, ((mkRat (9151) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [31, 2, 20, 9, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (387181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [31, 2, 20, 9, 48], ⟨areaIndex (0, 4, 8), true, ((mkRat (27743) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [37, 2, 20, 13, 47], ⟨areaIndex (1, 4, 7), true, ((mkRat (286511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [60, 63, 37, 9, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (41749) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [60, 14, 38, 9, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (921) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 6, 8⟩), [25, 20, 36, 61, 54], ⟨areaIndex (1, 4, 6), true, ((mkRat (107053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [66, 20, 39, 62, 55], ⟨areaIndex (1, 4, 9), true, ((mkRat (21211) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [29, 64, 37, 17, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (40139) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [65, 3, 20, 11, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (274961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [65, 21, 39, 70, 49], ⟨areaIndex (3, 8, 9), true, ((mkRat (125419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [37, 21, 39, 69, 49], ⟨areaIndex (7, 8, 9), true, ((mkRat (98797) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [36, 4, 28, 9, 26, 57, 44], ⟨areaIndex (2, 4, 6), true, ((mkRat (5993) 40000))⟩⟩,
    ⟨.relation (.six 0 4 2 3 6 8), [22, 63, 34, 5, 28, 9, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (281933) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [62, 15, 67, 58, 18, 13, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (118813) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [65, 0, 63, 16, 11, 61, 43], ⟨areaIndex (1, 2, 8), true, ((mkRat (272133) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [74, 19, 15, 62, 13, 18, 40], ⟨areaIndex (4, 6, 7), true, ((mkRat (130017) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [1, 73, 18, 5, 57, 61, 51], ⟨areaIndex (0, 1, 6), true, ((mkRat (174951) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [33, 5, 15, 59, 58, 73, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (56767) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 73, 62, 6, 2, 22, 43], ⟨areaIndex (1, 2, 6), true, ((mkRat (4317) 40000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 28, 65, 6, 63, 22, 44], ⟨areaIndex (2, 4, 6), true, ((mkRat (169477) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [9, 29, 65, 7, 63, 23, 44], ⟨areaIndex (2, 4, 7), true, ((mkRat (363857) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 3 4 6 8), [75, 29, 36, 23, 65, 27, 53], ⟨areaIndex (3, 6, 8), true, ((mkRat (114681) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 6 7), [18, 29, 33, 76, 19, 28, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (101419) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [27, 65, 29, 75, 28, 60, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (11439) 100000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [17, 39, 29, 68, 76, 38, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (29471) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 36, 9, 28, 5, 83, 51], ⟨areaIndex (0, 6, 8), true, ((mkRat (59507) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 39, 9, 21, 2, 71, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (52887) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [5, 72, 82, 88, 7, 39, 46], ⟨areaIndex (2, 8, 9), true, ((mkRat (130889) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 72, 60, 88, 58, 39, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (27929) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [62, 43, 41], ⟨areaIndex (0, 1, 3), false, ((mkRat (818311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [65, 9, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (531787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [66, 9, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (23179) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [39, 93, 88], ⟨areaIndex (0, 4, 8), true, ((mkRat (268169) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 87, 85], ⟨areaIndex (0, 7, 8), true, ((mkRat (222709) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [27, 80, 84], ⟨areaIndex (1, 2, 7), true, ((mkRat (37793) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [39, 68, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (58411) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [22, 81, 75], ⟨areaIndex (2, 3, 4), true, ((mkRat (38129) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [22, 28, 83], ⟨areaIndex (2, 3, 8), true, ((mkRat (300681) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [81, 27, 77], ⟨areaIndex (2, 4, 7), true, ((mkRat (196247) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [86, 89, 39], ⟨areaIndex (2, 4, 8), true, ((mkRat (341773) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [27, 28, 85], ⟨areaIndex (2, 7, 8), true, ((mkRat (30039) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [66, 90, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (34777) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [38, 39, 72], ⟨areaIndex (4, 7, 8), true, ((mkRat (284797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [91, 18, 79, 78, 9, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (161429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [91, 18, 79, 78, 13, 64, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (54511) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [91, 18, 79, 78, 94, 97, 103], ⟨areaIndex (4, 6, 8), true, ((mkRat (331729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [91, 18, 79, 78, 93, 68, 66], ⟨areaIndex (4, 6, 9), true, ((mkRat (122283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [43, 105, 74, 79, 92, 103], ⟨areaIndex (3, 6, 8), true, ((mkRat (63319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [44, 109, 87, 79, 9, 94], ⟨areaIndex (0, 4, 6), true, ((mkRat (15127) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [46, 106, 15, 110, 9, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (135563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [46, 106, 15, 110, 4, 98, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (120587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [47, 39, 88, 93, 58, 60, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (55671) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [47, 39, 88, 93, 92, 103], ⟨areaIndex (3, 8, 9), true, ((mkRat (164043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 8, false⟩, [47, 39, 88, 93, 87, 107], ⟨areaIndex (6, 8, 9), true, ((mkRat (12309) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [47, 39, 88, 93, 95, 104], ⟨areaIndex (7, 8, 9), true, ((mkRat (135569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 2, false⟩, [49, 39, 21, 68, 0, 5, 8], ⟨areaIndex (0, 2, 9), true, ((mkRat (746) 3125))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 3, false⟩, [49, 39, 21, 68, 1, 9, 92], ⟨areaIndex (0, 3, 9), true, ((mkRat (276033) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [49, 39, 21, 68, 2, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (421883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 7, false⟩, [49, 39, 21, 68, 96, 100, 102], ⟨areaIndex (2, 7, 9), true, ((mkRat (159881) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 3, 8, false⟩, [51, 105, 81, 112, 99, 103], ⟨areaIndex (3, 6, 8), true, ((mkRat (13473) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 7, 8, false⟩, [51, 105, 81, 112, 102, 35, 104], ⟨areaIndex (6, 7, 8), true, ((mkRat (35459) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 7, 9, false⟩, [51, 105, 81, 112, 120, 113, 38], ⟨areaIndex (6, 7, 9), true, ((mkRat (7607) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [52, 121, 28, 112, 5, 9, 94], ⟨areaIndex (0, 4, 6), true, ((mkRat (256709) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 9, true⟩, [52, 121, 28, 112, 117, 118, 88], ⟨areaIndex (0, 6, 9), true, ((mkRat (848) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [55, 39, 114, 66, 9, 94], ⟨areaIndex (0, 4, 9), true, ((mkRat (58333) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [55, 39, 114, 66, 62, 97], ⟨areaIndex (1, 4, 9), true, ((mkRat (21679) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 4, true⟩, [56, 116, 39, 38, 100, 101], ⟨areaIndex (2, 4, 9), true, ((mkRat (4187) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [43, 111, 124], ⟨areaIndex (3, 4, 6), false, ((mkRat (340687) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [106, 124, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (412231) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [46, 124, 15], ⟨areaIndex (4, 6, 7), false, ((mkRat (365437) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [39, 126, 88], ⟨areaIndex (0, 4, 8), true, ((mkRat (13447) 25000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 87, 122], ⟨areaIndex (0, 7, 8), true, ((mkRat (508323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [15, 125, 123], ⟨areaIndex (0, 7, 9), true, ((mkRat (1033) 2000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [39, 127, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (58879) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [112, 81, 105], ⟨areaIndex (2, 3, 4), true, ((mkRat (451493) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [81, 27, 106], ⟨areaIndex (2, 4, 7), true, ((mkRat (480521) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [128, 89, 39], ⟨areaIndex (2, 4, 8), true, ((mkRat (357873) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [66, 114, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (46521) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [39, 108, 115], ⟨areaIndex (4, 6, 8), true, ((mkRat (338373) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [38, 39, 116], ⟨areaIndex (4, 7, 8), true, ((mkRat (321569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 130, 5, 58, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (6779) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 6, 7⟩), [5, 15, 142, 124, 46], ⟨areaIndex (0, 2, 6), true, ((mkRat (109803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 15, 58, 124, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (83419) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [62, 144, 18, 9, 91], ⟨areaIndex (3, 4, 6), true, ((mkRat (3733) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 9, 60, 4, 51], ⟨areaIndex (0, 3, 7), true, ((mkRat (150027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [139, 146, 35, 9, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (30409) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [147, 18, 33, 62, 129], ⟨areaIndex (1, 3, 7), true, ((mkRat (36799) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [138, 2, 135, 5, 47], ⟨areaIndex (1, 2, 4), true, ((mkRat (200991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [139, 2, 135, 9, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (41819) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [141, 2, 135, 130, 47], ⟨areaIndex (1, 4, 7), true, ((mkRat (90879) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 8⟩), [137, 132, 141, 5, 46], ⟨areaIndex (2, 4, 8), true, ((mkRat (198979) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [147, 124, 145, 130, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (23437) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [147, 132, 141, 9, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (79549) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [147, 126, 38, 9, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (63599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 132, 39, 130, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (24859) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 7, 8, 9⟩), [38, 135, 39, 151, 56], ⟨areaIndex (1, 4, 9), true, ((mkRat (120051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 7, 8, 9⟩), [137, 39, 152, 38, 56], ⟨areaIndex (2, 4, 9), true, ((mkRat (80149) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [145, 15, 33, 124, 131], ⟨areaIndex (0, 3, 6), true, ((mkRat (2227) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [155, 88, 39, 118, 119], ⟨areaIndex (3, 8, 9), true, ((mkRat (185479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [38, 88, 39, 134, 119], ⟨areaIndex (7, 8, 9), true, ((mkRat (160491) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [140, 4, 28, 9, 152, 159, 44], ⟨areaIndex (2, 4, 6), true, ((mkRat (100593) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [124, 148, 15, 150, 130, 18, 131], ⟨areaIndex (0, 1, 3), true, ((mkRat (130761) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [163, 162, 18, 5, 159, 149, 51], ⟨areaIndex (0, 1, 6), true, ((mkRat (132639) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [163, 162, 150, 143, 2, 112, 43], ⟨areaIndex (1, 2, 6), true, ((mkRat (164057) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [9, 28, 154, 143, 132, 112, 44], ⟨areaIndex (2, 4, 6), true, ((mkRat (103849) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [141, 159, 133, 145, 132, 33, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (208047) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 153, 136, 15, 5, 33, 43], ⟨areaIndex (2, 6, 7), true, ((mkRat (50971) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 140, 9, 28, 5, 167, 51], ⟨areaIndex (0, 6, 8), true, ((mkRat (301721) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 6), [145, 133, 124, 35, 159, 141, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (50501) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [163, 39, 9, 21, 2, 160, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (23547) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [5, 161, 137, 171, 142, 39, 46], ⟨areaIndex (2, 8, 9), true, ((mkRat (48821) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 161, 147, 171, 146, 39, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (207707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [150, 43, 41], ⟨areaIndex (0, 1, 3), false, ((mkRat (393651) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [151, 46, 41], ⟨areaIndex (0, 1, 7), false, ((mkRat (412081) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [167, 159, 169], ⟨areaIndex (0, 3, 8), true, ((mkRat (85991) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [153, 124, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (210197) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [39, 156, 171], ⟨areaIndex (0, 4, 8), true, ((mkRat (28853) 50000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [15, 169, 170], ⟨areaIndex (0, 7, 8), true, ((mkRat (23869) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [112, 165, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (94411) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [39, 157, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (306051) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [112, 166, 145], ⟨areaIndex (2, 3, 4), true, ((mkRat (102987) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [166, 168, 153], ⟨areaIndex (2, 4, 7), true, ((mkRat (54401) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [158, 172, 39], ⟨areaIndex (2, 4, 8), true, ((mkRat (224291) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [155, 173, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (85581) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [38, 39, 161], ⟨areaIndex (4, 7, 8), true, ((mkRat (346491) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [180], ⟨areaIndex (1, 3, 4), false, ((mkRat (155589) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [174, 18, 159, 164, 9, 150], ⟨areaIndex (3, 4, 6), true, ((mkRat (103293) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [174, 18, 159, 164, 177, 151, 147], ⟨areaIndex (4, 6, 7), true, ((mkRat (35157) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [174, 18, 159, 164, 178, 181, 185], ⟨areaIndex (4, 6, 8), true, ((mkRat (189561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [174, 18, 159, 164, 156, 157, 155], ⟨areaIndex (4, 6, 9), true, ((mkRat (68821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [43, 188, 124, 159, 176, 185], ⟨areaIndex (3, 6, 8), true, ((mkRat (220631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [43, 188, 124, 159, 179, 35, 186], ⟨areaIndex (6, 7, 8), true, ((mkRat (121891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [46, 189, 15, 124, 4, 182, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (2084) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [47, 39, 171, 156, 176, 185], ⟨areaIndex (3, 8, 9), true, ((mkRat (219659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 8, false⟩, [47, 39, 171, 156, 169, 190], ⟨areaIndex (6, 8, 9), true, ((mkRat (3129) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [47, 39, 171, 156, 179, 186], ⟨areaIndex (7, 8, 9), true, ((mkRat (182787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [52, 192, 28, 194, 5, 9, 178], ⟨areaIndex (0, 4, 6), true, ((mkRat (131397) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 3, 8, true⟩, [52, 192, 28, 194, 52], ⟨areaIndex (3, 6, 8), false, ((mkRat (72857) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 4, true⟩, [56, 197, 39, 38, 177, 178], ⟨areaIndex (0, 4, 9), true, ((mkRat (258719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 8, true⟩, [56, 197, 39, 38, 47, 179], ⟨areaIndex (0, 8, 9), false, ((mkRat (367379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 4, true⟩, [56, 197, 39, 38, 151, 181], ⟨areaIndex (1, 4, 9), true, ((mkRat (61089) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 4, true⟩, [56, 197, 39, 38, 183, 184], ⟨areaIndex (2, 4, 9), true, ((mkRat (181121) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [43, 159, 198], ⟨areaIndex (3, 4, 6), false, ((mkRat (1787) 6250))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [189, 198, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (224961) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [46, 198, 15], ⟨areaIndex (4, 6, 7), false, ((mkRat (353267) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [39, 200, 171], ⟨areaIndex (0, 4, 8), true, ((mkRat (587189) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [15, 169, 193], ⟨areaIndex (0, 7, 8), true, ((mkRat (638503) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [39, 202, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (154089) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [166, 168, 189], ⟨areaIndex (2, 4, 7), true, ((mkRat (36931) 62500))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [203, 172, 39], ⟨areaIndex (2, 4, 8), true, ((mkRat (93881) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [155, 195, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (439857) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [39, 191, 196], ⟨areaIndex (4, 6, 8), true, ((mkRat (96773) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [38, 39, 197], ⟨areaIndex (4, 7, 8), true, ((mkRat (368787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 208, 146, 207, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (178329) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 9, 147, 4, 51], ⟨areaIndex (0, 3, 7), true, ((mkRat (152311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 7, 8⟩), [212, 33, 188, 35, 199], ⟨areaIndex (3, 4, 7), true, ((mkRat (165033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [211, 2, 209, 5, 47], ⟨areaIndex (1, 2, 4), true, ((mkRat (111077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [212, 2, 209, 9, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (222001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 8⟩), [213, 2, 209, 198, 47], ⟨areaIndex (1, 4, 6), true, ((mkRat (263979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [214, 2, 209, 205, 47], ⟨areaIndex (1, 4, 7), true, ((mkRat (831) 2000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 8⟩), [210, 207, 214, 5, 46], ⟨areaIndex (2, 4, 8), true, ((mkRat (50841) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [217, 207, 214, 9, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (229677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [217, 200, 38, 9, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (134627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 207, 39, 205, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (271343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [188, 15, 33, 198, 206], ⟨areaIndex (0, 3, 6), true, ((mkRat (192749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 7⟩), [33, 220, 189, 18, 204], ⟨areaIndex (1, 6, 7), true, ((mkRat (88673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 6⟩), [217, 227, 33, 221, 206], ⟨areaIndex (1, 3, 7), true, ((mkRat (24029) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [223, 171, 39, 215, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (116341) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [214, 171, 39, 208, 47], ⟨areaIndex (7, 8, 9), true, ((mkRat (24371) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [213, 4, 28, 9, 222, 226, 44], ⟨areaIndex (2, 4, 6), true, ((mkRat (46917) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [198, 228, 15, 219, 205, 18, 174], ⟨areaIndex (4, 6, 7), true, ((mkRat (8971) 31250))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [198, 228, 15, 219, 205, 18, 206], ⟨areaIndex (0, 1, 3), true, ((mkRat (319889) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [233, 231, 18, 5, 226, 218, 51], ⟨areaIndex (0, 1, 6), true, ((mkRat (21407) 62500))⟩⟩,
    ⟨.relation (.six 3 6 0 1 4 7), [2, 33, 221, 226, 205, 18, 204], ⟨areaIndex (0, 1, 7), true, ((mkRat (603041) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 4 7), [2, 33, 221, 226, 205, 18, 175], ⟨areaIndex (3, 4, 6), true, ((mkRat (26151) 125000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [214, 226, 208, 236, 207, 33, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (13339) 50000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 213, 9, 28, 5, 237, 51], ⟨areaIndex (0, 6, 8), true, ((mkRat (171681) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [233, 39, 9, 21, 2, 229, 201], ⟨areaIndex (1, 3, 4), true, ((mkRat (460777) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [233, 39, 9, 21, 2, 229, 187], ⟨areaIndex (0, 8, 9), true, ((mkRat (135999) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 4 7), [2, 230, 205, 21, 235, 39, 201], ⟨areaIndex (1, 4, 7), true, ((mkRat (214901) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 230, 217, 240, 216, 39, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (250897) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [239, 43, 41], ⟨areaIndex (0, 1, 3), false, ((mkRat (148943) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [237, 226, 238], ⟨areaIndex (0, 3, 8), true, ((mkRat (802891) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [232, 198, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (45283) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [39, 225, 240], ⟨areaIndex (0, 4, 8), true, ((mkRat (636341) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [194, 231, 236], ⟨areaIndex (2, 3, 4), true, ((mkRat (577169) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [224, 242, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (119631) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [243, 18, 226, 234, 9, 239], ⟨areaIndex (3, 4, 6), true, ((mkRat (47523) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [243, 18, 226, 234, 245, 241, 217], ⟨areaIndex (4, 6, 7), true, ((mkRat (6521) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [43, 249, 198, 226, 244, 248], ⟨areaIndex (3, 6, 8), true, ((mkRat (17873) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [46, 250, 15, 198, 4, 247, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (139331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 8, true⟩, [46, 250, 15, 198, 44, 55, 35], ⟨areaIndex (3, 6, 8), false, ((mkRat (44423) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [47, 39, 240, 225, 244, 248], ⟨areaIndex (3, 8, 9), true, ((mkRat (68279) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [52, 251, 28, 252, 5, 9, 246], ⟨areaIndex (0, 4, 6), true, ((mkRat (541367) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [249, 226, 255], ⟨areaIndex (0, 3, 4), true, ((mkRat (971731) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [250, 255, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (960417) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [46, 255, 15], ⟨areaIndex (4, 6, 7), false, ((mkRat (21093) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [224, 254, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (500743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [239, 226, 18, 256, 243], ⟨areaIndex (3, 4, 6), true, ((mkRat (240609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 7, 8⟩), [259, 33, 260, 35, 253], ⟨areaIndex (3, 4, 7), true, ((mkRat (194003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [261, 255, 260, 257, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (16981) 50000))⟩⟩]⟩, .interval 262 258⟩

def ppmp_node_rmpppmpmpEndInput : Box := [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]

def ppmp_node_rmpppmpmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmpppmpmpEndSignData1 : List SignStep := (ppmp_node_rmpppmpmpEnd.signs.drop 0).take 8
def ppmp_node_rmpppmpmpEndFacts1 : List SFact := ppmp_node_rmpppmpmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmpmpEndFacts0
theorem ppmp_node_rmpppmpmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts0 ppmp_node_rmpppmpmpEndSignData1 = some ppmp_node_rmpppmpmpEndFacts1 := by
  decide +kernel

def ppmp_node_rmpppmpmpEndSignData2 : List SignStep := (ppmp_node_rmpppmpmpEnd.signs.drop 8).take 8
def ppmp_node_rmpppmpmpEndFacts2 : List SFact := ppmp_node_rmpppmpmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmpmpEndFacts1
theorem ppmp_node_rmpppmpmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts1 ppmp_node_rmpppmpmpEndSignData2 = some ppmp_node_rmpppmpmpEndFacts2 := by
  decide +kernel

def ppmp_node_rmpppmpmpEndSignData3 : List SignStep := (ppmp_node_rmpppmpmpEnd.signs.drop 16).take 6
def ppmp_node_rmpppmpmpEndFacts3 : List SFact := ppmp_node_rmpppmpmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmpmpEndFacts2
theorem ppmp_node_rmpppmpmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts2 ppmp_node_rmpppmpmpEndSignData3 = some ppmp_node_rmpppmpmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts0 ppmp_node_rmpppmpmpEnd.signs = some ppmp_node_rmpppmpmpEndFacts3 := by
  let chunks := ppmp_node_rmpppmpmpEndSignData1 ++ (ppmp_node_rmpppmpmpEndSignData2 ++ (ppmp_node_rmpppmpmpEndSignData3))
  have hSteps : chunks = ppmp_node_rmpppmpmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts0 steps = some ppmp_node_rmpppmpmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmpppmpmpEndSigns1_checked (replaySigns_compose ppmp_node_rmpppmpmpEndSigns2_checked (ppmp_node_rmpppmpmpEndSigns3_checked)))

theorem ppmp_node_rmpppmpmpEndSeeds0_checked :
    (listSlice ppmp_node_rmpppmpmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndSeeds1_checked :
    (listSlice ppmp_node_rmpppmpmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndSeeds2_checked :
    (listSlice ppmp_node_rmpppmpmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndSeeds3_checked :
    (listSlice ppmp_node_rmpppmpmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndSeeds4_checked :
    (listSlice ppmp_node_rmpppmpmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndSeeds5_checked :
    (listSlice ppmp_node_rmpppmpmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndSeeds6_checked :
    (listSlice ppmp_node_rmpppmpmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndSeeds7_checked :
    (listSlice ppmp_node_rmpppmpmpEnd.area.seeds (56,1)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndSeeds_checked : ppmp_node_rmpppmpmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmpmpEndSeeds0_checked, ppmp_node_rmpppmpmpEndSeeds1_checked, ppmp_node_rmpppmpmpEndSeeds2_checked, ppmp_node_rmpppmpmpEndSeeds3_checked, ppmp_node_rmpppmpmpEndSeeds4_checked, ppmp_node_rmpppmpmpEndSeeds5_checked, ppmp_node_rmpppmpmpEndSeeds6_checked, ppmp_node_rmpppmpmpEndSeeds7_checked]

def ppmp_node_rmpppmpmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (82753328237) 500000000000))⟩,
    ⟨13, true, ((mkRat (414839) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (205721563973) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (199483) 500000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (58149095017) 500000000000))⟩,
    ⟨28, true, ((mkRat (68126037779) 250000000000))⟩,
    ⟨34, true, ((mkRat (118469530919) 125000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (246417757039) 500000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (169287955257) 250000000000))⟩,
    ⟨49, true, ((mkRat (21895899871) 125000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨127, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (481483) 500000))⟩,
    ⟨14, false, ((mkRat (26977973973) 125000000000))⟩,
    ⟨17, false, ((mkRat (481483) 500000))⟩,
    ⟨34, false, ((mkRat (24741688561) 25000000000))⟩,
    ⟨38, false, ((mkRat (94693299193) 100000000000))⟩,
    ⟨39, false, ((mkRat (20777262121) 25000000000))⟩,
    ⟨47, false, ((mkRat (242963505639) 250000000000))⟩,
    ⟨48, false, ((mkRat (93745092693) 125000000000))⟩,
    ⟨134, false, ((mkRat (163538216699) 250000000000))⟩,
    ⟨148, false, ((mkRat (451544232699) 1000000000000))⟩,
    ⟨178, false, ((mkRat (34289773137) 50000000000))⟩,
    ⟨234, false, ((mkRat (33576318791) 50000000000))⟩,
    ⟨238, false, ((mkRat (59066034359) 100000000000))⟩,
    ⟨247, false, ((mkRat (78615518873) 100000000000))⟩,
    ⟨248, false, ((mkRat (143871) 200000))⟩,
    ⟨348, false, ((mkRat (12847536429) 20000000000))⟩,
    ⟨478, false, ((mkRat (101932747371) 200000000000))⟩,
    ⟨36, true, ((mkRat (99593) 1000000))⟩,
    ⟨37, true, ((mkRat (72067) 500000))⟩,
    ⟨234, true, ((mkRat (328571) 1000000))⟩,
    ⟨347, true, ((mkRat (135547) 1000000))⟩,
    ⟨124, true, ((mkRat (9151) 50000))⟩,
    ⟨134, true, ((mkRat (387181) 1000000))⟩,
    ⟨48, true, ((mkRat (27743) 62500))⟩,
    ⟨147, true, ((mkRat (286511) 1000000))⟩,
    ⟨348, true, ((mkRat (41749) 125000))⟩,
    ⟨349, true, ((mkRat (921) 8000))⟩,
    ⟨146, true, ((mkRat (107053) 1000000))⟩,
    ⟨149, true, ((mkRat (21211) 200000))⟩,
    ⟨178, true, ((mkRat (40139) 200000))⟩,
    ⟨138, true, ((mkRat (274961) 1000000))⟩,
    ⟨389, true, ((mkRat (125419) 1000000))⟩,
    ⟨789, true, ((mkRat (98797) 1000000))⟩,
    ⟨246, true, ((mkRat (5993) 40000))⟩,
    ⟨46, true, ((mkRat (281933) 1000000))⟩,
    ⟨346, true, ((mkRat (118813) 1000000))⟩,
    ⟨128, true, ((mkRat (272133) 1000000))⟩,
    ⟨467, true, ((mkRat (130017) 1000000))⟩,
    ⟨16, true, ((mkRat (174951) 1000000))⟩,
    ⟨36, true, ((mkRat (56767) 500000))⟩,
    ⟨126, true, ((mkRat (4317) 40000))⟩,
    ⟨246, true, ((mkRat (169477) 1000000))⟩,
    ⟨247, true, ((mkRat (363857) 1000000))⟩,
    ⟨368, true, ((mkRat (114681) 1000000))⟩,
    ⟨167, true, ((mkRat (101419) 1000000))⟩,
    ⟨678, true, ((mkRat (11439) 100000))⟩,
    ⟨249, true, ((mkRat (29471) 250000))⟩,
    ⟨68, true, ((mkRat (59507) 250000))⟩,
    ⟨89, true, ((mkRat (52887) 250000))⟩,
    ⟨289, true, ((mkRat (130889) 1000000))⟩,
    ⟨389, true, ((mkRat (27929) 200000))⟩,
    ⟨13, false, ((mkRat (818311) 1000000))⟩,
    ⟨38, true, ((mkRat (531787) 1000000))⟩,
    ⟨49, true, ((mkRat (23179) 100000))⟩,
    ⟨48, true, ((mkRat (268169) 500000))⟩,
    ⟨78, true, ((mkRat (222709) 500000))⟩,
    ⟨127, true, ((mkRat (37793) 125000))⟩,
    ⟨148, true, ((mkRat (58411) 200000))⟩,
    ⟨234, true, ((mkRat (38129) 100000))⟩,
    ⟨238, true, ((mkRat (300681) 1000000))⟩,
    ⟨247, true, ((mkRat (196247) 500000))⟩,
    ⟨248, true, ((mkRat (341773) 1000000))⟩,
    ⟨278, true, ((mkRat (30039) 100000))⟩,
    ⟨348, true, ((mkRat (34777) 100000))⟩,
    ⟨478, true, ((mkRat (284797) 1000000))⟩,
    ⟨346, true, ((mkRat (161429) 1000000))⟩,
    ⟨467, true, ((mkRat (54511) 250000))⟩,
    ⟨468, true, ((mkRat (331729) 1000000))⟩,
    ⟨469, true, ((mkRat (122283) 1000000))⟩,
    ⟨368, true, ((mkRat (63319) 500000))⟩,
    ⟨46, true, ((mkRat (15127) 50000))⟩,
    ⟨36, true, ((mkRat (135563) 1000000))⟩,
    ⟨236, true, ((mkRat (120587) 1000000))⟩,
    ⟨379, true, ((mkRat (55671) 500000))⟩,
    ⟨389, true, ((mkRat (164043) 1000000))⟩,
    ⟨689, true, ((mkRat (12309) 100000))⟩,
    ⟨789, true, ((mkRat (135569) 1000000))⟩,
    ⟨29, true, ((mkRat (746) 3125))⟩,
    ⟨39, true, ((mkRat (276033) 500000))⟩,
    ⟨49, false, ((mkRat (421883) 1000000))⟩,
    ⟨279, true, ((mkRat (159881) 500000))⟩,
    ⟨368, true, ((mkRat (13473) 100000))⟩,
    ⟨678, true, ((mkRat (35459) 200000))⟩,
    ⟨679, true, ((mkRat (7607) 50000))⟩,
    ⟨46, true, ((mkRat (256709) 500000))⟩,
    ⟨69, true, ((mkRat (848) 3125))⟩,
    ⟨49, true, ((mkRat (58333) 250000))⟩,
    ⟨149, true, ((mkRat (21679) 200000))⟩,
    ⟨249, true, ((mkRat (4187) 31250))⟩,
    ⟨346, false, ((mkRat (340687) 1000000))⟩,
    ⟨47, true, ((mkRat (412231) 500000))⟩,
    ⟨467, false, ((mkRat (365437) 1000000))⟩,
    ⟨48, true, ((mkRat (13447) 25000))⟩,
    ⟨78, true, ((mkRat (508323) 1000000))⟩,
    ⟨79, true, ((mkRat (1033) 2000))⟩,
    ⟨148, true, ((mkRat (58879) 200000))⟩,
    ⟨234, true, ((mkRat (451493) 1000000))⟩,
    ⟨247, true, ((mkRat (480521) 1000000))⟩,
    ⟨248, true, ((mkRat (357873) 1000000))⟩,
    ⟨348, true, ((mkRat (46521) 125000))⟩,
    ⟨468, true, ((mkRat (338373) 1000000))⟩,
    ⟨478, true, ((mkRat (321569) 1000000))⟩,
    ⟨27, true, ((mkRat (6779) 50000))⟩,
    ⟨26, true, ((mkRat (109803) 1000000))⟩,
    ⟨36, true, ((mkRat (83419) 500000))⟩,
    ⟨346, true, ((mkRat (3733) 20000))⟩,
    ⟨37, true, ((mkRat (150027) 1000000))⟩,
    ⟨347, true, ((mkRat (30409) 200000))⟩,
    ⟨137, true, ((mkRat (36799) 250000))⟩,
    ⟨124, true, ((mkRat (200991) 1000000))⟩,
    ⟨134, true, ((mkRat (41819) 100000))⟩,
    ⟨147, true, ((mkRat (90879) 250000))⟩,
    ⟨248, true, ((mkRat (198979) 500000))⟩,
    ⟨467, true, ((mkRat (23437) 100000))⟩,
    ⟨348, true, ((mkRat (79549) 200000))⟩,
    ⟨349, true, ((mkRat (63599) 500000))⟩,
    ⟨49, true, ((mkRat (24859) 100000))⟩,
    ⟨149, true, ((mkRat (120051) 1000000))⟩,
    ⟨249, true, ((mkRat (80149) 500000))⟩,
    ⟨36, true, ((mkRat (2227) 12500))⟩,
    ⟨389, true, ((mkRat (185479) 1000000))⟩,
    ⟨789, true, ((mkRat (160491) 1000000))⟩,
    ⟨246, true, ((mkRat (100593) 500000))⟩,
    ⟨13, true, ((mkRat (130761) 250000))⟩,
    ⟨16, true, ((mkRat (132639) 500000))⟩,
    ⟨126, true, ((mkRat (164057) 1000000))⟩,
    ⟨246, true, ((mkRat (103849) 500000))⟩,
    ⟨368, true, ((mkRat (208047) 1000000))⟩,
    ⟨267, true, ((mkRat (50971) 500000))⟩,
    ⟨68, true, ((mkRat (301721) 1000000))⟩,
    ⟨678, true, ((mkRat (50501) 250000))⟩,
    ⟨89, true, ((mkRat (23547) 100000))⟩,
    ⟨289, true, ((mkRat (48821) 250000))⟩,
    ⟨389, true, ((mkRat (207707) 1000000))⟩,
    ⟨13, false, ((mkRat (393651) 500000))⟩,
    ⟨17, false, ((mkRat (412081) 500000))⟩,
    ⟨38, true, ((mkRat (85991) 125000))⟩,
    ⟨47, true, ((mkRat (210197) 250000))⟩,
    ⟨48, true, ((mkRat (28853) 50000))⟩,
    ⟨78, true, ((mkRat (23869) 40000))⟩,
    ⟨123, true, ((mkRat (94411) 250000))⟩,
    ⟨148, true, ((mkRat (306051) 1000000))⟩,
    ⟨234, true, ((mkRat (102987) 200000))⟩,
    ⟨247, true, ((mkRat (54401) 100000))⟩,
    ⟨248, true, ((mkRat (224291) 500000))⟩,
    ⟨348, true, ((mkRat (85581) 200000))⟩,
    ⟨478, true, ((mkRat (346491) 1000000))⟩,
    ⟨134, false, ((mkRat (155589) 250000))⟩,
    ⟨346, true, ((mkRat (103293) 500000))⟩,
    ⟨467, true, ((mkRat (35157) 125000))⟩,
    ⟨468, true, ((mkRat (189561) 500000))⟩,
    ⟨469, true, ((mkRat (68821) 500000))⟩,
    ⟨368, true, ((mkRat (220631) 1000000))⟩,
    ⟨678, true, ((mkRat (121891) 500000))⟩,
    ⟨236, true, ((mkRat (2084) 15625))⟩,
    ⟨389, true, ((mkRat (219659) 1000000))⟩,
    ⟨689, true, ((mkRat (3129) 20000))⟩,
    ⟨789, true, ((mkRat (182787) 1000000))⟩,
    ⟨46, true, ((mkRat (131397) 250000))⟩,
    ⟨368, false, ((mkRat (72857) 200000))⟩,
    ⟨49, true, ((mkRat (258719) 1000000))⟩,
    ⟨89, false, ((mkRat (367379) 1000000))⟩,
    ⟨149, true, ((mkRat (61089) 500000))⟩,
    ⟨249, true, ((mkRat (181121) 1000000))⟩,
    ⟨346, false, ((mkRat (1787) 6250))⟩,
    ⟨47, true, ((mkRat (224961) 250000))⟩,
    ⟨467, false, ((mkRat (353267) 1000000))⟩,
    ⟨48, true, ((mkRat (587189) 1000000))⟩,
    ⟨78, true, ((mkRat (638503) 1000000))⟩,
    ⟨148, true, ((mkRat (154089) 500000))⟩,
    ⟨247, true, ((mkRat (36931) 62500))⟩,
    ⟨248, true, ((mkRat (93881) 200000))⟩,
    ⟨348, true, ((mkRat (439857) 1000000))⟩,
    ⟨468, true, ((mkRat (96773) 250000))⟩,
    ⟨478, true, ((mkRat (368787) 1000000))⟩,
    ⟨38, true, ((mkRat (178329) 250000))⟩,
    ⟨37, true, ((mkRat (152311) 1000000))⟩,
    ⟨347, true, ((mkRat (165033) 1000000))⟩,
    ⟨124, true, ((mkRat (111077) 500000))⟩,
    ⟨134, true, ((mkRat (222001) 500000))⟩,
    ⟨146, true, ((mkRat (263979) 1000000))⟩,
    ⟨147, true, ((mkRat (831) 2000))⟩,
    ⟨248, true, ((mkRat (50841) 100000))⟩,
    ⟨348, true, ((mkRat (229677) 500000))⟩,
    ⟨349, true, ((mkRat (134627) 1000000))⟩,
    ⟨49, true, ((mkRat (271343) 1000000))⟩,
    ⟨36, true, ((mkRat (192749) 1000000))⟩,
    ⟨167, true, ((mkRat (88673) 500000))⟩,
    ⟨137, true, ((mkRat (24029) 125000))⟩,
    ⟨389, true, ((mkRat (116341) 500000))⟩,
    ⟨789, true, ((mkRat (24371) 125000))⟩,
    ⟨246, true, ((mkRat (46917) 200000))⟩,
    ⟨467, true, ((mkRat (8971) 31250))⟩,
    ⟨13, true, ((mkRat (319889) 500000))⟩,
    ⟨16, true, ((mkRat (21407) 62500))⟩,
    ⟨17, true, ((mkRat (603041) 1000000))⟩,
    ⟨346, true, ((mkRat (26151) 125000))⟩,
    ⟨368, true, ((mkRat (13339) 50000))⟩,
    ⟨68, true, ((mkRat (171681) 500000))⟩,
    ⟨134, true, ((mkRat (460777) 1000000))⟩,
    ⟨89, true, ((mkRat (135999) 500000))⟩,
    ⟨147, true, ((mkRat (214901) 500000))⟩,
    ⟨389, true, ((mkRat (250897) 1000000))⟩,
    ⟨13, false, ((mkRat (148943) 200000))⟩,
    ⟨38, true, ((mkRat (802891) 1000000))⟩,
    ⟨47, true, ((mkRat (45283) 50000))⟩,
    ⟨48, true, ((mkRat (636341) 1000000))⟩,
    ⟨234, true, ((mkRat (577169) 1000000))⟩,
    ⟨348, true, ((mkRat (119631) 250000))⟩,
    ⟨346, true, ((mkRat (47523) 200000))⟩,
    ⟨467, true, ((mkRat (6521) 20000))⟩,
    ⟨368, true, ((mkRat (17873) 62500))⟩,
    ⟨236, true, ((mkRat (139331) 1000000))⟩,
    ⟨368, false, ((mkRat (44423) 125000))⟩,
    ⟨389, true, ((mkRat (68279) 250000))⟩,
    ⟨46, true, ((mkRat (541367) 1000000))⟩,
    ⟨34, true, ((mkRat (971731) 1000000))⟩,
    ⟨47, true, ((mkRat (960417) 1000000))⟩,
    ⟨467, false, ((mkRat (21093) 62500))⟩,
    ⟨348, true, ((mkRat (500743) 1000000))⟩,
    ⟨346, true, ((mkRat (240609) 1000000))⟩,
    ⟨347, true, ((mkRat (194003) 1000000))⟩,
    ⟨467, true, ((mkRat (16981) 50000))⟩]
theorem ppmp_node_rmpppmpmpEndRecords_eq : ppmp_node_rmpppmpmpEndRecords = ppmp_node_rmpppmpmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpppmpmpEndArea0_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea1_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea2_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea3_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea4_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea5_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea6_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea7_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea8_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea9_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea10_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea11_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea12_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea13_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea14_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea15_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea16_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea17_checked :
    ppmp_node_rmpppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 ppmp_node_rmpppmpmpEndRecords (204,2) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmpEndArea_checked :
    ppmp_node_rmpppmpmpEnd.area.check .ppmp ppmp_node_rmpppmpmpEndInput ppmp_node_rmpppmpmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpppmpmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 2)] ppmp_node_rmpppmpmpEndRecords_eq (by decide +kernel) ppmp_node_rmpppmpmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmpmpEndArea0_checked, ppmp_node_rmpppmpmpEndArea1_checked, ppmp_node_rmpppmpmpEndArea2_checked, ppmp_node_rmpppmpmpEndArea3_checked, ppmp_node_rmpppmpmpEndArea4_checked, ppmp_node_rmpppmpmpEndArea5_checked, ppmp_node_rmpppmpmpEndArea6_checked, ppmp_node_rmpppmpmpEndArea7_checked, ppmp_node_rmpppmpmpEndArea8_checked, ppmp_node_rmpppmpmpEndArea9_checked, ppmp_node_rmpppmpmpEndArea10_checked, ppmp_node_rmpppmpmpEndArea11_checked, ppmp_node_rmpppmpmpEndArea12_checked, ppmp_node_rmpppmpmpEndArea13_checked, ppmp_node_rmpppmpmpEndArea14_checked, ppmp_node_rmpppmpmpEndArea15_checked, ppmp_node_rmpppmpmpEndArea16_checked, ppmp_node_rmpppmpmpEndArea17_checked]

theorem ppmp_node_rmpppmpmpEnd_checked : ppmp_node_rmpppmpmpEnd.check .ppmp ppmp_node_rmpppmpmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmpppmpmpEndSigns_checked ppmp_node_rmpppmpmpEndArea_checked
  rw [← ppmp_node_rmpppmpmpEndRecords_eq]
  decide +kernel

def ppmp_node_rmpppmpmp : Branch :=
  .area ppmp_node_rmpppmpmpEnd

theorem ppmp_node_rmpppmpmp_checked : ppmp_node_rmpppmpmp.check .ppmp [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))] (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmpppmpmpEnd.check .ppmp ppmp_node_rmpppmpmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmpppmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
