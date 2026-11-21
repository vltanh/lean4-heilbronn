module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmpmm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmpppmpmmStage0 : Stage :=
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
    .support ⟨(6, 8, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (414839) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (6756482793) 20000000000))),
    (.floor (0, 1, 8) false, ((mkRat (205721563973) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (199483) 500000))),
    (.floor (0, 3, 4) true, ((mkRat (118469530919) 125000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (246417757039) 500000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (169287955257) 250000000000))),
    (.floor (0, 4, 9) false, ((mkRat (21895899871) 125000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (5387772597) 50000000000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 8) true, ((mkRat (47619915089) 500000000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (26977973973) 125000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (101266152207) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (24741688561) 25000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (1050018813) 2000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (94693299193) 100000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (20777262121) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (242963505639) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93745092693) 125000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (423446467153) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (163538216699) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (505143) 1000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (451544232699) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33576318791) 50000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (78615518873) 100000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (143871) 200000))),
    (.cap (3, 4, 8) false .box, ((mkRat (12847536429) 20000000000)))], #[⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 12, 7, 9, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (99593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 8⟩), [24, 16, 26, 15, 49], ⟨areaIndex (1, 2, 8), true, ((mkRat (303619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 7, 8⟩), [21, 28, 23, 26, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (115103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 6, 29, 4, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (72067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [30, 56, 32, 6, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (135547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [26, 1, 19, 5, 44], ⟨areaIndex (1, 2, 4), true, ((mkRat (234483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [30, 1, 19, 6, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (387181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [30, 1, 19, 6, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (27743) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [34, 1, 19, 10, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (286511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [25, 60, 33, 5, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (53031) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [57, 60, 34, 6, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (41749) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [57, 11, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (921) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 6, 8⟩), [25, 19, 33, 58, 51], ⟨areaIndex (1, 4, 6), true, ((mkRat (127013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [64, 19, 36, 59, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (21211) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [63, 3, 19, 8, 44], ⟨areaIndex (1, 3, 8), true, ((mkRat (274961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [26, 20, 36, 54, 48], ⟨areaIndex (2, 8, 9), true, ((mkRat (205469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [63, 20, 36, 67, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (125419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [55, 34, 26, 32, 52], ⟨areaIndex (2, 7, 8), true, ((mkRat (30093) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 4, 6, 7⟩), [70, 33, 27, 34, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (94427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 4, 7, 9⟩), [70, 36, 68, 34, 51], ⟨areaIndex (7, 8, 9), true, ((mkRat (99143) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 25, 18, 5, 53, 58, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (3687) 25000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [59, 27, 65, 55, 18, 26, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (13599) 100000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [34, 53, 14, 74, 60, 31, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (27527) 250000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [58, 75, 26, 18, 19, 22, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (68667) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 36, 6, 20, 1, 69, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (52887) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 72, 57, 77, 56, 36, 43], ⟨areaIndex (3, 8, 9), true, ((mkRat (69991) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [59, 39, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (818311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [63, 6, 44], ⟨areaIndex (0, 3, 8), true, ((mkRat (531787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [64, 6, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (23179) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 81, 77], ⟨areaIndex (0, 4, 8), true, ((mkRat (268169) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 71], ⟨areaIndex (0, 7, 8), true, ((mkRat (280427) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 66, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (58411) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [22, 25, 76], ⟨areaIndex (2, 3, 4), true, ((mkRat (161667) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [64, 78, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (348107) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 72], ⟨areaIndex (4, 7, 8), true, ((mkRat (285143) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [59], ⟨areaIndex (1, 2, 3), false, ((mkRat (612819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [79, 18, 53, 73, 6, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (154833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [79, 18, 53, 73, 10, 61, 57], ⟨areaIndex (4, 6, 7), true, ((mkRat (13467) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [39, 89, 62, 53, 83, 32, 87], ⟨areaIndex (6, 7, 8), true, ((mkRat (70829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [43, 90, 12, 62, 4, 85, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (115041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [44, 36, 77, 81, 80, 86], ⟨areaIndex (3, 8, 9), true, ((mkRat (82069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [44, 36, 77, 81, 83, 87], ⟨areaIndex (7, 8, 9), true, ((mkRat (115207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [88, 92, 18, 17, 84, 26, 86], ⟨areaIndex (4, 6, 8), true, ((mkRat (361559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 3, false⟩, [48, 36, 20, 66, 0, 6, 80], ⟨areaIndex (0, 3, 9), true, ((mkRat (276033) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [48, 36, 20, 66, 1, 44], ⟨areaIndex (0, 4, 9), false, ((mkRat (421883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 7, false⟩, [48, 36, 20, 66, 2, 10, 83], ⟨areaIndex (0, 7, 9), true, ((mkRat (373957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 4, true⟩, [51, 95, 27, 25, 5, 82], ⟨areaIndex (0, 4, 6), true, ((mkRat (53973) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [52, 36, 93, 64, 6, 82], ⟨areaIndex (0, 4, 9), true, ((mkRat (58333) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [52, 36, 93, 64, 59, 84], ⟨areaIndex (1, 4, 9), true, ((mkRat (21679) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 2, 0, 1, 4), false, ((mkRat (66) 125), (mkRat (203) 500), (mkRat (38) 125)), ⟨.seed (.cost (0, 2, 8) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.floor (0, 1, 2) false), ((mkRat (82753328237) 500000000000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 4, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 2, 8) true .box), ((mkRat (423446467153) 500000000000))⟩, ⟨.seed (.cost (1, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 2, 4) true .box), ((mkRat (601396607013) 1000000000000))⟩⟩) ⟨areaIndex (2, 4, 8), areaIndex (1, 4, 8), areaIndex (1, 2, 8), (mkRat (383161) 250000)⟩, [26, 48], ⟨areaIndex (1, 2, 8), true, ((mkRat (97907) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (118469530919) 125000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (242963505639) 250000000000))⟩, ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (114092103123) 250000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1156) 625)⟩, [6, 40], ⟨areaIndex (0, 4, 7), true, ((mkRat (135747) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 100, 77], ⟨areaIndex (0, 4, 8), true, ((mkRat (13447) 25000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 91], ⟨areaIndex (0, 7, 8), true, ((mkRat (163829) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 101, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (58879) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [64, 93, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (372263) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 36, 94], ⟨areaIndex (4, 7, 8), true, ((mkRat (301207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 12, 56, 99, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (130717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [25, 102, 27, 58, 51], ⟨areaIndex (1, 2, 6), true, ((mkRat (46801) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [59, 109, 18, 6, 79], ⟨areaIndex (3, 4, 6), true, ((mkRat (169559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 6, 57, 4, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (150027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [107, 112, 32, 6, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (7603) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [26, 1, 106, 5, 44], ⟨areaIndex (1, 2, 4), true, ((mkRat (242673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [107, 1, 106, 6, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (209101) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [108, 1, 106, 103, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (303787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [25, 104, 95, 5, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (16879) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [113, 104, 108, 6, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (377897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [113, 100, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (63601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [119, 106, 36, 115, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (2971) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [119, 77, 36, 96, 97], ⟨areaIndex (3, 8, 9), true, ((mkRat (185481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [35, 77, 36, 98, 97], ⟨areaIndex (7, 8, 9), true, ((mkRat (32267) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 25, 18, 5, 109, 114, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (79971) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 36, 6, 20, 1, 121, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (220087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [115, 39, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (78729) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [118, 6, 44], ⟨areaIndex (0, 3, 8), true, ((mkRat (143923) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [119, 6, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (243867) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [119, 6, 97], ⟨areaIndex (0, 3, 9), true, ((mkRat (26123) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 127, 124], ⟨areaIndex (0, 4, 8), true, ((mkRat (278477) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 120, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (7621) 25000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [92, 25, 111], ⟨areaIndex (2, 3, 4), true, ((mkRat (236) 625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [119, 121, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (405683) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 122], ⟨areaIndex (4, 7, 8), true, ((mkRat (78767) 250000))⟩⟩,
    ⟨.relation (.anchorQuad false), [115], ⟨areaIndex (1, 2, 3), false, ((mkRat (290899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [125, 18, 109, 123, 103, 116, 113], ⟨areaIndex (4, 6, 7), true, ((mkRat (119733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [43, 135, 12, 117, 4, 131, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (60117) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [44, 36, 124, 127, 126, 132], ⟨areaIndex (3, 8, 9), true, ((mkRat (190443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [44, 36, 124, 127, 105, 133], ⟨areaIndex (7, 8, 9), true, ((mkRat (133093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [134, 136, 18, 110, 130, 26, 132], ⟨areaIndex (4, 6, 8), true, ((mkRat (38327) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 4, true⟩, [51, 139, 27, 25, 5, 129], ⟨areaIndex (0, 4, 6), true, ((mkRat (71143) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [51, 139, 27, 25, 114, 102], ⟨areaIndex (1, 2, 6), true, ((mkRat (94661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [52, 36, 137, 119, 6, 129], ⟨areaIndex (0, 4, 9), true, ((mkRat (123749) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [52, 36, 137, 119, 115, 130], ⟨areaIndex (1, 4, 9), true, ((mkRat (30227) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 142, 124], ⟨areaIndex (0, 4, 8), true, ((mkRat (112117) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 143, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (76727) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [119, 137, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (82129) 200000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 36, 138], ⟨areaIndex (4, 7, 8), true, ((mkRat (319093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 12, 112, 140, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (134623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [115, 148, 18, 6, 125], ⟨areaIndex (3, 4, 6), true, ((mkRat (36693) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 6, 113, 4, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (76157) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [146, 150, 32, 6, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (159133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [26, 1, 145, 5, 44], ⟨areaIndex (1, 2, 4), true, ((mkRat (24933) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [146, 1, 145, 6, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (219387) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [147, 1, 145, 103, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (317329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [25, 144, 139, 5, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (285041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [151, 142, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (131219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [156, 144, 36, 6, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (125861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [156, 145, 36, 153, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (25243) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [32, 144, 147, 126, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (183563) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [147, 124, 36, 159, 44], ⟨areaIndex (7, 8, 9), true, ((mkRat (4349) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [156, 124, 36, 128, 97], ⟨areaIndex (3, 8, 9), true, ((mkRat (106209) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 25, 18, 5, 148, 152, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (2542) 15625))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 36, 6, 20, 1, 161, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (223917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [153, 39, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (383359) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [146, 6, 44], ⟨areaIndex (0, 3, 8), true, ((mkRat (15211) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [156, 6, 97], ⟨areaIndex (0, 3, 9), true, ((mkRat (164273) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 157, 163], ⟨areaIndex (0, 4, 8), true, ((mkRat (568639) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [26, 152, 48], ⟨areaIndex (1, 2, 8), true, ((mkRat (98357) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 158, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (62443) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [136, 25, 149], ⟨areaIndex (2, 3, 4), true, ((mkRat (396699) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [156, 161, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (436637) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 160], ⟨areaIndex (4, 7, 8), true, ((mkRat (20323) 62500))⟩⟩,
    ⟨.relation (.anchorQuad false), [153], ⟨areaIndex (1, 2, 3), false, ((mkRat (280613) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [164, 18, 148, 162, 103, 154, 151], ⟨areaIndex (4, 6, 7), true, ((mkRat (49987) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [43, 174, 12, 155, 4, 170, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (122061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [44, 36, 163, 157, 159, 172], ⟨areaIndex (7, 8, 9), true, ((mkRat (142611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [173, 175, 18, 141, 169, 26, 171], ⟨areaIndex (4, 6, 8), true, ((mkRat (198233) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 4, true⟩, [51, 177, 27, 25, 5, 167], ⟨areaIndex (0, 4, 6), true, ((mkRat (293401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [51, 177, 27, 25, 152, 168], ⟨areaIndex (1, 2, 6), true, ((mkRat (95813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [52, 36, 161, 156, 6, 167], ⟨areaIndex (0, 4, 9), true, ((mkRat (253367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [52, 36, 161, 156, 153, 169], ⟨areaIndex (1, 4, 9), true, ((mkRat (127299) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 180, 163], ⟨areaIndex (0, 4, 8), true, ((mkRat (142571) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 181, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (313299) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 36, 176], ⟨areaIndex (4, 7, 8), true, ((mkRat (328611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 12, 150, 178, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (136677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [153, 185, 18, 6, 164], ⟨areaIndex (3, 4, 6), true, ((mkRat (24147) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 6, 151, 4, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (153293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [171, 187, 32, 6, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (32753) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [26, 1, 183, 5, 44], ⟨areaIndex (1, 2, 4), true, ((mkRat (25273) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [171, 1, 183, 6, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (225037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [184, 1, 183, 103, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (162147) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [25, 182, 177, 5, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (146807) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [188, 180, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (33347) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [193, 182, 36, 6, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (255629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [193, 183, 36, 190, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (26043) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [32, 182, 184, 165, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (393813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [184, 163, 36, 196, 44], ⟨areaIndex (7, 8, 9), true, ((mkRat (146949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [193, 163, 36, 166, 97], ⟨areaIndex (3, 8, 9), true, ((mkRat (107823) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 25, 18, 5, 185, 189, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (82071) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 36, 6, 20, 1, 198, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (28047) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [190, 39, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (377709) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [193, 6, 97], ⟨areaIndex (0, 3, 9), true, ((mkRat (659261) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 194, 200], ⟨areaIndex (0, 4, 8), true, ((mkRat (114601) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [26, 189, 48], ⟨areaIndex (1, 2, 8), true, ((mkRat (99037) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 195, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (63243) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [175, 25, 186], ⟨areaIndex (2, 3, 4), true, ((mkRat (408237) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [193, 198, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (221017) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 197], ⟨areaIndex (4, 7, 8), true, ((mkRat (332949) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [190], ⟨areaIndex (1, 2, 3), false, ((mkRat (274963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [201, 18, 185, 199, 103, 191, 188], ⟨areaIndex (4, 6, 7), true, ((mkRat (256207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [43, 210, 12, 192, 4, 206, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (61583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [44, 36, 200, 194, 196, 208], ⟨areaIndex (7, 8, 9), true, ((mkRat (4639) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [209, 211, 18, 179, 205, 26, 207], ⟨areaIndex (4, 6, 8), true, ((mkRat (50253) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 4, true⟩, [51, 213, 27, 25, 5, 203], ⟨areaIndex (0, 4, 6), true, ((mkRat (37131) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [51, 213, 27, 25, 189, 204], ⟨areaIndex (1, 2, 6), true, ((mkRat (24173) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [52, 36, 198, 193, 6, 203], ⟨areaIndex (0, 4, 9), true, ((mkRat (128097) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [52, 36, 198, 193, 190, 205], ⟨areaIndex (1, 4, 9), true, ((mkRat (6541) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 216, 200], ⟨areaIndex (0, 4, 8), true, ((mkRat (57357) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 217, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (15841) 50000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 36, 212], ⟨areaIndex (4, 7, 8), true, ((mkRat (20903) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 12, 187, 214, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (34387) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [190, 221, 18, 6, 201], ⟨areaIndex (3, 4, 6), true, ((mkRat (198629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 6, 188, 4, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (30787) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [207, 223, 32, 6, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (82469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [26, 1, 219, 5, 44], ⟨areaIndex (1, 2, 4), true, ((mkRat (254603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [207, 1, 219, 6, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (455193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [220, 1, 219, 103, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (82051) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [25, 218, 213, 5, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (297121) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [224, 216, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (134173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [229, 218, 36, 6, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (64253) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [229, 219, 36, 226, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (66037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [229, 200, 36, 202, 97], ⟨areaIndex (3, 8, 9), true, ((mkRat (108343) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 25, 18, 5, 221, 225, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (82427) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 36, 6, 20, 1, 232, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (56131) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [226, 39, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (750299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [229, 6, 97], ⟨areaIndex (0, 3, 9), true, ((mkRat (330023) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 230, 234], ⟨areaIndex (0, 4, 8), true, ((mkRat (71817) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [26, 225, 48], ⟨areaIndex (1, 2, 8), true, ((mkRat (248529) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 231, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (159037) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [211, 25, 222], ⟨areaIndex (2, 3, 4), true, ((mkRat (82959) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [229, 232, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (443859) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [226], ⟨areaIndex (1, 2, 3), false, ((mkRat (544807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [235, 18, 221, 233, 103, 227, 224], ⟨areaIndex (4, 6, 7), true, ((mkRat (129277) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [43, 243, 12, 228, 4, 240, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (123793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [242, 244, 18, 215, 239, 26, 241], ⟨areaIndex (4, 6, 8), true, ((mkRat (404569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 4, true⟩, [51, 245, 27, 25, 5, 237], ⟨areaIndex (0, 4, 6), true, ((mkRat (298657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [51, 245, 27, 25, 225, 238], ⟨areaIndex (1, 2, 6), true, ((mkRat (12147) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [52, 36, 232, 229, 6, 237], ⟨areaIndex (0, 4, 9), true, ((mkRat (128607) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [52, 36, 232, 229, 226, 239], ⟨areaIndex (1, 4, 9), true, ((mkRat (8271) 62500))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (1, 3, 4) true), ((mkRat (3359585887) 31250000000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (7660055677) 12500000000))⟩, ⟨.seed (.cost (1, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (114092103123) 250000000000))⟩⟩) ⟨areaIndex (1, 3, 4), areaIndex (1, 3, 7), areaIndex (1, 4, 7), (mkRat (1156) 625)⟩, [226, 47], ⟨areaIndex (1, 4, 7), true, ((mkRat (2647) 8000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 248, 234], ⟨areaIndex (0, 4, 8), true, ((mkRat (287369) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 249, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (4974) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 12, 223, 246, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (137999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [226, 253, 18, 6, 235], ⟨areaIndex (3, 4, 6), true, ((mkRat (50299) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 6, 224, 4, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (154097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [241, 255, 32, 6, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (165311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [26, 1, 252, 5, 44], ⟨areaIndex (1, 2, 4), true, ((mkRat (255409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [241, 1, 252, 6, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (91467) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [25, 251, 245, 5, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (74671) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [256, 248, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (26889) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [260, 251, 36, 6, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (257499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [260, 252, 36, 258, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (33209) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [260, 234, 36, 236, 97], ⟨areaIndex (3, 8, 9), true, ((mkRat (217051) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 25, 18, 5, 253, 257, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (16519) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 36, 6, 20, 1, 263, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (3509) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [258, 39, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (748157) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [260, 6, 97], ⟨areaIndex (0, 3, 9), true, ((mkRat (330159) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 261, 265], ⟨areaIndex (0, 4, 8), true, ((mkRat (23003) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [26, 257, 48], ⟨areaIndex (1, 2, 8), true, ((mkRat (62233) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 262, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (79709) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [244, 25, 254], ⟨areaIndex (2, 3, 4), true, ((mkRat (417989) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [260, 263, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (27781) 62500))⟩⟩,
    ⟨.relation (.anchorQuad false), [258], ⟨areaIndex (1, 2, 3), false, ((mkRat (108533) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [266, 18, 253, 264, 103, 250, 256], ⟨areaIndex (4, 6, 7), true, ((mkRat (259671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [43, 274, 12, 259, 4, 271, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (124099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [273, 275, 18, 247, 270, 26, 272], ⟨areaIndex (4, 6, 8), true, ((mkRat (6338) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 4, true⟩, [51, 276, 27, 25, 5, 268], ⟨areaIndex (0, 4, 6), true, ((mkRat (299317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [51, 276, 27, 25, 257, 269], ⟨areaIndex (1, 2, 6), true, ((mkRat (19477) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [52, 36, 263, 260, 6, 268], ⟨areaIndex (0, 4, 9), true, ((mkRat (25757) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [52, 36, 263, 260, 258, 270], ⟨areaIndex (1, 4, 9), true, ((mkRat (6647) 50000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (1, 3, 4) true), ((mkRat (3359585887) 31250000000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (7660055677) 12500000000))⟩, ⟨.seed (.cost (1, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (114092103123) 250000000000))⟩⟩) ⟨areaIndex (1, 3, 4), areaIndex (1, 3, 7), areaIndex (1, 4, 7), (mkRat (1156) 625)⟩, [258, 47], ⟨areaIndex (1, 4, 7), true, ((mkRat (20777) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 279, 265], ⟨areaIndex (0, 4, 8), true, ((mkRat (287573) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 280, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (15947) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 12, 255, 277, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (138153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [258, 284, 18, 6, 266], ⟨areaIndex (3, 4, 6), true, ((mkRat (202261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 6, 256, 4, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (154149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [272, 286, 32, 6, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (165439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [26, 1, 283, 5, 44], ⟨areaIndex (1, 2, 4), true, ((mkRat (255731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [272, 1, 283, 6, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (458177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [25, 282, 276, 5, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (149663) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [287, 279, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (6727) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [291, 282, 36, 6, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (25767) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [291, 283, 36, 289, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (133131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [291, 265, 36, 267, 97], ⟨areaIndex (3, 8, 9), true, ((mkRat (108589) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 25, 18, 5, 284, 288, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (33063) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 36, 6, 20, 1, 294, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (112297) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [289, 39, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (149463) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [291, 6, 97], ⟨areaIndex (0, 3, 9), true, ((mkRat (660413) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 292, 296], ⟨areaIndex (0, 4, 8), true, ((mkRat (17977) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [26, 288, 48], ⟨areaIndex (1, 2, 8), true, ((mkRat (249093) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 293, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (319131) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [275, 25, 285], ⟨areaIndex (2, 3, 4), true, ((mkRat (2621) 6250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [291, 294, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (222359) 500000))⟩⟩,
    ⟨.relation (.anchorQuad false), [289], ⟨areaIndex (1, 2, 3), false, ((mkRat (541823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [297, 18, 284, 295, 103, 281, 287], ⟨areaIndex (4, 6, 7), true, ((mkRat (260187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [43, 305, 12, 290, 4, 302, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (12423) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [304, 306, 18, 278, 301, 26, 303], ⟨areaIndex (4, 6, 8), true, ((mkRat (406047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 4, true⟩, [51, 307, 27, 25, 5, 299], ⟨areaIndex (0, 4, 6), true, ((mkRat (299571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [51, 307, 27, 25, 288, 300], ⟨areaIndex (1, 2, 6), true, ((mkRat (24367) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [52, 36, 294, 291, 6, 299], ⟨areaIndex (0, 4, 9), true, ((mkRat (51539) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [52, 36, 294, 291, 289, 301], ⟨areaIndex (1, 4, 9), true, ((mkRat (133171) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (1, 3, 4) true), ((mkRat (3359585887) 31250000000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (7660055677) 12500000000))⟩, ⟨.seed (.cost (1, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (114092103123) 250000000000))⟩⟩) ⟨areaIndex (1, 3, 4), areaIndex (1, 3, 7), areaIndex (1, 4, 7), (mkRat (1156) 625)⟩, [289, 47], ⟨areaIndex (1, 4, 7), true, ((mkRat (83261) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 310, 296], ⟨areaIndex (0, 4, 8), true, ((mkRat (575289) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 311, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (319171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 12, 286, 308, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (138209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [289, 315, 18, 6, 297], ⟨areaIndex (3, 4, 6), true, ((mkRat (202679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 6, 287, 4, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (77083) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [303, 317, 32, 6, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (165483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [26, 1, 314, 5, 44], ⟨areaIndex (1, 2, 4), true, ((mkRat (255853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [303, 1, 314, 6, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (458497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [25, 313, 307, 5, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (11983) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [318, 310, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (134573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [322, 313, 36, 6, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (257729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [322, 314, 36, 320, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (66621) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [322, 296, 36, 298, 97], ⟨areaIndex (3, 8, 9), true, ((mkRat (217223) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 25, 18, 5, 315, 319, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (82681) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 36, 6, 20, 1, 325, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (1123) 5000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [320, 39, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (149399) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [322, 6, 97], ⟨areaIndex (0, 3, 9), true, ((mkRat (330223) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 323, 327], ⟨areaIndex (0, 4, 8), true, ((mkRat (575329) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [26, 319, 48], ⟨areaIndex (1, 2, 8), true, ((mkRat (124577) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 324, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (159621) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [306, 25, 316], ⟨areaIndex (2, 3, 4), true, ((mkRat (419909) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [322, 325, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (111199) 250000))⟩⟩,
    ⟨.relation (.anchorQuad false), [320], ⟨areaIndex (1, 2, 3), false, ((mkRat (541503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [328, 18, 315, 326, 103, 312, 318], ⟨areaIndex (4, 6, 7), true, ((mkRat (8137) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [43, 336, 12, 321, 4, 333, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (124283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [335, 337, 18, 309, 332, 26, 334], ⟨areaIndex (4, 6, 8), true, ((mkRat (406203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 4, true⟩, [51, 338, 27, 25, 5, 330], ⟨areaIndex (0, 4, 6), true, ((mkRat (149833) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [51, 338, 27, 25, 319, 331], ⟨areaIndex (1, 2, 6), true, ((mkRat (97499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [52, 36, 325, 322, 6, 330], ⟨areaIndex (0, 4, 9), true, ((mkRat (128869) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [52, 36, 325, 322, 320, 332], ⟨areaIndex (1, 4, 9), true, ((mkRat (133257) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (1, 3, 4) true), ((mkRat (3359585887) 31250000000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (7660055677) 12500000000))⟩, ⟨.seed (.cost (1, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (114092103123) 250000000000))⟩⟩) ⟨areaIndex (1, 3, 4), areaIndex (1, 3, 7), areaIndex (1, 4, 7), (mkRat (1156) 625)⟩, [320, 47], ⟨areaIndex (1, 4, 7), true, ((mkRat (333277) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 341, 327], ⟨areaIndex (0, 4, 8), true, ((mkRat (287669) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 342, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (319257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 12, 317, 339, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (13823) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [320, 346, 18, 6, 328], ⟨areaIndex (3, 4, 6), true, ((mkRat (101419) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 6, 318, 4, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (154173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [334, 348, 32, 6, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (165499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [26, 1, 345, 5, 44], ⟨areaIndex (1, 2, 4), true, ((mkRat (255899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [334, 1, 345, 6, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (91723) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [25, 344, 338, 5, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (299667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [349, 341, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (16823) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [353, 344, 36, 6, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (257749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [353, 345, 36, 351, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (133283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [353, 327, 36, 329, 97], ⟨areaIndex (3, 8, 9), true, ((mkRat (108619) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 25, 18, 5, 346, 350, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (165379) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 36, 6, 20, 1, 356, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (112301) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [351, 39, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (746877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [353, 6, 97], ⟨areaIndex (0, 3, 9), true, ((mkRat (660457) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 354, 358], ⟨areaIndex (0, 4, 8), true, ((mkRat (575351) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [36, 355, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (319283) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [337, 25, 347], ⟨areaIndex (2, 3, 4), true, ((mkRat (420121) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [353, 356, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (222411) 500000))⟩⟩,
    ⟨.relation (.anchorQuad false), [351], ⟨areaIndex (1, 2, 3), false, ((mkRat (108277) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [359, 18, 346, 357, 6, 351], ⟨areaIndex (3, 4, 6), true, ((mkRat (50723) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [359, 18, 346, 357, 103, 343, 349], ⟨areaIndex (4, 6, 7), true, ((mkRat (130229) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [43, 367, 12, 352, 4, 363, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (124303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [365, 368, 18, 340, 362, 26, 364], ⟨areaIndex (4, 6, 8), true, ((mkRat (406261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 4, true⟩, [51, 369, 27, 25, 5, 361], ⟨areaIndex (0, 4, 6), true, ((mkRat (299701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [52, 36, 356, 353, 6, 361], ⟨areaIndex (0, 4, 9), true, ((mkRat (32219) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [52, 36, 356, 353, 351, 362], ⟨areaIndex (1, 4, 9), true, ((mkRat (16661) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 371, 358], ⟨areaIndex (0, 4, 8), true, ((mkRat (287677) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [36, 372, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (39911) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [368, 25, 366], ⟨areaIndex (2, 3, 4), true, ((mkRat (84039) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 12, 348, 370, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (138237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [351, 376, 18, 6, 359], ⟨areaIndex (3, 4, 6), true, ((mkRat (12681) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 6, 349, 4, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (6167) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [364, 378, 32, 6, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (2586) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [364, 1, 374, 6, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (229329) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [379, 371, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (33647) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [381, 373, 36, 6, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (64439) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [381, 358, 36, 360, 97], ⟨areaIndex (3, 8, 9), true, ((mkRat (217243) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 36, 6, 20, 1, 383, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (224603) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [380, 39, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (373417) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [375, 38, 39], ⟨areaIndex (0, 2, 4), false, ((mkRat (154401) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [364, 6, 44], ⟨areaIndex (0, 3, 8), true, ((mkRat (642617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 382, 384], ⟨areaIndex (0, 4, 8), true, ((mkRat (575359) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [368, 25, 377], ⟨areaIndex (2, 3, 4), true, ((mkRat (420199) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 386 (0, 2, 4) true, [((mkRat (154401) 200000), []), (-1, [1])]⟩,
    ⟨.endpoint 387 (0, 3, 8) true, [((mkRat (-642617) 1000000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 385 (0, 1, 3) false, [((mkRat (373417) 500000), []), (-1, [0])]⟩,
    ⟨.endpoint 388 (0, 4, 8) false, [((mkRat (-575359) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 389 (2, 3, 4) true, [((mkRat (579801) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 26 (2, 4, 8) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩],
    [⟨0, 2, true, ((mkRat (107037) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (154401) 200000))⟩,
    ⟨2, 11, true, ((mkRat (695697) 1000000))⟩,
    ⟨3, 0, false, ((mkRat (373417) 500000))⟩,
    ⟨4, 10, true, ((mkRat (160633) 250000))⟩,
    ⟨5, 0, true, ((mkRat (103737) 250000))⟩,
    ⟨5, 3, true, ((mkRat (4981) 40000))⟩,
    ⟨6, 1, false, ((mkRat (143637) 200000))⟩],
    [((mkRat (103737) 250000), (mkRat (373417) 500000)), ((mkRat (199483) 500000), (mkRat (143637) 200000)), ((mkRat (107037) 1000000), (mkRat (116551) 500000)), ((mkRat (4981) 40000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (160633) 250000), (mkRat (815911) 1000000)), ((mkRat (695697) 1000000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]⟩⟩

def ppmp_node_rmpppmpmmEnd : CoordinateLeaf := ⟨ppmp_node_rmpppmpmmStage0, 7⟩

def ppmp_node_rmpppmpmmStage0Input : Box := [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]

def ppmp_node_rmpppmpmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmpppmpmmStage0SignData1 : List SignStep := (ppmp_node_rmpppmpmmStage0.signs.drop 0).take 8
def ppmp_node_rmpppmpmmStage0Facts1 : List SFact := ppmp_node_rmpppmpmmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmpmmStage0Facts0
theorem ppmp_node_rmpppmpmmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts0 ppmp_node_rmpppmpmmStage0SignData1 = some ppmp_node_rmpppmpmmStage0Facts1 := by
  decide +kernel

def ppmp_node_rmpppmpmmStage0SignData2 : List SignStep := (ppmp_node_rmpppmpmmStage0.signs.drop 8).take 8
def ppmp_node_rmpppmpmmStage0Facts2 : List SFact := ppmp_node_rmpppmpmmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmpmmStage0Facts1
theorem ppmp_node_rmpppmpmmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts1 ppmp_node_rmpppmpmmStage0SignData2 = some ppmp_node_rmpppmpmmStage0Facts2 := by
  decide +kernel

def ppmp_node_rmpppmpmmStage0SignData3 : List SignStep := (ppmp_node_rmpppmpmmStage0.signs.drop 16).take 5
def ppmp_node_rmpppmpmmStage0Facts3 : List SFact := ppmp_node_rmpppmpmmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmpmmStage0Facts2
theorem ppmp_node_rmpppmpmmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts2 ppmp_node_rmpppmpmmStage0SignData3 = some ppmp_node_rmpppmpmmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts0 ppmp_node_rmpppmpmmStage0.signs = some ppmp_node_rmpppmpmmStage0Facts3 := by
  let chunks := ppmp_node_rmpppmpmmStage0SignData1 ++ (ppmp_node_rmpppmpmmStage0SignData2 ++ (ppmp_node_rmpppmpmmStage0SignData3))
  have hSteps : chunks = ppmp_node_rmpppmpmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts0 steps = some ppmp_node_rmpppmpmmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmpppmpmmStage0Signs1_checked (replaySigns_compose ppmp_node_rmpppmpmmStage0Signs2_checked (ppmp_node_rmpppmpmmStage0Signs3_checked)))

theorem ppmp_node_rmpppmpmmStage0Seeds0_checked :
    (listSlice ppmp_node_rmpppmpmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Seeds1_checked :
    (listSlice ppmp_node_rmpppmpmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Seeds2_checked :
    (listSlice ppmp_node_rmpppmpmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Seeds3_checked :
    (listSlice ppmp_node_rmpppmpmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Seeds4_checked :
    (listSlice ppmp_node_rmpppmpmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Seeds5_checked :
    (listSlice ppmp_node_rmpppmpmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Seeds6_checked :
    (listSlice ppmp_node_rmpppmpmmStage0.area.seeds (48,5)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Seeds_checked : ppmp_node_rmpppmpmmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmpmmStage0Seeds0_checked, ppmp_node_rmpppmpmmStage0Seeds1_checked, ppmp_node_rmpppmpmmStage0Seeds2_checked, ppmp_node_rmpppmpmmStage0Seeds3_checked, ppmp_node_rmpppmpmmStage0Seeds4_checked, ppmp_node_rmpppmpmmStage0Seeds5_checked, ppmp_node_rmpppmpmmStage0Seeds6_checked]

def ppmp_node_rmpppmpmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (414839) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (6756482793) 20000000000))⟩,
    ⟨18, true, ((mkRat (205721563973) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (199483) 500000))⟩,
    ⟨34, true, ((mkRat (118469530919) 125000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (246417757039) 500000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (169287955257) 250000000000))⟩,
    ⟨49, true, ((mkRat (21895899871) 125000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (5387772597) 50000000000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (47619915089) 500000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (26977973973) 125000000000))⟩,
    ⟨23, false, ((mkRat (101266152207) 500000000000))⟩,
    ⟨34, false, ((mkRat (24741688561) 25000000000))⟩,
    ⟨37, false, ((mkRat (1050018813) 2000000000))⟩,
    ⟨38, false, ((mkRat (94693299193) 100000000000))⟩,
    ⟨39, false, ((mkRat (20777262121) 25000000000))⟩,
    ⟨47, false, ((mkRat (242963505639) 250000000000))⟩,
    ⟨48, false, ((mkRat (93745092693) 125000000000))⟩,
    ⟨128, false, ((mkRat (423446467153) 500000000000))⟩,
    ⟨134, false, ((mkRat (163538216699) 250000000000))⟩,
    ⟨137, false, ((mkRat (505143) 1000000))⟩,
    ⟨148, false, ((mkRat (451544232699) 1000000000000))⟩,
    ⟨234, false, ((mkRat (33576318791) 50000000000))⟩,
    ⟨247, false, ((mkRat (78615518873) 100000000000))⟩,
    ⟨248, false, ((mkRat (143871) 200000))⟩,
    ⟨348, false, ((mkRat (12847536429) 20000000000))⟩,
    ⟨36, true, ((mkRat (99593) 1000000))⟩,
    ⟨128, true, ((mkRat (303619) 1000000))⟩,
    ⟨238, true, ((mkRat (115103) 1000000))⟩,
    ⟨37, true, ((mkRat (72067) 500000))⟩,
    ⟨347, true, ((mkRat (135547) 1000000))⟩,
    ⟨124, true, ((mkRat (234483) 1000000))⟩,
    ⟨134, true, ((mkRat (387181) 1000000))⟩,
    ⟨48, true, ((mkRat (27743) 62500))⟩,
    ⟨147, true, ((mkRat (286511) 1000000))⟩,
    ⟨46, true, ((mkRat (53031) 250000))⟩,
    ⟨348, true, ((mkRat (41749) 125000))⟩,
    ⟨349, true, ((mkRat (921) 8000))⟩,
    ⟨146, true, ((mkRat (127013) 1000000))⟩,
    ⟨149, true, ((mkRat (21211) 200000))⟩,
    ⟨138, true, ((mkRat (274961) 1000000))⟩,
    ⟨289, true, ((mkRat (205469) 1000000))⟩,
    ⟨389, true, ((mkRat (125419) 1000000))⟩,
    ⟨278, true, ((mkRat (30093) 200000))⟩,
    ⟨678, true, ((mkRat (94427) 1000000))⟩,
    ⟨789, true, ((mkRat (99143) 1000000))⟩,
    ⟨16, true, ((mkRat (3687) 25000))⟩,
    ⟨346, true, ((mkRat (13599) 100000))⟩,
    ⟨368, true, ((mkRat (27527) 250000))⟩,
    ⟨346, true, ((mkRat (68667) 500000))⟩,
    ⟨89, true, ((mkRat (52887) 250000))⟩,
    ⟨389, true, ((mkRat (69991) 500000))⟩,
    ⟨13, false, ((mkRat (818311) 1000000))⟩,
    ⟨38, true, ((mkRat (531787) 1000000))⟩,
    ⟨49, true, ((mkRat (23179) 100000))⟩,
    ⟨48, true, ((mkRat (268169) 500000))⟩,
    ⟨78, true, ((mkRat (280427) 1000000))⟩,
    ⟨148, true, ((mkRat (58411) 200000))⟩,
    ⟨234, true, ((mkRat (161667) 500000))⟩,
    ⟨348, true, ((mkRat (348107) 1000000))⟩,
    ⟨478, true, ((mkRat (285143) 1000000))⟩,
    ⟨123, false, ((mkRat (612819) 1000000))⟩,
    ⟨346, true, ((mkRat (154833) 1000000))⟩,
    ⟨467, true, ((mkRat (13467) 62500))⟩,
    ⟨678, true, ((mkRat (70829) 500000))⟩,
    ⟨236, true, ((mkRat (115041) 1000000))⟩,
    ⟨389, true, ((mkRat (82069) 500000))⟩,
    ⟨789, true, ((mkRat (115207) 1000000))⟩,
    ⟨468, true, ((mkRat (361559) 1000000))⟩,
    ⟨39, true, ((mkRat (276033) 500000))⟩,
    ⟨49, false, ((mkRat (421883) 1000000))⟩,
    ⟨79, true, ((mkRat (373957) 1000000))⟩,
    ⟨46, true, ((mkRat (53973) 200000))⟩,
    ⟨49, true, ((mkRat (58333) 250000))⟩,
    ⟨149, true, ((mkRat (21679) 200000))⟩,
    ⟨128, true, ((mkRat (97907) 200000))⟩,
    ⟨47, true, ((mkRat (135747) 200000))⟩,
    ⟨48, true, ((mkRat (13447) 25000))⟩,
    ⟨78, true, ((mkRat (163829) 500000))⟩,
    ⟨148, true, ((mkRat (58879) 200000))⟩,
    ⟨348, true, ((mkRat (372263) 1000000))⟩,
    ⟨478, true, ((mkRat (301207) 1000000))⟩,
    ⟨36, true, ((mkRat (130717) 1000000))⟩,
    ⟨126, true, ((mkRat (46801) 500000))⟩,
    ⟨346, true, ((mkRat (169559) 1000000))⟩,
    ⟨37, true, ((mkRat (150027) 1000000))⟩,
    ⟨347, true, ((mkRat (7603) 50000))⟩,
    ⟨124, true, ((mkRat (242673) 1000000))⟩,
    ⟨134, true, ((mkRat (209101) 500000))⟩,
    ⟨147, true, ((mkRat (303787) 1000000))⟩,
    ⟨46, true, ((mkRat (16879) 62500))⟩,
    ⟨348, true, ((mkRat (377897) 1000000))⟩,
    ⟨349, true, ((mkRat (63601) 500000))⟩,
    ⟨149, true, ((mkRat (2971) 25000))⟩,
    ⟨389, true, ((mkRat (185481) 1000000))⟩,
    ⟨789, true, ((mkRat (32267) 250000))⟩,
    ⟨16, true, ((mkRat (79971) 500000))⟩,
    ⟨89, true, ((mkRat (220087) 1000000))⟩,
    ⟨13, false, ((mkRat (78729) 100000))⟩,
    ⟨38, true, ((mkRat (143923) 250000))⟩,
    ⟨49, true, ((mkRat (243867) 1000000))⟩,
    ⟨39, true, ((mkRat (26123) 40000))⟩,
    ⟨48, true, ((mkRat (278477) 500000))⟩,
    ⟨148, true, ((mkRat (7621) 25000))⟩,
    ⟨234, true, ((mkRat (236) 625))⟩,
    ⟨348, true, ((mkRat (405683) 1000000))⟩,
    ⟨478, true, ((mkRat (78767) 250000))⟩,
    ⟨123, false, ((mkRat (290899) 500000))⟩,
    ⟨467, true, ((mkRat (119733) 500000))⟩,
    ⟨236, true, ((mkRat (60117) 500000))⟩,
    ⟨389, true, ((mkRat (190443) 1000000))⟩,
    ⟨789, true, ((mkRat (133093) 1000000))⟩,
    ⟨468, true, ((mkRat (38327) 100000))⟩,
    ⟨46, true, ((mkRat (71143) 250000))⟩,
    ⟨126, true, ((mkRat (94661) 1000000))⟩,
    ⟨49, true, ((mkRat (123749) 500000))⟩,
    ⟨149, true, ((mkRat (30227) 250000))⟩,
    ⟨48, true, ((mkRat (112117) 200000))⟩,
    ⟨148, true, ((mkRat (76727) 250000))⟩,
    ⟨348, true, ((mkRat (82129) 200000))⟩,
    ⟨478, true, ((mkRat (319093) 1000000))⟩,
    ⟨36, true, ((mkRat (134623) 1000000))⟩,
    ⟨346, true, ((mkRat (36693) 200000))⟩,
    ⟨37, true, ((mkRat (76157) 500000))⟩,
    ⟨347, true, ((mkRat (159133) 1000000))⟩,
    ⟨124, true, ((mkRat (24933) 100000))⟩,
    ⟨134, true, ((mkRat (219387) 500000))⟩,
    ⟨147, true, ((mkRat (317329) 1000000))⟩,
    ⟨46, true, ((mkRat (285041) 1000000))⟩,
    ⟨349, true, ((mkRat (131219) 1000000))⟩,
    ⟨49, true, ((mkRat (125861) 500000))⟩,
    ⟨149, true, ((mkRat (25243) 200000))⟩,
    ⟨78, true, ((mkRat (183563) 500000))⟩,
    ⟨789, true, ((mkRat (4349) 31250))⟩,
    ⟨389, true, ((mkRat (106209) 500000))⟩,
    ⟨16, true, ((mkRat (2542) 15625))⟩,
    ⟨89, true, ((mkRat (223917) 1000000))⟩,
    ⟨13, false, ((mkRat (383359) 500000))⟩,
    ⟨38, true, ((mkRat (15211) 25000))⟩,
    ⟨39, true, ((mkRat (164273) 250000))⟩,
    ⟨48, true, ((mkRat (568639) 1000000))⟩,
    ⟨128, true, ((mkRat (98357) 200000))⟩,
    ⟨148, true, ((mkRat (62443) 200000))⟩,
    ⟨234, true, ((mkRat (396699) 1000000))⟩,
    ⟨348, true, ((mkRat (436637) 1000000))⟩,
    ⟨478, true, ((mkRat (20323) 62500))⟩,
    ⟨123, false, ((mkRat (280613) 500000))⟩,
    ⟨467, true, ((mkRat (49987) 200000))⟩,
    ⟨236, true, ((mkRat (122061) 1000000))⟩,
    ⟨789, true, ((mkRat (142611) 1000000))⟩,
    ⟨468, true, ((mkRat (198233) 500000))⟩,
    ⟨46, true, ((mkRat (293401) 1000000))⟩,
    ⟨126, true, ((mkRat (95813) 1000000))⟩,
    ⟨49, true, ((mkRat (253367) 1000000))⟩,
    ⟨149, true, ((mkRat (127299) 1000000))⟩,
    ⟨48, true, ((mkRat (142571) 250000))⟩,
    ⟨148, true, ((mkRat (313299) 1000000))⟩,
    ⟨478, true, ((mkRat (328611) 1000000))⟩,
    ⟨36, true, ((mkRat (136677) 1000000))⟩,
    ⟨346, true, ((mkRat (24147) 125000))⟩,
    ⟨37, true, ((mkRat (153293) 1000000))⟩,
    ⟨347, true, ((mkRat (32753) 200000))⟩,
    ⟨124, true, ((mkRat (25273) 100000))⟩,
    ⟨134, true, ((mkRat (225037) 500000))⟩,
    ⟨147, true, ((mkRat (162147) 500000))⟩,
    ⟨46, true, ((mkRat (146807) 500000))⟩,
    ⟨349, true, ((mkRat (33347) 250000))⟩,
    ⟨49, true, ((mkRat (255629) 1000000))⟩,
    ⟨149, true, ((mkRat (26043) 200000))⟩,
    ⟨78, true, ((mkRat (393813) 1000000))⟩,
    ⟨789, true, ((mkRat (146949) 1000000))⟩,
    ⟨389, true, ((mkRat (107823) 500000))⟩,
    ⟨16, true, ((mkRat (82071) 500000))⟩,
    ⟨89, true, ((mkRat (28047) 125000))⟩,
    ⟨13, false, ((mkRat (377709) 500000))⟩,
    ⟨39, true, ((mkRat (659261) 1000000))⟩,
    ⟨48, true, ((mkRat (114601) 200000))⟩,
    ⟨128, true, ((mkRat (99037) 200000))⟩,
    ⟨148, true, ((mkRat (63243) 200000))⟩,
    ⟨234, true, ((mkRat (408237) 1000000))⟩,
    ⟨348, true, ((mkRat (221017) 500000))⟩,
    ⟨478, true, ((mkRat (332949) 1000000))⟩,
    ⟨123, false, ((mkRat (274963) 500000))⟩,
    ⟨467, true, ((mkRat (256207) 1000000))⟩,
    ⟨236, true, ((mkRat (61583) 500000))⟩,
    ⟨789, true, ((mkRat (4639) 31250))⟩,
    ⟨468, true, ((mkRat (50253) 125000))⟩,
    ⟨46, true, ((mkRat (37131) 125000))⟩,
    ⟨126, true, ((mkRat (24173) 250000))⟩,
    ⟨49, true, ((mkRat (128097) 500000))⟩,
    ⟨149, true, ((mkRat (6541) 50000))⟩,
    ⟨48, true, ((mkRat (57357) 100000))⟩,
    ⟨148, true, ((mkRat (15841) 50000))⟩,
    ⟨478, true, ((mkRat (20903) 62500))⟩,
    ⟨36, true, ((mkRat (34387) 250000))⟩,
    ⟨346, true, ((mkRat (198629) 1000000))⟩,
    ⟨37, true, ((mkRat (30787) 200000))⟩,
    ⟨347, true, ((mkRat (82469) 500000))⟩,
    ⟨124, true, ((mkRat (254603) 1000000))⟩,
    ⟨134, true, ((mkRat (455193) 1000000))⟩,
    ⟨147, true, ((mkRat (82051) 250000))⟩,
    ⟨46, true, ((mkRat (297121) 1000000))⟩,
    ⟨349, true, ((mkRat (134173) 1000000))⟩,
    ⟨49, true, ((mkRat (64253) 250000))⟩,
    ⟨149, true, ((mkRat (66037) 500000))⟩,
    ⟨389, true, ((mkRat (108343) 500000))⟩,
    ⟨16, true, ((mkRat (82427) 500000))⟩,
    ⟨89, true, ((mkRat (56131) 250000))⟩,
    ⟨13, false, ((mkRat (750299) 1000000))⟩,
    ⟨39, true, ((mkRat (330023) 500000))⟩,
    ⟨48, true, ((mkRat (71817) 125000))⟩,
    ⟨128, true, ((mkRat (248529) 500000))⟩,
    ⟨148, true, ((mkRat (159037) 500000))⟩,
    ⟨234, true, ((mkRat (82959) 200000))⟩,
    ⟨348, true, ((mkRat (443859) 1000000))⟩,
    ⟨123, false, ((mkRat (544807) 1000000))⟩,
    ⟨467, true, ((mkRat (129277) 500000))⟩,
    ⟨236, true, ((mkRat (123793) 1000000))⟩,
    ⟨468, true, ((mkRat (404569) 1000000))⟩,
    ⟨46, true, ((mkRat (298657) 1000000))⟩,
    ⟨126, true, ((mkRat (12147) 125000))⟩,
    ⟨49, true, ((mkRat (128607) 500000))⟩,
    ⟨149, true, ((mkRat (8271) 62500))⟩,
    ⟨147, true, ((mkRat (2647) 8000))⟩,
    ⟨48, true, ((mkRat (287369) 500000))⟩,
    ⟨148, true, ((mkRat (4974) 15625))⟩,
    ⟨36, true, ((mkRat (137999) 1000000))⟩,
    ⟨346, true, ((mkRat (50299) 250000))⟩,
    ⟨37, true, ((mkRat (154097) 1000000))⟩,
    ⟨347, true, ((mkRat (165311) 1000000))⟩,
    ⟨124, true, ((mkRat (255409) 1000000))⟩,
    ⟨134, true, ((mkRat (91467) 200000))⟩,
    ⟨46, true, ((mkRat (74671) 250000))⟩,
    ⟨349, true, ((mkRat (26889) 200000))⟩,
    ⟨49, true, ((mkRat (257499) 1000000))⟩,
    ⟨149, true, ((mkRat (33209) 250000))⟩,
    ⟨389, true, ((mkRat (217051) 1000000))⟩,
    ⟨16, true, ((mkRat (16519) 100000))⟩,
    ⟨89, true, ((mkRat (3509) 15625))⟩,
    ⟨13, false, ((mkRat (748157) 1000000))⟩,
    ⟨39, true, ((mkRat (330159) 500000))⟩,
    ⟨48, true, ((mkRat (23003) 40000))⟩,
    ⟨128, true, ((mkRat (62233) 125000))⟩,
    ⟨148, true, ((mkRat (79709) 250000))⟩,
    ⟨234, true, ((mkRat (417989) 1000000))⟩,
    ⟨348, true, ((mkRat (27781) 62500))⟩,
    ⟨123, false, ((mkRat (108533) 200000))⟩,
    ⟨467, true, ((mkRat (259671) 1000000))⟩,
    ⟨236, true, ((mkRat (124099) 1000000))⟩,
    ⟨468, true, ((mkRat (6338) 15625))⟩,
    ⟨46, true, ((mkRat (299317) 1000000))⟩,
    ⟨126, true, ((mkRat (19477) 200000))⟩,
    ⟨49, true, ((mkRat (25757) 100000))⟩,
    ⟨149, true, ((mkRat (6647) 50000))⟩,
    ⟨147, true, ((mkRat (20777) 62500))⟩,
    ⟨48, true, ((mkRat (287573) 500000))⟩,
    ⟨148, true, ((mkRat (15947) 50000))⟩,
    ⟨36, true, ((mkRat (138153) 1000000))⟩,
    ⟨346, true, ((mkRat (202261) 1000000))⟩,
    ⟨37, true, ((mkRat (154149) 1000000))⟩,
    ⟨347, true, ((mkRat (165439) 1000000))⟩,
    ⟨124, true, ((mkRat (255731) 1000000))⟩,
    ⟨134, true, ((mkRat (458177) 1000000))⟩,
    ⟨46, true, ((mkRat (149663) 500000))⟩,
    ⟨349, true, ((mkRat (6727) 50000))⟩,
    ⟨49, true, ((mkRat (25767) 100000))⟩,
    ⟨149, true, ((mkRat (133131) 1000000))⟩,
    ⟨389, true, ((mkRat (108589) 500000))⟩,
    ⟨16, true, ((mkRat (33063) 200000))⟩,
    ⟨89, true, ((mkRat (112297) 500000))⟩,
    ⟨13, false, ((mkRat (149463) 200000))⟩,
    ⟨39, true, ((mkRat (660413) 1000000))⟩,
    ⟨48, true, ((mkRat (17977) 31250))⟩,
    ⟨128, true, ((mkRat (249093) 500000))⟩,
    ⟨148, true, ((mkRat (319131) 1000000))⟩,
    ⟨234, true, ((mkRat (2621) 6250))⟩,
    ⟨348, true, ((mkRat (222359) 500000))⟩,
    ⟨123, false, ((mkRat (541823) 1000000))⟩,
    ⟨467, true, ((mkRat (260187) 1000000))⟩,
    ⟨236, true, ((mkRat (12423) 100000))⟩,
    ⟨468, true, ((mkRat (406047) 1000000))⟩,
    ⟨46, true, ((mkRat (299571) 1000000))⟩,
    ⟨126, true, ((mkRat (24367) 250000))⟩,
    ⟨49, true, ((mkRat (51539) 200000))⟩,
    ⟨149, true, ((mkRat (133171) 1000000))⟩,
    ⟨147, true, ((mkRat (83261) 250000))⟩,
    ⟨48, true, ((mkRat (575289) 1000000))⟩,
    ⟨148, true, ((mkRat (319171) 1000000))⟩,
    ⟨36, true, ((mkRat (138209) 1000000))⟩,
    ⟨346, true, ((mkRat (202679) 1000000))⟩,
    ⟨37, true, ((mkRat (77083) 500000))⟩,
    ⟨347, true, ((mkRat (165483) 1000000))⟩,
    ⟨124, true, ((mkRat (255853) 1000000))⟩,
    ⟨134, true, ((mkRat (458497) 1000000))⟩,
    ⟨46, true, ((mkRat (11983) 40000))⟩,
    ⟨349, true, ((mkRat (134573) 1000000))⟩,
    ⟨49, true, ((mkRat (257729) 1000000))⟩,
    ⟨149, true, ((mkRat (66621) 500000))⟩,
    ⟨389, true, ((mkRat (217223) 1000000))⟩,
    ⟨16, true, ((mkRat (82681) 500000))⟩,
    ⟨89, true, ((mkRat (1123) 5000))⟩,
    ⟨13, false, ((mkRat (149399) 200000))⟩,
    ⟨39, true, ((mkRat (330223) 500000))⟩,
    ⟨48, true, ((mkRat (575329) 1000000))⟩,
    ⟨128, true, ((mkRat (124577) 250000))⟩,
    ⟨148, true, ((mkRat (159621) 500000))⟩,
    ⟨234, true, ((mkRat (419909) 1000000))⟩,
    ⟨348, true, ((mkRat (111199) 250000))⟩,
    ⟨123, false, ((mkRat (541503) 1000000))⟩,
    ⟨467, true, ((mkRat (8137) 31250))⟩,
    ⟨236, true, ((mkRat (124283) 1000000))⟩,
    ⟨468, true, ((mkRat (406203) 1000000))⟩,
    ⟨46, true, ((mkRat (149833) 500000))⟩,
    ⟨126, true, ((mkRat (97499) 1000000))⟩,
    ⟨49, true, ((mkRat (128869) 500000))⟩,
    ⟨149, true, ((mkRat (133257) 1000000))⟩,
    ⟨147, true, ((mkRat (333277) 1000000))⟩,
    ⟨48, true, ((mkRat (287669) 500000))⟩,
    ⟨148, true, ((mkRat (319257) 1000000))⟩,
    ⟨36, true, ((mkRat (13823) 100000))⟩,
    ⟨346, true, ((mkRat (101419) 500000))⟩,
    ⟨37, true, ((mkRat (154173) 1000000))⟩,
    ⟨347, true, ((mkRat (165499) 1000000))⟩,
    ⟨124, true, ((mkRat (255899) 1000000))⟩,
    ⟨134, true, ((mkRat (91723) 200000))⟩,
    ⟨46, true, ((mkRat (299667) 1000000))⟩,
    ⟨349, true, ((mkRat (16823) 125000))⟩,
    ⟨49, true, ((mkRat (257749) 1000000))⟩,
    ⟨149, true, ((mkRat (133283) 1000000))⟩,
    ⟨389, true, ((mkRat (108619) 500000))⟩,
    ⟨16, true, ((mkRat (165379) 1000000))⟩,
    ⟨89, true, ((mkRat (112301) 500000))⟩,
    ⟨13, false, ((mkRat (746877) 1000000))⟩,
    ⟨39, true, ((mkRat (660457) 1000000))⟩,
    ⟨48, true, ((mkRat (575351) 1000000))⟩,
    ⟨148, true, ((mkRat (319283) 1000000))⟩,
    ⟨234, true, ((mkRat (420121) 1000000))⟩,
    ⟨348, true, ((mkRat (222411) 500000))⟩,
    ⟨123, false, ((mkRat (108277) 200000))⟩,
    ⟨346, true, ((mkRat (50723) 250000))⟩,
    ⟨467, true, ((mkRat (130229) 500000))⟩,
    ⟨236, true, ((mkRat (124303) 1000000))⟩,
    ⟨468, true, ((mkRat (406261) 1000000))⟩,
    ⟨46, true, ((mkRat (299701) 1000000))⟩,
    ⟨49, true, ((mkRat (32219) 125000))⟩,
    ⟨149, true, ((mkRat (16661) 125000))⟩,
    ⟨48, true, ((mkRat (287677) 500000))⟩,
    ⟨148, true, ((mkRat (39911) 125000))⟩,
    ⟨234, true, ((mkRat (84039) 200000))⟩,
    ⟨36, true, ((mkRat (138237) 1000000))⟩,
    ⟨346, true, ((mkRat (12681) 62500))⟩,
    ⟨37, true, ((mkRat (6167) 40000))⟩,
    ⟨347, true, ((mkRat (2586) 15625))⟩,
    ⟨134, true, ((mkRat (229329) 500000))⟩,
    ⟨349, true, ((mkRat (33647) 250000))⟩,
    ⟨49, true, ((mkRat (64439) 250000))⟩,
    ⟨389, true, ((mkRat (217243) 1000000))⟩,
    ⟨89, true, ((mkRat (224603) 1000000))⟩,
    ⟨13, false, ((mkRat (373417) 500000))⟩,
    ⟨24, false, ((mkRat (154401) 200000))⟩,
    ⟨38, true, ((mkRat (642617) 1000000))⟩,
    ⟨48, true, ((mkRat (575359) 1000000))⟩,
    ⟨234, true, ((mkRat (420199) 1000000))⟩]
theorem ppmp_node_rmpppmpmmStage0Records_eq : ppmp_node_rmpppmpmmStage0Records = ppmp_node_rmpppmpmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpppmpmmStage0Area0_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area1_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area2_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area3_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area4_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area5_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area6_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area7_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area8_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area9_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area10_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area11_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area12_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area13_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area14_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area15_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area16_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area17_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area18_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area19_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area20_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area21_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area22_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area23_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area24_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area25_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area26_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (312,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area27_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (324,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area28_checked :
    ppmp_node_rmpppmpmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records (336,1) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Area_checked :
    ppmp_node_rmpppmpmmStage0.area.check .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpppmpmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 1)] ppmp_node_rmpppmpmmStage0Records_eq (by decide +kernel) ppmp_node_rmpppmpmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmpmmStage0Area0_checked, ppmp_node_rmpppmpmmStage0Area1_checked, ppmp_node_rmpppmpmmStage0Area2_checked, ppmp_node_rmpppmpmmStage0Area3_checked, ppmp_node_rmpppmpmmStage0Area4_checked, ppmp_node_rmpppmpmmStage0Area5_checked, ppmp_node_rmpppmpmmStage0Area6_checked, ppmp_node_rmpppmpmmStage0Area7_checked, ppmp_node_rmpppmpmmStage0Area8_checked, ppmp_node_rmpppmpmmStage0Area9_checked, ppmp_node_rmpppmpmmStage0Area10_checked, ppmp_node_rmpppmpmmStage0Area11_checked, ppmp_node_rmpppmpmmStage0Area12_checked, ppmp_node_rmpppmpmmStage0Area13_checked, ppmp_node_rmpppmpmmStage0Area14_checked, ppmp_node_rmpppmpmmStage0Area15_checked, ppmp_node_rmpppmpmmStage0Area16_checked, ppmp_node_rmpppmpmmStage0Area17_checked, ppmp_node_rmpppmpmmStage0Area18_checked, ppmp_node_rmpppmpmmStage0Area19_checked, ppmp_node_rmpppmpmmStage0Area20_checked, ppmp_node_rmpppmpmmStage0Area21_checked, ppmp_node_rmpppmpmmStage0Area22_checked, ppmp_node_rmpppmpmmStage0Area23_checked, ppmp_node_rmpppmpmmStage0Area24_checked, ppmp_node_rmpppmpmmStage0Area25_checked, ppmp_node_rmpppmpmmStage0Area26_checked, ppmp_node_rmpppmpmmStage0Area27_checked, ppmp_node_rmpppmpmmStage0Area28_checked]

theorem ppmp_node_rmpppmpmmStage0Factors0_checked :
    (listSlice ppmp_node_rmpppmpmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Factors_checked : ppmp_node_rmpppmpmmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmpmmStage0Factors0_checked]

def ppmp_node_rmpppmpmmStage0CutData1 : List Cut := (ppmp_node_rmpppmpmmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmpppmpmmStage0CutBox1 : Box := [((mkRat (414839) 1000000), (mkRat (373417) 500000)), ((mkRat (199483) 500000), (mkRat (154401) 200000)), ((mkRat (107037) 1000000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (160633) 250000), (mkRat (815911) 1000000)), ((mkRat (695697) 1000000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmpmmStage0Cut1_checked : fastRefineBox (ppmp_node_rmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0CutData1 = some ppmp_node_rmpppmpmmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmpppmpmmStage0CutData2 : List Cut := (ppmp_node_rmpppmpmmStage0.coordinate.updates.drop 5).take 3
def ppmp_node_rmpppmpmmStage0CutBox2 : Box := [((mkRat (103737) 250000), (mkRat (373417) 500000)), ((mkRat (199483) 500000), (mkRat (143637) 200000)), ((mkRat (107037) 1000000), (mkRat (116551) 500000)), ((mkRat (4981) 40000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (160633) 250000), (mkRat (815911) 1000000)), ((mkRat (695697) 1000000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmpmmStage0Cut2_checked : fastRefineBox (ppmp_node_rmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmpmmStage0CutBox1 ppmp_node_rmpppmpmmStage0CutData2 = some ppmp_node_rmpppmpmmStage0CutBox2 := by
  decide +kernel

theorem ppmp_node_rmpppmpmmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0.coordinate.updates = some ppmp_node_rmpppmpmmStage0.coordinate.final := by
  let chunks := ppmp_node_rmpppmpmmStage0CutData1 ++ (ppmp_node_rmpppmpmmStage0CutData2)
  have hUpdates : chunks = ppmp_node_rmpppmpmmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmpppmpmmStage0CutBox2 = ppmp_node_rmpppmpmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmpmmStage0Input updates = some ppmp_node_rmpppmpmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmpmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmpppmpmmStage0Cut1_checked (ppmp_node_rmpppmpmmStage0Cut2_checked)))

theorem ppmp_node_rmpppmpmmStage0Coordinate_checked :
    ppmp_node_rmpppmpmmStage0.coordinate.check .ppmp ppmp_node_rmpppmpmmStage0Input ppmp_node_rmpppmpmmStage0Facts3 ppmp_node_rmpppmpmmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmpppmpmmStage0Factors_checked ppmp_node_rmpppmpmmStage0Cuts_checked

theorem ppmp_node_rmpppmpmmStage0_checked : ppmp_node_rmpppmpmmStage0.check .ppmp ppmp_node_rmpppmpmmStage0Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmpppmpmmStage0Signs_checked ppmp_node_rmpppmpmmStage0Area_checked (ppmp_node_rmpppmpmmStage0Records_eq ▸ ppmp_node_rmpppmpmmStage0Coordinate_checked)

theorem ppmp_node_rmpppmpmmEnd_checked : ppmp_node_rmpppmpmmEnd.check .ppmp [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply CoordinateLeaf.check_of_parts ppmp_node_rmpppmpmmStage0_checked
  decide +kernel

def ppmp_node_rmpppmpmm : Branch :=
  .coordinateEnd ppmp_node_rmpppmpmmEnd

theorem ppmp_node_rmpppmpmm_checked : ppmp_node_rmpppmpmm.check .ppmp [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmpppmpmmEnd.check .ppmp [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmpppmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
