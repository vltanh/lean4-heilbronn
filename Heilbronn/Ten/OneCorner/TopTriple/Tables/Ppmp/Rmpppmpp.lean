module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmpp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmpppmppEnd : WeightedLeaf :=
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
    .support ⟨(2, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(6, 8, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩], ⟨[(.floor (0, 1, 2) false, ((mkRat (82753328237) 500000000000))),
    (.floor (0, 1, 3) false, ((mkRat (414839) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (6756482793) 20000000000))),
    (.floor (0, 1, 8) false, ((mkRat (205721563973) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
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
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (20013587833) 100000000000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (26977973973) 125000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (101266152207) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (868857) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (24741688561) 25000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (1050018813) 2000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (94693299193) 100000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (20777262121) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (242963505639) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93745092693) 125000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (601396607013) 1000000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (423446467153) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (163538216699) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (505143) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (836322067219) 1000000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (451544232699) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33576318791) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (12847536429) 20000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (254639050299) 1000000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (101932747371) 200000000000)))], #[⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [8, 14, 9, 11, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (99593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 8, 27, 6, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (72067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [25, 10, 29, 6, 38], ⟨areaIndex (2, 3, 8), true, ((mkRat (51887) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [28, 54, 29, 8, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (135547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [28, 2, 21, 8, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (387181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [28, 2, 21, 8, 45], ⟨areaIndex (0, 4, 8), true, ((mkRat (27743) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [31, 2, 21, 12, 42], ⟨areaIndex (1, 4, 7), true, ((mkRat (286511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [56, 58, 31, 8, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (41749) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [56, 13, 32, 8, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (921) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [61, 21, 33, 57, 50], ⟨areaIndex (1, 4, 9), true, ((mkRat (21211) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [60, 5, 21, 10, 42], ⟨areaIndex (1, 3, 8), true, ((mkRat (274961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [31, 5, 21, 16, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (7213) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [60, 23, 33, 63, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (125419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [31, 23, 33, 64, 48], ⟨areaIndex (7, 8, 9), true, ((mkRat (47301) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [30, 0, 15, 18, 58, 19, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (133907) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 33, 8, 23, 2, 65, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (52887) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 66, 56, 68, 54, 33, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (67777) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [57, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (818311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [59, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (901167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [60, 8, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (531787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [61, 8, 40], ⟨areaIndex (0, 4, 9), true, ((mkRat (23179) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [33, 73, 68], ⟨areaIndex (0, 4, 8), true, ((mkRat (268169) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [33, 62, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (58411) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [61, 69, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (343679) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 66], ⟨areaIndex (4, 7, 8), true, ((mkRat (140301) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [70, 20, 53, 3, 8, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (154833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [70, 20, 53, 3, 12, 59, 56], ⟨areaIndex (4, 6, 7), true, ((mkRat (13467) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [70, 20, 53, 3, 74, 75, 76], ⟨areaIndex (4, 6, 8), true, ((mkRat (81421) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 3, false⟩, [71, 22, 14, 3, 6, 17, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (22439) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [36, 26, 67, 7, 72, 55, 76], ⟨areaIndex (3, 6, 8), true, ((mkRat (87633) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [37, 78, 67, 53, 16, 29, 77], ⟨areaIndex (6, 7, 8), true, ((mkRat (70489) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [39, 82, 15, 53, 8, 74], ⟨areaIndex (0, 4, 6), true, ((mkRat (149489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 82, 15, 53, 2, 57, 75], ⟨areaIndex (1, 4, 6), true, ((mkRat (142827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [41, 79, 14, 84, 8, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (3527) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [42, 33, 68, 73, 72, 76], ⟨areaIndex (3, 8, 9), true, ((mkRat (162889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 33, 68, 73, 16, 77], ⟨areaIndex (7, 8, 9), true, ((mkRat (113749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 3, false⟩, [48, 33, 23, 62, 1, 8, 72], ⟨areaIndex (0, 3, 9), true, ((mkRat (276033) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [48, 33, 23, 62, 2, 42], ⟨areaIndex (0, 4, 9), false, ((mkRat (421883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 7, false⟩, [48, 33, 23, 62, 4, 12, 16], ⟨areaIndex (0, 7, 9), true, ((mkRat (186559) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 33, 87, 61, 8, 74], ⟨areaIndex (0, 4, 9), true, ((mkRat (58333) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [50, 33, 87, 61, 57, 75], ⟨areaIndex (1, 4, 9), true, ((mkRat (21679) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 8, true⟩, [52, 88, 33, 32, 50, 29], ⟨areaIndex (3, 8, 9), false, ((mkRat (195487) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (118469530919) 125000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (242963505639) 250000000000))⟩, ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (114092103123) 250000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1156) 625)⟩, [8, 38], ⟨areaIndex (0, 4, 7), true, ((mkRat (135747) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [33, 92, 68], ⟨areaIndex (0, 4, 8), true, ((mkRat (13447) 25000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [14, 15, 83], ⟨areaIndex (0, 7, 8), true, ((mkRat (163489) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [81, 19, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (59639) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 19, 85], ⟨areaIndex (1, 2, 4), true, ((mkRat (328827) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [33, 93, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (58879) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [61, 87, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (185507) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 33, 88], ⟨areaIndex (4, 7, 8), true, ((mkRat (299749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [101, 1, 57, 72, 37], ⟨areaIndex (1, 3, 8), true, ((mkRat (72713) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 8, 56, 6, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (150027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [101, 104, 29, 8, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (75931) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [25, 103, 29, 98, 46], ⟨areaIndex (2, 3, 8), true, ((mkRat (60917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [101, 2, 100, 8, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (418047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [102, 2, 100, 95, 42], ⟨areaIndex (1, 4, 7), true, ((mkRat (151803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [105, 96, 102, 8, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (75273) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [105, 92, 32, 8, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (63577) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [110, 100, 33, 107, 50], ⟨areaIndex (1, 4, 9), true, ((mkRat (29699) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [110, 68, 33, 89, 90], ⟨areaIndex (3, 8, 9), true, ((mkRat (185457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [32, 68, 33, 91, 90], ⟨areaIndex (7, 8, 9), true, ((mkRat (128883) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [80, 0, 15, 99, 96, 19, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (158823) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [105, 3, 95, 20, 104, 85, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (99703) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 33, 8, 23, 2, 112, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (55021) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [98, 33, 24, 23, 99, 112, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (164071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [107, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (157489) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [108, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (110509) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [109, 8, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (7177) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [110, 8, 40], ⟨areaIndex (0, 4, 9), true, ((mkRat (243819) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [110, 8, 90], ⟨areaIndex (0, 3, 9), true, ((mkRat (653027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [33, 121, 116], ⟨areaIndex (0, 4, 8), true, ((mkRat (556903) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [33, 111, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (76199) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [110, 112, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (405611) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 113], ⟨areaIndex (4, 7, 8), true, ((mkRat (314883) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [107], ⟨areaIndex (1, 2, 3), false, ((mkRat (581953) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [99], ⟨areaIndex (2, 3, 4), false, ((mkRat (671173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [118, 20, 86, 3, 95, 108, 105], ⟨areaIndex (4, 6, 7), true, ((mkRat (58959) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [118, 20, 86, 3, 121, 111, 110], ⟨areaIndex (4, 6, 9), true, ((mkRat (33637) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 3, false⟩, [119, 115, 14, 3, 6, 98, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (22917) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [36, 26, 114, 7, 120, 106, 125], ⟨areaIndex (3, 6, 8), true, ((mkRat (12539) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [39, 132, 15, 86, 8, 123], ⟨areaIndex (0, 4, 6), true, ((mkRat (159457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 132, 15, 86, 2, 107, 124], ⟨areaIndex (1, 4, 6), true, ((mkRat (150167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [41, 129, 14, 133, 8, 104], ⟨areaIndex (0, 3, 6), true, ((mkRat (115309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [42, 33, 116, 121, 120, 125], ⟨areaIndex (3, 8, 9), true, ((mkRat (19023) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 33, 116, 121, 97, 126], ⟨areaIndex (7, 8, 9), true, ((mkRat (132953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 8, 9, false⟩, [127, 131, 20, 19, 23, 117, 136], ⟨areaIndex (6, 8, 9), true, ((mkRat (23979) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 3, false⟩, [48, 33, 23, 111, 98, 24, 106], ⟨areaIndex (2, 3, 9), true, ((mkRat (43571) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 33, 136, 110, 8, 123], ⟨areaIndex (0, 4, 9), true, ((mkRat (123723) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [50, 33, 136, 110, 107, 124], ⟨areaIndex (1, 4, 9), true, ((mkRat (60427) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [33, 140, 116], ⟨areaIndex (0, 4, 8), true, ((mkRat (56053) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [131, 19, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (60117) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 19, 134], ⟨areaIndex (1, 2, 4), true, ((mkRat (336167) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [33, 141, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (153427) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [110, 136, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (25649) 62500))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [33, 130, 138], ⟨areaIndex (4, 6, 8), true, ((mkRat (347443) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 33, 137], ⟨areaIndex (4, 7, 8), true, ((mkRat (318953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [146, 1, 107, 120, 37], ⟨areaIndex (1, 3, 8), true, ((mkRat (51819) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 8, 105, 6, 128], ⟨areaIndex (0, 3, 7), true, ((mkRat (76183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [139, 8, 110, 6, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (106489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [146, 150, 29, 8, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (159113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [25, 149, 29, 143, 46], ⟨areaIndex (2, 3, 8), true, ((mkRat (131661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [146, 2, 145, 8, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (219337) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [148, 2, 145, 95, 42], ⟨areaIndex (1, 4, 7), true, ((mkRat (317263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [152, 140, 32, 8, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (65603) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [156, 142, 33, 8, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (251699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [156, 145, 33, 154, 50], ⟨areaIndex (1, 4, 9), true, ((mkRat (15773) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [29, 142, 148, 120, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (45779) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [148, 116, 33, 159, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (27803) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [156, 116, 33, 122, 90], ⟨areaIndex (3, 8, 9), true, ((mkRat (212399) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [147, 0, 15, 144, 142, 19, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (166369) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [152, 3, 95, 20, 150, 134, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (25463) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 33, 8, 23, 2, 161, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (111957) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [143, 33, 151, 23, 144, 161, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (182163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [154, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (383409) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [155, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (174083) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [146, 8, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (608179) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [156, 8, 90], ⟨areaIndex (0, 3, 9), true, ((mkRat (657079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [33, 157, 164], ⟨areaIndex (0, 4, 8), true, ((mkRat (568613) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [33, 158, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (39023) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [156, 161, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (87321) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 160], ⟨areaIndex (4, 7, 8), true, ((mkRat (65003) 200000))⟩⟩,
    ⟨.relation (.anchorQuad false), [154], ⟨areaIndex (1, 2, 3), false, ((mkRat (280663) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [144], ⟨areaIndex (2, 3, 4), false, ((mkRat (663833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [166, 20, 135, 3, 95, 155, 152], ⟨areaIndex (4, 6, 7), true, ((mkRat (122957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [166, 20, 135, 3, 157, 158, 156], ⟨areaIndex (4, 6, 9), true, ((mkRat (28403) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 3, false⟩, [167, 163, 14, 3, 6, 143, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (115179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [36, 26, 162, 7, 168, 153, 172], ⟨areaIndex (3, 6, 8), true, ((mkRat (107653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 179, 15, 135, 2, 154, 171], ⟨areaIndex (1, 4, 6), true, ((mkRat (153639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [41, 176, 14, 162, 8, 150], ⟨areaIndex (0, 3, 6), true, ((mkRat (116777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 33, 164, 157, 159, 173], ⟨areaIndex (7, 8, 9), true, ((mkRat (71227) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 1, true⟩, [174, 178, 20, 19, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (96151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 8, 9, false⟩, [174, 178, 20, 19, 23, 165, 161], ⟨areaIndex (6, 8, 9), true, ((mkRat (63777) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 33, 161, 156, 8, 170], ⟨areaIndex (0, 4, 9), true, ((mkRat (5067) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [50, 33, 161, 156, 154, 171], ⟨areaIndex (1, 4, 9), true, ((mkRat (15909) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [33, 185, 164], ⟨areaIndex (0, 4, 8), true, ((mkRat (71283) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [178, 19, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (301179) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 19, 180], ⟨areaIndex (1, 2, 4), true, ((mkRat (339639) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [33, 186, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (39159) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [33, 177, 184], ⟨areaIndex (4, 6, 8), true, ((mkRat (362569) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 33, 182], ⟨areaIndex (4, 7, 8), true, ((mkRat (164227) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [172, 1, 154, 168, 37], ⟨areaIndex (1, 3, 8), true, ((mkRat (452589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 8, 152, 6, 175], ⟨areaIndex (0, 3, 7), true, ((mkRat (155067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [172, 194, 29, 8, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (82289) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 8⟩), [153, 154, 172, 188, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (226291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [25, 193, 29, 188, 46], ⟨areaIndex (2, 3, 8), true, ((mkRat (138773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [172, 2, 190, 8, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (112509) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [192, 2, 190, 95, 42], ⟨areaIndex (1, 4, 7), true, ((mkRat (1297) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [195, 185, 32, 8, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (133597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [200, 187, 33, 8, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (25581) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [200, 190, 33, 198, 50], ⟨areaIndex (1, 4, 9), true, ((mkRat (26061) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [29, 187, 192, 168, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (49191) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [192, 164, 33, 203, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (29373) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [200, 164, 33, 169, 90], ⟨areaIndex (3, 8, 9), true, ((mkRat (215753) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [191, 0, 15, 189, 187, 19, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (6831) 40000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [195, 183, 95, 20, 194, 180, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (103843) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 33, 8, 23, 2, 205, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (224391) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [188, 33, 196, 23, 189, 205, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (187009) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [198, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (11804) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [199, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (215857) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [172, 8, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (793) 1250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [200, 8, 90], ⟨areaIndex (0, 3, 9), true, ((mkRat (65947) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [33, 201, 208], ⟨areaIndex (0, 4, 8), true, ((mkRat (573201) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [33, 202, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (63261) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [200, 205, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (8847) 20000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 204], ⟨areaIndex (4, 7, 8), true, ((mkRat (66573) 200000))⟩⟩,
    ⟨.relation (.anchorQuad false), [198], ⟨areaIndex (1, 2, 3), false, ((mkRat (137491) 250000))⟩⟩,
    ⟨.relation (.anchorQuad true), [189], ⟨areaIndex (2, 3, 4), false, ((mkRat (660361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [210, 20, 181, 183, 95, 199, 195], ⟨areaIndex (4, 6, 7), true, ((mkRat (126277) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [210, 20, 181, 183, 201, 202, 200], ⟨areaIndex (4, 6, 9), true, ((mkRat (73087) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 3, false⟩, [211, 207, 14, 183, 6, 188, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (115423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [36, 26, 206, 7, 212, 197, 216], ⟨areaIndex (3, 6, 8), true, ((mkRat (224317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 223, 15, 181, 2, 198, 215], ⟨areaIndex (1, 4, 6), true, ((mkRat (155603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [41, 220, 14, 206, 8, 194], ⟨areaIndex (0, 3, 6), true, ((mkRat (58971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 33, 208, 201, 203, 217], ⟨areaIndex (7, 8, 9), true, ((mkRat (74197) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 1, true⟩, [218, 222, 20, 19, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (98137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 8, 9, false⟩, [218, 222, 20, 19, 23, 209, 205], ⟨areaIndex (6, 8, 9), true, ((mkRat (64827) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [43, 26, 224, 19, 193, 197, 216], ⟨areaIndex (3, 6, 8), true, ((mkRat (117123) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 33, 205, 200, 8, 214], ⟨areaIndex (0, 4, 9), true, ((mkRat (256421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [50, 33, 205, 200, 198, 215], ⟨areaIndex (1, 4, 9), true, ((mkRat (16367) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [33, 230, 208], ⟨areaIndex (0, 4, 8), true, ((mkRat (143453) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [222, 19, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (301423) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 19, 224], ⟨areaIndex (1, 2, 4), true, ((mkRat (341603) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [33, 231, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (39617) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [33, 221, 228], ⟨areaIndex (4, 6, 8), true, ((mkRat (92207) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 33, 226], ⟨areaIndex (4, 7, 8), true, ((mkRat (167197) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [216, 1, 198, 212, 37], ⟨areaIndex (1, 3, 8), true, ((mkRat (473903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 8, 195, 6, 219], ⟨areaIndex (0, 3, 7), true, ((mkRat (39163) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [216, 239, 29, 8, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (166259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 8⟩), [197, 198, 216, 233, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (46821) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [25, 238, 29, 233, 46], ⟨areaIndex (2, 3, 8), true, ((mkRat (71371) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [216, 2, 235, 8, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (455379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [237, 2, 235, 95, 42], ⟨areaIndex (1, 4, 7), true, ((mkRat (164151) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [240, 230, 32, 8, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (841) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [245, 232, 33, 8, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (4022) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [245, 235, 33, 243, 50], ⟨areaIndex (1, 4, 9), true, ((mkRat (33079) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [29, 232, 237, 212, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (82663) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [237, 208, 33, 248, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (30261) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [245, 208, 33, 213, 90], ⟨areaIndex (3, 8, 9), true, ((mkRat (216943) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [236, 0, 15, 234, 232, 19, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (172603) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [240, 227, 95, 20, 239, 224, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (104897) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 33, 8, 23, 2, 250, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (2807) 12500))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [233, 33, 241, 23, 234, 250, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (11839) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [243, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (750113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [244, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (53711) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [216, 8, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (128029) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [245, 8, 90], ⟨areaIndex (0, 3, 9), true, ((mkRat (660433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [33, 246, 253], ⟨areaIndex (0, 4, 8), true, ((mkRat (71871) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [33, 247, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (79579) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [245, 250, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (444503) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 249], ⟨areaIndex (4, 7, 8), true, ((mkRat (67461) 200000))⟩⟩,
    ⟨.relation (.anchorQuad false), [243], ⟨areaIndex (1, 2, 3), false, ((mkRat (544621) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [234], ⟨areaIndex (2, 3, 4), false, ((mkRat (658397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [255, 20, 225, 227, 95, 244, 240], ⟨areaIndex (4, 6, 7), true, ((mkRat (127637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [255, 20, 225, 227, 246, 247, 245], ⟨areaIndex (4, 6, 9), true, ((mkRat (74059) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 3, false⟩, [256, 252, 14, 227, 6, 233, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (23111) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 229, 15, 225, 2, 243, 260], ⟨areaIndex (1, 4, 6), true, ((mkRat (156653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [41, 265, 14, 251, 8, 239], ⟨areaIndex (0, 3, 6), true, ((mkRat (23703) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 33, 253, 246, 248, 262], ⟨areaIndex (7, 8, 9), true, ((mkRat (38063) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 1, true⟩, [263, 267, 20, 19, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (991) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 8, 9, false⟩, [263, 267, 20, 19, 23, 254, 250], ⟨areaIndex (6, 8, 9), true, ((mkRat (13063) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [43, 26, 268, 19, 238, 242, 261], ⟨areaIndex (3, 6, 8), true, ((mkRat (240617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 33, 250, 245, 8, 259], ⟨areaIndex (0, 4, 9), true, ((mkRat (5153) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [50, 33, 250, 245, 243, 260], ⟨areaIndex (1, 4, 9), true, ((mkRat (26521) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (1, 3, 4) true), ((mkRat (3359585887) 31250000000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (7660055677) 12500000000))⟩, ⟨.seed (.cost (1, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (114092103123) 250000000000))⟩⟩) ⟨areaIndex (1, 3, 4), areaIndex (1, 3, 7), areaIndex (1, 4, 7), (mkRat (1156) 625)⟩, [243, 46], ⟨areaIndex (1, 4, 7), true, ((mkRat (33101) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [33, 274, 253], ⟨areaIndex (0, 4, 8), true, ((mkRat (57521) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [267, 19, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (60311) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 19, 268], ⟨areaIndex (1, 2, 4), true, ((mkRat (342653) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [33, 275, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (63721) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [33, 266, 272], ⟨areaIndex (4, 6, 8), true, ((mkRat (92937) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 33, 270], ⟨areaIndex (4, 7, 8), true, ((mkRat (84563) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [261, 1, 243, 257, 37], ⟨areaIndex (1, 3, 8), true, ((mkRat (240437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 8, 240, 6, 264], ⟨areaIndex (0, 3, 7), true, ((mkRat (157357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [261, 284, 29, 8, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (83473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 8⟩), [242, 243, 261, 278, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (118999) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [25, 283, 29, 278, 46], ⟨areaIndex (2, 3, 8), true, ((mkRat (2881) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [261, 2, 280, 8, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (91551) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [285, 274, 32, 8, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (134953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [289, 277, 33, 8, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (258053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [289, 280, 33, 288, 50], ⟨areaIndex (1, 4, 9), true, ((mkRat (26641) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [29, 277, 282, 257, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (6568) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [282, 253, 33, 292, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (2397) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [289, 253, 33, 258, 90], ⟨areaIndex (3, 8, 9), true, ((mkRat (108709) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [281, 0, 15, 279, 277, 19, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (173443) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [285, 271, 95, 20, 284, 268, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (52703) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 33, 8, 23, 2, 294, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (56157) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [278, 33, 286, 23, 279, 294, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (190593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [288, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (747737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [276, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (214167) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [261, 8, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (321149) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [289, 8, 90], ⟨areaIndex (0, 3, 9), true, ((mkRat (330413) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [33, 290, 297], ⟨areaIndex (0, 4, 8), true, ((mkRat (575681) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [33, 291, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (63841) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [289, 294, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (445371) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 293], ⟨areaIndex (4, 7, 8), true, ((mkRat (21213) 62500))⟩⟩,
    ⟨.relation (.anchorQuad false), [288], ⟨areaIndex (1, 2, 3), false, ((mkRat (108449) 200000))⟩⟩,
    ⟨.relation (.anchorQuad true), [279], ⟨areaIndex (2, 3, 4), false, ((mkRat (657347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [299, 20, 269, 271, 95, 276, 285], ⟨areaIndex (4, 6, 7), true, ((mkRat (256603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [299, 20, 269, 271, 290, 291, 289], ⟨areaIndex (4, 6, 9), true, ((mkRat (37241) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 3, false⟩, [300, 296, 14, 271, 6, 278, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (2891) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 273, 15, 269, 2, 288, 304], ⟨areaIndex (1, 4, 6), true, ((mkRat (78567) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [41, 309, 14, 295, 8, 284], ⟨areaIndex (0, 3, 6), true, ((mkRat (14847) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 33, 297, 290, 292, 306], ⟨areaIndex (7, 8, 9), true, ((mkRat (30757) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 1, true⟩, [307, 311, 20, 19, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (49767) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 8, 9, false⟩, [307, 311, 20, 19, 23, 298, 294], ⟨areaIndex (6, 8, 9), true, ((mkRat (32769) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [43, 26, 312, 19, 283, 287, 305], ⟨areaIndex (3, 6, 8), true, ((mkRat (60683) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 33, 294, 289, 8, 303], ⟨areaIndex (0, 4, 9), true, ((mkRat (32269) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [50, 33, 294, 289, 288, 304], ⟨areaIndex (1, 4, 9), true, ((mkRat (133331) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (1, 3, 4) true), ((mkRat (3359585887) 31250000000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (7660055677) 12500000000))⟩, ⟨.seed (.cost (1, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (114092103123) 250000000000))⟩⟩) ⟨areaIndex (1, 3, 4), areaIndex (1, 3, 7), areaIndex (1, 4, 7), (mkRat (1156) 625)⟩, [288, 46], ⟨areaIndex (1, 4, 7), true, ((mkRat (332737) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [33, 318, 297], ⟨areaIndex (0, 4, 8), true, ((mkRat (28789) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [311, 19, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (7541) 25000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 19, 312], ⟨areaIndex (1, 2, 4), true, ((mkRat (171567) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [33, 319, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (319331) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [33, 310, 316], ⟨areaIndex (4, 6, 8), true, ((mkRat (4663) 12500))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 33, 314], ⟨areaIndex (4, 7, 8), true, ((mkRat (67957) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [305, 1, 288, 301, 37], ⟨areaIndex (1, 3, 8), true, ((mkRat (48377) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 8, 285, 6, 308], ⟨areaIndex (0, 3, 7), true, ((mkRat (31541) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [305, 328, 29, 8, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (83627) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [25, 327, 29, 322, 46], ⟨areaIndex (2, 3, 8), true, ((mkRat (72299) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [305, 2, 324, 8, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (22939) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [329, 318, 32, 8, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (135121) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [332, 321, 33, 8, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (258323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [332, 324, 33, 331, 50], ⟨areaIndex (1, 4, 9), true, ((mkRat (133589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [29, 321, 326, 301, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (423101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [326, 297, 33, 335, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (154239) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [332, 297, 33, 302, 90], ⟨areaIndex (3, 8, 9), true, ((mkRat (13601) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [325, 0, 15, 323, 321, 19, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (173811) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [329, 315, 95, 20, 328, 312, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (52821) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 33, 8, 23, 2, 337, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (14041) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [331, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (93339) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [320, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (854941) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [305, 8, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (321583) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [332, 8, 90], ⟨areaIndex (0, 3, 9), true, ((mkRat (330497) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [33, 333, 340], ⟨areaIndex (0, 4, 8), true, ((mkRat (575979) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [33, 334, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (319589) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [332, 337, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (445737) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 336], ⟨areaIndex (4, 7, 8), true, ((mkRat (340239) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [331], ⟨areaIndex (1, 2, 3), false, ((mkRat (27061) 50000))⟩⟩,
    ⟨.relation (.anchorQuad true), [323], ⟨areaIndex (2, 3, 4), false, ((mkRat (328433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [341, 20, 313, 315, 95, 320, 329], ⟨areaIndex (4, 6, 7), true, ((mkRat (257279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 3, false⟩, [342, 339, 14, 315, 6, 322, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (23139) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 317, 15, 313, 2, 331, 346], ⟨areaIndex (1, 4, 6), true, ((mkRat (31469) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [41, 351, 14, 338, 8, 328], ⟨areaIndex (0, 3, 6), true, ((mkRat (59449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 33, 340, 333, 335, 348], ⟨areaIndex (7, 8, 9), true, ((mkRat (38597) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 1, true⟩, [349, 352, 20, 19, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (99723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [43, 26, 353, 19, 327, 330, 347], ⟨areaIndex (3, 6, 8), true, ((mkRat (48723) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 33, 337, 332, 8, 345], ⟨areaIndex (0, 4, 9), true, ((mkRat (51673) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [50, 33, 337, 332, 331, 346], ⟨areaIndex (1, 4, 9), true, ((mkRat (133643) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (1, 3, 4) true), ((mkRat (3359585887) 31250000000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (7660055677) 12500000000))⟩, ⟨.seed (.cost (1, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (114092103123) 250000000000))⟩⟩) ⟨areaIndex (1, 3, 4), areaIndex (1, 3, 7), areaIndex (1, 4, 7), (mkRat (1156) 625)⟩, [331, 46], ⟨areaIndex (1, 4, 7), true, ((mkRat (166741) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [33, 358, 340], ⟨areaIndex (0, 4, 8), true, ((mkRat (576021) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [352, 19, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (60339) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 19, 353], ⟨areaIndex (1, 2, 4), true, ((mkRat (68669) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [33, 359, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (319643) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 33, 355], ⟨areaIndex (4, 7, 8), true, ((mkRat (85097) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 8, 329, 6, 350], ⟨areaIndex (0, 3, 7), true, ((mkRat (19733) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [347, 366, 29, 8, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (16739) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [347, 2, 364, 8, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (22961) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [367, 358, 32, 8, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (67597) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [369, 361, 33, 8, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (6461) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [369, 364, 33, 368, 50], ⟨areaIndex (1, 4, 9), true, ((mkRat (26751) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [29, 361, 365, 343, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (424199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [365, 340, 33, 372, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (154569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [369, 340, 33, 344, 90], ⟨areaIndex (3, 8, 9), true, ((mkRat (217701) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [367, 356, 95, 20, 366, 353, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (52873) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 33, 8, 23, 2, 374, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (56167) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [360, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (213549) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [347, 8, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (160883) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [369, 8, 90], ⟨areaIndex (0, 3, 9), true, ((mkRat (661067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [33, 370, 376], ⟨areaIndex (0, 4, 8), true, ((mkRat (144027) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [33, 371, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (63951) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [369, 374, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (89179) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 373], ⟨areaIndex (4, 7, 8), true, ((mkRat (340569) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [368], ⟨areaIndex (1, 2, 3), false, ((mkRat (27039) 50000))⟩⟩,
    ⟨.relation (.anchorQuad true), [363], ⟨areaIndex (2, 3, 4), false, ((mkRat (131331) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 3, false⟩, [377, 375, 14, 356, 6, 362, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (115721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [39, 357, 15, 354, 2, 368, 381], ⟨areaIndex (1, 4, 6), true, ((mkRat (78719) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 33, 376, 370, 372, 383], ⟨areaIndex (7, 8, 9), true, ((mkRat (38657) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 1, true⟩, [384, 386, 20, 19, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (24951) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 33, 374, 369, 8, 380], ⟨areaIndex (0, 4, 9), true, ((mkRat (129229) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [50, 33, 374, 369, 368, 381], ⟨areaIndex (1, 4, 9), true, ((mkRat (66889) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (1, 3, 4) true), ((mkRat (3359585887) 31250000000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (7660055677) 12500000000))⟩, ⟨.seed (.cost (1, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (114092103123) 250000000000))⟩⟩) ⟨areaIndex (1, 3, 4), areaIndex (1, 3, 7), areaIndex (1, 4, 7), (mkRat (1156) 625)⟩, [368, 46], ⟨areaIndex (1, 4, 7), true, ((mkRat (166901) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [33, 390, 376], ⟨areaIndex (0, 4, 8), true, ((mkRat (288063) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [386, 19, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (301721) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 19, 387], ⟨areaIndex (1, 2, 4), true, ((mkRat (171719) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [33, 391, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (159889) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 33, 388], ⟨areaIndex (4, 7, 8), true, ((mkRat (85157) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 8, 367, 6, 385], ⟨areaIndex (0, 3, 7), true, ((mkRat (78967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [382, 398, 29, 8, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (167449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [382, 2, 396, 8, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (45941) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [399, 390, 32, 8, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (5409) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [401, 393, 33, 8, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (258489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [401, 396, 33, 400, 50], ⟨areaIndex (1, 4, 9), true, ((mkRat (66913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [29, 393, 397, 378, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (424649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [397, 376, 33, 404, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (77351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [401, 376, 33, 379, 90], ⟨areaIndex (3, 8, 9), true, ((mkRat (108869) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [399, 389, 95, 20, 398, 387, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (1653) 15625))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 33, 8, 23, 2, 406, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (224673) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [392, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (213469) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [382, 8, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (64369) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [401, 8, 90], ⟨areaIndex (0, 3, 9), true, ((mkRat (330549) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [33, 402, 408], ⟨areaIndex (0, 4, 8), true, ((mkRat (288081) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [33, 403, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (159913) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [401, 406, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (445963) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 405], ⟨areaIndex (4, 7, 8), true, ((mkRat (170351) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [395], ⟨areaIndex (2, 3, 4), false, ((mkRat (328281) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 3, false⟩, [409, 407, 14, 389, 6, 394, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (28933) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [42, 33, 408, 402, 404, 415], ⟨areaIndex (7, 8, 9), true, ((mkRat (77363) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [50, 33, 406, 401, 8, 412], ⟨areaIndex (0, 4, 9), true, ((mkRat (258497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [50, 33, 406, 401, 400, 413], ⟨areaIndex (1, 4, 9), true, ((mkRat (33459) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [33, 419, 408], ⟨areaIndex (0, 4, 8), true, ((mkRat (57617) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [417, 19, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (75433) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [33, 420, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (79959) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 33, 418], ⟨areaIndex (4, 7, 8), true, ((mkRat (170363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 8, 399, 6, 416], ⟨areaIndex (0, 3, 7), true, ((mkRat (31593) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [414, 425, 29, 8, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (6699) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [414, 2, 423, 8, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (114873) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [426, 419, 32, 8, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (135239) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [428, 421, 33, 8, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (258511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [428, 423, 33, 427, 50], ⟨areaIndex (1, 4, 9), true, ((mkRat (133857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [29, 421, 424, 410, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (424837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [424, 408, 33, 431, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (154757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [428, 408, 33, 411, 90], ⟨areaIndex (3, 8, 9), true, ((mkRat (217753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [94, 90, 428, 408, 411], ⟨areaIndex (4, 8, 9), false, ((mkRat (101771) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 33, 8, 23, 2, 433, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (8987) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [414, 8, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (321879) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [33, 430, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (319857) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 432], ⟨areaIndex (4, 7, 8), true, ((mkRat (340757) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [427], ⟨areaIndex (1, 2, 3), false, ((mkRat (135127) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 4, 7, true⟩, [42, 33, 435, 429, 95, 52], ⟨areaIndex (4, 7, 9), false, ((mkRat (209609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 8, true⟩, [50, 33, 433, 428, 436, 42], ⟨areaIndex (0, 8, 9), false, ((mkRat (390297) 1000000))⟩⟩]⟩, .lift ⟨[.rectangle 1 2 false true,
    .rectangle 2 8 false false,
    .rectangle 2 10 true false,
    .rectangle 3 9 true false,
    .rectangle 3 11 false false,
    .rectangle 3 13 true false,
    .rectangle 8 11 false true,
    .rectangle 9 10 false false,
    .rectangle 8 13 false true,
    .rectangle 9 12 true true,
    .rectangle 10 13 false false,
    .rectangle 11 12 false true,
    .rectangle 0 1 false false,
    .rectangle 0 3 false true,
    .rectangle 0 10 false false,
    .identity [(-1, [.coordinate 2, .coordinate 8]), (1, [.coordinate 2, .coordinate 10]), (1, [.coordinate 8, .coordinate 11]), (1, [.coordinate 9]), (-1, [.coordinate 9, .coordinate 10]), (-1, [.coordinate 11]), (-1, [.area (3, 7, 8) true])],
    .identity [(1, [.coordinate 3, .coordinate 9]), (-1, [.coordinate 3, .coordinate 11]), (-1, [.coordinate 8]), (1, [.coordinate 8, .coordinate 11]), (-1, [.coordinate 9, .coordinate 10]), (1, [.coordinate 10]), (-1, [.area (4, 7, 8) true])],
    .identity [(1, [.coordinate 3, .coordinate 9]), (-1, [.coordinate 3, .coordinate 13]), (-1, [.coordinate 8]), (1, [.coordinate 8, .coordinate 13]), (-1, [.coordinate 9, .coordinate 12]), (1, [.coordinate 12]), (-1, [.area (4, 7, 9) true])],
    .identity [(-1, [.coordinate 3, .coordinate 11]), (1, [.coordinate 3, .coordinate 13]), (1, [.coordinate 10]), (-1, [.coordinate 10, .coordinate 13]), (1, [.coordinate 11, .coordinate 12]), (-1, [.coordinate 12]), (-1, [.area (4, 8, 9) false])],
    .identity [(1, [.coordinate 0]), (-1, [.coordinate 0, .coordinate 1]), (1, [.coordinate 1, .coordinate 2]), (-1, [.area (1, 2, 3) true])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.coordinate 0, .coordinate 10]), (-1, [.coordinate 3, .coordinate 11]), (1, [.coordinate 10]), (-1, [.area (1, 4, 8) false])],
    .identity [(1, [.coordinate 1, .coordinate 2]), (-1, [.area (0, 2, 3) true])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.area (0, 1, 4) false])],
    .identity [(1, [.coordinate 10, .coordinate 13]), (-1, [.coordinate 11, .coordinate 12]), (-1, [.area (0, 8, 9) true])]], [20, 95, 95, 59, 100, 36, 98, 98, 40, 57, 53, 53, 2, 33, 4, 95, 3, 57, 93, 2, 4, 18, 29, 40], [((mkRat (6904232281013) 500000000000), []), ((mkRat (18499) 100000), [0]), ((mkRat (53567) 250000), [1]), ((mkRat (-22263) 200000), [2]), ((mkRat (-759247) 1000000), [3]), (1, [3, 9]), ((mkRat (3404989) 500000), [8]), (17, [8, 13]), ((mkRat (-185243) 500000), [9]), ((mkRat (87519) 500000), [10]), ((mkRat (53587) 250000), [11]), ((mkRat (384557) 1000000), [12]), ((mkRat (232733) 1000000), [13]), (-29, [28]), (-18, [37]), (-40, [103]), (-2, [137]), (-4, [162]), (-95, [392]), (-3, [492]), (-57, [493]), (-93, [503])], [2, 6, 29, 32, 33, 34, 35, 48, 51, 52, 422, 434, 435, 437, 438, 439, 440, 441]⟩⟩

def ppmp_node_rmpppmppEndInput : Box := [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]

def ppmp_node_rmpppmppEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))

def ppmp_node_rmpppmppEndSignData1 : List SignStep := (ppmp_node_rmpppmppEnd.signs.drop 0).take 8
def ppmp_node_rmpppmppEndFacts1 : List SFact := ppmp_node_rmpppmppEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmppEndFacts0
theorem ppmp_node_rmpppmppEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts0 ppmp_node_rmpppmppEndSignData1 = some ppmp_node_rmpppmppEndFacts1 := by
  decide +kernel

def ppmp_node_rmpppmppEndSignData2 : List SignStep := (ppmp_node_rmpppmppEnd.signs.drop 8).take 8
def ppmp_node_rmpppmppEndFacts2 : List SFact := ppmp_node_rmpppmppEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmppEndFacts1
theorem ppmp_node_rmpppmppEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts1 ppmp_node_rmpppmppEndSignData2 = some ppmp_node_rmpppmppEndFacts2 := by
  decide +kernel

def ppmp_node_rmpppmppEndSignData3 : List SignStep := (ppmp_node_rmpppmppEnd.signs.drop 16).take 7
def ppmp_node_rmpppmppEndFacts3 : List SFact := ppmp_node_rmpppmppEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmppEndFacts2
theorem ppmp_node_rmpppmppEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts2 ppmp_node_rmpppmppEndSignData3 = some ppmp_node_rmpppmppEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmpppmppEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts0 ppmp_node_rmpppmppEnd.signs = some ppmp_node_rmpppmppEndFacts3 := by
  let chunks := ppmp_node_rmpppmppEndSignData1 ++ (ppmp_node_rmpppmppEndSignData2 ++ (ppmp_node_rmpppmppEndSignData3))
  have hSteps : chunks = ppmp_node_rmpppmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts0 steps = some ppmp_node_rmpppmppEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmpppmppEndSigns1_checked (replaySigns_compose ppmp_node_rmpppmppEndSigns2_checked (ppmp_node_rmpppmppEndSigns3_checked)))

theorem ppmp_node_rmpppmppEndSeeds0_checked :
    (listSlice ppmp_node_rmpppmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndSeeds1_checked :
    (listSlice ppmp_node_rmpppmppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndSeeds2_checked :
    (listSlice ppmp_node_rmpppmppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndSeeds3_checked :
    (listSlice ppmp_node_rmpppmppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndSeeds4_checked :
    (listSlice ppmp_node_rmpppmppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndSeeds5_checked :
    (listSlice ppmp_node_rmpppmppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndSeeds6_checked :
    (listSlice ppmp_node_rmpppmppEnd.area.seeds (48,5)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndSeeds_checked : ppmp_node_rmpppmppEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmppEndSeeds0_checked, ppmp_node_rmpppmppEndSeeds1_checked, ppmp_node_rmpppmppEndSeeds2_checked, ppmp_node_rmpppmppEndSeeds3_checked, ppmp_node_rmpppmppEndSeeds4_checked, ppmp_node_rmpppmppEndSeeds5_checked, ppmp_node_rmpppmppEndSeeds6_checked]

def ppmp_node_rmpppmppEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (82753328237) 500000000000))⟩,
    ⟨13, true, ((mkRat (414839) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (6756482793) 20000000000))⟩,
    ⟨18, true, ((mkRat (205721563973) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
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
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (20013587833) 100000000000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (26977973973) 125000000000))⟩,
    ⟨23, false, ((mkRat (101266152207) 500000000000))⟩,
    ⟨24, false, ((mkRat (868857) 1000000))⟩,
    ⟨34, false, ((mkRat (24741688561) 25000000000))⟩,
    ⟨37, false, ((mkRat (1050018813) 2000000000))⟩,
    ⟨38, false, ((mkRat (94693299193) 100000000000))⟩,
    ⟨39, false, ((mkRat (20777262121) 25000000000))⟩,
    ⟨47, false, ((mkRat (242963505639) 250000000000))⟩,
    ⟨48, false, ((mkRat (93745092693) 125000000000))⟩,
    ⟨124, false, ((mkRat (601396607013) 1000000000000))⟩,
    ⟨128, false, ((mkRat (423446467153) 500000000000))⟩,
    ⟨134, false, ((mkRat (163538216699) 250000000000))⟩,
    ⟨137, false, ((mkRat (505143) 1000000))⟩,
    ⟨138, false, ((mkRat (836322067219) 1000000000000))⟩,
    ⟨148, false, ((mkRat (451544232699) 1000000000000))⟩,
    ⟨234, false, ((mkRat (33576318791) 50000000000))⟩,
    ⟨348, false, ((mkRat (12847536429) 20000000000))⟩,
    ⟨378, false, ((mkRat (254639050299) 1000000000000))⟩,
    ⟨478, false, ((mkRat (101932747371) 200000000000))⟩,
    ⟨36, true, ((mkRat (99593) 1000000))⟩,
    ⟨37, true, ((mkRat (72067) 500000))⟩,
    ⟨238, true, ((mkRat (51887) 500000))⟩,
    ⟨347, true, ((mkRat (135547) 1000000))⟩,
    ⟨134, true, ((mkRat (387181) 1000000))⟩,
    ⟨48, true, ((mkRat (27743) 62500))⟩,
    ⟨147, true, ((mkRat (286511) 1000000))⟩,
    ⟨348, true, ((mkRat (41749) 125000))⟩,
    ⟨349, true, ((mkRat (921) 8000))⟩,
    ⟨149, true, ((mkRat (21211) 200000))⟩,
    ⟨138, true, ((mkRat (274961) 1000000))⟩,
    ⟨178, true, ((mkRat (7213) 40000))⟩,
    ⟨389, true, ((mkRat (125419) 1000000))⟩,
    ⟨789, true, ((mkRat (47301) 500000))⟩,
    ⟨46, true, ((mkRat (133907) 1000000))⟩,
    ⟨89, true, ((mkRat (52887) 250000))⟩,
    ⟨389, true, ((mkRat (67777) 500000))⟩,
    ⟨13, false, ((mkRat (818311) 1000000))⟩,
    ⟨17, false, ((mkRat (901167) 1000000))⟩,
    ⟨38, true, ((mkRat (531787) 1000000))⟩,
    ⟨49, true, ((mkRat (23179) 100000))⟩,
    ⟨48, true, ((mkRat (268169) 500000))⟩,
    ⟨148, true, ((mkRat (58411) 200000))⟩,
    ⟨348, true, ((mkRat (343679) 1000000))⟩,
    ⟨478, true, ((mkRat (140301) 500000))⟩,
    ⟨346, true, ((mkRat (154833) 1000000))⟩,
    ⟨467, true, ((mkRat (13467) 62500))⟩,
    ⟨468, true, ((mkRat (81421) 250000))⟩,
    ⟨236, true, ((mkRat (22439) 200000))⟩,
    ⟨368, true, ((mkRat (87633) 500000))⟩,
    ⟨678, true, ((mkRat (70489) 500000))⟩,
    ⟨46, true, ((mkRat (149489) 1000000))⟩,
    ⟨146, true, ((mkRat (142827) 1000000))⟩,
    ⟨36, true, ((mkRat (3527) 31250))⟩,
    ⟨389, true, ((mkRat (162889) 1000000))⟩,
    ⟨789, true, ((mkRat (113749) 1000000))⟩,
    ⟨39, true, ((mkRat (276033) 500000))⟩,
    ⟨49, false, ((mkRat (421883) 1000000))⟩,
    ⟨79, true, ((mkRat (186559) 500000))⟩,
    ⟨49, true, ((mkRat (58333) 250000))⟩,
    ⟨149, true, ((mkRat (21679) 200000))⟩,
    ⟨389, false, ((mkRat (195487) 500000))⟩,
    ⟨47, true, ((mkRat (135747) 200000))⟩,
    ⟨48, true, ((mkRat (13447) 25000))⟩,
    ⟨78, true, ((mkRat (163489) 500000))⟩,
    ⟨123, true, ((mkRat (59639) 200000))⟩,
    ⟨124, true, ((mkRat (328827) 1000000))⟩,
    ⟨148, true, ((mkRat (58879) 200000))⟩,
    ⟨348, true, ((mkRat (185507) 500000))⟩,
    ⟨478, true, ((mkRat (299749) 1000000))⟩,
    ⟨138, true, ((mkRat (72713) 200000))⟩,
    ⟨37, true, ((mkRat (150027) 1000000))⟩,
    ⟨347, true, ((mkRat (75931) 500000))⟩,
    ⟨238, true, ((mkRat (60917) 500000))⟩,
    ⟨134, true, ((mkRat (418047) 1000000))⟩,
    ⟨147, true, ((mkRat (151803) 500000))⟩,
    ⟨348, true, ((mkRat (75273) 200000))⟩,
    ⟨349, true, ((mkRat (63577) 500000))⟩,
    ⟨149, true, ((mkRat (29699) 250000))⟩,
    ⟨389, true, ((mkRat (185457) 1000000))⟩,
    ⟨789, true, ((mkRat (128883) 1000000))⟩,
    ⟨46, true, ((mkRat (158823) 1000000))⟩,
    ⟨167, true, ((mkRat (99703) 1000000))⟩,
    ⟨89, true, ((mkRat (55021) 250000))⟩,
    ⟨289, true, ((mkRat (164071) 1000000))⟩,
    ⟨13, false, ((mkRat (157489) 200000))⟩,
    ⟨17, false, ((mkRat (110509) 125000))⟩,
    ⟨38, true, ((mkRat (7177) 12500))⟩,
    ⟨49, true, ((mkRat (243819) 1000000))⟩,
    ⟨39, true, ((mkRat (653027) 1000000))⟩,
    ⟨48, true, ((mkRat (556903) 1000000))⟩,
    ⟨148, true, ((mkRat (76199) 250000))⟩,
    ⟨348, true, ((mkRat (405611) 1000000))⟩,
    ⟨478, true, ((mkRat (314883) 1000000))⟩,
    ⟨123, false, ((mkRat (581953) 1000000))⟩,
    ⟨234, false, ((mkRat (671173) 1000000))⟩,
    ⟨467, true, ((mkRat (58959) 250000))⟩,
    ⟨469, true, ((mkRat (33637) 250000))⟩,
    ⟨236, true, ((mkRat (22917) 200000))⟩,
    ⟨368, true, ((mkRat (12539) 62500))⟩,
    ⟨46, true, ((mkRat (159457) 1000000))⟩,
    ⟨146, true, ((mkRat (150167) 1000000))⟩,
    ⟨36, true, ((mkRat (115309) 1000000))⟩,
    ⟨389, true, ((mkRat (19023) 100000))⟩,
    ⟨789, true, ((mkRat (132953) 1000000))⟩,
    ⟨689, true, ((mkRat (23979) 200000))⟩,
    ⟨239, true, ((mkRat (43571) 250000))⟩,
    ⟨49, true, ((mkRat (123723) 500000))⟩,
    ⟨149, true, ((mkRat (60427) 500000))⟩,
    ⟨48, true, ((mkRat (56053) 100000))⟩,
    ⟨123, true, ((mkRat (60117) 200000))⟩,
    ⟨124, true, ((mkRat (336167) 1000000))⟩,
    ⟨148, true, ((mkRat (153427) 500000))⟩,
    ⟨348, true, ((mkRat (25649) 62500))⟩,
    ⟨468, true, ((mkRat (347443) 1000000))⟩,
    ⟨478, true, ((mkRat (318953) 1000000))⟩,
    ⟨138, true, ((mkRat (51819) 125000))⟩,
    ⟨37, true, ((mkRat (76183) 500000))⟩,
    ⟨234, true, ((mkRat (106489) 500000))⟩,
    ⟨347, true, ((mkRat (159113) 1000000))⟩,
    ⟨238, true, ((mkRat (131661) 1000000))⟩,
    ⟨134, true, ((mkRat (219337) 500000))⟩,
    ⟨147, true, ((mkRat (317263) 1000000))⟩,
    ⟨349, true, ((mkRat (65603) 500000))⟩,
    ⟨49, true, ((mkRat (251699) 1000000))⟩,
    ⟨149, true, ((mkRat (15773) 125000))⟩,
    ⟨78, true, ((mkRat (45779) 125000))⟩,
    ⟨789, true, ((mkRat (27803) 200000))⟩,
    ⟨389, true, ((mkRat (212399) 1000000))⟩,
    ⟨46, true, ((mkRat (166369) 1000000))⟩,
    ⟨167, true, ((mkRat (25463) 250000))⟩,
    ⟨89, true, ((mkRat (111957) 500000))⟩,
    ⟨289, true, ((mkRat (182163) 1000000))⟩,
    ⟨13, false, ((mkRat (383409) 500000))⟩,
    ⟨17, false, ((mkRat (174083) 200000))⟩,
    ⟨38, true, ((mkRat (608179) 1000000))⟩,
    ⟨39, true, ((mkRat (657079) 1000000))⟩,
    ⟨48, true, ((mkRat (568613) 1000000))⟩,
    ⟨148, true, ((mkRat (39023) 125000))⟩,
    ⟨348, true, ((mkRat (87321) 200000))⟩,
    ⟨478, true, ((mkRat (65003) 200000))⟩,
    ⟨123, false, ((mkRat (280663) 500000))⟩,
    ⟨234, false, ((mkRat (663833) 1000000))⟩,
    ⟨467, true, ((mkRat (122957) 500000))⟩,
    ⟨469, true, ((mkRat (28403) 200000))⟩,
    ⟨236, true, ((mkRat (115179) 1000000))⟩,
    ⟨368, true, ((mkRat (107653) 500000))⟩,
    ⟨146, true, ((mkRat (153639) 1000000))⟩,
    ⟨36, true, ((mkRat (116777) 1000000))⟩,
    ⟨789, true, ((mkRat (71227) 500000))⟩,
    ⟨16, true, ((mkRat (96151) 1000000))⟩,
    ⟨689, true, ((mkRat (63777) 500000))⟩,
    ⟨49, true, ((mkRat (5067) 20000))⟩,
    ⟨149, true, ((mkRat (15909) 125000))⟩,
    ⟨48, true, ((mkRat (71283) 125000))⟩,
    ⟨123, true, ((mkRat (301179) 1000000))⟩,
    ⟨124, true, ((mkRat (339639) 1000000))⟩,
    ⟨148, true, ((mkRat (39159) 125000))⟩,
    ⟨468, true, ((mkRat (362569) 1000000))⟩,
    ⟨478, true, ((mkRat (164227) 500000))⟩,
    ⟨138, true, ((mkRat (452589) 1000000))⟩,
    ⟨37, true, ((mkRat (155067) 1000000))⟩,
    ⟨347, true, ((mkRat (82289) 500000))⟩,
    ⟨234, true, ((mkRat (226291) 1000000))⟩,
    ⟨238, true, ((mkRat (138773) 1000000))⟩,
    ⟨134, true, ((mkRat (112509) 250000))⟩,
    ⟨147, true, ((mkRat (1297) 4000))⟩,
    ⟨349, true, ((mkRat (133597) 1000000))⟩,
    ⟨49, true, ((mkRat (25581) 100000))⟩,
    ⟨149, true, ((mkRat (26061) 200000))⟩,
    ⟨78, true, ((mkRat (49191) 125000))⟩,
    ⟨789, true, ((mkRat (29373) 200000))⟩,
    ⟨389, true, ((mkRat (215753) 1000000))⟩,
    ⟨46, true, ((mkRat (6831) 40000))⟩,
    ⟨167, true, ((mkRat (103843) 1000000))⟩,
    ⟨89, true, ((mkRat (224391) 1000000))⟩,
    ⟨289, true, ((mkRat (187009) 1000000))⟩,
    ⟨13, false, ((mkRat (11804) 15625))⟩,
    ⟨17, false, ((mkRat (215857) 250000))⟩,
    ⟨38, true, ((mkRat (793) 1250))⟩,
    ⟨39, true, ((mkRat (65947) 100000))⟩,
    ⟨48, true, ((mkRat (573201) 1000000))⟩,
    ⟨148, true, ((mkRat (63261) 200000))⟩,
    ⟨348, true, ((mkRat (8847) 20000))⟩,
    ⟨478, true, ((mkRat (66573) 200000))⟩,
    ⟨123, false, ((mkRat (137491) 250000))⟩,
    ⟨234, false, ((mkRat (660361) 1000000))⟩,
    ⟨467, true, ((mkRat (126277) 500000))⟩,
    ⟨469, true, ((mkRat (73087) 500000))⟩,
    ⟨236, true, ((mkRat (115423) 1000000))⟩,
    ⟨368, true, ((mkRat (224317) 1000000))⟩,
    ⟨146, true, ((mkRat (155603) 1000000))⟩,
    ⟨36, true, ((mkRat (58971) 500000))⟩,
    ⟨789, true, ((mkRat (74197) 500000))⟩,
    ⟨16, true, ((mkRat (98137) 1000000))⟩,
    ⟨689, true, ((mkRat (64827) 500000))⟩,
    ⟨368, true, ((mkRat (117123) 500000))⟩,
    ⟨49, true, ((mkRat (256421) 1000000))⟩,
    ⟨149, true, ((mkRat (16367) 125000))⟩,
    ⟨48, true, ((mkRat (143453) 250000))⟩,
    ⟨123, true, ((mkRat (301423) 1000000))⟩,
    ⟨124, true, ((mkRat (341603) 1000000))⟩,
    ⟨148, true, ((mkRat (39617) 125000))⟩,
    ⟨468, true, ((mkRat (92207) 250000))⟩,
    ⟨478, true, ((mkRat (167197) 500000))⟩,
    ⟨138, true, ((mkRat (473903) 1000000))⟩,
    ⟨37, true, ((mkRat (39163) 250000))⟩,
    ⟨347, true, ((mkRat (166259) 1000000))⟩,
    ⟨234, true, ((mkRat (46821) 200000))⟩,
    ⟨238, true, ((mkRat (71371) 500000))⟩,
    ⟨134, true, ((mkRat (455379) 1000000))⟩,
    ⟨147, true, ((mkRat (164151) 500000))⟩,
    ⟨349, true, ((mkRat (841) 6250))⟩,
    ⟨49, true, ((mkRat (4022) 15625))⟩,
    ⟨149, true, ((mkRat (33079) 250000))⟩,
    ⟨78, true, ((mkRat (82663) 200000))⟩,
    ⟨789, true, ((mkRat (30261) 200000))⟩,
    ⟨389, true, ((mkRat (216943) 1000000))⟩,
    ⟨46, true, ((mkRat (172603) 1000000))⟩,
    ⟨167, true, ((mkRat (104897) 1000000))⟩,
    ⟨89, true, ((mkRat (2807) 12500))⟩,
    ⟨289, true, ((mkRat (11839) 62500))⟩,
    ⟨13, false, ((mkRat (750113) 1000000))⟩,
    ⟨17, false, ((mkRat (53711) 62500))⟩,
    ⟨38, true, ((mkRat (128029) 200000))⟩,
    ⟨39, true, ((mkRat (660433) 1000000))⟩,
    ⟨48, true, ((mkRat (71871) 125000))⟩,
    ⟨148, true, ((mkRat (79579) 250000))⟩,
    ⟨348, true, ((mkRat (444503) 1000000))⟩,
    ⟨478, true, ((mkRat (67461) 200000))⟩,
    ⟨123, false, ((mkRat (544621) 1000000))⟩,
    ⟨234, false, ((mkRat (658397) 1000000))⟩,
    ⟨467, true, ((mkRat (127637) 500000))⟩,
    ⟨469, true, ((mkRat (74059) 500000))⟩,
    ⟨236, true, ((mkRat (23111) 200000))⟩,
    ⟨146, true, ((mkRat (156653) 1000000))⟩,
    ⟨36, true, ((mkRat (23703) 200000))⟩,
    ⟨789, true, ((mkRat (38063) 250000))⟩,
    ⟨16, true, ((mkRat (991) 10000))⟩,
    ⟨689, true, ((mkRat (13063) 100000))⟩,
    ⟨368, true, ((mkRat (240617) 1000000))⟩,
    ⟨49, true, ((mkRat (5153) 20000))⟩,
    ⟨149, true, ((mkRat (26521) 200000))⟩,
    ⟨147, true, ((mkRat (33101) 100000))⟩,
    ⟨48, true, ((mkRat (57521) 100000))⟩,
    ⟨123, true, ((mkRat (60311) 200000))⟩,
    ⟨124, true, ((mkRat (342653) 1000000))⟩,
    ⟨148, true, ((mkRat (63721) 200000))⟩,
    ⟨468, true, ((mkRat (92937) 250000))⟩,
    ⟨478, true, ((mkRat (84563) 250000))⟩,
    ⟨138, true, ((mkRat (240437) 500000))⟩,
    ⟨37, true, ((mkRat (157357) 1000000))⟩,
    ⟨347, true, ((mkRat (83473) 500000))⟩,
    ⟨234, true, ((mkRat (118999) 500000))⟩,
    ⟨238, true, ((mkRat (2881) 20000))⟩,
    ⟨134, true, ((mkRat (91551) 200000))⟩,
    ⟨349, true, ((mkRat (134953) 1000000))⟩,
    ⟨49, true, ((mkRat (258053) 1000000))⟩,
    ⟨149, true, ((mkRat (26641) 200000))⟩,
    ⟨78, true, ((mkRat (6568) 15625))⟩,
    ⟨789, true, ((mkRat (2397) 15625))⟩,
    ⟨389, true, ((mkRat (108709) 500000))⟩,
    ⟨46, true, ((mkRat (173443) 1000000))⟩,
    ⟨167, true, ((mkRat (52703) 500000))⟩,
    ⟨89, true, ((mkRat (56157) 250000))⟩,
    ⟨289, true, ((mkRat (190593) 1000000))⟩,
    ⟨13, false, ((mkRat (747737) 1000000))⟩,
    ⟨17, false, ((mkRat (214167) 250000))⟩,
    ⟨38, true, ((mkRat (321149) 500000))⟩,
    ⟨39, true, ((mkRat (330413) 500000))⟩,
    ⟨48, true, ((mkRat (575681) 1000000))⟩,
    ⟨148, true, ((mkRat (63841) 200000))⟩,
    ⟨348, true, ((mkRat (445371) 1000000))⟩,
    ⟨478, true, ((mkRat (21213) 62500))⟩,
    ⟨123, false, ((mkRat (108449) 200000))⟩,
    ⟨234, false, ((mkRat (657347) 1000000))⟩,
    ⟨467, true, ((mkRat (256603) 1000000))⟩,
    ⟨469, true, ((mkRat (37241) 250000))⟩,
    ⟨236, true, ((mkRat (2891) 25000))⟩,
    ⟨146, true, ((mkRat (78567) 500000))⟩,
    ⟨36, true, ((mkRat (14847) 125000))⟩,
    ⟨789, true, ((mkRat (30757) 200000))⟩,
    ⟨16, true, ((mkRat (49767) 500000))⟩,
    ⟨689, true, ((mkRat (32769) 250000))⟩,
    ⟨368, true, ((mkRat (60683) 250000))⟩,
    ⟨49, true, ((mkRat (32269) 125000))⟩,
    ⟨149, true, ((mkRat (133331) 1000000))⟩,
    ⟨147, true, ((mkRat (332737) 1000000))⟩,
    ⟨48, true, ((mkRat (28789) 50000))⟩,
    ⟨123, true, ((mkRat (7541) 25000))⟩,
    ⟨124, true, ((mkRat (171567) 500000))⟩,
    ⟨148, true, ((mkRat (319331) 1000000))⟩,
    ⟨468, true, ((mkRat (4663) 12500))⟩,
    ⟨478, true, ((mkRat (67957) 200000))⟩,
    ⟨138, true, ((mkRat (48377) 100000))⟩,
    ⟨37, true, ((mkRat (31541) 200000))⟩,
    ⟨347, true, ((mkRat (83627) 500000))⟩,
    ⟨238, true, ((mkRat (72299) 500000))⟩,
    ⟨134, true, ((mkRat (22939) 50000))⟩,
    ⟨349, true, ((mkRat (135121) 1000000))⟩,
    ⟨49, true, ((mkRat (258323) 1000000))⟩,
    ⟨149, true, ((mkRat (133589) 1000000))⟩,
    ⟨78, true, ((mkRat (423101) 1000000))⟩,
    ⟨789, true, ((mkRat (154239) 1000000))⟩,
    ⟨389, true, ((mkRat (13601) 62500))⟩,
    ⟨46, true, ((mkRat (173811) 1000000))⟩,
    ⟨167, true, ((mkRat (52821) 500000))⟩,
    ⟨89, true, ((mkRat (14041) 62500))⟩,
    ⟨13, false, ((mkRat (93339) 125000))⟩,
    ⟨17, false, ((mkRat (854941) 1000000))⟩,
    ⟨38, true, ((mkRat (321583) 500000))⟩,
    ⟨39, true, ((mkRat (330497) 500000))⟩,
    ⟨48, true, ((mkRat (575979) 1000000))⟩,
    ⟨148, true, ((mkRat (319589) 1000000))⟩,
    ⟨348, true, ((mkRat (445737) 1000000))⟩,
    ⟨478, true, ((mkRat (340239) 1000000))⟩,
    ⟨123, false, ((mkRat (27061) 50000))⟩,
    ⟨234, false, ((mkRat (328433) 500000))⟩,
    ⟨467, true, ((mkRat (257279) 1000000))⟩,
    ⟨236, true, ((mkRat (23139) 200000))⟩,
    ⟨146, true, ((mkRat (31469) 200000))⟩,
    ⟨36, true, ((mkRat (59449) 500000))⟩,
    ⟨789, true, ((mkRat (38597) 250000))⟩,
    ⟨16, true, ((mkRat (99723) 1000000))⟩,
    ⟨368, true, ((mkRat (48723) 200000))⟩,
    ⟨49, true, ((mkRat (51673) 200000))⟩,
    ⟨149, true, ((mkRat (133643) 1000000))⟩,
    ⟨147, true, ((mkRat (166741) 500000))⟩,
    ⟨48, true, ((mkRat (576021) 1000000))⟩,
    ⟨123, true, ((mkRat (60339) 200000))⟩,
    ⟨124, true, ((mkRat (68669) 200000))⟩,
    ⟨148, true, ((mkRat (319643) 1000000))⟩,
    ⟨478, true, ((mkRat (85097) 250000))⟩,
    ⟨37, true, ((mkRat (19733) 125000))⟩,
    ⟨347, true, ((mkRat (16739) 100000))⟩,
    ⟨134, true, ((mkRat (22961) 50000))⟩,
    ⟨349, true, ((mkRat (67597) 500000))⟩,
    ⟨49, true, ((mkRat (6461) 25000))⟩,
    ⟨149, true, ((mkRat (26751) 200000))⟩,
    ⟨78, true, ((mkRat (424199) 1000000))⟩,
    ⟨789, true, ((mkRat (154569) 1000000))⟩,
    ⟨389, true, ((mkRat (217701) 1000000))⟩,
    ⟨167, true, ((mkRat (52873) 500000))⟩,
    ⟨89, true, ((mkRat (56167) 250000))⟩,
    ⟨17, false, ((mkRat (213549) 250000))⟩,
    ⟨38, true, ((mkRat (160883) 250000))⟩,
    ⟨39, true, ((mkRat (661067) 1000000))⟩,
    ⟨48, true, ((mkRat (144027) 250000))⟩,
    ⟨148, true, ((mkRat (63951) 200000))⟩,
    ⟨348, true, ((mkRat (89179) 200000))⟩,
    ⟨478, true, ((mkRat (340569) 1000000))⟩,
    ⟨123, false, ((mkRat (27039) 50000))⟩,
    ⟨234, false, ((mkRat (131331) 200000))⟩,
    ⟨236, true, ((mkRat (115721) 1000000))⟩,
    ⟨146, true, ((mkRat (78719) 500000))⟩,
    ⟨789, true, ((mkRat (38657) 250000))⟩,
    ⟨16, true, ((mkRat (24951) 250000))⟩,
    ⟨49, true, ((mkRat (129229) 500000))⟩,
    ⟨149, true, ((mkRat (66889) 500000))⟩,
    ⟨147, true, ((mkRat (166901) 500000))⟩,
    ⟨48, true, ((mkRat (288063) 500000))⟩,
    ⟨123, true, ((mkRat (301721) 1000000))⟩,
    ⟨124, true, ((mkRat (171719) 500000))⟩,
    ⟨148, true, ((mkRat (159889) 500000))⟩,
    ⟨478, true, ((mkRat (85157) 250000))⟩,
    ⟨37, true, ((mkRat (78967) 500000))⟩,
    ⟨347, true, ((mkRat (167449) 1000000))⟩,
    ⟨134, true, ((mkRat (45941) 100000))⟩,
    ⟨349, true, ((mkRat (5409) 40000))⟩,
    ⟨49, true, ((mkRat (258489) 1000000))⟩,
    ⟨149, true, ((mkRat (66913) 500000))⟩,
    ⟨78, true, ((mkRat (424649) 1000000))⟩,
    ⟨789, true, ((mkRat (77351) 500000))⟩,
    ⟨389, true, ((mkRat (108869) 500000))⟩,
    ⟨167, true, ((mkRat (1653) 15625))⟩,
    ⟨89, true, ((mkRat (224673) 1000000))⟩,
    ⟨17, false, ((mkRat (213469) 250000))⟩,
    ⟨38, true, ((mkRat (64369) 100000))⟩,
    ⟨39, true, ((mkRat (330549) 500000))⟩,
    ⟨48, true, ((mkRat (288081) 500000))⟩,
    ⟨148, true, ((mkRat (159913) 500000))⟩,
    ⟨348, true, ((mkRat (445963) 1000000))⟩,
    ⟨478, true, ((mkRat (170351) 500000))⟩,
    ⟨234, false, ((mkRat (328281) 500000))⟩,
    ⟨236, true, ((mkRat (28933) 250000))⟩,
    ⟨789, true, ((mkRat (77363) 500000))⟩,
    ⟨49, true, ((mkRat (258497) 1000000))⟩,
    ⟨149, true, ((mkRat (33459) 250000))⟩,
    ⟨48, true, ((mkRat (57617) 100000))⟩,
    ⟨123, true, ((mkRat (75433) 250000))⟩,
    ⟨148, true, ((mkRat (79959) 250000))⟩,
    ⟨478, true, ((mkRat (170363) 500000))⟩,
    ⟨37, true, ((mkRat (31593) 200000))⟩,
    ⟨347, true, ((mkRat (6699) 40000))⟩,
    ⟨134, true, ((mkRat (114873) 250000))⟩,
    ⟨349, true, ((mkRat (135239) 1000000))⟩,
    ⟨49, true, ((mkRat (258511) 1000000))⟩,
    ⟨149, true, ((mkRat (133857) 1000000))⟩,
    ⟨78, true, ((mkRat (424837) 1000000))⟩,
    ⟨789, true, ((mkRat (154757) 1000000))⟩,
    ⟨389, true, ((mkRat (217753) 1000000))⟩,
    ⟨489, false, ((mkRat (101771) 500000))⟩,
    ⟨89, true, ((mkRat (8987) 40000))⟩,
    ⟨38, true, ((mkRat (321879) 500000))⟩,
    ⟨148, true, ((mkRat (319857) 1000000))⟩,
    ⟨478, true, ((mkRat (340757) 1000000))⟩,
    ⟨123, false, ((mkRat (135127) 250000))⟩,
    ⟨479, false, ((mkRat (209609) 1000000))⟩,
    ⟨89, false, ((mkRat (390297) 1000000))⟩]
theorem ppmp_node_rmpppmppEndRecords_eq : ppmp_node_rmpppmppEndRecords = ppmp_node_rmpppmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpppmppEndArea0_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea1_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea2_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea3_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea4_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea5_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea6_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea7_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea8_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea9_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea10_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea11_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea12_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea13_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea14_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea15_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea16_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea17_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea18_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea19_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea20_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea21_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea22_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea23_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea24_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea25_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea26_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (312,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea27_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (324,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea28_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (336,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea29_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (348,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea30_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (360,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea31_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (372,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea32_checked :
    ppmp_node_rmpppmppEnd.area.checkSlice .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 ppmp_node_rmpppmppEndRecords (384,5) = true := by
  decide +kernel

theorem ppmp_node_rmpppmppEndArea_checked :
    ppmp_node_rmpppmppEnd.area.check .ppmp ppmp_node_rmpppmppEndInput ppmp_node_rmpppmppEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpppmppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 5)] ppmp_node_rmpppmppEndRecords_eq (by decide +kernel) ppmp_node_rmpppmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmppEndArea0_checked, ppmp_node_rmpppmppEndArea1_checked, ppmp_node_rmpppmppEndArea2_checked, ppmp_node_rmpppmppEndArea3_checked, ppmp_node_rmpppmppEndArea4_checked, ppmp_node_rmpppmppEndArea5_checked, ppmp_node_rmpppmppEndArea6_checked, ppmp_node_rmpppmppEndArea7_checked, ppmp_node_rmpppmppEndArea8_checked, ppmp_node_rmpppmppEndArea9_checked, ppmp_node_rmpppmppEndArea10_checked, ppmp_node_rmpppmppEndArea11_checked, ppmp_node_rmpppmppEndArea12_checked, ppmp_node_rmpppmppEndArea13_checked, ppmp_node_rmpppmppEndArea14_checked, ppmp_node_rmpppmppEndArea15_checked, ppmp_node_rmpppmppEndArea16_checked, ppmp_node_rmpppmppEndArea17_checked, ppmp_node_rmpppmppEndArea18_checked, ppmp_node_rmpppmppEndArea19_checked, ppmp_node_rmpppmppEndArea20_checked, ppmp_node_rmpppmppEndArea21_checked, ppmp_node_rmpppmppEndArea22_checked, ppmp_node_rmpppmppEndArea23_checked, ppmp_node_rmpppmppEndArea24_checked, ppmp_node_rmpppmppEndArea25_checked, ppmp_node_rmpppmppEndArea26_checked, ppmp_node_rmpppmppEndArea27_checked, ppmp_node_rmpppmppEndArea28_checked, ppmp_node_rmpppmppEndArea29_checked, ppmp_node_rmpppmppEndArea30_checked, ppmp_node_rmpppmppEndArea31_checked, ppmp_node_rmpppmppEndArea32_checked]

theorem ppmp_node_rmpppmppEnd_checked : ppmp_node_rmpppmppEnd.check .ppmp ppmp_node_rmpppmppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  apply WeightedLeaf.check_of_parts ppmp_node_rmpppmppEndSigns_checked ppmp_node_rmpppmppEndArea_checked
  rw [← ppmp_node_rmpppmppEndRecords_eq]
  decide +kernel

def ppmp_node_rmpppmpp : Branch :=
  .weighted ppmp_node_rmpppmppEnd

theorem ppmp_node_rmpppmpp_checked : ppmp_node_rmpppmpp.check .ppmp [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  change ppmp_node_rmpppmppEnd.check .ppmp ppmp_node_rmpppmppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true
  rw [ppmp_node_rmpppmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
