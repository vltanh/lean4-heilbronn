module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmpppmmmmStage0 : Stage :=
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
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (82753328237) 500000000000))),
    (.floor (0, 1, 3) false, ((mkRat (414839) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 9) false, ((mkRat (38405379781) 250000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (199483) 500000))),
    (.floor (0, 3, 4) true, ((mkRat (118469530919) 125000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (169287955257) 250000000000))),
    (.floor (0, 4, 9) false, ((mkRat (21895899871) 125000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (481483) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (392847276013) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (1050018813) 2000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (94693299193) 100000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (20777262121) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (242963505639) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93745092693) 125000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (41985942461) 62500000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (423446467153) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33576318791) 50000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (78615518873) 100000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (143871) 200000))),
    (.cap (3, 4, 8) false .box, ((mkRat (12847536429) 20000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (101932747371) 200000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [19, 3, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (339621) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [34, 10, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (361167) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [43, 34, 13], ⟨areaIndex (0, 4, 9), false, ((mkRat (563961) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [48, 23, 25], ⟨areaIndex (4, 6, 8), false, ((mkRat (106671) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 11, 7, 8, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (99593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 7, 8⟩), [20, 26, 22, 24, 47], ⟨areaIndex (2, 3, 8), true, ((mkRat (115103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [22, 6, 27, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (72067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [28, 57, 30, 6, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (135547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [24, 2, 17, 5, 43], ⟨areaIndex (1, 2, 4), true, ((mkRat (67767) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 2, 18, 6, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (1373) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [33, 2, 18, 9, 53], ⟨areaIndex (1, 4, 7), true, ((mkRat (127001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [23, 52, 31, 5, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (20143) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [58, 10, 33, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (921) 8000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [1, 23, 15, 5, 55, 59, 46], ⟨areaIndex (0, 1, 6), true, ((mkRat (26561) 200000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [60, 25, 16, 56, 15, 24, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (6731) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [51, 63, 19, 6, 13, 60, 49], ⟨areaIndex (0, 1, 9), true, ((mkRat (55731) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [19, 66, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (102231) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (23179) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 68, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (41779) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [21, 23, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (4589) 15625))⟩⟩,
    ⟨.support (.relation (.supportQuad (2, 8, 4, 1) [6, 9] true 2)) ⟨areaIndex (1, 2, 8), areaIndex (2, 4, 8), areaIndex (1, 2, 4), (mkRat (897) 1000)⟩, [14, 48], ⟨areaIndex (1, 2, 4), true, ((mkRat (68721) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 15, 55, 64, 9, 61, 58], ⟨areaIndex (4, 6, 7), true, ((mkRat (181311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [37, 15, 55, 64, 68, 18, 63], ⟨areaIndex (4, 6, 9), true, ((mkRat (21891) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [38, 19, 13, 66, 2, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (561413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [42, 72, 11, 62, 4, 70, 22], ⟨areaIndex (2, 3, 6), true, ((mkRat (22441) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 1, true⟩, [48, 31, 25, 23, 0, 2, 67], ⟨areaIndex (0, 1, 6), true, ((mkRat (40491) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 4, true⟩, [48, 31, 25, 23, 5, 69], ⟨areaIndex (0, 4, 6), true, ((mkRat (167) 800))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [48, 31, 25, 23, 71, 14], ⟨areaIndex (1, 2, 6), true, ((mkRat (10749) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (118469530919) 125000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (242963505639) 250000000000))⟩, ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (114092103123) 250000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1156) 625)⟩, [6, 39], ⟨areaIndex (0, 4, 7), true, ((mkRat (135747) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 2, 3, 7, 8), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 4, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (78615518873) 100000000000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 8) true .box), ((mkRat (572775795441) 1000000000000))⟩⟩) ⟨areaIndex (2, 4, 8), areaIndex (4, 7, 8), areaIndex (2, 4, 7), (mkRat (20164) 15625)⟩, [24, 50], ⟨areaIndex (2, 4, 7), true, ((mkRat (209957) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 8, 7, 3, 2), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 4, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (3, 4, 8) false .box), ((mkRat (12847536429) 20000000000))⟩, ⟨.seed (.cost (2, 3, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 8) true .box), ((mkRat (59066034359) 100000000000))⟩⟩) ⟨areaIndex (2, 4, 8), areaIndex (2, 3, 4), areaIndex (3, 4, 8), (mkRat (26842383571) 20000000000)⟩, [24, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (173379) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [34, 73, 35], ⟨areaIndex (4, 6, 8), true, ((mkRat (59091) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 11, 57, 77, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (121653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [60, 83, 15, 6, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (28303) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [22, 6, 58, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (150027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [81, 85, 30, 6, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (148019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [63, 2, 18, 6, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (176069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [33, 2, 18, 79, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (799) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [23, 69, 82, 5, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (217877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [86, 68, 33, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (31499) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 7, 8, 9⟩), [80, 34, 24, 33, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (203259) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [67, 90, 19, 6, 13, 87, 49], ⟨areaIndex (0, 1, 9), true, ((mkRat (60727) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [19, 92, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (107227) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [90, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (242661) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 94, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (428661) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [75, 23, 84], ⟨areaIndex (2, 3, 4), true, ((mkRat (318417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 15, 83, 76, 79, 88, 86], ⟨areaIndex (4, 6, 7), true, ((mkRat (184437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [42, 97, 11, 89, 4, 96, 22], ⟨areaIndex (2, 3, 6), true, ((mkRat (11457) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [44, 98, 15, 78, 18, 91, 90], ⟨areaIndex (4, 6, 9), true, ((mkRat (113543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 1, true⟩, [48, 82, 25, 23, 0, 2, 93], ⟨areaIndex (0, 1, 6), true, ((mkRat (166207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 4, true⟩, [48, 82, 25, 23, 5, 95], ⟨areaIndex (0, 4, 6), true, ((mkRat (109641) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [34, 99, 35], ⟨areaIndex (4, 6, 8), true, ((mkRat (299543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 11, 85, 101, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (1946) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [87, 103, 15, 6, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (57151) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [22, 6, 86, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (75877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [81, 105, 30, 6, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (148651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [90, 2, 18, 6, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (17787) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [23, 95, 102, 5, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (221549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [106, 94, 33, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (12781) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [93, 109, 19, 6, 13, 107, 49], ⟨areaIndex (0, 1, 9), true, ((mkRat (248299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [19, 110, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (434299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [109, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (9779) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 112, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (17219) 40000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [98, 23, 104], ⟨areaIndex (2, 3, 4), true, ((mkRat (20117) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 15, 103, 100, 79, 88, 106], ⟨areaIndex (4, 6, 7), true, ((mkRat (36927) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [42, 115, 11, 108, 4, 114, 22], ⟨areaIndex (2, 3, 6), true, ((mkRat (114901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [44, 116, 15, 78, 18, 91, 109], ⟨areaIndex (4, 6, 9), true, ((mkRat (56917) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 1, true⟩, [48, 102, 25, 23, 0, 2, 111], ⟨areaIndex (0, 1, 6), true, ((mkRat (41829) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 4, true⟩, [48, 102, 25, 23, 5, 113], ⟨areaIndex (0, 4, 6), true, ((mkRat (27723) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [34, 117, 35], ⟨areaIndex (4, 6, 8), true, ((mkRat (149917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 11, 105, 119, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (5013) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [107, 121, 15, 6, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (114679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [22, 6, 106, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (151841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [81, 123, 30, 6, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (148683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [109, 2, 18, 6, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (178171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [23, 113, 120, 5, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (44389) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [124, 112, 33, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (25619) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [111, 127, 19, 6, 13, 125, 49], ⟨areaIndex (0, 1, 9), true, ((mkRat (31201) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 36, 124, 13, 123, 34, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (29863) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [19, 128, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (54451) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [127, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (6119) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 131, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (10769) 25000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [116, 23, 122], ⟨areaIndex (2, 3, 4), true, ((mkRat (16129) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 15, 121, 118, 79, 88, 124], ⟨areaIndex (4, 6, 7), true, ((mkRat (36933) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [42, 134, 11, 126, 4, 133, 22], ⟨areaIndex (2, 3, 6), true, ((mkRat (114969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [44, 135, 15, 78, 18, 91, 127], ⟨areaIndex (4, 6, 9), true, ((mkRat (113879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 1, true⟩, [48, 120, 25, 23, 0, 2, 130], ⟨areaIndex (0, 1, 6), true, ((mkRat (83757) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 4, true⟩, [48, 120, 25, 23, 5, 132], ⟨areaIndex (0, 4, 6), true, ((mkRat (110991) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [34, 136, 35], ⟨areaIndex (4, 6, 8), true, ((mkRat (299879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 11, 123, 138, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (1959) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [125, 140, 15, 6, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (14341) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [22, 6, 124, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (75923) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [81, 142, 30, 6, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (29737) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [127, 2, 18, 6, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (89109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [23, 132, 139, 5, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (222007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [143, 131, 33, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (6407) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [130, 146, 19, 6, 13, 144, 49], ⟨areaIndex (0, 1, 9), true, ((mkRat (124953) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [19, 147, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (217953) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [146, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (48961) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 149, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (86161) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [135, 23, 141], ⟨areaIndex (2, 3, 4), true, ((mkRat (322697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 15, 140, 137, 79, 88, 143], ⟨areaIndex (4, 6, 7), true, ((mkRat (184669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [42, 152, 11, 145, 4, 151, 22], ⟨areaIndex (2, 3, 6), true, ((mkRat (5749) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [44, 153, 15, 78, 18, 91, 146], ⟨areaIndex (4, 6, 9), true, ((mkRat (56943) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 1, true⟩, [48, 139, 25, 23, 0, 2, 148], ⟨areaIndex (0, 1, 6), true, ((mkRat (167557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 4, true⟩, [48, 139, 25, 23, 5, 150], ⟨areaIndex (0, 4, 6), true, ((mkRat (222013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 3, 7, false⟩, [48, 139, 25, 23, 22, 143, 30], ⟨areaIndex (3, 6, 7), true, ((mkRat (100199) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [34, 154, 35], ⟨areaIndex (4, 6, 8), true, ((mkRat (149943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 11, 142, 156, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (62691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [144, 159, 15, 6, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (22947) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [146, 2, 18, 6, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (7129) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [23, 150, 158, 5, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (222017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [143, 149, 33, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (64073) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [148, 163, 19, 6, 13, 161, 49], ⟨areaIndex (0, 1, 9), true, ((mkRat (249971) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [19, 164, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (435971) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [163, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (244811) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [153, 23, 160], ⟨areaIndex (2, 3, 4), true, ((mkRat (64543) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 15, 159, 155, 79, 88, 143], ⟨areaIndex (4, 6, 7), true, ((mkRat (18467) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [42, 168, 11, 162, 4, 167, 22], ⟨areaIndex (2, 3, 6), true, ((mkRat (57491) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [169, 78, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (19717) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [163, 2, 18, 6, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (89113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [143, 166, 33, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (128147) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [165, 172, 19, 6, 13, 171, 49], ⟨areaIndex (0, 1, 9), true, ((mkRat (49997) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [19, 173, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (87197) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [172, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (61203) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 175, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (107703) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [44, 169, 15, 78, 18, 91, 172], ⟨areaIndex (4, 6, 9), true, ((mkRat (3559) 31250))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [34, 177, 35], ⟨areaIndex (4, 6, 8), true, ((mkRat (18743) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [172, 2, 18, 6, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (178227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [23, 176, 178, 5, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (222019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [143, 175, 33, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (32037) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [174, 181, 19, 6, 13, 179, 49], ⟨areaIndex (0, 1, 9), true, ((mkRat (62497) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [19, 182, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (108997) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [181, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (244813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 184, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (430813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [42, 168, 11, 180, 6, 142], ⟨areaIndex (0, 3, 6), true, ((mkRat (125383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 1, true⟩, [48, 178, 25, 23, 0, 2, 183], ⟨areaIndex (0, 1, 6), true, ((mkRat (167569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [179, 186, 15, 6, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (114737) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [183, 181, 19, 6, 13, 179, 49], ⟨areaIndex (0, 1, 9), true, ((mkRat (249989) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [19, 189, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (435989) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [169, 23, 188], ⟨areaIndex (2, 3, 4), true, ((mkRat (322719) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 185 (0, 4, 8) false, [((mkRat (-430813) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 190 (0, 1, 8) false, [((mkRat (-435989) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 22 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 191 (2, 3, 4) true, [((mkRat (677281) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 24 (2, 4, 8) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 30 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 179 (1, 3, 4) true, [((mkRat (821773) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 32 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 88 (1, 4, 7) false, [((mkRat (-799) 6250), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 17 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 157 (3, 6, 7) false, [((mkRat (-100199) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 178 (4, 6, 8) true, [((mkRat (-18743) 62500), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 54 (4, 6, 8) true, [((mkRat (106671) 200000), []), (-1, [3, 7]), (1, [3, 11]), (1, [6]), (-1, [6, 11]), (1, [7, 10]), (-1, [10])]⟩,
    ⟨.endpoint 187 (0, 1, 6) false, [((mkRat (-167569) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 181 (3, 4, 9) false, [((mkRat (-282037) 250000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 33 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 129 (3, 8, 9) true, [((mkRat (-29863) 250000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 11 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 12 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 13 (0, 8, 9) true, [((mkRat (-93) 1000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 19 (1, 8, 9) false, [((mkRat (-93) 1000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 23 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 25 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 170 (1, 2, 3) true, [((mkRat (-19717) 62500), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 15 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 35 (6, 8, 9) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 18 (1, 4, 9) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩],
    [⟨0, 2, true, ((mkRat (107037) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (496763) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (267179) 500000))⟩,
    ⟨3, 3, true, ((mkRat (1509) 15625))⟩,
    ⟨4, 1, false, ((mkRat (868819) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (853789) 1000000))⟩,
    ⟨6, 3, false, ((mkRat (121911) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (49411) 62500))⟩,
    ⟨6, 11, true, ((mkRat (916217) 1000000))⟩,
    ⟨7, 2, false, ((mkRat (84039) 500000))⟩,
    ⟨7, 8, true, ((mkRat (492101) 500000))⟩,
    ⟨7, 9, true, ((mkRat (68889) 125000))⟩,
    ⟨7, 10, false, ((mkRat (203971) 250000))⟩,
    ⟨8, 0, false, ((mkRat (184201) 200000))⟩,
    ⟨9, 9, false, ((mkRat (19129) 31250))⟩,
    ⟨9, 11, true, ((mkRat (475277) 500000))⟩,
    ⟨10, 0, false, ((mkRat (458367) 500000))⟩,
    ⟨11, 0, false, ((mkRat (219337) 250000))⟩,
    ⟨12, 6, false, ((mkRat (400811) 500000))⟩,
    ⟨13, 7, false, ((mkRat (583089) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (30419) 200000))⟩,
    ⟨15, 6, true, ((mkRat (95497) 500000))⟩,
    ⟨16, 12, true, ((mkRat (370881) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (111879) 200000))⟩,
    ⟨17, 13, true, ((mkRat (76941) 100000))⟩,
    ⟨18, 12, false, ((mkRat (364829) 500000))⟩,
    ⟨19, 7, true, ((mkRat (198259) 1000000))⟩,
    ⟨20, 6, true, ((mkRat (124869) 500000))⟩,
    ⟨21, 12, false, ((mkRat (324761) 500000))⟩,
    ⟨22, 13, false, ((mkRat (215251) 250000))⟩,
    ⟨23, 6, true, ((mkRat (63129) 200000))⟩,
    ⟨24, 6, false, ((mkRat (376637) 500000))⟩,
    ⟨0, 1, true, ((mkRat (276657) 500000))⟩,
    ⟨0, 2, true, ((mkRat (54463) 500000))⟩,
    ⟨2, 0, true, ((mkRat (66797) 125000))⟩,
    ⟨3, 0, true, ((mkRat (762851) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (106001) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (204651) 250000))⟩,
    ⟨5, 1, false, ((mkRat (7927) 10000))⟩,
    ⟨25, 1, false, ((mkRat (79219) 100000))⟩,
    ⟨6, 3, false, ((mkRat (30471) 250000))⟩,
    ⟨6, 10, true, ((mkRat (800001) 1000000))⟩,
    ⟨6, 11, true, ((mkRat (241123) 250000))⟩,
    ⟨7, 2, false, ((mkRat (73563) 500000))⟩,
    ⟨7, 8, true, ((mkRat (99107) 100000))⟩,
    ⟨7, 9, true, ((mkRat (71741) 125000))⟩,
    ⟨7, 10, false, ((mkRat (50949) 62500))⟩,
    ⟨9, 9, false, ((mkRat (60659) 100000))⟩,
    ⟨9, 11, true, ((mkRat (973829) 1000000))⟩,
    ⟨11, 0, false, ((mkRat (34911) 40000))⟩,
    ⟨13, 7, false, ((mkRat (36071) 62500))⟩,
    ⟨17, 9, false, ((mkRat (602553) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (306503) 500000))⟩,
    ⟨17, 13, true, ((mkRat (33737) 40000))⟩,
    ⟨19, 7, true, ((mkRat (274157) 1000000))⟩,
    ⟨21, 10, true, ((mkRat (801347) 1000000))⟩,
    ⟨21, 11, false, ((mkRat (62079) 62500))⟩,
    ⟨21, 12, false, ((mkRat (15631) 25000))⟩,
    ⟨21, 13, true, ((mkRat (846389) 1000000))⟩,
    ⟨26, 6, false, ((mkRat (696781) 1000000))⟩,
    ⟨26, 7, false, ((mkRat (68841) 125000))⟩,
    ⟨22, 0, true, ((mkRat (852537) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (197423) 200000))⟩,
    ⟨22, 13, false, ((mkRat (170221) 200000))⟩,
    ⟨23, 6, true, ((mkRat (199983) 500000))⟩,
    ⟨27, 6, true, ((mkRat (439149) 1000000))⟩,
    ⟨27, 7, false, ((mkRat (22501) 50000))⟩,
    ⟨0, 1, true, ((mkRat (632111) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (29349) 250000))⟩,
    ⟨3, 3, true, ((mkRat (26639) 250000))⟩,
    ⟨5, 1, false, ((mkRat (155147) 200000))⟩,
    ⟨25, 1, false, ((mkRat (768007) 1000000))⟩,
    ⟨6, 3, false, ((mkRat (2943) 25000))⟩,
    ⟨6, 10, true, ((mkRat (12564) 15625))⟩,
    ⟨7, 2, false, ((mkRat (127831) 1000000))⟩,
    ⟨7, 8, true, ((mkRat (997649) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (296059) 500000))⟩,
    ⟨7, 10, false, ((mkRat (80831) 100000))⟩,
    ⟨9, 3, false, ((mkRat (13703) 125000))⟩,
    ⟨9, 9, false, ((mkRat (37117) 62500))⟩,
    ⟨9, 10, true, ((mkRat (805293) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (991883) 1000000))⟩,
    ⟨11, 0, false, ((mkRat (217177) 250000))⟩],
    [((mkRat (852537) 1000000), (mkRat (217177) 250000)), ((mkRat (632111) 1000000), (mkRat (768007) 1000000)), ((mkRat (29349) 250000), (mkRat (127831) 1000000)), ((mkRat (26639) 250000), (mkRat (13703) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (439149) 1000000), (mkRat (696781) 1000000)), ((mkRat (274157) 1000000), (mkRat (22501) 50000)), ((mkRat (997649) 1000000), 1), ((mkRat (296059) 500000), (mkRat (37117) 62500)), ((mkRat (805293) 1000000), (mkRat (80831) 100000)), ((mkRat (991883) 1000000), (mkRat (62079) 62500)), ((mkRat (306503) 500000), (mkRat (15631) 25000)), ((mkRat (846389) 1000000), (mkRat (170221) 200000))]⟩⟩

def ppmp_node_rmpppmmmmEnd : CoordinateLeaf := ⟨ppmp_node_rmpppmmmmStage0, 28⟩

def ppmp_node_rmpppmmmmStage0Input : Box := [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]

def ppmp_node_rmpppmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmpppmmmmStage0SignData1 : List SignStep := (ppmp_node_rmpppmmmmStage0.signs.drop 0).take 8
def ppmp_node_rmpppmmmmStage0Facts1 : List SFact := ppmp_node_rmpppmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmmmmStage0Facts0
theorem ppmp_node_rmpppmmmmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts0 ppmp_node_rmpppmmmmStage0SignData1 = some ppmp_node_rmpppmmmmStage0Facts1 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0SignData2 : List SignStep := (ppmp_node_rmpppmmmmStage0.signs.drop 8).take 8
def ppmp_node_rmpppmmmmStage0Facts2 : List SFact := ppmp_node_rmpppmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmmmmStage0Facts1
theorem ppmp_node_rmpppmmmmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts1 ppmp_node_rmpppmmmmStage0SignData2 = some ppmp_node_rmpppmmmmStage0Facts2 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0SignData3 : List SignStep := (ppmp_node_rmpppmmmmStage0.signs.drop 16).take 5
def ppmp_node_rmpppmmmmStage0Facts3 : List SFact := ppmp_node_rmpppmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmmmmStage0Facts2
theorem ppmp_node_rmpppmmmmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts2 ppmp_node_rmpppmmmmStage0SignData3 = some ppmp_node_rmpppmmmmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts0 ppmp_node_rmpppmmmmStage0.signs = some ppmp_node_rmpppmmmmStage0Facts3 := by
  let chunks := ppmp_node_rmpppmmmmStage0SignData1 ++ (ppmp_node_rmpppmmmmStage0SignData2 ++ (ppmp_node_rmpppmmmmStage0SignData3))
  have hSteps : chunks = ppmp_node_rmpppmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts0 steps = some ppmp_node_rmpppmmmmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmpppmmmmStage0Signs1_checked (replaySigns_compose ppmp_node_rmpppmmmmStage0Signs2_checked (ppmp_node_rmpppmmmmStage0Signs3_checked)))

theorem ppmp_node_rmpppmmmmStage0Seeds0_checked :
    (listSlice ppmp_node_rmpppmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Seeds1_checked :
    (listSlice ppmp_node_rmpppmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Seeds2_checked :
    (listSlice ppmp_node_rmpppmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Seeds3_checked :
    (listSlice ppmp_node_rmpppmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Seeds4_checked :
    (listSlice ppmp_node_rmpppmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Seeds5_checked :
    (listSlice ppmp_node_rmpppmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Seeds6_checked :
    (listSlice ppmp_node_rmpppmmmmStage0.area.seeds (48,3)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Seeds_checked : ppmp_node_rmpppmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmmmmStage0Seeds0_checked, ppmp_node_rmpppmmmmStage0Seeds1_checked, ppmp_node_rmpppmmmmStage0Seeds2_checked, ppmp_node_rmpppmmmmStage0Seeds3_checked, ppmp_node_rmpppmmmmStage0Seeds4_checked, ppmp_node_rmpppmmmmStage0Seeds5_checked, ppmp_node_rmpppmmmmStage0Seeds6_checked]

def ppmp_node_rmpppmmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (82753328237) 500000000000))⟩,
    ⟨13, true, ((mkRat (414839) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨19, true, ((mkRat (38405379781) 250000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (199483) 500000))⟩,
    ⟨34, true, ((mkRat (118469530919) 125000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (169287955257) 250000000000))⟩,
    ⟨49, true, ((mkRat (21895899871) 125000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (481483) 500000))⟩,
    ⟨18, false, ((mkRat (392847276013) 500000000000))⟩,
    ⟨37, false, ((mkRat (1050018813) 2000000000))⟩,
    ⟨38, false, ((mkRat (94693299193) 100000000000))⟩,
    ⟨39, false, ((mkRat (20777262121) 25000000000))⟩,
    ⟨47, false, ((mkRat (242963505639) 250000000000))⟩,
    ⟨48, false, ((mkRat (93745092693) 125000000000))⟩,
    ⟨123, false, ((mkRat (41985942461) 62500000000))⟩,
    ⟨128, false, ((mkRat (423446467153) 500000000000))⟩,
    ⟨234, false, ((mkRat (33576318791) 50000000000))⟩,
    ⟨247, false, ((mkRat (78615518873) 100000000000))⟩,
    ⟨248, false, ((mkRat (143871) 200000))⟩,
    ⟨348, false, ((mkRat (12847536429) 20000000000))⟩,
    ⟨478, false, ((mkRat (101932747371) 200000000000))⟩,
    ⟨18, true, ((mkRat (339621) 1000000))⟩,
    ⟨48, true, ((mkRat (361167) 1000000))⟩,
    ⟨49, false, ((mkRat (563961) 1000000))⟩,
    ⟨468, false, ((mkRat (106671) 200000))⟩,
    ⟨36, true, ((mkRat (99593) 1000000))⟩,
    ⟨238, true, ((mkRat (115103) 1000000))⟩,
    ⟨37, true, ((mkRat (72067) 500000))⟩,
    ⟨347, true, ((mkRat (135547) 1000000))⟩,
    ⟨124, true, ((mkRat (67767) 500000))⟩,
    ⟨134, true, ((mkRat (1373) 8000))⟩,
    ⟨147, true, ((mkRat (127001) 1000000))⟩,
    ⟨46, true, ((mkRat (20143) 100000))⟩,
    ⟨349, true, ((mkRat (921) 8000))⟩,
    ⟨16, true, ((mkRat (26561) 200000))⟩,
    ⟨346, true, ((mkRat (6731) 62500))⟩,
    ⟨19, true, ((mkRat (55731) 250000))⟩,
    ⟨18, true, ((mkRat (102231) 250000))⟩,
    ⟨49, true, ((mkRat (23179) 100000))⟩,
    ⟨48, true, ((mkRat (41779) 100000))⟩,
    ⟨234, true, ((mkRat (4589) 15625))⟩,
    ⟨124, true, ((mkRat (68721) 500000))⟩,
    ⟨467, true, ((mkRat (181311) 1000000))⟩,
    ⟨469, true, ((mkRat (21891) 200000))⟩,
    ⟨49, false, ((mkRat (561413) 1000000))⟩,
    ⟨236, true, ((mkRat (22441) 200000))⟩,
    ⟨16, true, ((mkRat (40491) 250000))⟩,
    ⟨46, true, ((mkRat (167) 800))⟩,
    ⟨126, true, ((mkRat (10749) 100000))⟩,
    ⟨47, true, ((mkRat (135747) 200000))⟩,
    ⟨247, true, ((mkRat (209957) 500000))⟩,
    ⟨348, true, ((mkRat (173379) 500000))⟩,
    ⟨468, true, ((mkRat (59091) 200000))⟩,
    ⟨36, true, ((mkRat (121653) 1000000))⟩,
    ⟨346, true, ((mkRat (28303) 250000))⟩,
    ⟨37, true, ((mkRat (150027) 1000000))⟩,
    ⟨347, true, ((mkRat (148019) 1000000))⟩,
    ⟨134, true, ((mkRat (176069) 1000000))⟩,
    ⟨147, true, ((mkRat (799) 6250))⟩,
    ⟨46, true, ((mkRat (217877) 1000000))⟩,
    ⟨349, true, ((mkRat (31499) 250000))⟩,
    ⟨249, true, ((mkRat (203259) 1000000))⟩,
    ⟨19, true, ((mkRat (60727) 250000))⟩,
    ⟨18, true, ((mkRat (107227) 250000))⟩,
    ⟨49, true, ((mkRat (242661) 1000000))⟩,
    ⟨48, true, ((mkRat (428661) 1000000))⟩,
    ⟨234, true, ((mkRat (318417) 1000000))⟩,
    ⟨467, true, ((mkRat (184437) 1000000))⟩,
    ⟨236, true, ((mkRat (11457) 100000))⟩,
    ⟨469, true, ((mkRat (113543) 1000000))⟩,
    ⟨16, true, ((mkRat (166207) 1000000))⟩,
    ⟨46, true, ((mkRat (109641) 500000))⟩,
    ⟨468, true, ((mkRat (299543) 1000000))⟩,
    ⟨36, true, ((mkRat (1946) 15625))⟩,
    ⟨346, true, ((mkRat (57151) 500000))⟩,
    ⟨37, true, ((mkRat (75877) 500000))⟩,
    ⟨347, true, ((mkRat (148651) 1000000))⟩,
    ⟨134, true, ((mkRat (17787) 100000))⟩,
    ⟨46, true, ((mkRat (221549) 1000000))⟩,
    ⟨349, true, ((mkRat (12781) 100000))⟩,
    ⟨19, true, ((mkRat (248299) 1000000))⟩,
    ⟨18, true, ((mkRat (434299) 1000000))⟩,
    ⟨49, true, ((mkRat (9779) 40000))⟩,
    ⟨48, true, ((mkRat (17219) 40000))⟩,
    ⟨234, true, ((mkRat (20117) 62500))⟩,
    ⟨467, true, ((mkRat (36927) 200000))⟩,
    ⟨236, true, ((mkRat (114901) 1000000))⟩,
    ⟨469, true, ((mkRat (56917) 500000))⟩,
    ⟨16, true, ((mkRat (41829) 250000))⟩,
    ⟨46, true, ((mkRat (27723) 125000))⟩,
    ⟨468, true, ((mkRat (149917) 500000))⟩,
    ⟨36, true, ((mkRat (5013) 40000))⟩,
    ⟨346, true, ((mkRat (114679) 1000000))⟩,
    ⟨37, true, ((mkRat (151841) 1000000))⟩,
    ⟨347, true, ((mkRat (148683) 1000000))⟩,
    ⟨134, true, ((mkRat (178171) 1000000))⟩,
    ⟨46, true, ((mkRat (44389) 200000))⟩,
    ⟨349, true, ((mkRat (25619) 200000))⟩,
    ⟨19, true, ((mkRat (31201) 125000))⟩,
    ⟨389, true, ((mkRat (29863) 250000))⟩,
    ⟨18, true, ((mkRat (54451) 125000))⟩,
    ⟨49, true, ((mkRat (6119) 25000))⟩,
    ⟨48, true, ((mkRat (10769) 25000))⟩,
    ⟨234, true, ((mkRat (16129) 50000))⟩,
    ⟨467, true, ((mkRat (36933) 200000))⟩,
    ⟨236, true, ((mkRat (114969) 1000000))⟩,
    ⟨469, true, ((mkRat (113879) 1000000))⟩,
    ⟨16, true, ((mkRat (83757) 500000))⟩,
    ⟨46, true, ((mkRat (110991) 500000))⟩,
    ⟨468, true, ((mkRat (299879) 1000000))⟩,
    ⟨36, true, ((mkRat (1959) 15625))⟩,
    ⟨346, true, ((mkRat (14341) 125000))⟩,
    ⟨37, true, ((mkRat (75923) 500000))⟩,
    ⟨347, true, ((mkRat (29737) 200000))⟩,
    ⟨134, true, ((mkRat (89109) 500000))⟩,
    ⟨46, true, ((mkRat (222007) 1000000))⟩,
    ⟨349, true, ((mkRat (6407) 50000))⟩,
    ⟨19, true, ((mkRat (124953) 500000))⟩,
    ⟨18, true, ((mkRat (217953) 500000))⟩,
    ⟨49, true, ((mkRat (48961) 200000))⟩,
    ⟨48, true, ((mkRat (86161) 200000))⟩,
    ⟨234, true, ((mkRat (322697) 1000000))⟩,
    ⟨467, true, ((mkRat (184669) 1000000))⟩,
    ⟨236, true, ((mkRat (5749) 50000))⟩,
    ⟨469, true, ((mkRat (56943) 500000))⟩,
    ⟨16, true, ((mkRat (167557) 1000000))⟩,
    ⟨46, true, ((mkRat (222013) 1000000))⟩,
    ⟨367, true, ((mkRat (100199) 1000000))⟩,
    ⟨468, true, ((mkRat (149943) 500000))⟩,
    ⟨36, true, ((mkRat (62691) 500000))⟩,
    ⟨346, true, ((mkRat (22947) 200000))⟩,
    ⟨134, true, ((mkRat (7129) 40000))⟩,
    ⟨46, true, ((mkRat (222017) 1000000))⟩,
    ⟨349, true, ((mkRat (64073) 500000))⟩,
    ⟨19, true, ((mkRat (249971) 1000000))⟩,
    ⟨18, true, ((mkRat (435971) 1000000))⟩,
    ⟨49, true, ((mkRat (244811) 1000000))⟩,
    ⟨234, true, ((mkRat (64543) 200000))⟩,
    ⟨467, true, ((mkRat (18467) 100000))⟩,
    ⟨236, true, ((mkRat (57491) 500000))⟩,
    ⟨123, true, ((mkRat (19717) 62500))⟩,
    ⟨134, true, ((mkRat (89113) 500000))⟩,
    ⟨349, true, ((mkRat (128147) 1000000))⟩,
    ⟨19, true, ((mkRat (49997) 200000))⟩,
    ⟨18, true, ((mkRat (87197) 200000))⟩,
    ⟨49, true, ((mkRat (61203) 250000))⟩,
    ⟨48, true, ((mkRat (107703) 250000))⟩,
    ⟨469, true, ((mkRat (3559) 31250))⟩,
    ⟨468, true, ((mkRat (18743) 62500))⟩,
    ⟨134, true, ((mkRat (178227) 1000000))⟩,
    ⟨46, true, ((mkRat (222019) 1000000))⟩,
    ⟨349, true, ((mkRat (32037) 250000))⟩,
    ⟨19, true, ((mkRat (62497) 250000))⟩,
    ⟨18, true, ((mkRat (108997) 250000))⟩,
    ⟨49, true, ((mkRat (244813) 1000000))⟩,
    ⟨48, true, ((mkRat (430813) 1000000))⟩,
    ⟨36, true, ((mkRat (125383) 1000000))⟩,
    ⟨16, true, ((mkRat (167569) 1000000))⟩,
    ⟨346, true, ((mkRat (114737) 1000000))⟩,
    ⟨19, true, ((mkRat (249989) 1000000))⟩,
    ⟨18, true, ((mkRat (435989) 1000000))⟩,
    ⟨234, true, ((mkRat (322719) 1000000))⟩]
theorem ppmp_node_rmpppmmmmStage0Records_eq : ppmp_node_rmpppmmmmStage0Records = ppmp_node_rmpppmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpppmmmmStage0Area0_checked :
    ppmp_node_rmpppmmmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Area1_checked :
    ppmp_node_rmpppmmmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Area2_checked :
    ppmp_node_rmpppmmmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Area3_checked :
    ppmp_node_rmpppmmmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Area4_checked :
    ppmp_node_rmpppmmmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Area5_checked :
    ppmp_node_rmpppmmmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Area6_checked :
    ppmp_node_rmpppmmmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Area7_checked :
    ppmp_node_rmpppmmmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Area8_checked :
    ppmp_node_rmpppmmmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Area9_checked :
    ppmp_node_rmpppmmmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Area10_checked :
    ppmp_node_rmpppmmmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Area11_checked :
    ppmp_node_rmpppmmmmStage0.area.checkSlice .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records (132,9) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Area_checked :
    ppmp_node_rmpppmmmmStage0.area.check .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpppmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 9)] ppmp_node_rmpppmmmmStage0Records_eq (by decide +kernel) ppmp_node_rmpppmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmmmmStage0Area0_checked, ppmp_node_rmpppmmmmStage0Area1_checked, ppmp_node_rmpppmmmmStage0Area2_checked, ppmp_node_rmpppmmmmStage0Area3_checked, ppmp_node_rmpppmmmmStage0Area4_checked, ppmp_node_rmpppmmmmStage0Area5_checked, ppmp_node_rmpppmmmmStage0Area6_checked, ppmp_node_rmpppmmmmStage0Area7_checked, ppmp_node_rmpppmmmmStage0Area8_checked, ppmp_node_rmpppmmmmStage0Area9_checked, ppmp_node_rmpppmmmmStage0Area10_checked, ppmp_node_rmpppmmmmStage0Area11_checked]

theorem ppmp_node_rmpppmmmmStage0Factors0_checked :
    (listSlice ppmp_node_rmpppmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Factors1_checked :
    (listSlice ppmp_node_rmpppmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Factors2_checked :
    (listSlice ppmp_node_rmpppmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Factors3_checked :
    (listSlice ppmp_node_rmpppmmmmStage0.coordinate.factors (24,5)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Factors_checked : ppmp_node_rmpppmmmmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmmmmStage0Factors0_checked, ppmp_node_rmpppmmmmStage0Factors1_checked, ppmp_node_rmpppmmmmStage0Factors2_checked, ppmp_node_rmpppmmmmStage0Factors3_checked]

def ppmp_node_rmpppmmmmStage0CutData1 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmpppmmmmStage0CutBox1 : Box := [((mkRat (267179) 500000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868819) 1000000)), ((mkRat (107037) 1000000), (mkRat (116551) 500000)), ((mkRat (1509) 15625), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (496763) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmmmmStage0Cut1_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0CutData1 = some ppmp_node_rmpppmmmmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData2 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmpppmmmmStage0CutBox2 : Box := [((mkRat (267179) 500000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (853789) 1000000)), ((mkRat (107037) 1000000), (mkRat (84039) 500000)), ((mkRat (1509) 15625), (mkRat (121911) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (49411) 62500), (mkRat (815911) 1000000)), ((mkRat (916217) 1000000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmmmmStage0Cut2_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox1 ppmp_node_rmpppmmmmStage0CutData2 = some ppmp_node_rmpppmmmmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData3 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmpppmmmmStage0CutBox3 : Box := [((mkRat (267179) 500000), (mkRat (184201) 200000)), ((mkRat (199483) 500000), (mkRat (853789) 1000000)), ((mkRat (107037) 1000000), (mkRat (84039) 500000)), ((mkRat (1509) 15625), (mkRat (121911) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (492101) 500000), 1), ((mkRat (68889) 125000), (mkRat (19129) 31250)), ((mkRat (49411) 62500), (mkRat (203971) 250000)), ((mkRat (916217) 1000000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmmmmStage0Cut3_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox2 ppmp_node_rmpppmmmmStage0CutData3 = some ppmp_node_rmpppmmmmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData4 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmpppmmmmStage0CutBox4 : Box := [((mkRat (267179) 500000), (mkRat (219337) 250000)), ((mkRat (199483) 500000), (mkRat (853789) 1000000)), ((mkRat (107037) 1000000), (mkRat (84039) 500000)), ((mkRat (1509) 15625), (mkRat (121911) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (400811) 500000)), ((mkRat (141691) 1000000), (mkRat (583089) 1000000)), ((mkRat (492101) 500000), 1), ((mkRat (68889) 125000), (mkRat (19129) 31250)), ((mkRat (49411) 62500), (mkRat (203971) 250000)), ((mkRat (475277) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmmmmStage0Cut4_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox3 ppmp_node_rmpppmmmmStage0CutData4 = some ppmp_node_rmpppmmmmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData5 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmpppmmmmStage0CutBox5 : Box := [((mkRat (267179) 500000), (mkRat (219337) 250000)), ((mkRat (199483) 500000), (mkRat (853789) 1000000)), ((mkRat (107037) 1000000), (mkRat (84039) 500000)), ((mkRat (1509) 15625), (mkRat (121911) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (95497) 500000), (mkRat (400811) 500000)), ((mkRat (30419) 200000), (mkRat (583089) 1000000)), ((mkRat (492101) 500000), 1), ((mkRat (68889) 125000), (mkRat (19129) 31250)), ((mkRat (49411) 62500), (mkRat (203971) 250000)), ((mkRat (475277) 500000), 1), ((mkRat (111879) 200000), (mkRat (759719) 1000000)), ((mkRat (76941) 100000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmmmmStage0Cut5_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox4 ppmp_node_rmpppmmmmStage0CutData5 = some ppmp_node_rmpppmmmmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData6 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rmpppmmmmStage0CutBox6 : Box := [((mkRat (267179) 500000), (mkRat (219337) 250000)), ((mkRat (199483) 500000), (mkRat (853789) 1000000)), ((mkRat (107037) 1000000), (mkRat (84039) 500000)), ((mkRat (1509) 15625), (mkRat (121911) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (124869) 500000), (mkRat (400811) 500000)), ((mkRat (198259) 1000000), (mkRat (583089) 1000000)), ((mkRat (492101) 500000), 1), ((mkRat (68889) 125000), (mkRat (19129) 31250)), ((mkRat (49411) 62500), (mkRat (203971) 250000)), ((mkRat (475277) 500000), 1), ((mkRat (111879) 200000), (mkRat (324761) 500000)), ((mkRat (76941) 100000), (mkRat (215251) 250000))]
theorem ppmp_node_rmpppmmmmStage0Cut6_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox5 ppmp_node_rmpppmmmmStage0CutData6 = some ppmp_node_rmpppmmmmStage0CutBox6 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData7 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rmpppmmmmStage0CutBox7 : Box := [((mkRat (66797) 125000), (mkRat (219337) 250000)), ((mkRat (276657) 500000), (mkRat (853789) 1000000)), ((mkRat (54463) 500000), (mkRat (84039) 500000)), ((mkRat (1509) 15625), (mkRat (121911) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63129) 200000), (mkRat (376637) 500000)), ((mkRat (198259) 1000000), (mkRat (583089) 1000000)), ((mkRat (492101) 500000), 1), ((mkRat (68889) 125000), (mkRat (19129) 31250)), ((mkRat (49411) 62500), (mkRat (203971) 250000)), ((mkRat (475277) 500000), 1), ((mkRat (111879) 200000), (mkRat (324761) 500000)), ((mkRat (76941) 100000), (mkRat (215251) 250000))]
theorem ppmp_node_rmpppmmmmStage0Cut7_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox6 ppmp_node_rmpppmmmmStage0CutData7 = some ppmp_node_rmpppmmmmStage0CutBox7 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData8 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rmpppmmmmStage0CutBox8 : Box := [((mkRat (762851) 1000000), (mkRat (219337) 250000)), ((mkRat (276657) 500000), (mkRat (79219) 100000)), ((mkRat (54463) 500000), (mkRat (84039) 500000)), ((mkRat (106001) 1000000), (mkRat (121911) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63129) 200000), (mkRat (376637) 500000)), ((mkRat (198259) 1000000), (mkRat (583089) 1000000)), ((mkRat (492101) 500000), 1), ((mkRat (68889) 125000), (mkRat (19129) 31250)), ((mkRat (49411) 62500), (mkRat (203971) 250000)), ((mkRat (475277) 500000), 1), ((mkRat (111879) 200000), (mkRat (324761) 500000)), ((mkRat (76941) 100000), (mkRat (215251) 250000))]
theorem ppmp_node_rmpppmmmmStage0Cut8_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox7 ppmp_node_rmpppmmmmStage0CutData8 = some ppmp_node_rmpppmmmmStage0CutBox8 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData9 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rmpppmmmmStage0CutBox9 : Box := [((mkRat (762851) 1000000), (mkRat (219337) 250000)), ((mkRat (276657) 500000), (mkRat (79219) 100000)), ((mkRat (54463) 500000), (mkRat (73563) 500000)), ((mkRat (106001) 1000000), (mkRat (30471) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63129) 200000), (mkRat (376637) 500000)), ((mkRat (198259) 1000000), (mkRat (583089) 1000000)), ((mkRat (99107) 100000), 1), ((mkRat (68889) 125000), (mkRat (19129) 31250)), ((mkRat (800001) 1000000), (mkRat (203971) 250000)), ((mkRat (241123) 250000), 1), ((mkRat (111879) 200000), (mkRat (324761) 500000)), ((mkRat (76941) 100000), (mkRat (215251) 250000))]
theorem ppmp_node_rmpppmmmmStage0Cut9_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox8 ppmp_node_rmpppmmmmStage0CutData9 = some ppmp_node_rmpppmmmmStage0CutBox9 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData10 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rmpppmmmmStage0CutBox10 : Box := [((mkRat (762851) 1000000), (mkRat (34911) 40000)), ((mkRat (276657) 500000), (mkRat (79219) 100000)), ((mkRat (54463) 500000), (mkRat (73563) 500000)), ((mkRat (106001) 1000000), (mkRat (30471) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63129) 200000), (mkRat (376637) 500000)), ((mkRat (198259) 1000000), (mkRat (583089) 1000000)), ((mkRat (99107) 100000), 1), ((mkRat (71741) 125000), (mkRat (60659) 100000)), ((mkRat (800001) 1000000), (mkRat (50949) 62500)), ((mkRat (973829) 1000000), 1), ((mkRat (111879) 200000), (mkRat (324761) 500000)), ((mkRat (76941) 100000), (mkRat (215251) 250000))]
theorem ppmp_node_rmpppmmmmStage0Cut10_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox9 ppmp_node_rmpppmmmmStage0CutData10 = some ppmp_node_rmpppmmmmStage0CutBox10 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData11 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rmpppmmmmStage0CutBox11 : Box := [((mkRat (762851) 1000000), (mkRat (34911) 40000)), ((mkRat (276657) 500000), (mkRat (79219) 100000)), ((mkRat (54463) 500000), (mkRat (73563) 500000)), ((mkRat (106001) 1000000), (mkRat (30471) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63129) 200000), (mkRat (376637) 500000)), ((mkRat (274157) 1000000), (mkRat (36071) 62500)), ((mkRat (99107) 100000), 1), ((mkRat (71741) 125000), (mkRat (602553) 1000000)), ((mkRat (800001) 1000000), (mkRat (50949) 62500)), ((mkRat (973829) 1000000), 1), ((mkRat (306503) 500000), (mkRat (324761) 500000)), ((mkRat (33737) 40000), (mkRat (215251) 250000))]
theorem ppmp_node_rmpppmmmmStage0Cut11_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox10 ppmp_node_rmpppmmmmStage0CutData11 = some ppmp_node_rmpppmmmmStage0CutBox11 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData12 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rmpppmmmmStage0CutBox12 : Box := [((mkRat (762851) 1000000), (mkRat (34911) 40000)), ((mkRat (276657) 500000), (mkRat (79219) 100000)), ((mkRat (54463) 500000), (mkRat (73563) 500000)), ((mkRat (106001) 1000000), (mkRat (30471) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63129) 200000), (mkRat (696781) 1000000)), ((mkRat (274157) 1000000), (mkRat (36071) 62500)), ((mkRat (99107) 100000), 1), ((mkRat (71741) 125000), (mkRat (602553) 1000000)), ((mkRat (801347) 1000000), (mkRat (50949) 62500)), ((mkRat (973829) 1000000), (mkRat (62079) 62500)), ((mkRat (306503) 500000), (mkRat (15631) 25000)), ((mkRat (846389) 1000000), (mkRat (215251) 250000))]
theorem ppmp_node_rmpppmmmmStage0Cut12_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox11 ppmp_node_rmpppmmmmStage0CutData12 = some ppmp_node_rmpppmmmmStage0CutBox12 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData13 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rmpppmmmmStage0CutBox13 : Box := [((mkRat (852537) 1000000), (mkRat (34911) 40000)), ((mkRat (276657) 500000), (mkRat (79219) 100000)), ((mkRat (54463) 500000), (mkRat (73563) 500000)), ((mkRat (106001) 1000000), (mkRat (30471) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (199983) 500000), (mkRat (696781) 1000000)), ((mkRat (274157) 1000000), (mkRat (68841) 125000)), ((mkRat (99107) 100000), 1), ((mkRat (71741) 125000), (mkRat (602553) 1000000)), ((mkRat (801347) 1000000), (mkRat (50949) 62500)), ((mkRat (197423) 200000), (mkRat (62079) 62500)), ((mkRat (306503) 500000), (mkRat (15631) 25000)), ((mkRat (846389) 1000000), (mkRat (170221) 200000))]
theorem ppmp_node_rmpppmmmmStage0Cut13_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox12 ppmp_node_rmpppmmmmStage0CutData13 = some ppmp_node_rmpppmmmmStage0CutBox13 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData14 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 65).take 5
def ppmp_node_rmpppmmmmStage0CutBox14 : Box := [((mkRat (852537) 1000000), (mkRat (34911) 40000)), ((mkRat (632111) 1000000), (mkRat (79219) 100000)), ((mkRat (29349) 250000), (mkRat (73563) 500000)), ((mkRat (26639) 250000), (mkRat (30471) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (439149) 1000000), (mkRat (696781) 1000000)), ((mkRat (274157) 1000000), (mkRat (22501) 50000)), ((mkRat (99107) 100000), 1), ((mkRat (71741) 125000), (mkRat (602553) 1000000)), ((mkRat (801347) 1000000), (mkRat (50949) 62500)), ((mkRat (197423) 200000), (mkRat (62079) 62500)), ((mkRat (306503) 500000), (mkRat (15631) 25000)), ((mkRat (846389) 1000000), (mkRat (170221) 200000))]
theorem ppmp_node_rmpppmmmmStage0Cut14_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox13 ppmp_node_rmpppmmmmStage0CutData14 = some ppmp_node_rmpppmmmmStage0CutBox14 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData15 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 70).take 5
def ppmp_node_rmpppmmmmStage0CutBox15 : Box := [((mkRat (852537) 1000000), (mkRat (34911) 40000)), ((mkRat (632111) 1000000), (mkRat (768007) 1000000)), ((mkRat (29349) 250000), (mkRat (127831) 1000000)), ((mkRat (26639) 250000), (mkRat (2943) 25000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (439149) 1000000), (mkRat (696781) 1000000)), ((mkRat (274157) 1000000), (mkRat (22501) 50000)), ((mkRat (99107) 100000), 1), ((mkRat (71741) 125000), (mkRat (602553) 1000000)), ((mkRat (12564) 15625), (mkRat (50949) 62500)), ((mkRat (197423) 200000), (mkRat (62079) 62500)), ((mkRat (306503) 500000), (mkRat (15631) 25000)), ((mkRat (846389) 1000000), (mkRat (170221) 200000))]
theorem ppmp_node_rmpppmmmmStage0Cut15_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox14 ppmp_node_rmpppmmmmStage0CutData15 = some ppmp_node_rmpppmmmmStage0CutBox15 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData16 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 75).take 5
def ppmp_node_rmpppmmmmStage0CutBox16 : Box := [((mkRat (852537) 1000000), (mkRat (34911) 40000)), ((mkRat (632111) 1000000), (mkRat (768007) 1000000)), ((mkRat (29349) 250000), (mkRat (127831) 1000000)), ((mkRat (26639) 250000), (mkRat (13703) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (439149) 1000000), (mkRat (696781) 1000000)), ((mkRat (274157) 1000000), (mkRat (22501) 50000)), ((mkRat (997649) 1000000), 1), ((mkRat (296059) 500000), (mkRat (37117) 62500)), ((mkRat (12564) 15625), (mkRat (80831) 100000)), ((mkRat (197423) 200000), (mkRat (62079) 62500)), ((mkRat (306503) 500000), (mkRat (15631) 25000)), ((mkRat (846389) 1000000), (mkRat (170221) 200000))]
theorem ppmp_node_rmpppmmmmStage0Cut16_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox15 ppmp_node_rmpppmmmmStage0CutData16 = some ppmp_node_rmpppmmmmStage0CutBox16 := by
  decide +kernel

def ppmp_node_rmpppmmmmStage0CutData17 : List Cut := (ppmp_node_rmpppmmmmStage0.coordinate.updates.drop 80).take 3
def ppmp_node_rmpppmmmmStage0CutBox17 : Box := [((mkRat (852537) 1000000), (mkRat (217177) 250000)), ((mkRat (632111) 1000000), (mkRat (768007) 1000000)), ((mkRat (29349) 250000), (mkRat (127831) 1000000)), ((mkRat (26639) 250000), (mkRat (13703) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (439149) 1000000), (mkRat (696781) 1000000)), ((mkRat (274157) 1000000), (mkRat (22501) 50000)), ((mkRat (997649) 1000000), 1), ((mkRat (296059) 500000), (mkRat (37117) 62500)), ((mkRat (805293) 1000000), (mkRat (80831) 100000)), ((mkRat (991883) 1000000), (mkRat (62079) 62500)), ((mkRat (306503) 500000), (mkRat (15631) 25000)), ((mkRat (846389) 1000000), (mkRat (170221) 200000))]
theorem ppmp_node_rmpppmmmmStage0Cut17_checked : fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0CutBox16 ppmp_node_rmpppmmmmStage0CutData17 = some ppmp_node_rmpppmmmmStage0CutBox17 := by
  decide +kernel

theorem ppmp_node_rmpppmmmmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0.coordinate.updates = some ppmp_node_rmpppmmmmStage0.coordinate.final := by
  let chunks := ppmp_node_rmpppmmmmStage0CutData1 ++ (ppmp_node_rmpppmmmmStage0CutData2 ++ (ppmp_node_rmpppmmmmStage0CutData3 ++ (ppmp_node_rmpppmmmmStage0CutData4 ++ (ppmp_node_rmpppmmmmStage0CutData5 ++ (ppmp_node_rmpppmmmmStage0CutData6 ++ (ppmp_node_rmpppmmmmStage0CutData7 ++ (ppmp_node_rmpppmmmmStage0CutData8 ++ (ppmp_node_rmpppmmmmStage0CutData9 ++ (ppmp_node_rmpppmmmmStage0CutData10 ++ (ppmp_node_rmpppmmmmStage0CutData11 ++ (ppmp_node_rmpppmmmmStage0CutData12 ++ (ppmp_node_rmpppmmmmStage0CutData13 ++ (ppmp_node_rmpppmmmmStage0CutData14 ++ (ppmp_node_rmpppmmmmStage0CutData15 ++ (ppmp_node_rmpppmmmmStage0CutData16 ++ (ppmp_node_rmpppmmmmStage0CutData17))))))))))))))))
  have hUpdates : chunks = ppmp_node_rmpppmmmmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmpppmmmmStage0CutBox17 = ppmp_node_rmpppmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0Input updates = some ppmp_node_rmpppmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut5_checked (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut6_checked (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut7_checked (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut8_checked (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut9_checked (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut10_checked (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut11_checked (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut12_checked (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut13_checked (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut14_checked (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut15_checked (fastRefineBox_compose ppmp_node_rmpppmmmmStage0Cut16_checked (ppmp_node_rmpppmmmmStage0Cut17_checked))))))))))))))))))

theorem ppmp_node_rmpppmmmmStage0Coordinate_checked :
    ppmp_node_rmpppmmmmStage0.coordinate.check .ppmp ppmp_node_rmpppmmmmStage0Input ppmp_node_rmpppmmmmStage0Facts3 ppmp_node_rmpppmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmpppmmmmStage0Factors_checked ppmp_node_rmpppmmmmStage0Cuts_checked

theorem ppmp_node_rmpppmmmmStage0_checked : ppmp_node_rmpppmmmmStage0.check .ppmp ppmp_node_rmpppmmmmStage0Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmpppmmmmStage0Signs_checked ppmp_node_rmpppmmmmStage0Area_checked (ppmp_node_rmpppmmmmStage0Records_eq ▸ ppmp_node_rmpppmmmmStage0Coordinate_checked)

theorem ppmp_node_rmpppmmmmEnd_checked : ppmp_node_rmpppmmmmEnd.check .ppmp [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply CoordinateLeaf.check_of_parts ppmp_node_rmpppmmmmStage0_checked
  decide +kernel

def ppmp_node_rmpppmmmm : Branch :=
  .coordinateEnd ppmp_node_rmpppmmmmEnd

theorem ppmp_node_rmpppmmmm_checked : ppmp_node_rmpppmmmm.check .ppmp [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmpppmmmmEnd.check .ppmp [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmpppmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
