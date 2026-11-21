module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmpppmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmpStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-181069656133) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-2112759517) 40000000000)),
    .box (0, 3, 9) true ((mkRat (-288084542533) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-96066460817) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-11671140693) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (7299080679) 125000000000)),
    .box (1, 6, 8) true ((mkRat (133830817) 6250000000)),
    .box (2, 4, 5) true ((mkRat (-313395799) 15625000000)),
    .box (2, 5, 7) false ((mkRat (-170743379747) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-41892457351) 200000000000)),
    .box (2, 5, 9) false ((mkRat (13054780069) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-24250344981) 100000000000)),
    .box (3, 5, 8) false ((mkRat (-64430156251) 200000000000)),
    .box (3, 5, 9) false ((mkRat (12334367001) 200000000000)),
    .box (4, 5, 7) true ((mkRat (-38034717603) 250000000000)),
    .box (4, 5, 9) true ((mkRat (1362405483) 250000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (342811126581) 500000000000)),
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (444731) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (109219) 250000))),
    (.floor (0, 2, 8) true, ((mkRat (98964318871) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (915956337801) 1000000000000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (718829648139) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (31815084321) 200000000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (49815115249) 62500000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (223193) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (39566069439) 40000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (122450550937) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (80301276657) 100000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (190617946741) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (157156643421) 200000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (21555939033) 31250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (388003) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (26719688487) 31250000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (388477214037) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (346152804189) 500000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [51, 37, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (76709) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [56, 37, 43], ⟨areaIndex (3, 5, 9), false, ((mkRat (118191) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [7, 1, 10, 0, 48], ⟨areaIndex (0, 1, 7), true, ((mkRat (338259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [4, 11, 5, 9, 52], ⟨areaIndex (0, 2, 5), true, ((mkRat (24639) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 11, 8, 9, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (96741) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [10, 11, 9, 14, 52], ⟨areaIndex (0, 5, 7), true, ((mkRat (115157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [26, 0, 18, 6, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (45863) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [25, 11, 31, 9, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (36949) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 9⟩), [39, 63, 10, 42, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (108697) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [17, 13, 26, 60, 18, 10, 50], ⟨areaIndex (1, 4, 6), true, ((mkRat (151861) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [25, 13, 30, 10, 26, 63, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (126023) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [13, 20, 44, 0, 66, 18, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (99761) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 21, 23, 2, 6, 16, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (121673) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [27, 2, 10, 70, 7, 21, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (13783) 100000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 38, 17, 13, 1, 33, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (5013) 31250))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [62, 45, 11, 36, 8, 42, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (120333) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [48, 62, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (70267) 100000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [73, 15, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (306333) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 18, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (337861) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [33, 18, 72], ⟨areaIndex (1, 3, 7), true, ((mkRat (21651) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 30, 68], ⟨areaIndex (3, 4, 5), true, ((mkRat (312023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [46, 16, 61, 2, 64, 18, 24], ⟨areaIndex (3, 5, 6), true, ((mkRat (51777) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 78, 9, 62, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (584129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [50, 33, 13, 64, 11, 31, 41], ⟨areaIndex (5, 6, 8), true, ((mkRat (25637) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [50, 33, 13, 64, 12, 32, 42], ⟨areaIndex (5, 6, 9), true, ((mkRat (114541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [58, 34, 69, 64, 75, 35, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (118863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [52, 65, 11, 9, 10, 75], ⟨areaIndex (0, 5, 7), true, ((mkRat (14799) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [52, 65, 11, 9, 13, 38, 83], ⟨areaIndex (5, 6, 7), true, ((mkRat (59037) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [74, 68, 79, 26, 28, 31], ⟨areaIndex (3, 6, 8), true, ((mkRat (132969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [56, 81, 86, 79, 76, 21, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (157637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [59, 82, 34, 79, 35, 41, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (122271) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [71, 2, 84], ⟨areaIndex (0, 1, 7), true, ((mkRat (174611) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [26, 18, 87], ⟨areaIndex (1, 3, 4), true, ((mkRat (343637) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [26, 79, 68], ⟨areaIndex (3, 4, 5), true, ((mkRat (322577) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [79, 33, 85], ⟨areaIndex (3, 5, 7), true, ((mkRat (78657) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [79, 34, 82], ⟨areaIndex (3, 5, 9), true, ((mkRat (62219) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [91, 11, 31, 9, 80], ⟨areaIndex (4, 5, 8), true, ((mkRat (3237) 20000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [70, 10, 92, 1, 77, 9, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (73759) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [90, 13, 26, 89, 18, 10, 50], ⟨areaIndex (1, 4, 6), true, ((mkRat (160617) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [91, 13, 79, 10, 26, 84, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (70283) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 38, 90, 13, 1, 33, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (166493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [95, 2, 84], ⟨areaIndex (0, 1, 7), true, ((mkRat (35891) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 18, 96], ⟨areaIndex (1, 3, 4), true, ((mkRat (346617) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [33, 18, 98], ⟨areaIndex (1, 3, 7), true, ((mkRat (352493) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 79, 97], ⟨areaIndex (3, 4, 5), true, ((mkRat (2107) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [50, 33, 13, 64, 12, 93, 42], ⟨areaIndex (5, 6, 9), true, ((mkRat (59129) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [52, 94, 11, 9, 13, 38, 88], ⟨areaIndex (5, 6, 7), true, ((mkRat (59239) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [79, 33, 104], ⟨areaIndex (3, 5, 7), true, ((mkRat (39379) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [79, 34, 103], ⟨areaIndex (3, 5, 9), true, ((mkRat (78703) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [70, 10, 105, 1, 101, 9, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (148127) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [100, 13, 26, 99, 18, 10, 50], ⟨areaIndex (1, 4, 6), true, ((mkRat (40521) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [102, 13, 79, 10, 26, 84, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (569) 4000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 38, 100, 13, 1, 33, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (166773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [107, 2, 84], ⟨areaIndex (0, 1, 7), true, ((mkRat (359519) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 18, 108], ⟨areaIndex (1, 3, 4), true, ((mkRat (87021) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [33, 18, 110], ⟨areaIndex (1, 3, 7), true, ((mkRat (352773) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 79, 109], ⟨areaIndex (3, 4, 5), true, ((mkRat (84701) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [50, 33, 13, 64, 12, 106, 42], ⟨areaIndex (5, 6, 9), true, ((mkRat (3709) 31250))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [79, 34, 115], ⟨areaIndex (3, 5, 9), true, ((mkRat (157621) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [70, 10, 105, 1, 113, 9, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (74077) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [112, 13, 26, 111, 18, 10, 50], ⟨areaIndex (1, 4, 6), true, ((mkRat (6493) 40000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [114, 13, 79, 10, 26, 84, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (28489) 200000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 38, 112, 13, 1, 33, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (166911) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [117, 2, 84], ⟨areaIndex (0, 1, 7), true, ((mkRat (179773) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 18, 118], ⟨areaIndex (1, 3, 4), true, ((mkRat (13933) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [33, 18, 120], ⟨areaIndex (1, 3, 7), true, ((mkRat (352911) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 79, 119], ⟨areaIndex (3, 4, 5), true, ((mkRat (338999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [50, 33, 13, 64, 12, 116, 42], ⟨areaIndex (5, 6, 9), true, ((mkRat (59369) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [79, 34, 125], ⟨areaIndex (3, 5, 9), true, ((mkRat (78823) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [70, 10, 105, 1, 123, 9, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (148167) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [122, 13, 26, 121, 18, 10, 50], ⟨areaIndex (1, 4, 6), true, ((mkRat (40589) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [124, 13, 79, 10, 26, 84, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (35617) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [127, 2, 84], ⟨areaIndex (0, 1, 7), true, ((mkRat (359559) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 18, 128], ⟨areaIndex (1, 3, 4), true, ((mkRat (87089) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 79, 129], ⟨areaIndex (3, 4, 5), true, ((mkRat (169511) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 132, 9, 62, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (55713) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [50, 33, 13, 64, 12, 126, 42], ⟨areaIndex (5, 6, 9), true, ((mkRat (14843) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [79, 34, 134], ⟨areaIndex (3, 5, 9), true, ((mkRat (157649) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [132, 11, 31, 9, 133], ⟨areaIndex (4, 5, 8), true, ((mkRat (172439) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [131, 13, 26, 130, 18, 10, 50], ⟨areaIndex (1, 4, 6), true, ((mkRat (162361) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [132, 13, 79, 10, 26, 84, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (14247) 100000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 38, 131, 13, 1, 33, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (166937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [136, 9, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (358439) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 18, 137], ⟨areaIndex (1, 3, 4), true, ((mkRat (348361) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [33, 18, 139], ⟨areaIndex (1, 3, 7), true, ((mkRat (352937) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 79, 138], ⟨areaIndex (3, 4, 5), true, ((mkRat (21189) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 143, 9, 62, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (69641) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [50, 33, 13, 64, 12, 135, 42], ⟨areaIndex (5, 6, 9), true, ((mkRat (23749) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [56, 81, 86, 79, 6, 9, 140], ⟨areaIndex (0, 4, 6), true, ((mkRat (345617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [56, 43, 37, 135, 141, 21, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (61783) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [79, 34, 145], ⟨areaIndex (3, 5, 9), true, ((mkRat (315299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [143, 11, 31, 9, 144], ⟨areaIndex (4, 5, 8), true, ((mkRat (4311) 25000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [70, 140, 31, 1, 19, 9, 48], ⟨areaIndex (1, 5, 8), true, ((mkRat (17459) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [143, 13, 79, 10, 26, 84, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (142471) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [70, 40, 31, 147, 150, 29, 55], ⟨areaIndex (4, 5, 9), true, ((mkRat (66259) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [149, 9, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (8961) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [152, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (159259) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 79, 151], ⟨areaIndex (3, 4, 5), true, ((mkRat (13561) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 155, 9, 62, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (557127) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 10 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 153 (0, 4, 8) false, [((mkRat (-8961) 25000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 142 (1, 3, 7) true, [((mkRat (-352937) 1000000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 22 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 105 (3, 5, 7) false, [((mkRat (-39379) 125000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 39 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 37 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 79 (3, 5, 6) false, [((mkRat (-51777) 500000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 9 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 11 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 18 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 156 (0, 3, 5) true, [((mkRat (557127) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 146 (0, 4, 6) false, [((mkRat (-345617) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 154 (0, 4, 9) false, [((mkRat (-159259) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 31 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 148 (3, 5, 9) false, [((mkRat (-315299) 1000000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 38 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 86 (3, 6, 8) false, [((mkRat (-132969) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (437073) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (104169) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (740733) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (90563) 200000))⟩,
    ⟨3, 3, true, ((mkRat (104169) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (228553) 500000))⟩,
    ⟨5, 0, false, ((mkRat (446379) 500000))⟩,
    ⟨6, 0, true, ((mkRat (22241) 50000))⟩,
    ⟨7, 9, true, ((mkRat (46073) 100000))⟩,
    ⟨8, 13, false, ((mkRat (175679) 200000))⟩,
    ⟨9, 12, false, ((mkRat (42373) 50000))⟩,
    ⟨10, 7, true, ((mkRat (48687) 200000))⟩,
    ⟨11, 4, true, ((mkRat (23299) 200000))⟩,
    ⟨12, 5, true, ((mkRat (28199) 125000))⟩,
    ⟨13, 7, true, ((mkRat (251869) 1000000))⟩,
    ⟨14, 5, false, ((mkRat (300807) 500000))⟩,
    ⟨15, 6, true, ((mkRat (371853) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (367311) 1000000))⟩,
    ⟨17, 2, false, ((mkRat (212751) 1000000))⟩,
    ⟨17, 4, false, ((mkRat (209057) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (453073) 500000))⟩,
    ⟨18, 13, true, ((mkRat (96401) 200000))⟩,
    ⟨19, 7, false, ((mkRat (652749) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (831811) 1000000))⟩,
    ⟨21, 1, false, ((mkRat (446379) 500000))⟩,
    ⟨22, 3, false, ((mkRat (394971) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (43713) 100000))⟩,
    ⟨1, 8, true, ((mkRat (741993) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (14151) 31250))⟩,
    ⟨6, 0, true, ((mkRat (222427) 500000))⟩,
    ⟨8, 13, false, ((mkRat (870943) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (845641) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (63617) 250000))⟩,
    ⟨15, 6, true, ((mkRat (93031) 250000))⟩,
    ⟨16, 12, true, ((mkRat (368727) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (96451) 200000))⟩,
    ⟨19, 7, false, ((mkRat (81589) 125000))⟩,
    ⟨20, 6, false, ((mkRat (831463) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (10871) 12500))⟩,
    ⟨9, 12, false, ((mkRat (845607) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (254587) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (372137) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (184377) 500000))⟩,
    ⟨20, 6, false, ((mkRat (831447) 1000000))⟩],
    [((mkRat (222427) 500000), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300807) 500000)), ((mkRat (372137) 1000000), (mkRat (831447) 1000000)), ((mkRat (254587) 1000000), (mkRat (81589) 125000)), ((mkRat (741993) 1000000), 1), ((mkRat (46073) 100000), (mkRat (880161) 1000000)), ((mkRat (14151) 31250), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (184377) 500000), (mkRat (845607) 1000000)), ((mkRat (96451) 200000), (mkRat (10871) 12500))]⟩⟩

def bittt_node_rmmppppmmmmpppmpStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-181114914193) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-77695819303) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-302351265143) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-14291836081) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-315695259) 12500000000)),
    .box (1, 2, 9) true ((mkRat (18635876871) 500000000000)),
    .box (1, 5, 8) true ((mkRat (842355133) 10000000000)),
    .box (1, 6, 8) true ((mkRat (5642134209) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-13879500473) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-86927363593) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-105104841121) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-14470083299) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-131462303419) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-335662531501) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (16152955513) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-80264227169) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-490707243) 125000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (17139820299) 25000000000)),
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (222427) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (43713) 100000))),
    (.floor (0, 2, 8) true, ((mkRat (19805180049) 50000000000))),
    (.floor (0, 3, 4) true, ((mkRat (915969524779) 1000000000000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (718891292591) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (159095974003) 1000000000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (199254211641) 250000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (446379) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989148819439) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (117895766469) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (802868331183) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (29775904481) 31250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (392883338663) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (137941339027) 200000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (96999) 125000))),
    (.cap (1, 3, 8) true .box, ((mkRat (171000593783) 200000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (97114964239) 125000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (346130778767) 500000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [51, 37, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (766829) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [56, 37, 43], ⟨areaIndex (3, 5, 9), false, ((mkRat (14773) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [7, 1, 10, 0, 48], ⟨areaIndex (0, 1, 7), true, ((mkRat (338347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [4, 11, 5, 9, 52], ⟨areaIndex (0, 2, 5), true, ((mkRat (98617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 11, 8, 9, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (38699) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [10, 11, 9, 14, 52], ⟨areaIndex (0, 5, 7), true, ((mkRat (2879) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [26, 0, 18, 6, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (183493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [25, 11, 31, 9, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (76753) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 9⟩), [39, 63, 10, 42, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (3397) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [17, 13, 26, 60, 18, 10, 50], ⟨areaIndex (1, 4, 6), true, ((mkRat (151899) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [25, 13, 30, 10, 26, 63, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (63023) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [13, 20, 44, 0, 66, 18, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (99779) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 21, 23, 2, 6, 16, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (121679) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [27, 2, 10, 70, 7, 21, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (68917) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 38, 17, 13, 1, 33, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (160451) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [62, 45, 11, 36, 8, 42, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (30087) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [48, 62, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (351327) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [73, 15, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (76587) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 18, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (337899) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [33, 18, 72], ⟨areaIndex (1, 3, 7), true, ((mkRat (346451) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 30, 68], ⟨areaIndex (3, 4, 5), true, ((mkRat (156023) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [46, 16, 61, 2, 64, 18, 24], ⟨areaIndex (3, 5, 6), true, ((mkRat (103559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 78, 9, 62, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (584103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [50, 33, 13, 64, 11, 31, 41], ⟨areaIndex (5, 6, 8), true, ((mkRat (102563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [50, 33, 13, 64, 12, 32, 42], ⟨areaIndex (5, 6, 9), true, ((mkRat (22909) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [58, 34, 69, 64, 75, 35, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (59437) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [52, 65, 11, 9, 10, 75], ⟨areaIndex (0, 5, 7), true, ((mkRat (29599) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [52, 65, 11, 9, 13, 38, 83], ⟨areaIndex (5, 6, 7), true, ((mkRat (29519) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [74, 68, 79, 26, 28, 31], ⟨areaIndex (3, 6, 8), true, ((mkRat (66487) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [56, 81, 86, 79, 76, 21, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (157659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [59, 82, 34, 79, 35, 41, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (3821) 31250))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [71, 2, 84], ⟨areaIndex (0, 1, 7), true, ((mkRat (34923) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [26, 18, 87], ⟨areaIndex (1, 3, 4), true, ((mkRat (343659) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [26, 79, 68], ⟨areaIndex (3, 4, 5), true, ((mkRat (64521) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [79, 33, 85], ⟨areaIndex (3, 5, 7), true, ((mkRat (62927) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [79, 34, 82], ⟨areaIndex (3, 5, 9), true, ((mkRat (4861) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [91, 11, 31, 9, 80], ⟨areaIndex (4, 5, 8), true, ((mkRat (80931) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [70, 10, 92, 1, 77, 9, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (147527) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [90, 13, 26, 89, 18, 10, 50], ⟨areaIndex (1, 4, 6), true, ((mkRat (160649) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [91, 13, 79, 10, 26, 84, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (140599) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 38, 90, 13, 1, 33, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (16653) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [95, 2, 84], ⟨areaIndex (0, 1, 7), true, ((mkRat (358923) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 18, 96], ⟨areaIndex (1, 3, 4), true, ((mkRat (346649) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [33, 18, 98], ⟨areaIndex (1, 3, 7), true, ((mkRat (35253) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 79, 97], ⟨areaIndex (3, 4, 5), true, ((mkRat (168579) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [50, 33, 13, 64, 12, 93, 42], ⟨areaIndex (5, 6, 9), true, ((mkRat (14783) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [52, 94, 11, 9, 13, 38, 88], ⟨areaIndex (5, 6, 7), true, ((mkRat (59239) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [79, 33, 104], ⟨areaIndex (3, 5, 7), true, ((mkRat (315037) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [79, 34, 103], ⟨areaIndex (3, 5, 9), true, ((mkRat (314823) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [70, 10, 105, 1, 101, 9, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (18517) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [100, 13, 26, 99, 18, 10, 50], ⟨areaIndex (1, 4, 6), true, ((mkRat (81059) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [102, 13, 79, 10, 26, 84, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (28457) 200000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 38, 100, 13, 1, 33, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (166811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [107, 2, 84], ⟨areaIndex (0, 1, 7), true, ((mkRat (89883) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 18, 108], ⟨areaIndex (1, 3, 4), true, ((mkRat (174059) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [33, 18, 110], ⟨areaIndex (1, 3, 7), true, ((mkRat (352811) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 79, 109], ⟨areaIndex (3, 4, 5), true, ((mkRat (84711) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [50, 33, 13, 64, 12, 106, 42], ⟨areaIndex (5, 6, 9), true, ((mkRat (59347) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [79, 34, 115], ⟨areaIndex (3, 5, 9), true, ((mkRat (315253) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [70, 10, 105, 1, 113, 9, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (74081) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [112, 13, 26, 111, 18, 10, 50], ⟨areaIndex (1, 4, 6), true, ((mkRat (162359) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [114, 13, 79, 10, 26, 84, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (1781) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [117, 2, 84], ⟨areaIndex (0, 1, 7), true, ((mkRat (179779) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 18, 118], ⟨areaIndex (1, 3, 4), true, ((mkRat (348359) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 79, 119], ⟨areaIndex (3, 4, 5), true, ((mkRat (339039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 122, 9, 62, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (55711) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [50, 33, 13, 64, 12, 116, 42], ⟨areaIndex (5, 6, 9), true, ((mkRat (14843) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [79, 34, 124], ⟨areaIndex (3, 5, 9), true, ((mkRat (315303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [122, 11, 31, 9, 123], ⟨areaIndex (4, 5, 8), true, ((mkRat (5389) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [121, 13, 26, 120, 18, 10, 50], ⟨areaIndex (1, 4, 6), true, ((mkRat (16239) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [122, 13, 79, 10, 26, 84, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (142503) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [126, 9, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (22403) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [26, 18, 127], ⟨areaIndex (1, 3, 4), true, ((mkRat (34839) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 79, 128], ⟨areaIndex (3, 4, 5), true, ((mkRat (169531) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 131, 9, 62, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (557087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [50, 33, 13, 64, 12, 125, 42], ⟨areaIndex (5, 6, 9), true, ((mkRat (19) 160))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [56, 43, 37, 125, 130, 21, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (123571) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [79, 34, 133], ⟨areaIndex (3, 5, 9), true, ((mkRat (315309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [131, 11, 31, 9, 132], ⟨areaIndex (4, 5, 8), true, ((mkRat (172459) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [70, 129, 31, 1, 19, 9, 48], ⟨areaIndex (1, 5, 8), true, ((mkRat (87297) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [131, 13, 79, 10, 26, 84, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (28501) 200000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [70, 40, 31, 134, 137, 29, 55], ⟨areaIndex (4, 5, 9), true, ((mkRat (132527) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [136, 9, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (358459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [139, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (318527) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 79, 138], ⟨areaIndex (3, 4, 5), true, ((mkRat (42383) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 142, 9, 62, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (111417) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [50, 33, 13, 64, 12, 135, 42], ⟨areaIndex (5, 6, 9), true, ((mkRat (118751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [56, 81, 86, 79, 6, 9, 140], ⟨areaIndex (0, 4, 6), true, ((mkRat (86417) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [79, 34, 144], ⟨areaIndex (3, 5, 9), true, ((mkRat (31531) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [142, 11, 31, 9, 143], ⟨areaIndex (4, 5, 8), true, ((mkRat (8623) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [142, 13, 79, 10, 26, 84, 50], ⟨areaIndex (4, 5, 6), true, ((mkRat (71253) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [147, 9, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (17923) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 79, 148], ⟨areaIndex (3, 4, 5), true, ((mkRat (67813) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [48, 150, 9, 62, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (139271) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 149 (0, 4, 8) false, [((mkRat (-17923) 50000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 105 (3, 5, 7) false, [((mkRat (-315037) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 39 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 151 (0, 3, 5) true, [((mkRat (139271) 250000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 145 (0, 4, 6) false, [((mkRat (-86417) 250000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 146 (3, 5, 9) false, [((mkRat (-31531) 100000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 141 (0, 4, 9) false, [((mkRat (-318527) 1000000), []), (-1, [3, 13]), (1, [12])]⟩],
    [⟨0, 10, true, ((mkRat (113213) 250000))⟩,
    ⟨1, 9, true, ((mkRat (92149) 200000))⟩,
    ⟨2, 13, false, ((mkRat (108707) 125000))⟩,
    ⟨3, 5, false, ((mkRat (300781) 500000))⟩,
    ⟨4, 6, true, ((mkRat (93047) 250000))⟩,
    ⟨5, 13, true, ((mkRat (482273) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (92191) 250000))⟩],
    [((mkRat (222427) 500000), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300781) 500000)), ((mkRat (93047) 250000), (mkRat (831447) 1000000)), ((mkRat (254587) 1000000), (mkRat (81589) 125000)), ((mkRat (741993) 1000000), 1), ((mkRat (92149) 200000), (mkRat (880161) 1000000)), ((mkRat (113213) 250000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (92191) 250000), (mkRat (845607) 1000000)), ((mkRat (482273) 1000000), (mkRat (108707) 125000))]⟩⟩

def bittt_node_rmmppppmmmmpppmpStage0Input : Box := [((mkRat (444731) 1000000), (mkRat (223193) 250000)), ((mkRat (109219) 250000), (mkRat (223193) 250000)), ((mkRat (20831) 200000), (mkRat (212779) 1000000)), ((mkRat (20831) 200000), (mkRat (394981) 1000000)), ((mkRat (116473) 1000000), (mkRat (209073) 1000000)), ((mkRat (56389) 250000), (mkRat (9756) 15625)), ((mkRat (88699) 250000), (mkRat (33577) 40000)), ((mkRat (231431) 1000000), (mkRat (655043) 1000000)), ((mkRat (370353) 500000), 1), ((mkRat (448689) 1000000), (mkRat (880161) 1000000)), ((mkRat (450389) 1000000), (mkRat (880159) 1000000)), ((mkRat (906109) 1000000), 1), ((mkRat (358957) 1000000), (mkRat (847473) 1000000)), ((mkRat (468409) 1000000), (mkRat (879247) 1000000))]

def bittt_node_rmmppppmmmmpppmpStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))

def bittt_node_rmmppppmmmmpppmpStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmpStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmpStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpStage0Facts0
theorem bittt_node_rmmppppmmmmpppmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts0 bittt_node_rmmppppmmmmpppmpStage0SignData1 = some bittt_node_rmmppppmmmmpppmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmpStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmpStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpStage0Facts1
theorem bittt_node_rmmppppmmmmpppmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts1 bittt_node_rmmppppmmmmpppmpStage0SignData2 = some bittt_node_rmmppppmmmmpppmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmpStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmpStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpStage0Facts2
theorem bittt_node_rmmppppmmmmpppmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts2 bittt_node_rmmppppmmmmpppmpStage0SignData3 = some bittt_node_rmmppppmmmmpppmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmpStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmpStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpStage0Facts3
theorem bittt_node_rmmppppmmmmpppmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts3 bittt_node_rmmppppmmmmpppmpStage0SignData4 = some bittt_node_rmmppppmmmmpppmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmpStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmpStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpStage0Facts4
theorem bittt_node_rmmppppmmmmpppmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts4 bittt_node_rmmppppmmmmpppmpStage0SignData5 = some bittt_node_rmmppppmmmmpppmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts0 bittt_node_rmmppppmmmmpppmpStage0.signs = some bittt_node_rmmppppmmmmpppmpStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmpStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmpStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmpStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmpStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmpStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmpStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmpStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmpStage0Signs4_checked (bittt_node_rmmppppmmmmpppmpStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmpStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage0.area.seeds (56,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Seeds_checked : bittt_node_rmmppppmmmmpppmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmpStage0Seeds0_checked, bittt_node_rmmppppmmmmpppmpStage0Seeds1_checked, bittt_node_rmmppppmmmmpppmpStage0Seeds2_checked, bittt_node_rmmppppmmmmpppmpStage0Seeds3_checked, bittt_node_rmmppppmmmmpppmpStage0Seeds4_checked, bittt_node_rmmppppmmmmpppmpStage0Seeds5_checked, bittt_node_rmmppppmmmmpppmpStage0Seeds6_checked, bittt_node_rmmppppmmmmpppmpStage0Seeds7_checked]

def bittt_node_rmmppppmmmmpppmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (444731) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (109219) 250000))⟩,
    ⟨28, true, ((mkRat (98964318871) 250000000000))⟩,
    ⟨34, true, ((mkRat (915956337801) 1000000000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (718829648139) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (31815084321) 200000000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (49815115249) 62500000000))⟩,
    ⟨24, false, ((mkRat (223193) 250000))⟩,
    ⟨34, false, ((mkRat (39566069439) 40000000000))⟩,
    ⟨35, false, ((mkRat (122450550937) 200000000000))⟩,
    ⟨37, false, ((mkRat (80301276657) 100000000000))⟩,
    ⟨38, false, ((mkRat (190617946741) 200000000000))⟩,
    ⟨48, false, ((mkRat (157156643421) 200000000000))⟩,
    ⟨134, false, ((mkRat (21555939033) 31250000000))⟩,
    ⟨137, false, ((mkRat (388003) 500000))⟩,
    ⟨138, false, ((mkRat (26719688487) 31250000000))⟩,
    ⟨358, false, ((mkRat (388477214037) 500000000000))⟩,
    ⟨457, false, ((mkRat (346152804189) 500000000000))⟩,
    ⟨39, false, ((mkRat (76709) 100000))⟩,
    ⟨359, false, ((mkRat (118191) 200000))⟩,
    ⟨17, true, ((mkRat (338259) 1000000))⟩,
    ⟨25, true, ((mkRat (24639) 250000))⟩,
    ⟨35, true, ((mkRat (96741) 500000))⟩,
    ⟨57, true, ((mkRat (115157) 1000000))⟩,
    ⟨36, true, ((mkRat (45863) 250000))⟩,
    ⟨458, true, ((mkRat (36949) 250000))⟩,
    ⟨79, true, ((mkRat (108697) 1000000))⟩,
    ⟨146, true, ((mkRat (151861) 1000000))⟩,
    ⟨456, true, ((mkRat (126023) 1000000))⟩,
    ⟨69, true, ((mkRat (99761) 1000000))⟩,
    ⟨135, true, ((mkRat (121673) 1000000))⟩,
    ⟨157, true, ((mkRat (13783) 100000))⟩,
    ⟨167, true, ((mkRat (5013) 31250))⟩,
    ⟨79, true, ((mkRat (120333) 1000000))⟩,
    ⟨345, false, ((mkRat (70267) 100000))⟩,
    ⟨78, true, ((mkRat (306333) 1000000))⟩,
    ⟨134, true, ((mkRat (337861) 1000000))⟩,
    ⟨137, true, ((mkRat (21651) 62500))⟩,
    ⟨345, true, ((mkRat (312023) 1000000))⟩,
    ⟨356, true, ((mkRat (51777) 500000))⟩,
    ⟨35, false, ((mkRat (584129) 1000000))⟩,
    ⟨568, true, ((mkRat (25637) 125000))⟩,
    ⟨569, true, ((mkRat (114541) 1000000))⟩,
    ⟨678, true, ((mkRat (118863) 1000000))⟩,
    ⟨57, true, ((mkRat (14799) 125000))⟩,
    ⟨567, true, ((mkRat (59037) 500000))⟩,
    ⟨368, true, ((mkRat (132969) 1000000))⟩,
    ⟨146, true, ((mkRat (157637) 1000000))⟩,
    ⟨678, true, ((mkRat (122271) 1000000))⟩,
    ⟨17, true, ((mkRat (174611) 500000))⟩,
    ⟨134, true, ((mkRat (343637) 1000000))⟩,
    ⟨345, true, ((mkRat (322577) 1000000))⟩,
    ⟨357, true, ((mkRat (78657) 250000))⟩,
    ⟨359, true, ((mkRat (62219) 200000))⟩,
    ⟨458, true, ((mkRat (3237) 20000))⟩,
    ⟨157, true, ((mkRat (73759) 500000))⟩,
    ⟨146, true, ((mkRat (160617) 1000000))⟩,
    ⟨456, true, ((mkRat (70283) 500000))⟩,
    ⟨167, true, ((mkRat (166493) 1000000))⟩,
    ⟨17, true, ((mkRat (35891) 100000))⟩,
    ⟨134, true, ((mkRat (346617) 1000000))⟩,
    ⟨137, true, ((mkRat (352493) 1000000))⟩,
    ⟨345, true, ((mkRat (2107) 6250))⟩,
    ⟨569, true, ((mkRat (59129) 500000))⟩,
    ⟨567, true, ((mkRat (59239) 500000))⟩,
    ⟨357, true, ((mkRat (39379) 125000))⟩,
    ⟨359, true, ((mkRat (78703) 250000))⟩,
    ⟨157, true, ((mkRat (148127) 1000000))⟩,
    ⟨146, true, ((mkRat (40521) 250000))⟩,
    ⟨456, true, ((mkRat (569) 4000))⟩,
    ⟨167, true, ((mkRat (166773) 1000000))⟩,
    ⟨17, true, ((mkRat (359519) 1000000))⟩,
    ⟨134, true, ((mkRat (87021) 250000))⟩,
    ⟨137, true, ((mkRat (352773) 1000000))⟩,
    ⟨345, true, ((mkRat (84701) 250000))⟩,
    ⟨569, true, ((mkRat (3709) 31250))⟩,
    ⟨359, true, ((mkRat (157621) 500000))⟩,
    ⟨157, true, ((mkRat (74077) 500000))⟩,
    ⟨146, true, ((mkRat (6493) 40000))⟩,
    ⟨456, true, ((mkRat (28489) 200000))⟩,
    ⟨167, true, ((mkRat (166911) 1000000))⟩,
    ⟨17, true, ((mkRat (179773) 500000))⟩,
    ⟨134, true, ((mkRat (13933) 40000))⟩,
    ⟨137, true, ((mkRat (352911) 1000000))⟩,
    ⟨345, true, ((mkRat (338999) 1000000))⟩,
    ⟨569, true, ((mkRat (59369) 500000))⟩,
    ⟨359, true, ((mkRat (78823) 250000))⟩,
    ⟨157, true, ((mkRat (148167) 1000000))⟩,
    ⟨146, true, ((mkRat (40589) 250000))⟩,
    ⟨456, true, ((mkRat (35617) 250000))⟩,
    ⟨17, true, ((mkRat (359559) 1000000))⟩,
    ⟨134, true, ((mkRat (87089) 250000))⟩,
    ⟨345, true, ((mkRat (169511) 500000))⟩,
    ⟨35, false, ((mkRat (55713) 100000))⟩,
    ⟨569, true, ((mkRat (14843) 125000))⟩,
    ⟨359, true, ((mkRat (157649) 500000))⟩,
    ⟨458, true, ((mkRat (172439) 1000000))⟩,
    ⟨146, true, ((mkRat (162361) 1000000))⟩,
    ⟨456, true, ((mkRat (14247) 100000))⟩,
    ⟨167, true, ((mkRat (166937) 1000000))⟩,
    ⟨48, true, ((mkRat (358439) 1000000))⟩,
    ⟨134, true, ((mkRat (348361) 1000000))⟩,
    ⟨137, true, ((mkRat (352937) 1000000))⟩,
    ⟨345, true, ((mkRat (21189) 62500))⟩,
    ⟨35, false, ((mkRat (69641) 125000))⟩,
    ⟨569, true, ((mkRat (23749) 200000))⟩,
    ⟨46, true, ((mkRat (345617) 1000000))⟩,
    ⟨149, true, ((mkRat (61783) 500000))⟩,
    ⟨359, true, ((mkRat (315299) 1000000))⟩,
    ⟨458, true, ((mkRat (4311) 25000))⟩,
    ⟨158, true, ((mkRat (17459) 100000))⟩,
    ⟨456, true, ((mkRat (142471) 1000000))⟩,
    ⟨459, true, ((mkRat (66259) 500000))⟩,
    ⟨48, true, ((mkRat (8961) 25000))⟩,
    ⟨49, true, ((mkRat (159259) 500000))⟩,
    ⟨345, true, ((mkRat (13561) 40000))⟩,
    ⟨35, false, ((mkRat (557127) 1000000))⟩]
theorem bittt_node_rmmppppmmmmpppmpStage0Records_eq : bittt_node_rmmppppmmmmpppmpStage0Records = bittt_node_rmmppppmmmmpppmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmpStage0Area0_checked :
    bittt_node_rmmppppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 bittt_node_rmmppppmmmmpppmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Area1_checked :
    bittt_node_rmmppppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 bittt_node_rmmppppmmmmpppmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Area2_checked :
    bittt_node_rmmppppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 bittt_node_rmmppppmmmmpppmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Area3_checked :
    bittt_node_rmmppppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 bittt_node_rmmppppmmmmpppmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Area4_checked :
    bittt_node_rmmppppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 bittt_node_rmmppppmmmmpppmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Area5_checked :
    bittt_node_rmmppppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 bittt_node_rmmppppmmmmpppmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Area6_checked :
    bittt_node_rmmppppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 bittt_node_rmmppppmmmmpppmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Area7_checked :
    bittt_node_rmmppppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 bittt_node_rmmppppmmmmpppmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Area8_checked :
    bittt_node_rmmppppmmmmpppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 bittt_node_rmmppppmmmmpppmpStage0Records (96,3) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Area_checked :
    bittt_node_rmmppppmmmmpppmpStage0.area.check .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 3)] bittt_node_rmmppppmmmmpppmpStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmpStage0Area0_checked, bittt_node_rmmppppmmmmpppmpStage0Area1_checked, bittt_node_rmmppppmmmmpppmpStage0Area2_checked, bittt_node_rmmppppmmmmpppmpStage0Area3_checked, bittt_node_rmmppppmmmmpppmpStage0Area4_checked, bittt_node_rmmppppmmmmpppmpStage0Area5_checked, bittt_node_rmmppppmmmmpppmpStage0Area6_checked, bittt_node_rmmppppmmmmpppmpStage0Area7_checked, bittt_node_rmmppppmmmmpppmpStage0Area8_checked]

theorem bittt_node_rmmppppmmmmpppmpStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 bittt_node_rmmppppmmmmpppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 bittt_node_rmmppppmmmmpppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors (16,7)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 bittt_node_rmmppppmmmmpppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Factors_checked : bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 bittt_node_rmmppppmmmmpppmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmpStage0Factors0_checked, bittt_node_rmmppppmmmmpppmpStage0Factors1_checked, bittt_node_rmmppppmmmmpppmpStage0Factors2_checked]

def bittt_node_rmmppppmmmmpppmpStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmpStage0CutBox1 : Box := [((mkRat (444731) 1000000), (mkRat (223193) 250000)), ((mkRat (437073) 1000000), (mkRat (223193) 250000)), ((mkRat (104169) 1000000), (mkRat (212779) 1000000)), ((mkRat (104169) 1000000), (mkRat (394981) 1000000)), ((mkRat (116473) 1000000), (mkRat (209073) 1000000)), ((mkRat (56389) 250000), (mkRat (9756) 15625)), ((mkRat (88699) 250000), (mkRat (33577) 40000)), ((mkRat (231431) 1000000), (mkRat (655043) 1000000)), ((mkRat (740733) 1000000), 1), ((mkRat (448689) 1000000), (mkRat (880161) 1000000)), ((mkRat (90563) 200000), (mkRat (880159) 1000000)), ((mkRat (906109) 1000000), 1), ((mkRat (358957) 1000000), (mkRat (847473) 1000000)), ((mkRat (468409) 1000000), (mkRat (879247) 1000000))]
theorem bittt_node_rmmppppmmmmpppmpStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0CutData1 = some bittt_node_rmmppppmmmmpppmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmpStage0CutBox2 : Box := [((mkRat (22241) 50000), (mkRat (446379) 500000)), ((mkRat (437073) 1000000), (mkRat (223193) 250000)), ((mkRat (104169) 1000000), (mkRat (212779) 1000000)), ((mkRat (104169) 1000000), (mkRat (394981) 1000000)), ((mkRat (116473) 1000000), (mkRat (209073) 1000000)), ((mkRat (56389) 250000), (mkRat (9756) 15625)), ((mkRat (88699) 250000), (mkRat (33577) 40000)), ((mkRat (231431) 1000000), (mkRat (655043) 1000000)), ((mkRat (740733) 1000000), 1), ((mkRat (46073) 100000), (mkRat (880161) 1000000)), ((mkRat (90563) 200000), (mkRat (880159) 1000000)), ((mkRat (906109) 1000000), 1), ((mkRat (358957) 1000000), (mkRat (847473) 1000000)), ((mkRat (468409) 1000000), (mkRat (175679) 200000))]
theorem bittt_node_rmmppppmmmmpppmpStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage0CutBox1 bittt_node_rmmppppmmmmpppmpStage0CutData2 = some bittt_node_rmmppppmmmmpppmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmpStage0CutBox3 : Box := [((mkRat (22241) 50000), (mkRat (446379) 500000)), ((mkRat (437073) 1000000), (mkRat (223193) 250000)), ((mkRat (104169) 1000000), (mkRat (212779) 1000000)), ((mkRat (104169) 1000000), (mkRat (394981) 1000000)), ((mkRat (23299) 200000), (mkRat (209073) 1000000)), ((mkRat (28199) 125000), (mkRat (9756) 15625)), ((mkRat (88699) 250000), (mkRat (33577) 40000)), ((mkRat (251869) 1000000), (mkRat (655043) 1000000)), ((mkRat (740733) 1000000), 1), ((mkRat (46073) 100000), (mkRat (880161) 1000000)), ((mkRat (90563) 200000), (mkRat (880159) 1000000)), ((mkRat (906109) 1000000), 1), ((mkRat (358957) 1000000), (mkRat (42373) 50000)), ((mkRat (468409) 1000000), (mkRat (175679) 200000))]
theorem bittt_node_rmmppppmmmmpppmpStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage0CutBox2 bittt_node_rmmppppmmmmpppmpStage0CutData3 = some bittt_node_rmmppppmmmmpppmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmpStage0CutBox4 : Box := [((mkRat (22241) 50000), (mkRat (446379) 500000)), ((mkRat (437073) 1000000), (mkRat (223193) 250000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394981) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300807) 500000)), ((mkRat (371853) 1000000), (mkRat (33577) 40000)), ((mkRat (251869) 1000000), (mkRat (655043) 1000000)), ((mkRat (740733) 1000000), 1), ((mkRat (46073) 100000), (mkRat (880161) 1000000)), ((mkRat (90563) 200000), (mkRat (880159) 1000000)), ((mkRat (906109) 1000000), 1), ((mkRat (367311) 1000000), (mkRat (42373) 50000)), ((mkRat (468409) 1000000), (mkRat (175679) 200000))]
theorem bittt_node_rmmppppmmmmpppmpStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage0CutBox3 bittt_node_rmmppppmmmmpppmpStage0CutData4 = some bittt_node_rmmppppmmmmpppmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmpStage0CutBox5 : Box := [((mkRat (22241) 50000), (mkRat (446379) 500000)), ((mkRat (437073) 1000000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394981) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300807) 500000)), ((mkRat (371853) 1000000), (mkRat (831811) 1000000)), ((mkRat (251869) 1000000), (mkRat (652749) 1000000)), ((mkRat (740733) 1000000), 1), ((mkRat (46073) 100000), (mkRat (880161) 1000000)), ((mkRat (90563) 200000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (367311) 1000000), (mkRat (42373) 50000)), ((mkRat (96401) 200000), (mkRat (175679) 200000))]
theorem bittt_node_rmmppppmmmmpppmpStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage0CutBox4 bittt_node_rmmppppmmmmpppmpStage0CutData5 = some bittt_node_rmmppppmmmmpppmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmpStage0CutBox6 : Box := [((mkRat (222427) 500000), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300807) 500000)), ((mkRat (371853) 1000000), (mkRat (831811) 1000000)), ((mkRat (251869) 1000000), (mkRat (652749) 1000000)), ((mkRat (741993) 1000000), 1), ((mkRat (46073) 100000), (mkRat (880161) 1000000)), ((mkRat (14151) 31250), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (367311) 1000000), (mkRat (42373) 50000)), ((mkRat (96401) 200000), (mkRat (175679) 200000))]
theorem bittt_node_rmmppppmmmmpppmpStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage0CutBox5 bittt_node_rmmppppmmmmpppmpStage0CutData6 = some bittt_node_rmmppppmmmmpppmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppmpStage0CutBox7 : Box := [((mkRat (222427) 500000), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300807) 500000)), ((mkRat (93031) 250000), (mkRat (831811) 1000000)), ((mkRat (63617) 250000), (mkRat (652749) 1000000)), ((mkRat (741993) 1000000), 1), ((mkRat (46073) 100000), (mkRat (880161) 1000000)), ((mkRat (14151) 31250), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (368727) 1000000), (mkRat (845641) 1000000)), ((mkRat (96401) 200000), (mkRat (870943) 1000000))]
theorem bittt_node_rmmppppmmmmpppmpStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage0CutBox6 bittt_node_rmmppppmmmmpppmpStage0CutData7 = some bittt_node_rmmppppmmmmpppmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmpppmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmpppmpStage0CutBox8 : Box := [((mkRat (222427) 500000), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300807) 500000)), ((mkRat (93031) 250000), (mkRat (831463) 1000000)), ((mkRat (63617) 250000), (mkRat (81589) 125000)), ((mkRat (741993) 1000000), 1), ((mkRat (46073) 100000), (mkRat (880161) 1000000)), ((mkRat (14151) 31250), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (368727) 1000000), (mkRat (845607) 1000000)), ((mkRat (96451) 200000), (mkRat (10871) 12500))]
theorem bittt_node_rmmppppmmmmpppmpStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage0CutBox7 bittt_node_rmmppppmmmmpppmpStage0CutData8 = some bittt_node_rmmppppmmmmpppmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage0CutData9 : List Cut := (bittt_node_rmmppppmmmmpppmpStage0.coordinate.updates.drop 40).take 4
def bittt_node_rmmppppmmmmpppmpStage0CutBox9 : Box := [((mkRat (222427) 500000), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300807) 500000)), ((mkRat (372137) 1000000), (mkRat (831447) 1000000)), ((mkRat (254587) 1000000), (mkRat (81589) 125000)), ((mkRat (741993) 1000000), 1), ((mkRat (46073) 100000), (mkRat (880161) 1000000)), ((mkRat (14151) 31250), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (184377) 500000), (mkRat (845607) 1000000)), ((mkRat (96451) 200000), (mkRat (10871) 12500))]
theorem bittt_node_rmmppppmmmmpppmpStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage0CutBox8 bittt_node_rmmppppmmmmpppmpStage0CutData9 = some bittt_node_rmmppppmmmmpppmpStage0CutBox9 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmpStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmpStage0CutData1 ++ (bittt_node_rmmppppmmmmpppmpStage0CutData2 ++ (bittt_node_rmmppppmmmmpppmpStage0CutData3 ++ (bittt_node_rmmppppmmmmpppmpStage0CutData4 ++ (bittt_node_rmmppppmmmmpppmpStage0CutData5 ++ (bittt_node_rmmppppmmmmpppmpStage0CutData6 ++ (bittt_node_rmmppppmmmmpppmpStage0CutData7 ++ (bittt_node_rmmppppmmmmpppmpStage0CutData8 ++ (bittt_node_rmmppppmmmmpppmpStage0CutData9))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmpStage0CutBox9 = bittt_node_rmmppppmmmmpppmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage0Input updates = some bittt_node_rmmppppmmmmpppmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpStage0Cut8_checked (bittt_node_rmmppppmmmmpppmpStage0Cut9_checked))))))))))

theorem bittt_node_rmmppppmmmmpppmpStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmpStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmpStage0Input bittt_node_rmmppppmmmmpppmpStage0Facts5 bittt_node_rmmppppmmmmpppmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmpStage0Factors_checked bittt_node_rmmppppmmmmpppmpStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmpStage0_checked : bittt_node_rmmppppmmmmpppmpStage0.check .bittt bittt_node_rmmppppmmmmpppmpStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmpStage0Signs_checked bittt_node_rmmppppmmmmpppmpStage0Area_checked (bittt_node_rmmppppmmmmpppmpStage0Records_eq ▸ bittt_node_rmmppppmmmmpppmpStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmpStage1Input : Box := [((mkRat (222427) 500000), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300807) 500000)), ((mkRat (372137) 1000000), (mkRat (831447) 1000000)), ((mkRat (254587) 1000000), (mkRat (81589) 125000)), ((mkRat (741993) 1000000), 1), ((mkRat (46073) 100000), (mkRat (880161) 1000000)), ((mkRat (14151) 31250), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (184377) 500000), (mkRat (845607) 1000000)), ((mkRat (96451) 200000), (mkRat (10871) 12500))]

def bittt_node_rmmppppmmmmpppmpStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))

def bittt_node_rmmppppmmmmpppmpStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmpStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmpStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpStage1Facts0
theorem bittt_node_rmmppppmmmmpppmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts0 bittt_node_rmmppppmmmmpppmpStage1SignData1 = some bittt_node_rmmppppmmmmpppmpStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmpStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmpStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpStage1Facts1
theorem bittt_node_rmmppppmmmmpppmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts1 bittt_node_rmmppppmmmmpppmpStage1SignData2 = some bittt_node_rmmppppmmmmpppmpStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmpStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmpStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpStage1Facts2
theorem bittt_node_rmmppppmmmmpppmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts2 bittt_node_rmmppppmmmmpppmpStage1SignData3 = some bittt_node_rmmppppmmmmpppmpStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmpStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmpStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpStage1Facts3
theorem bittt_node_rmmppppmmmmpppmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts3 bittt_node_rmmppppmmmmpppmpStage1SignData4 = some bittt_node_rmmppppmmmmpppmpStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmpStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmpStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpStage1Facts4
theorem bittt_node_rmmppppmmmmpppmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts4 bittt_node_rmmppppmmmmpppmpStage1SignData5 = some bittt_node_rmmppppmmmmpppmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts0 bittt_node_rmmppppmmmmpppmpStage1.signs = some bittt_node_rmmppppmmmmpppmpStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmpStage1SignData1 ++ (bittt_node_rmmppppmmmmpppmpStage1SignData2 ++ (bittt_node_rmmppppmmmmpppmpStage1SignData3 ++ (bittt_node_rmmppppmmmmpppmpStage1SignData4 ++ (bittt_node_rmmppppmmmmpppmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts0 steps = some bittt_node_rmmppppmmmmpppmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmpStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmpStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmpStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmpStage1Signs4_checked (bittt_node_rmmppppmmmmpppmpStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmpStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage1.area.seeds (56,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Seeds_checked : bittt_node_rmmppppmmmmpppmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmpStage1Seeds0_checked, bittt_node_rmmppppmmmmpppmpStage1Seeds1_checked, bittt_node_rmmppppmmmmpppmpStage1Seeds2_checked, bittt_node_rmmppppmmmmpppmpStage1Seeds3_checked, bittt_node_rmmppppmmmmpppmpStage1Seeds4_checked, bittt_node_rmmppppmmmmpppmpStage1Seeds5_checked, bittt_node_rmmppppmmmmpppmpStage1Seeds6_checked, bittt_node_rmmppppmmmmpppmpStage1Seeds7_checked]

def bittt_node_rmmppppmmmmpppmpStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (222427) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (43713) 100000))⟩,
    ⟨28, true, ((mkRat (19805180049) 50000000000))⟩,
    ⟨34, true, ((mkRat (915969524779) 1000000000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (718891292591) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (159095974003) 1000000000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (199254211641) 250000000000))⟩,
    ⟨24, false, ((mkRat (446379) 500000))⟩,
    ⟨34, false, ((mkRat (989148819439) 1000000000000))⟩,
    ⟨35, false, ((mkRat (117895766469) 200000000000))⟩,
    ⟨37, false, ((mkRat (802868331183) 1000000000000))⟩,
    ⟨38, false, ((mkRat (29775904481) 31250000000))⟩,
    ⟨48, false, ((mkRat (392883338663) 500000000000))⟩,
    ⟨134, false, ((mkRat (137941339027) 200000000000))⟩,
    ⟨137, false, ((mkRat (96999) 125000))⟩,
    ⟨138, false, ((mkRat (171000593783) 200000000000))⟩,
    ⟨358, false, ((mkRat (97114964239) 125000000000))⟩,
    ⟨457, false, ((mkRat (346130778767) 500000000000))⟩,
    ⟨39, false, ((mkRat (766829) 1000000))⟩,
    ⟨359, false, ((mkRat (14773) 25000))⟩,
    ⟨17, true, ((mkRat (338347) 1000000))⟩,
    ⟨25, true, ((mkRat (98617) 1000000))⟩,
    ⟨35, true, ((mkRat (38699) 200000))⟩,
    ⟨57, true, ((mkRat (2879) 25000))⟩,
    ⟨36, true, ((mkRat (183493) 1000000))⟩,
    ⟨458, true, ((mkRat (76753) 500000))⟩,
    ⟨79, true, ((mkRat (3397) 31250))⟩,
    ⟨146, true, ((mkRat (151899) 1000000))⟩,
    ⟨456, true, ((mkRat (63023) 500000))⟩,
    ⟨69, true, ((mkRat (99779) 1000000))⟩,
    ⟨135, true, ((mkRat (121679) 1000000))⟩,
    ⟨157, true, ((mkRat (68917) 500000))⟩,
    ⟨167, true, ((mkRat (160451) 1000000))⟩,
    ⟨79, true, ((mkRat (30087) 250000))⟩,
    ⟨345, false, ((mkRat (351327) 500000))⟩,
    ⟨78, true, ((mkRat (76587) 250000))⟩,
    ⟨134, true, ((mkRat (337899) 1000000))⟩,
    ⟨137, true, ((mkRat (346451) 1000000))⟩,
    ⟨345, true, ((mkRat (156023) 500000))⟩,
    ⟨356, true, ((mkRat (103559) 1000000))⟩,
    ⟨35, false, ((mkRat (584103) 1000000))⟩,
    ⟨568, true, ((mkRat (102563) 500000))⟩,
    ⟨569, true, ((mkRat (22909) 200000))⟩,
    ⟨678, true, ((mkRat (59437) 500000))⟩,
    ⟨57, true, ((mkRat (29599) 250000))⟩,
    ⟨567, true, ((mkRat (29519) 250000))⟩,
    ⟨368, true, ((mkRat (66487) 500000))⟩,
    ⟨146, true, ((mkRat (157659) 1000000))⟩,
    ⟨678, true, ((mkRat (3821) 31250))⟩,
    ⟨17, true, ((mkRat (34923) 100000))⟩,
    ⟨134, true, ((mkRat (343659) 1000000))⟩,
    ⟨345, true, ((mkRat (64521) 200000))⟩,
    ⟨357, true, ((mkRat (62927) 200000))⟩,
    ⟨359, true, ((mkRat (4861) 15625))⟩,
    ⟨458, true, ((mkRat (80931) 500000))⟩,
    ⟨157, true, ((mkRat (147527) 1000000))⟩,
    ⟨146, true, ((mkRat (160649) 1000000))⟩,
    ⟨456, true, ((mkRat (140599) 1000000))⟩,
    ⟨167, true, ((mkRat (16653) 100000))⟩,
    ⟨17, true, ((mkRat (358923) 1000000))⟩,
    ⟨134, true, ((mkRat (346649) 1000000))⟩,
    ⟨137, true, ((mkRat (35253) 100000))⟩,
    ⟨345, true, ((mkRat (168579) 500000))⟩,
    ⟨569, true, ((mkRat (14783) 125000))⟩,
    ⟨567, true, ((mkRat (59239) 500000))⟩,
    ⟨357, true, ((mkRat (315037) 1000000))⟩,
    ⟨359, true, ((mkRat (314823) 1000000))⟩,
    ⟨157, true, ((mkRat (18517) 125000))⟩,
    ⟨146, true, ((mkRat (81059) 500000))⟩,
    ⟨456, true, ((mkRat (28457) 200000))⟩,
    ⟨167, true, ((mkRat (166811) 1000000))⟩,
    ⟨17, true, ((mkRat (89883) 250000))⟩,
    ⟨134, true, ((mkRat (174059) 500000))⟩,
    ⟨137, true, ((mkRat (352811) 1000000))⟩,
    ⟨345, true, ((mkRat (84711) 250000))⟩,
    ⟨569, true, ((mkRat (59347) 500000))⟩,
    ⟨359, true, ((mkRat (315253) 1000000))⟩,
    ⟨157, true, ((mkRat (74081) 500000))⟩,
    ⟨146, true, ((mkRat (162359) 1000000))⟩,
    ⟨456, true, ((mkRat (1781) 12500))⟩,
    ⟨17, true, ((mkRat (179779) 500000))⟩,
    ⟨134, true, ((mkRat (348359) 1000000))⟩,
    ⟨345, true, ((mkRat (339039) 1000000))⟩,
    ⟨35, false, ((mkRat (55711) 100000))⟩,
    ⟨569, true, ((mkRat (14843) 125000))⟩,
    ⟨359, true, ((mkRat (315303) 1000000))⟩,
    ⟨458, true, ((mkRat (5389) 31250))⟩,
    ⟨146, true, ((mkRat (16239) 100000))⟩,
    ⟨456, true, ((mkRat (142503) 1000000))⟩,
    ⟨48, true, ((mkRat (22403) 62500))⟩,
    ⟨134, true, ((mkRat (34839) 100000))⟩,
    ⟨345, true, ((mkRat (169531) 500000))⟩,
    ⟨35, false, ((mkRat (557087) 1000000))⟩,
    ⟨569, true, ((mkRat (19) 160))⟩,
    ⟨149, true, ((mkRat (123571) 1000000))⟩,
    ⟨359, true, ((mkRat (315309) 1000000))⟩,
    ⟨458, true, ((mkRat (172459) 1000000))⟩,
    ⟨158, true, ((mkRat (87297) 500000))⟩,
    ⟨456, true, ((mkRat (28501) 200000))⟩,
    ⟨459, true, ((mkRat (132527) 1000000))⟩,
    ⟨48, true, ((mkRat (358459) 1000000))⟩,
    ⟨49, true, ((mkRat (318527) 1000000))⟩,
    ⟨345, true, ((mkRat (42383) 125000))⟩,
    ⟨35, false, ((mkRat (111417) 200000))⟩,
    ⟨569, true, ((mkRat (118751) 1000000))⟩,
    ⟨46, true, ((mkRat (86417) 250000))⟩,
    ⟨359, true, ((mkRat (31531) 100000))⟩,
    ⟨458, true, ((mkRat (8623) 50000))⟩,
    ⟨456, true, ((mkRat (71253) 500000))⟩,
    ⟨48, true, ((mkRat (17923) 50000))⟩,
    ⟨345, true, ((mkRat (67813) 200000))⟩,
    ⟨35, false, ((mkRat (139271) 250000))⟩]
theorem bittt_node_rmmppppmmmmpppmpStage1Records_eq : bittt_node_rmmppppmmmmpppmpStage1Records = bittt_node_rmmppppmmmmpppmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmpStage1Area0_checked :
    bittt_node_rmmppppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 bittt_node_rmmppppmmmmpppmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Area1_checked :
    bittt_node_rmmppppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 bittt_node_rmmppppmmmmpppmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Area2_checked :
    bittt_node_rmmppppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 bittt_node_rmmppppmmmmpppmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Area3_checked :
    bittt_node_rmmppppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 bittt_node_rmmppppmmmmpppmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Area4_checked :
    bittt_node_rmmppppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 bittt_node_rmmppppmmmmpppmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Area5_checked :
    bittt_node_rmmppppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 bittt_node_rmmppppmmmmpppmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Area6_checked :
    bittt_node_rmmppppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 bittt_node_rmmppppmmmmpppmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Area7_checked :
    bittt_node_rmmppppmmmmpppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 bittt_node_rmmppppmmmmpppmpStage1Records (84,10) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Area_checked :
    bittt_node_rmmppppmmmmpppmpStage1.area.check .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 10)] bittt_node_rmmppppmmmmpppmpStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmpStage1Area0_checked, bittt_node_rmmppppmmmmpppmpStage1Area1_checked, bittt_node_rmmppppmmmmpppmpStage1Area2_checked, bittt_node_rmmppppmmmmpppmpStage1Area3_checked, bittt_node_rmmppppmmmmpppmpStage1Area4_checked, bittt_node_rmmppppmmmmpppmpStage1Area5_checked, bittt_node_rmmppppmmmmpppmpStage1Area6_checked, bittt_node_rmmppppmmmmpppmpStage1Area7_checked]

theorem bittt_node_rmmppppmmmmpppmpStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpStage1.coordinate.factors (0,7)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 bittt_node_rmmppppmmmmpppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Factors_checked : bittt_node_rmmppppmmmmpppmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 bittt_node_rmmppppmmmmpppmpStage1Records) = true := by
  apply list_all_of_slices [(0, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmpStage1Factors0_checked]

def bittt_node_rmmppppmmmmpppmpStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmpStage1CutBox1 : Box := [((mkRat (222427) 500000), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300781) 500000)), ((mkRat (93047) 250000), (mkRat (831447) 1000000)), ((mkRat (254587) 1000000), (mkRat (81589) 125000)), ((mkRat (741993) 1000000), 1), ((mkRat (92149) 200000), (mkRat (880161) 1000000)), ((mkRat (113213) 250000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (184377) 500000), (mkRat (845607) 1000000)), ((mkRat (96451) 200000), (mkRat (108707) 125000))]
theorem bittt_node_rmmppppmmmmpppmpStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1CutData1 = some bittt_node_rmmppppmmmmpppmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmpStage1.coordinate.updates.drop 5).take 2
def bittt_node_rmmppppmmmmpppmpStage1CutBox2 : Box := [((mkRat (222427) 500000), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300781) 500000)), ((mkRat (93047) 250000), (mkRat (831447) 1000000)), ((mkRat (254587) 1000000), (mkRat (81589) 125000)), ((mkRat (741993) 1000000), 1), ((mkRat (92149) 200000), (mkRat (880161) 1000000)), ((mkRat (113213) 250000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (92191) 250000), (mkRat (845607) 1000000)), ((mkRat (482273) 1000000), (mkRat (108707) 125000))]
theorem bittt_node_rmmppppmmmmpppmpStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage1CutBox1 bittt_node_rmmppppmmmmpppmpStage1CutData2 = some bittt_node_rmmppppmmmmpppmpStage1CutBox2 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppmpStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmpStage1CutData1 ++ (bittt_node_rmmppppmmmmpppmpStage1CutData2)
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmpStage1CutBox2 = bittt_node_rmmppppmmmmpppmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage1Input updates = some bittt_node_rmmppppmmmmpppmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpStage1Cut1_checked (bittt_node_rmmppppmmmmpppmpStage1Cut2_checked)))

theorem bittt_node_rmmppppmmmmpppmpStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppmpStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppmpStage1Input bittt_node_rmmppppmmmmpppmpStage1Facts5 bittt_node_rmmppppmmmmpppmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmpStage1Factors_checked bittt_node_rmmppppmmmmpppmpStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppmpStage1_checked : bittt_node_rmmppppmmmmpppmpStage1.check .bittt bittt_node_rmmppppmmmmpppmpStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmpStage1Signs_checked bittt_node_rmmppppmmmmpppmpStage1Area_checked (bittt_node_rmmppppmmmmpppmpStage1Records_eq ▸ bittt_node_rmmppppmmmmpppmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
