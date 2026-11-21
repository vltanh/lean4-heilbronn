module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmmmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmmpmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-5200092907) 15625000000)),
    .box (0, 3, 9) true ((mkRat (-201766457) 3125000000)),
    .box (0, 4, 9) false ((mkRat (-9443273579) 50000000000)),
    .box (0, 6, 7) false ((mkRat (486630681) 20000000000)),
    .box (1, 5, 7) true ((mkRat (655585003) 200000000000)),
    .box (1, 5, 8) true ((mkRat (-41259797727) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-9053327169) 200000000000)),
    .box (2, 5, 8) false ((mkRat (60834593727) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-11017716729) 250000000000)),
    .box (2, 6, 8) false ((mkRat (4132466577) 50000000000)),
    .box (3, 4, 5) true ((mkRat (-1741837521) 100000000000)),
    .box (3, 5, 8) false ((mkRat (-10273646799) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (92151026879) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-9494238981) 200000000000)),
    .box (4, 6, 7) true ((mkRat (39758347713) 500000000000)),
    .box (5, 6, 7) false ((mkRat (27249518343) 1000000000000)),
    .box (5, 6, 8) false ((mkRat (36493230223) 1000000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(3, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .capacity ⟨(2, 3, 7), [], 9, ((2, 7, 9), true)⟩ true ((mkRat (12927320217) 50000000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), false)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.floor (0, 1, 4) false, ((mkRat (104447) 781250))),
    (.floor (0, 1, 5) false, ((mkRat (26728369) 100000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 2, 5) true, ((mkRat (2253071) 12500000))),
    (.floor (0, 2, 7) true, ((mkRat (150212483) 500000000))),
    (.floor (0, 2, 9) true, ((mkRat (60461627) 250000000))),
    (.floor (0, 3, 4) true, ((mkRat (2712218781) 3125000000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (97361) 100000))),
    (.cap (0, 1, 4) false .box, ((mkRat (40189) 100000))),
    (.cap (0, 1, 9) false .box, ((mkRat (86383) 100000))),
    (.cap (0, 2, 3) true .box, ((mkRat (999994831) 3125000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (97361) 100000))),
    (.cap (0, 2, 7) true .box, ((mkRat (16897877799) 20000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (767132197) 781250000))),
    (.cap (0, 3, 8) true .box, ((mkRat (238624287089) 250000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (365101587) 625000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (1432200411) 1562500000))),
    (.cap (0, 4, 9) false .box, ((mkRat (1244841293) 1562500000))),
    (.cap (1, 2, 4) true .box, ((mkRat (3605227) 6250000))),
    (.cap (1, 4, 9) false .box, ((mkRat (20159610451) 50000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (3115715991) 12500000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (1852694253) 2500000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (62346600297) 100000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [20, 5, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (540529) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [43, 33, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (291249) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 13, 4, 9, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (499307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 5⟩), [19, 5, 20, 4, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (117943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [26, 8, 30, 3, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (19177) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 9, 33, 8, 51], ⟨areaIndex (0, 3, 9), true, ((mkRat (29123) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [56, 10, 55, 8, 40], ⟨areaIndex (3, 4, 5), true, ((mkRat (149101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [56, 14, 30, 4, 42], ⟨areaIndex (2, 4, 9), true, ((mkRat (174159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [55, 11, 34, 4, 44], ⟨areaIndex (2, 4, 6), true, ((mkRat (129263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 9⟩), [59, 10, 55, 14, 40], ⟨areaIndex (4, 5, 9), true, ((mkRat (66989) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [58, 11, 34, 8, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (16191) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [61, 11, 34, 14, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (26363) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 18, 33, 14, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (77673) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 17, 22, 7, 20, 14, 38], ⟨areaIndex (2, 4, 5), true, ((mkRat (11429) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [10, 21, 34, 52, 11, 20, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (147121) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 22, 56, 2, 8, 20, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (15167) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 14, 67, 57, 22, 42], ⟨areaIndex (1, 5, 9), true, ((mkRat (198709) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [8, 28, 30, 6, 14, 25, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (233709) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [3, 34, 56, 66, 8, 27, 40], ⟨areaIndex (3, 5, 6), true, ((mkRat (114969) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [60, 40, 11], ⟨areaIndex (0, 2, 6), false, ((mkRat (751347) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [33, 43, 69], ⟨areaIndex (0, 8, 9), false, ((mkRat (627789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [34, 11, 66], ⟨areaIndex (0, 4, 5), true, ((mkRat (333121) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [64, 14, 72], ⟨areaIndex (0, 4, 8), true, ((mkRat (221557) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 33, 64], ⟨areaIndex (3, 4, 8), true, ((mkRat (170673) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 3, false⟩, [38, 68, 17, 2, 0, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (147029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 4, false⟩, [38, 68, 17, 2, 1, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (256633) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [40, 65, 73, 5, 40], ⟨areaIndex (0, 2, 5), false, ((mkRat (3661) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [40, 65, 73, 5, 69, 26, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (29857) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [71, 27, 66, 5, 8, 56, 62], ⟨areaIndex (3, 4, 5), true, ((mkRat (60973) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [71, 27, 66, 5, 14, 59, 63], ⟨areaIndex (4, 5, 9), true, ((mkRat (52423) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [42, 80, 73, 76, 42], ⟨areaIndex (0, 3, 5), false, ((mkRat (404917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, true⟩, [42, 80, 73, 76, 12, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (267027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [77, 34, 66, 11, 40, 78], ⟨areaIndex (0, 2, 6), false, ((mkRat (703707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [77, 34, 66, 11, 4, 65], ⟨areaIndex (2, 4, 6), true, ((mkRat (158881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [77, 34, 66, 11, 8, 80], ⟨areaIndex (3, 4, 6), true, ((mkRat (4029) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [77, 34, 66, 11, 9, 75, 31], ⟨areaIndex (3, 6, 8), true, ((mkRat (74413) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [77, 34, 66, 11, 69, 30, 79], ⟨areaIndex (3, 6, 9), true, ((mkRat (123283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [46, 81, 17, 73, 4, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (91067) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [46, 81, 17, 73, 8, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (24879) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [46, 81, 17, 73, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (494007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [46, 81, 17, 73, 37, 48], ⟨areaIndex (1, 4, 5), false, ((mkRat (71157) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [92, 34, 24, 23, 2, 73], ⟨areaIndex (0, 5, 6), true, ((mkRat (78471) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [51, 64, 33, 30, 3, 4, 54], ⟨areaIndex (0, 2, 9), true, ((mkRat (30407) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [65, 89, 73], ⟨areaIndex (0, 2, 4), true, ((mkRat (698119) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [42, 86, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (17187) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [34, 11, 93], ⟨areaIndex (0, 4, 5), true, ((mkRat (171471) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [83, 97, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (702969) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [85, 21, 23], ⟨areaIndex (1, 2, 4), true, ((mkRat (344881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [90, 1, 97, 0, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (6737) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 74, 95, 9, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (257197) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [95, 17, 94, 97, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (186203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 17, 69, 97, 46], ⟨areaIndex (0, 3, 5), true, ((mkRat (201913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [56, 14, 30, 95, 42], ⟨areaIndex (2, 4, 9), true, ((mkRat (3491) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [80, 11, 34, 8, 91], ⟨areaIndex (3, 4, 6), true, ((mkRat (209303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [29, 97, 80, 98, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (54409) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [106, 11, 34, 98, 91], ⟨areaIndex (4, 6, 7), true, ((mkRat (2868) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [81, 11, 34, 14, 91], ⟨areaIndex (4, 6, 9), true, ((mkRat (1361) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 6⟩), [34, 100, 24, 97, 92], ⟨areaIndex (0, 5, 6), true, ((mkRat (160083) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 8 9), [75, 17, 33, 97, 30, 16, 82], ⟨areaIndex (4, 8, 9), true, ((mkRat (44631) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [99, 17, 22, 94, 20, 14, 38], ⟨areaIndex (2, 4, 5), true, ((mkRat (47603) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 5 8 9), [16, 88, 18, 70, 17, 87, 96], ⟨areaIndex (5, 8, 9), true, ((mkRat (56833) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [3, 34, 56, 109, 8, 27, 40], ⟨areaIndex (3, 5, 6), true, ((mkRat (117011) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 9), [30, 109, 14, 113, 69, 34, 42], ⟨areaIndex (5, 6, 9), true, ((mkRat (29999) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [111, 102, 97], ⟨areaIndex (0, 2, 4), true, ((mkRat (719557) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [105, 42, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (679627) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [75, 8, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (127379) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [34, 11, 109], ⟨areaIndex (0, 4, 5), true, ((mkRat (346083) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [106, 118, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (88891) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [17, 109, 114], ⟨areaIndex (0, 6, 9), true, ((mkRat (373079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 17, 112], ⟨areaIndex (0, 8, 9), true, ((mkRat (149833) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 33, 110], ⟨areaIndex (3, 4, 8), true, ((mkRat (91131) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [33, 79, 112], ⟨areaIndex (3, 5, 8), true, ((mkRat (163047) 500000))⟩⟩,
    ⟨.relation (.contact 0), [115], ⟨areaIndex (0, 1, 3), true, ((mkRat (719557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [40, 111, 118, 102, 40], ⟨areaIndex (0, 2, 5), false, ((mkRat (87423) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [40, 111, 118, 102, 69, 26, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (60259) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [84, 27, 109, 102, 8, 56, 105], ⟨areaIndex (3, 4, 5), true, ((mkRat (262629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [84, 27, 109, 102, 14, 104, 108], ⟨areaIndex (4, 5, 9), true, ((mkRat (48073) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [42, 127, 118, 103, 124, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (2811) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [42, 127, 118, 103, 42], ⟨areaIndex (0, 3, 5), false, ((mkRat (186609) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 7, true⟩, [42, 127, 118, 103, 41, 25, 50], ⟨areaIndex (2, 5, 7), false, ((mkRat (61623) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [116, 113, 109, 103, 119, 29, 107], ⟨areaIndex (4, 5, 7), true, ((mkRat (148433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 33, 121, 69, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (70229) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [91, 34, 109, 11, 40, 125], ⟨areaIndex (0, 2, 6), false, ((mkRat (172331) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [91, 34, 109, 11, 8, 127], ⟨areaIndex (3, 4, 6), true, ((mkRat (212831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [91, 34, 109, 11, 9, 122, 123], ⟨areaIndex (3, 6, 8), true, ((mkRat (407807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [91, 34, 109, 11, 69, 30, 126], ⟨areaIndex (3, 6, 9), true, ((mkRat (124669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 9, true⟩, [91, 34, 109, 11, 14, 128], ⟨areaIndex (4, 6, 9), true, ((mkRat (1759) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [46, 128, 17, 118, 115, 94], ⟨areaIndex (0, 2, 5), true, ((mkRat (5927) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [46, 128, 17, 118, 8, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (40567) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [46, 128, 17, 118, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (231667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [46, 128, 17, 118, 37, 48], ⟨areaIndex (1, 4, 5), false, ((mkRat (177867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [46, 128, 17, 118, 42, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (200181) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 9, true⟩, [46, 138, 120, 11, 46], ⟨areaIndex (0, 6, 9), false, ((mkRat (527799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [142, 34, 24, 23, 129, 118], ⟨areaIndex (0, 5, 6), true, ((mkRat (32793) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [51, 110, 33, 30, 3, 115, 101], ⟨areaIndex (0, 2, 9), true, ((mkRat (124659) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [111, 139, 118], ⟨areaIndex (0, 2, 4), true, ((mkRat (726159) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [42, 135, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (676099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [34, 11, 145], ⟨areaIndex (0, 4, 5), true, ((mkRat (69993) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [132, 149, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (739831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [140, 1, 149, 124, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (28407) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 117, 147, 9, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (537357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [147, 17, 146, 149, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (194283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 17, 69, 149, 46], ⟨areaIndex (0, 3, 5), true, ((mkRat (203973) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [26, 8, 30, 3, 133], ⟨areaIndex (2, 3, 4), true, ((mkRat (159059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [155, 14, 30, 147, 42], ⟨areaIndex (2, 4, 9), true, ((mkRat (90597) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [111, 11, 34, 147, 141], ⟨areaIndex (2, 4, 6), true, ((mkRat (183973) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [127, 11, 34, 8, 141], ⟨areaIndex (3, 4, 6), true, ((mkRat (5673) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [29, 149, 127, 150, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (148657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [159, 11, 34, 150, 141], ⟨areaIndex (4, 6, 7), true, ((mkRat (104087) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [128, 11, 34, 14, 141], ⟨areaIndex (4, 6, 9), true, ((mkRat (23443) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 6⟩), [34, 151, 24, 149, 142], ⟨areaIndex (0, 5, 6), true, ((mkRat (41439) 250000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 8 9), [122, 17, 33, 149, 30, 16, 130], ⟨areaIndex (4, 8, 9), true, ((mkRat (201213) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 2 4 5 6), [34, 146, 27, 14, 157, 17, 144], ⟨areaIndex (2, 4, 5), true, ((mkRat (24829) 125000))⟩⟩,
    ⟨.relation (.six 3 6 0 5 8 9), [16, 137, 121, 113, 17, 136, 148], ⟨areaIndex (5, 8, 9), true, ((mkRat (62553) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 9), [3, 128, 26, 149, 69, 164, 143], ⟨areaIndex (0, 2, 9), true, ((mkRat (253077) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [3, 34, 155, 162, 8, 27, 40], ⟨areaIndex (3, 5, 6), true, ((mkRat (59433) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 9), [30, 162, 14, 167, 69, 34, 42], ⟨areaIndex (5, 6, 9), true, ((mkRat (24369) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [164, 153, 149], ⟨areaIndex (0, 2, 4), true, ((mkRat (4643) 6250))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [164, 40, 149], ⟨areaIndex (0, 2, 5), false, ((mkRat (425013) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [131, 170, 15], ⟨areaIndex (0, 2, 7), false, ((mkRat (824997) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [158, 42, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (66201) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [34, 11, 162], ⟨areaIndex (0, 4, 5), true, ((mkRat (87939) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [159, 173, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (74207) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [17, 162, 168], ⟨areaIndex (0, 6, 9), true, ((mkRat (380601) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 17, 165], ⟨areaIndex (0, 8, 9), true, ((mkRat (155553) 500000))⟩⟩,
    ⟨.relation (.contact 0), [169], ⟨areaIndex (0, 1, 3), true, ((mkRat (4643) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [40, 164, 173, 153, 40], ⟨areaIndex (0, 2, 5), false, ((mkRat (211611) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [134, 27, 162, 153, 8, 155, 158], ⟨areaIndex (3, 4, 5), true, ((mkRat (273819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [134, 27, 162, 153, 14, 156, 161], ⟨areaIndex (4, 5, 9), true, ((mkRat (31521) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [42, 179, 173, 154, 177, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (73473) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [42, 179, 173, 154, 42], ⟨areaIndex (0, 3, 5), false, ((mkRat (71271) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 7, true⟩, [42, 179, 173, 154, 171, 25, 50], ⟨areaIndex (2, 5, 7), false, ((mkRat (59839) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [172, 167, 162, 154, 174, 29, 160], ⟨areaIndex (4, 5, 7), true, ((mkRat (32177) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 33, 176, 69, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (68799) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [43, 33, 176, 69, 8, 51], ⟨areaIndex (3, 4, 9), false, ((mkRat (137473) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [141, 34, 162, 11, 40, 178], ⟨areaIndex (0, 2, 6), false, ((mkRat (133543) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 9, true⟩, [141, 34, 162, 11, 14, 180], ⟨areaIndex (4, 6, 9), true, ((mkRat (94957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [46, 180, 17, 173, 169, 166], ⟨areaIndex (0, 2, 5), true, ((mkRat (39691) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [46, 180, 17, 173, 8, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (204499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [46, 180, 17, 173, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (451531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [46, 180, 17, 173, 37, 48], ⟨areaIndex (1, 4, 5), false, ((mkRat (71143) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [46, 180, 17, 173, 42, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (98177) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 9, true⟩, [46, 180, 17, 173, 185, 186], ⟨areaIndex (3, 5, 9), false, ((mkRat (8601) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 9, true⟩, [46, 188, 175, 11, 46], ⟨areaIndex (0, 6, 9), false, ((mkRat (102757) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [192, 34, 24, 23, 181, 173], ⟨areaIndex (0, 5, 6), true, ((mkRat (168801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [51, 163, 33, 30, 3, 169, 152], ⟨areaIndex (0, 2, 9), true, ((mkRat (256223) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [164, 189, 173], ⟨areaIndex (0, 2, 4), true, ((mkRat (748843) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [34, 11, 196], ⟨areaIndex (0, 4, 5), true, ((mkRat (354801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [184, 199, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (769571) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [180, 199, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (699969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [190, 1, 199, 177, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (74067) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [198, 17, 197, 199, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (201519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 17, 69, 199, 46], ⟨areaIndex (0, 3, 5), true, ((mkRat (12837) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [26, 8, 30, 3, 185], ⟨areaIndex (2, 3, 4), true, ((mkRat (32473) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [164, 11, 34, 198, 191], ⟨areaIndex (2, 4, 6), true, ((mkRat (195147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [179, 11, 34, 8, 191], ⟨areaIndex (3, 4, 6), true, ((mkRat (235157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [184, 11, 34, 200, 191], ⟨areaIndex (4, 6, 7), true, ((mkRat (224779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [180, 11, 34, 201, 191], ⟨areaIndex (4, 6, 9), true, ((mkRat (196107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 6⟩), [34, 202, 24, 199, 192], ⟨areaIndex (0, 5, 6), true, ((mkRat (85109) 500000))⟩⟩,
    ⟨.relation (.six 0 5 2 3 4 9), [205, 17, 30, 203, 26, 199, 182], ⟨areaIndex (2, 4, 9), true, ((mkRat (187559) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 2 4 5 6), [34, 197, 27, 201, 206, 17, 195], ⟨areaIndex (2, 4, 5), true, ((mkRat (208403) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [8, 28, 30, 6, 201, 25, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (117229) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 9), [3, 180, 26, 199, 213, 212, 193], ⟨areaIndex (0, 2, 9), true, ((mkRat (268163) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [3, 34, 205, 210, 8, 27, 40], ⟨areaIndex (3, 5, 6), true, ((mkRat (120173) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 4 9), [211, 210, 201, 27, 214, 34, 40], ⟨areaIndex (5, 6, 9), true, ((mkRat (31317) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [212, 203, 199], ⟨areaIndex (0, 2, 4), true, ((mkRat (764723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [27, 187, 210], ⟨areaIndex (0, 2, 5), false, ((mkRat (404497) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [183, 218, 15], ⟨areaIndex (0, 2, 7), false, ((mkRat (790209) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [179, 42, 199], ⟨areaIndex (0, 3, 5), false, ((mkRat (35331) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [207, 42, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (653773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [194, 220, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (267771) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [34, 11, 210], ⟨areaIndex (0, 4, 5), true, ((mkRat (178109) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [184, 223, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (192747) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [45, 223, 15], ⟨areaIndex (4, 5, 7), false, ((mkRat (467391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [180, 223, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (350693) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [17, 210, 216], ⟨areaIndex (0, 6, 9), true, ((mkRat (194243) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 5)), [49, 212, 193], ⟨areaIndex (2, 3, 4), false, ((mkRat (433563) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 7)), [212, 183, 225], ⟨areaIndex (2, 4, 7), false, ((mkRat (7377) 10000))⟩⟩,
    ⟨.relation (.contact 0), [217], ⟨areaIndex (0, 1, 3), true, ((mkRat (764723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [187, 27, 210, 203, 8, 205, 207], ⟨areaIndex (3, 4, 5), true, ((mkRat (141301) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [187, 27, 210, 203, 226, 211, 209], ⟨areaIndex (4, 5, 9), true, ((mkRat (52341) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [42, 231, 223, 204, 230, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (61077) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [42, 231, 223, 204, 42], ⟨areaIndex (0, 3, 5), false, ((mkRat (34311) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 3, true⟩, [42, 231, 223, 204, 39, 228], ⟨areaIndex (2, 3, 5), false, ((mkRat (121797) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 7, true⟩, [42, 231, 223, 204, 219, 25, 229], ⟨areaIndex (2, 5, 7), false, ((mkRat (458821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [221, 215, 210, 204, 224, 29, 208], ⟨areaIndex (4, 5, 7), true, ((mkRat (339297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [191, 34, 210, 11, 40, 218], ⟨areaIndex (0, 2, 6), false, ((mkRat (327931) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 9, true⟩, [191, 34, 210, 11, 226, 232], ⟨areaIndex (4, 6, 9), true, ((mkRat (198363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [46, 232, 17, 223, 217, 214], ⟨areaIndex (0, 2, 5), true, ((mkRat (209167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [46, 232, 17, 223, 8, 213], ⟨areaIndex (0, 3, 5), true, ((mkRat (103071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [46, 232, 17, 223, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (220997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [46, 232, 17, 223, 37, 48], ⟨areaIndex (1, 4, 5), false, ((mkRat (3557) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [46, 232, 17, 223, 42, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (386687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 9, true⟩, [46, 239, 227, 11, 46], ⟨areaIndex (0, 6, 9), false, ((mkRat (63167) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [243, 34, 24, 23, 233, 223], ⟨areaIndex (0, 5, 6), true, ((mkRat (8649) 50000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 4, 1, 5, 2), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (4, 5, 7) true .box), ((mkRat (22888946373) 40000000000))⟩, ⟨.seed (.cost (2, 5, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 4, 5) true .box), ((mkRat (137496213) 312500000))⟩⟩) ⟨areaIndex (2, 4, 7), areaIndex (2, 5, 7), areaIndex (4, 5, 7), (mkRat (20164) 15625)⟩, [225, 236], ⟨areaIndex (2, 4, 7), false, ((mkRat (725243) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [212, 240, 223], ⟨areaIndex (0, 2, 4), true, ((mkRat (193447) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [238, 27, 246], ⟨areaIndex (0, 2, 5), false, ((mkRat (194941) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [34, 11, 246], ⟨areaIndex (0, 4, 5), true, ((mkRat (17949) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [237, 250, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (791277) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [45, 250, 15], ⟨areaIndex (4, 5, 7), false, ((mkRat (464629) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [232, 250, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (142737) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [241, 1, 250, 230, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (307639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [248, 17, 214, 250, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (42231) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 17, 213, 250, 46], ⟨areaIndex (0, 3, 5), true, ((mkRat (41391) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 8, 29, 3, 228], ⟨areaIndex (0, 3, 7), true, ((mkRat (123007) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [26, 8, 30, 3, 222], ⟨areaIndex (2, 3, 4), true, ((mkRat (166867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [212, 11, 34, 248, 242], ⟨areaIndex (2, 4, 6), true, ((mkRat (103331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [231, 11, 34, 8, 242], ⟨areaIndex (3, 4, 6), true, ((mkRat (242079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [237, 11, 34, 251, 242], ⟨areaIndex (4, 6, 7), true, ((mkRat (59471) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [232, 11, 34, 253, 242], ⟨areaIndex (4, 6, 9), true, ((mkRat (205231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 6⟩), [34, 254, 24, 250, 243], ⟨areaIndex (0, 5, 6), true, ((mkRat (174291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 7⟩), [252, 249, 212, 15, 250], ⟨areaIndex (2, 5, 7), false, ((mkRat (112659) 250000))⟩⟩,
    ⟨.relation (.six 0 5 2 3 4 9), [258, 17, 30, 255, 26, 250, 234], ⟨areaIndex (2, 4, 9), true, ((mkRat (49941) 250000))⟩⟩,
    ⟨.relation (.six 0 9 2 4 5 6), [34, 214, 27, 253, 259, 17, 245], ⟨areaIndex (2, 4, 5), true, ((mkRat (27341) 125000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [8, 28, 30, 6, 253, 25, 247], ⟨areaIndex (0, 3, 9), true, ((mkRat (30167) 125000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 7), [3, 237, 25, 250, 257, 266, 244], ⟨areaIndex (0, 2, 7), true, ((mkRat (61419) 200000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 9), [3, 232, 26, 250, 267, 266, 244], ⟨areaIndex (0, 2, 9), true, ((mkRat (71447) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 4 9), [265, 263, 253, 27, 269, 34, 40], ⟨areaIndex (5, 6, 9), true, ((mkRat (131231) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [22, 242, 254], ⟨areaIndex (0, 1, 4), true, ((mkRat (28929) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [266, 255, 250], ⟨areaIndex (0, 2, 4), true, ((mkRat (788863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [27, 238, 263], ⟨areaIndex (0, 2, 5), false, ((mkRat (388571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [264, 273, 15], ⟨areaIndex (0, 2, 7), false, ((mkRat (746207) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [34, 11, 263], ⟨areaIndex (0, 4, 5), true, ((mkRat (360291) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [237, 275, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (198147) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [45, 275, 15], ⟨areaIndex (4, 5, 7), false, ((mkRat (231659) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [232, 275, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (178749) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [46, 275, 17], ⟨areaIndex (4, 5, 9), false, ((mkRat (21463) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [17, 263, 270], ⟨areaIndex (0, 6, 9), true, ((mkRat (199261) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 5)), [235, 266, 244], ⟨areaIndex (2, 3, 4), false, ((mkRat (411553) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 7)), [266, 264, 277], ⟨areaIndex (2, 4, 7), false, ((mkRat (347613) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [265, 28, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (96441) 250000))⟩⟩,
    ⟨.relation (.contact 0), [272], ⟨areaIndex (0, 1, 3), true, ((mkRat (788863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [40, 266, 275, 255, 267, 26, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (31581) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [238, 27, 263, 255, 8, 258, 260], ⟨areaIndex (3, 4, 5), true, ((mkRat (36311) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 7, true⟩, [238, 27, 263, 255, 276, 283, 261], ⟨areaIndex (4, 5, 7), true, ((mkRat (177919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [238, 27, 263, 255, 278, 265, 262], ⟨areaIndex (4, 5, 9), true, ((mkRat (274583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [42, 286, 275, 256, 284, 271], ⟨areaIndex (0, 1, 5), true, ((mkRat (4999) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [42, 286, 275, 256, 42], ⟨areaIndex (0, 3, 5), false, ((mkRat (331151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 7, true⟩, [42, 286, 275, 256, 274, 25, 282], ⟨areaIndex (2, 5, 7), false, ((mkRat (427539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [242, 34, 263, 11, 40, 273], ⟨areaIndex (0, 2, 6), false, ((mkRat (129131) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [242, 34, 263, 11, 8, 286], ⟨areaIndex (3, 4, 6), true, ((mkRat (121869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 9, true⟩, [242, 34, 263, 11, 278, 288], ⟨areaIndex (4, 6, 9), true, ((mkRat (208217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [46, 288, 17, 275, 272, 269], ⟨areaIndex (0, 2, 5), true, ((mkRat (221327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [46, 288, 17, 275, 8, 267], ⟨areaIndex (0, 3, 5), true, ((mkRat (52613) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [46, 288, 17, 275, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (107279) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [46, 288, 17, 275, 37, 48], ⟨areaIndex (1, 4, 5), false, ((mkRat (355679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [46, 288, 17, 275, 3, 258, 26], ⟨areaIndex (2, 3, 5), true, ((mkRat (50811) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [46, 288, 17, 275, 42, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (47649) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 9, true⟩, [46, 294, 280, 11, 46], ⟨areaIndex (0, 6, 9), false, ((mkRat (247741) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [298, 34, 24, 23, 284, 8, 296], ⟨areaIndex (0, 3, 6), true, ((mkRat (133399) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [298, 34, 24, 23, 289, 275], ⟨areaIndex (0, 5, 6), true, ((mkRat (8893) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 4, 9, false⟩, [298, 34, 24, 23, 48, 279], ⟨areaIndex (4, 6, 9), false, ((mkRat (282137) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 4, 1, 5, 2), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (4, 5, 7) true .box), ((mkRat (22888946373) 40000000000))⟩, ⟨.seed (.cost (2, 5, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 4, 5) true .box), ((mkRat (137496213) 312500000))⟩⟩) ⟨areaIndex (2, 4, 7), areaIndex (2, 5, 7), areaIndex (4, 5, 7), (mkRat (20164) 15625)⟩, [277, 291], ⟨areaIndex (2, 4, 7), false, ((mkRat (346431) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [266, 295, 275], ⟨areaIndex (0, 2, 4), true, ((mkRat (400173) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [27, 295, 303], ⟨areaIndex (0, 2, 6), true, ((mkRat (492187) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [292, 27, 303], ⟨areaIndex (0, 2, 5), false, ((mkRat (74959) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [293, 302, 11], ⟨areaIndex (0, 3, 4), true, ((mkRat (435167) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [34, 11, 303], ⟨areaIndex (0, 4, 5), true, ((mkRat (18193) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [297, 34, 11], ⟨areaIndex (0, 5, 6), false, ((mkRat (60779) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [287, 310, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (406349) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [45, 310, 15], ⟨areaIndex (4, 5, 7), false, ((mkRat (459749) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [288, 310, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (731443) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [46, 310, 17], ⟨areaIndex (4, 5, 9), false, ((mkRat (339839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [296, 271, 310, 284, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (323319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [302, 271, 11, 284, 42], ⟨areaIndex (0, 1, 6), true, ((mkRat (38329) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [306, 17, 269, 310, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (223947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [290, 46, 309, 17, 310], ⟨areaIndex (0, 3, 9), false, ((mkRat (502629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 309, 29, 3, 281], ⟨areaIndex (0, 3, 7), true, ((mkRat (129859) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [26, 309, 30, 3, 319], ⟨areaIndex (2, 3, 4), true, ((mkRat (89121) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [286, 11, 34, 309, 297], ⟨areaIndex (3, 4, 6), true, ((mkRat (125789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [287, 11, 34, 312, 297], ⟨areaIndex (4, 6, 7), true, ((mkRat (1013) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [288, 11, 34, 314, 297], ⟨areaIndex (4, 6, 9), true, ((mkRat (21803) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 6⟩), [34, 316, 24, 310, 298], ⟨areaIndex (0, 5, 6), true, ((mkRat (179677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 6⟩), [27, 310, 34, 318, 311], ⟨areaIndex (2, 4, 5), true, ((mkRat (44971) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 7⟩), [313, 308, 326, 15, 310], ⟨areaIndex (2, 5, 7), false, ((mkRat (83219) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [313, 290, 286, 15, 310], ⟨areaIndex (3, 5, 7), false, ((mkRat (172087) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [286, 17, 285, 310, 315], ⟨areaIndex (0, 3, 5), true, ((mkRat (214747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 4, 5⟩), [34, 317, 24, 11, 311], ⟨areaIndex (1, 4, 6), true, ((mkRat (5889) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 5⟩), [27, 11, 34, 307, 311], ⟨areaIndex (2, 4, 6), true, ((mkRat (223853) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 2 3 4 9), [321, 17, 30, 318, 26, 310, 290], ⟨areaIndex (2, 4, 9), true, ((mkRat (6723) 31250))⟩⟩,
    ⟨.relation (.six 0 9 2 4 5 6), [34, 269, 27, 314, 331, 17, 301], ⟨areaIndex (2, 4, 5), true, ((mkRat (116473) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [30, 318, 314, 299, 267, 333, 42], ⟨areaIndex (2, 5, 9), true, ((mkRat (154161) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 2 4 7), [306, 32, 312, 26, 268, 30, 305], ⟨areaIndex (0, 3, 9), true, ((mkRat (64433) 250000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 7), [3, 287, 25, 310, 320, 333, 300], ⟨areaIndex (0, 2, 7), true, ((mkRat (334299) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 9), [3, 288, 26, 310, 335, 333, 300], ⟨areaIndex (0, 2, 9), true, ((mkRat (313261) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 2 5 9), [334, 11, 17, 331, 337, 34, 304], ⟨areaIndex (0, 2, 5), true, ((mkRat (113931) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 4 9), [332, 325, 314, 27, 337, 34, 40], ⟨areaIndex (5, 6, 9), true, ((mkRat (139493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [22, 297, 316], ⟨areaIndex (0, 1, 4), true, ((mkRat (173203) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [333, 338, 310], ⟨areaIndex (0, 2, 4), true, ((mkRat (206167) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [27, 292, 325], ⟨areaIndex (0, 2, 5), false, ((mkRat (186489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [322, 302, 11], ⟨areaIndex (0, 3, 4), true, ((mkRat (439087) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [34, 11, 325], ⟨areaIndex (0, 4, 5), true, ((mkRat (365677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [287, 344, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (162903) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [45, 344, 15], ⟨areaIndex (4, 5, 7), false, ((mkRat (114483) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [288, 344, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (36663) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [46, 344, 17], ⟨areaIndex (4, 5, 9), false, ((mkRat (169011) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 6)), [34, 330, 24], ⟨areaIndex (1, 4, 5), true, ((mkRat (8757) 31250))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 7)), [333, 327, 346], ⟨areaIndex (2, 4, 7), false, ((mkRat (641081) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [332, 28, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (25071) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 7)), [286, 328, 346], ⟨areaIndex (3, 4, 7), false, ((mkRat (255809) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 2, 3, 9, 4) true)) ⟨areaIndex (2, 4, 5), areaIndex (4, 5, 9), areaIndex (2, 5, 9), (mkRat (1023) 1000)⟩, [333, 348], ⟨areaIndex (2, 5, 9), true, ((mkRat (6239) 40000))⟩⟩,
    ⟨.relation (.contact 0), [341], ⟨areaIndex (0, 1, 3), true, ((mkRat (206167) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [40, 333, 344, 338, 335, 26, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (132413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [292, 27, 325, 338, 343, 321, 322], ⟨areaIndex (3, 4, 5), true, ((mkRat (304941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 7, true⟩, [292, 27, 325, 338, 345, 351, 323], ⟨areaIndex (4, 5, 7), true, ((mkRat (375249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [292, 27, 325, 338, 347, 332, 324], ⟨areaIndex (4, 5, 9), true, ((mkRat (290787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [42, 356, 344, 329, 354, 340], ⟨areaIndex (0, 1, 5), true, ((mkRat (344991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [42, 356, 344, 329, 42], ⟨areaIndex (0, 3, 5), false, ((mkRat (19457) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [297, 34, 325, 11, 40, 342], ⟨areaIndex (0, 2, 6), false, ((mkRat (316217) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 3, true⟩, [297, 34, 325, 11, 42, 360], ⟨areaIndex (0, 3, 6), false, ((mkRat (311891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 1, 4, true⟩, [297, 34, 325, 11, 340, 349], ⟨areaIndex (1, 4, 6), true, ((mkRat (24567) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [297, 34, 325, 11, 343, 356], ⟨areaIndex (3, 4, 6), true, ((mkRat (25641) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 9, true⟩, [297, 34, 325, 11, 347, 358], ⟨areaIndex (4, 6, 9), true, ((mkRat (13871) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [46, 358, 17, 344, 341, 337], ⟨areaIndex (0, 2, 5), true, ((mkRat (15003) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [46, 358, 17, 344, 343, 335], ⟨areaIndex (0, 3, 5), true, ((mkRat (220807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [46, 358, 17, 344, 46], ⟨areaIndex (0, 4, 5), false, ((mkRat (25807) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [46, 358, 17, 344, 37, 48], ⟨areaIndex (1, 4, 5), false, ((mkRat (88913) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [46, 358, 17, 344, 3, 321, 26], ⟨areaIndex (2, 3, 5), true, ((mkRat (2059) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [46, 358, 17, 344, 42, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (14957) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [369, 34, 24, 363, 354, 343, 367], ⟨areaIndex (0, 3, 6), true, ((mkRat (550607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [369, 34, 24, 363, 359, 344], ⟨areaIndex (0, 5, 6), true, ((mkRat (185833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 1, 4, false⟩, [369, 34, 24, 363, 369], ⟨areaIndex (1, 4, 6), false, ((mkRat (42413) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 4, 9, false⟩, [369, 34, 24, 363, 48, 348], ⟨areaIndex (4, 6, 9), false, ((mkRat (55951) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [352, 35, 32, 30, 42, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (158313) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [333, 366, 344], ⟨areaIndex (0, 2, 4), true, ((mkRat (838671) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [27, 366, 373], ⟨areaIndex (0, 2, 6), true, ((mkRat (518881) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [364, 372, 11], ⟨areaIndex (0, 3, 4), true, ((mkRat (900017) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [42, 372, 11], ⟨areaIndex (3, 4, 6), false, ((mkRat (338323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [34, 11, 373], ⟨areaIndex (0, 4, 5), true, ((mkRat (371833) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [368, 34, 11], ⟨areaIndex (0, 5, 6), false, ((mkRat (7091) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [357, 381, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (420041) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [358, 381, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (37781) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [376, 381, 17], ⟨areaIndex (4, 5, 9), false, ((mkRat (81683) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [376, 358, 17], ⟨areaIndex (0, 4, 5), false, ((mkRat (203889) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [376, 365, 11], ⟨areaIndex (0, 6, 9), false, ((mkRat (476629) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [17, 373, 339], ⟨areaIndex (0, 6, 9), true, ((mkRat (209163) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [367, 340, 381, 354, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (35123) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [372, 340, 11, 354, 42], ⟨areaIndex (0, 1, 6), true, ((mkRat (175227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [377, 17, 337, 381, 376], ⟨areaIndex (0, 2, 5), true, ((mkRat (122843) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [360, 376, 379, 17, 381], ⟨areaIndex (0, 3, 9), false, ((mkRat (218811) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [26, 379, 30, 3, 392], ⟨areaIndex (2, 3, 4), true, ((mkRat (52757) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [393, 384, 30, 377, 42], ⟨areaIndex (2, 4, 9), true, ((mkRat (241823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 9⟩), [385, 40, 333, 384, 381], ⟨areaIndex (2, 4, 9), false, ((mkRat (382137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 9⟩), [385, 40, 394, 381, 384], ⟨areaIndex (2, 4, 5), false, ((mkRat (301993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [358, 11, 34, 384, 386], ⟨areaIndex (4, 6, 9), true, ((mkRat (238649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 6⟩), [34, 389, 24, 381, 382], ⟨areaIndex (1, 4, 5), true, ((mkRat (296347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 6⟩), [27, 381, 34, 391, 382], ⟨areaIndex (2, 4, 5), true, ((mkRat (25309) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 6⟩), [27, 381, 34, 391, 396], ⟨areaIndex (0, 5, 6), true, ((mkRat (190167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 9⟩), [399, 17, 353, 381, 385], ⟨areaIndex (0, 2, 5), true, ((mkRat (31193) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [356, 17, 355, 381, 385], ⟨areaIndex (0, 3, 5), true, ((mkRat (14843) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 4⟩), [370, 398, 356, 20, 396], ⟨areaIndex (1, 3, 5), true, ((mkRat (194933) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 4, 6⟩), [356, 24, 34, 403, 369], ⟨areaIndex (3, 5, 6), true, ((mkRat (16339) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 4, 9⟩), [355, 398, 358, 403, 371], ⟨areaIndex (1, 5, 9), true, ((mkRat (256533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 9⟩), [358, 24, 34, 405, 369], ⟨areaIndex (5, 6, 9), true, ((mkRat (143119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 4, 5⟩), [34, 390, 24, 11, 382], ⟨areaIndex (1, 4, 6), true, ((mkRat (27483) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 4, 5⟩), [374, 382, 24, 11, 34], ⟨areaIndex (0, 1, 6), false, ((mkRat (320937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 5⟩), [27, 11, 34, 378, 382], ⟨areaIndex (2, 4, 6), true, ((mkRat (250779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [404, 11, 34, 372, 382], ⟨areaIndex (3, 4, 6), true, ((mkRat (139619) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [26, 384, 30, 337, 395], ⟨areaIndex (0, 3, 9), true, ((mkRat (260131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 6⟩), [30, 406, 355, 397, 385], ⟨areaIndex (3, 6, 9), true, ((mkRat (137453) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 2 4 5 6), [34, 337, 27, 384, 409, 17, 387], ⟨areaIndex (2, 4, 5), true, ((mkRat (64373) 250000))⟩⟩,
    ⟨.relation (.six 2 3 0 4 6 9), [11, 26, 397, 3, 388, 393, 376], ⟨areaIndex (2, 3, 6), true, ((mkRat (150489) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [30, 401, 384, 370, 411, 413, 42], ⟨areaIndex (2, 5, 9), true, ((mkRat (171071) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [379, 27, 381, 414, 402, 409, 361], ⟨areaIndex (3, 4, 5), true, ((mkRat (314997) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 9), [385, 362, 381, 412, 17, 410, 384], ⟨areaIndex (3, 5, 6), false, ((mkRat (83859) 500000))⟩⟩,
    ⟨.relation (.six 3 9 0 2 4 7), [377, 32, 383, 26, 336, 30, 350], ⟨areaIndex (0, 3, 9), true, ((mkRat (73007) 250000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 9), [3, 358, 26, 381, 418, 413, 371], ⟨areaIndex (0, 2, 9), true, ((mkRat (182949) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 1 3 5), [354, 34, 403, 11, 402, 407, 380], ⟨areaIndex (0, 1, 5), true, ((mkRat (1117) 3125))⟩⟩,
    ⟨.relation (.six 4 6 0 2 5 9), [415, 11, 17, 409, 419, 34, 375], ⟨areaIndex (0, 2, 5), true, ((mkRat (130937) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [354, 34, 379, 24, 37, 417, 382], ⟨areaIndex (1, 3, 4), true, ((mkRat (409813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [21, 361, 408], ⟨areaIndex (0, 1, 2), false, ((mkRat (860371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [416, 402, 381], ⟨areaIndex (0, 3, 4), true, ((mkRat (462159) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [34, 11, 400], ⟨areaIndex (0, 4, 5), true, ((mkRat (376167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [376, 425, 17], ⟨areaIndex (4, 5, 9), false, ((mkRat (161199) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [423, 20, 421, 420, 424, 422, 393], ⟨areaIndex (3, 4, 5), true, ((mkRat (174317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [40, 413, 425, 421, 418, 26, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (145637) 1000000))⟩⟩]⟩, .baryZero ⟨(0, 3, 4), 5, 5, 9, true⟩ [42, 427, 425, 402, 17, 428, 426]⟩

def bittt_node_rpmmpmmmpmEndInput : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (97361) 100000)), ((mkRat (46903) 500000), (mkRat (10271) 31250)), ((mkRat (602) 3125), (mkRat (40189) 100000)), ((mkRat (77027) 200000), (mkRat (126839) 200000)), ((mkRat (6493) 25000), (mkRat (482817) 1000000)), ((mkRat (92893) 500000), (mkRat (227683) 500000)), ((mkRat (60309) 125000), (mkRat (219843) 250000)), ((mkRat (76861) 100000), 1), ((mkRat (432889) 1000000), (mkRat (173559) 200000)), ((mkRat (242537) 500000), (mkRat (176129) 200000)), ((mkRat (669483) 1000000), 1), ((mkRat (523631) 1000000), (mkRat (86383) 100000)), ((mkRat (174241) 500000), (mkRat (416489) 500000))]

def bittt_node_rpmmpmmmpmEndFacts0 : List SFact := (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmmpmmmpmEndSignData1 : List SignStep := (bittt_node_rpmmpmmmpmEnd.signs.drop 0).take 8
def bittt_node_rpmmpmmmpmEndFacts1 : List SFact := bittt_node_rpmmpmmmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmpmEndFacts0
theorem bittt_node_rpmmpmmmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts0 bittt_node_rpmmpmmmpmEndSignData1 = some bittt_node_rpmmpmmmpmEndFacts1 := by
  decide +kernel

def bittt_node_rpmmpmmmpmEndSignData2 : List SignStep := (bittt_node_rpmmpmmmpmEnd.signs.drop 8).take 8
def bittt_node_rpmmpmmmpmEndFacts2 : List SFact := bittt_node_rpmmpmmmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmpmEndFacts1
theorem bittt_node_rpmmpmmmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts1 bittt_node_rpmmpmmmpmEndSignData2 = some bittt_node_rpmmpmmmpmEndFacts2 := by
  decide +kernel

def bittt_node_rpmmpmmmpmEndSignData3 : List SignStep := (bittt_node_rpmmpmmmpmEnd.signs.drop 16).take 8
def bittt_node_rpmmpmmmpmEndFacts3 : List SFact := bittt_node_rpmmpmmmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmpmEndFacts2
theorem bittt_node_rpmmpmmmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts2 bittt_node_rpmmpmmmpmEndSignData3 = some bittt_node_rpmmpmmmpmEndFacts3 := by
  decide +kernel

def bittt_node_rpmmpmmmpmEndSignData4 : List SignStep := (bittt_node_rpmmpmmmpmEnd.signs.drop 24).take 8
def bittt_node_rpmmpmmmpmEndFacts4 : List SFact := bittt_node_rpmmpmmmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmpmEndFacts3
theorem bittt_node_rpmmpmmmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts3 bittt_node_rpmmpmmmpmEndSignData4 = some bittt_node_rpmmpmmmpmEndFacts4 := by
  decide +kernel

def bittt_node_rpmmpmmmpmEndSignData5 : List SignStep := (bittt_node_rpmmpmmmpmEnd.signs.drop 32).take 7
def bittt_node_rpmmpmmmpmEndFacts5 : List SFact := bittt_node_rpmmpmmmpmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmpmEndFacts4
theorem bittt_node_rpmmpmmmpmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts4 bittt_node_rpmmpmmmpmEndSignData5 = some bittt_node_rpmmpmmmpmEndFacts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts0 bittt_node_rpmmpmmmpmEnd.signs = some bittt_node_rpmmpmmmpmEndFacts5 := by
  let chunks := bittt_node_rpmmpmmmpmEndSignData1 ++ (bittt_node_rpmmpmmmpmEndSignData2 ++ (bittt_node_rpmmpmmmpmEndSignData3 ++ (bittt_node_rpmmpmmmpmEndSignData4 ++ (bittt_node_rpmmpmmmpmEndSignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts0 steps = some bittt_node_rpmmpmmmpmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmmpmEndSigns1_checked (replaySigns_compose bittt_node_rpmmpmmmpmEndSigns2_checked (replaySigns_compose bittt_node_rpmmpmmmpmEndSigns3_checked (replaySigns_compose bittt_node_rpmmpmmmpmEndSigns4_checked (bittt_node_rpmmpmmmpmEndSigns5_checked)))))

theorem bittt_node_rpmmpmmmpmEndSeeds0_checked :
    (listSlice bittt_node_rpmmpmmmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndSeeds1_checked :
    (listSlice bittt_node_rpmmpmmmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndSeeds2_checked :
    (listSlice bittt_node_rpmmpmmmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndSeeds3_checked :
    (listSlice bittt_node_rpmmpmmmpmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndSeeds4_checked :
    (listSlice bittt_node_rpmmpmmmpmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndSeeds5_checked :
    (listSlice bittt_node_rpmmpmmmpmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndSeeds6_checked :
    (listSlice bittt_node_rpmmpmmmpmEnd.area.seeds (48,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndSeeds_checked : bittt_node_rpmmpmmmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmmpmEndSeeds0_checked, bittt_node_rpmmpmmmpmEndSeeds1_checked, bittt_node_rpmmpmmmpmEndSeeds2_checked, bittt_node_rpmmpmmmpmEndSeeds3_checked, bittt_node_rpmmpmmmpmEndSeeds4_checked, bittt_node_rpmmpmmmpmEndSeeds5_checked, bittt_node_rpmmpmmmpmEndSeeds6_checked]

def bittt_node_rpmmpmmmpmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (104447) 781250))⟩,
    ⟨15, true, ((mkRat (26728369) 100000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (2253071) 12500000))⟩,
    ⟨27, true, ((mkRat (150212483) 500000000))⟩,
    ⟨29, true, ((mkRat (60461627) 250000000))⟩,
    ⟨34, true, ((mkRat (2712218781) 3125000000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (93) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (97361) 100000))⟩,
    ⟨14, false, ((mkRat (40189) 100000))⟩,
    ⟨19, false, ((mkRat (86383) 100000))⟩,
    ⟨23, false, ((mkRat (999994831) 3125000000))⟩,
    ⟨24, false, ((mkRat (97361) 100000))⟩,
    ⟨27, false, ((mkRat (16897877799) 20000000000))⟩,
    ⟨34, false, ((mkRat (767132197) 781250000))⟩,
    ⟨38, false, ((mkRat (238624287089) 250000000000))⟩,
    ⟨45, false, ((mkRat (365101587) 625000000))⟩,
    ⟨47, false, ((mkRat (1432200411) 1562500000))⟩,
    ⟨49, false, ((mkRat (1244841293) 1562500000))⟩,
    ⟨124, false, ((mkRat (3605227) 6250000))⟩,
    ⟨149, false, ((mkRat (20159610451) 50000000000))⟩,
    ⟨235, false, ((mkRat (3115715991) 12500000000))⟩,
    ⟨247, false, ((mkRat (1852694253) 2500000000))⟩,
    ⟨348, false, ((mkRat (62346600297) 100000000000))⟩,
    ⟨12, true, ((mkRat (540529) 1000000))⟩,
    ⟨39, false, ((mkRat (291249) 500000))⟩,
    ⟨28, true, ((mkRat (499307) 1000000))⟩,
    ⟨245, true, ((mkRat (117943) 1000000))⟩,
    ⟨234, true, ((mkRat (19177) 125000))⟩,
    ⟨39, true, ((mkRat (29123) 125000))⟩,
    ⟨345, true, ((mkRat (149101) 1000000))⟩,
    ⟨249, true, ((mkRat (174159) 1000000))⟩,
    ⟨246, true, ((mkRat (129263) 1000000))⟩,
    ⟨459, true, ((mkRat (66989) 500000))⟩,
    ⟨346, true, ((mkRat (16191) 100000))⟩,
    ⟨469, true, ((mkRat (26363) 200000))⟩,
    ⟨489, true, ((mkRat (77673) 500000))⟩,
    ⟨245, true, ((mkRat (11429) 62500))⟩,
    ⟨56, true, ((mkRat (147121) 1000000))⟩,
    ⟨135, true, ((mkRat (15167) 100000))⟩,
    ⟨159, true, ((mkRat (198709) 1000000))⟩,
    ⟨39, true, ((mkRat (233709) 1000000))⟩,
    ⟨356, true, ((mkRat (114969) 1000000))⟩,
    ⟨26, false, ((mkRat (751347) 1000000))⟩,
    ⟨89, false, ((mkRat (627789) 1000000))⟩,
    ⟨45, true, ((mkRat (333121) 1000000))⟩,
    ⟨48, true, ((mkRat (221557) 1000000))⟩,
    ⟨348, true, ((mkRat (170673) 500000))⟩,
    ⟨35, true, ((mkRat (147029) 1000000))⟩,
    ⟨45, false, ((mkRat (256633) 500000))⟩,
    ⟨25, false, ((mkRat (3661) 8000))⟩,
    ⟨359, true, ((mkRat (29857) 250000))⟩,
    ⟨345, true, ((mkRat (60973) 250000))⟩,
    ⟨459, true, ((mkRat (52423) 250000))⟩,
    ⟨35, false, ((mkRat (404917) 1000000))⟩,
    ⟨457, true, ((mkRat (267027) 1000000))⟩,
    ⟨26, false, ((mkRat (703707) 1000000))⟩,
    ⟨246, true, ((mkRat (158881) 1000000))⟩,
    ⟨346, true, ((mkRat (4029) 20000))⟩,
    ⟨368, true, ((mkRat (74413) 200000))⟩,
    ⟨369, true, ((mkRat (123283) 1000000))⟩,
    ⟨25, true, ((mkRat (91067) 500000))⟩,
    ⟨35, true, ((mkRat (24879) 125000))⟩,
    ⟨45, false, ((mkRat (494007) 1000000))⟩,
    ⟨145, false, ((mkRat (71157) 200000))⟩,
    ⟨56, true, ((mkRat (78471) 500000))⟩,
    ⟨29, true, ((mkRat (30407) 125000))⟩,
    ⟨24, true, ((mkRat (698119) 1000000))⟩,
    ⟨36, false, ((mkRat (17187) 25000))⟩,
    ⟨45, true, ((mkRat (171471) 500000))⟩,
    ⟨47, true, ((mkRat (702969) 1000000))⟩,
    ⟨124, true, ((mkRat (344881) 1000000))⟩,
    ⟨15, true, ((mkRat (6737) 25000))⟩,
    ⟨28, true, ((mkRat (257197) 500000))⟩,
    ⟨25, true, ((mkRat (186203) 1000000))⟩,
    ⟨35, true, ((mkRat (201913) 1000000))⟩,
    ⟨249, true, ((mkRat (3491) 20000))⟩,
    ⟨346, true, ((mkRat (209303) 1000000))⟩,
    ⟨457, true, ((mkRat (54409) 200000))⟩,
    ⟨467, true, ((mkRat (2868) 15625))⟩,
    ⟨469, true, ((mkRat (1361) 8000))⟩,
    ⟨56, true, ((mkRat (160083) 1000000))⟩,
    ⟨489, true, ((mkRat (44631) 250000))⟩,
    ⟨245, true, ((mkRat (47603) 250000))⟩,
    ⟨589, true, ((mkRat (56833) 500000))⟩,
    ⟨356, true, ((mkRat (117011) 1000000))⟩,
    ⟨569, true, ((mkRat (29999) 250000))⟩,
    ⟨24, true, ((mkRat (719557) 1000000))⟩,
    ⟨36, false, ((mkRat (679627) 1000000))⟩,
    ⟨48, true, ((mkRat (127379) 500000))⟩,
    ⟨45, true, ((mkRat (346083) 1000000))⟩,
    ⟨47, true, ((mkRat (88891) 125000))⟩,
    ⟨69, true, ((mkRat (373079) 1000000))⟩,
    ⟨89, true, ((mkRat (149833) 500000))⟩,
    ⟨348, true, ((mkRat (91131) 250000))⟩,
    ⟨358, true, ((mkRat (163047) 500000))⟩,
    ⟨13, true, ((mkRat (719557) 1000000))⟩,
    ⟨25, false, ((mkRat (87423) 200000))⟩,
    ⟨359, true, ((mkRat (60259) 500000))⟩,
    ⟨345, true, ((mkRat (262629) 1000000))⟩,
    ⟨459, true, ((mkRat (48073) 200000))⟩,
    ⟨15, true, ((mkRat (2811) 10000))⟩,
    ⟨35, false, ((mkRat (186609) 500000))⟩,
    ⟨257, false, ((mkRat (61623) 125000))⟩,
    ⟨457, true, ((mkRat (148433) 500000))⟩,
    ⟨39, false, ((mkRat (70229) 125000))⟩,
    ⟨26, false, ((mkRat (172331) 250000))⟩,
    ⟨346, true, ((mkRat (212831) 1000000))⟩,
    ⟨368, true, ((mkRat (407807) 1000000))⟩,
    ⟨369, true, ((mkRat (124669) 1000000))⟩,
    ⟨469, true, ((mkRat (1759) 10000))⟩,
    ⟨25, true, ((mkRat (5927) 31250))⟩,
    ⟨35, true, ((mkRat (40567) 200000))⟩,
    ⟨45, false, ((mkRat (231667) 500000))⟩,
    ⟨145, false, ((mkRat (177867) 500000))⟩,
    ⟨345, false, ((mkRat (200181) 500000))⟩,
    ⟨69, false, ((mkRat (527799) 1000000))⟩,
    ⟨56, true, ((mkRat (32793) 200000))⟩,
    ⟨29, true, ((mkRat (124659) 500000))⟩,
    ⟨24, true, ((mkRat (726159) 1000000))⟩,
    ⟨36, false, ((mkRat (676099) 1000000))⟩,
    ⟨45, true, ((mkRat (69993) 200000))⟩,
    ⟨47, true, ((mkRat (739831) 1000000))⟩,
    ⟨15, true, ((mkRat (28407) 100000))⟩,
    ⟨28, true, ((mkRat (537357) 1000000))⟩,
    ⟨25, true, ((mkRat (194283) 1000000))⟩,
    ⟨35, true, ((mkRat (203973) 1000000))⟩,
    ⟨234, true, ((mkRat (159059) 1000000))⟩,
    ⟨249, true, ((mkRat (90597) 500000))⟩,
    ⟨246, true, ((mkRat (183973) 1000000))⟩,
    ⟨346, true, ((mkRat (5673) 25000))⟩,
    ⟨457, true, ((mkRat (148657) 500000))⟩,
    ⟨467, true, ((mkRat (104087) 500000))⟩,
    ⟨469, true, ((mkRat (23443) 125000))⟩,
    ⟨56, true, ((mkRat (41439) 250000))⟩,
    ⟨489, true, ((mkRat (201213) 1000000))⟩,
    ⟨245, true, ((mkRat (24829) 125000))⟩,
    ⟨589, true, ((mkRat (62553) 500000))⟩,
    ⟨29, true, ((mkRat (253077) 1000000))⟩,
    ⟨356, true, ((mkRat (59433) 500000))⟩,
    ⟨569, true, ((mkRat (24369) 200000))⟩,
    ⟨24, true, ((mkRat (4643) 6250))⟩,
    ⟨25, false, ((mkRat (425013) 1000000))⟩,
    ⟨27, false, ((mkRat (824997) 1000000))⟩,
    ⟨36, false, ((mkRat (66201) 100000))⟩,
    ⟨45, true, ((mkRat (87939) 250000))⟩,
    ⟨47, true, ((mkRat (74207) 100000))⟩,
    ⟨69, true, ((mkRat (380601) 1000000))⟩,
    ⟨89, true, ((mkRat (155553) 500000))⟩,
    ⟨13, true, ((mkRat (4643) 6250))⟩,
    ⟨25, false, ((mkRat (211611) 500000))⟩,
    ⟨345, true, ((mkRat (273819) 1000000))⟩,
    ⟨459, true, ((mkRat (31521) 125000))⟩,
    ⟨15, true, ((mkRat (73473) 250000))⟩,
    ⟨35, false, ((mkRat (71271) 200000))⟩,
    ⟨257, false, ((mkRat (59839) 125000))⟩,
    ⟨457, true, ((mkRat (32177) 100000))⟩,
    ⟨39, false, ((mkRat (68799) 125000))⟩,
    ⟨349, false, ((mkRat (137473) 500000))⟩,
    ⟨26, false, ((mkRat (133543) 200000))⟩,
    ⟨469, true, ((mkRat (94957) 500000))⟩,
    ⟨25, true, ((mkRat (39691) 200000))⟩,
    ⟨35, true, ((mkRat (204499) 1000000))⟩,
    ⟨45, false, ((mkRat (451531) 1000000))⟩,
    ⟨145, false, ((mkRat (71143) 200000))⟩,
    ⟨345, false, ((mkRat (98177) 250000))⟩,
    ⟨359, false, ((mkRat (8601) 31250))⟩,
    ⟨69, false, ((mkRat (102757) 200000))⟩,
    ⟨56, true, ((mkRat (168801) 1000000))⟩,
    ⟨29, true, ((mkRat (256223) 1000000))⟩,
    ⟨24, true, ((mkRat (748843) 1000000))⟩,
    ⟨45, true, ((mkRat (354801) 1000000))⟩,
    ⟨47, true, ((mkRat (769571) 1000000))⟩,
    ⟨49, true, ((mkRat (699969) 1000000))⟩,
    ⟨15, true, ((mkRat (74067) 250000))⟩,
    ⟨25, true, ((mkRat (201519) 1000000))⟩,
    ⟨35, true, ((mkRat (12837) 62500))⟩,
    ⟨234, true, ((mkRat (32473) 200000))⟩,
    ⟨246, true, ((mkRat (195147) 1000000))⟩,
    ⟨346, true, ((mkRat (235157) 1000000))⟩,
    ⟨467, true, ((mkRat (224779) 1000000))⟩,
    ⟨469, true, ((mkRat (196107) 1000000))⟩,
    ⟨56, true, ((mkRat (85109) 500000))⟩,
    ⟨249, true, ((mkRat (187559) 1000000))⟩,
    ⟨245, true, ((mkRat (208403) 1000000))⟩,
    ⟨39, true, ((mkRat (117229) 500000))⟩,
    ⟨29, true, ((mkRat (268163) 1000000))⟩,
    ⟨356, true, ((mkRat (120173) 1000000))⟩,
    ⟨569, true, ((mkRat (31317) 250000))⟩,
    ⟨24, true, ((mkRat (764723) 1000000))⟩,
    ⟨25, false, ((mkRat (404497) 1000000))⟩,
    ⟨27, false, ((mkRat (790209) 1000000))⟩,
    ⟨35, false, ((mkRat (35331) 100000))⟩,
    ⟨36, false, ((mkRat (653773) 1000000))⟩,
    ⟨39, false, ((mkRat (267771) 500000))⟩,
    ⟨45, true, ((mkRat (178109) 500000))⟩,
    ⟨47, true, ((mkRat (192747) 250000))⟩,
    ⟨457, false, ((mkRat (467391) 1000000))⟩,
    ⟨49, true, ((mkRat (350693) 500000))⟩,
    ⟨69, true, ((mkRat (194243) 500000))⟩,
    ⟨234, false, ((mkRat (433563) 1000000))⟩,
    ⟨247, false, ((mkRat (7377) 10000))⟩,
    ⟨13, true, ((mkRat (764723) 1000000))⟩,
    ⟨345, true, ((mkRat (141301) 500000))⟩,
    ⟨459, true, ((mkRat (52341) 200000))⟩,
    ⟨15, true, ((mkRat (61077) 200000))⟩,
    ⟨35, false, ((mkRat (34311) 100000))⟩,
    ⟨235, false, ((mkRat (121797) 500000))⟩,
    ⟨257, false, ((mkRat (458821) 1000000))⟩,
    ⟨457, true, ((mkRat (339297) 1000000))⟩,
    ⟨26, false, ((mkRat (327931) 500000))⟩,
    ⟨469, true, ((mkRat (198363) 1000000))⟩,
    ⟨25, true, ((mkRat (209167) 1000000))⟩,
    ⟨35, true, ((mkRat (103071) 500000))⟩,
    ⟨45, false, ((mkRat (220997) 500000))⟩,
    ⟨145, false, ((mkRat (3557) 10000))⟩,
    ⟨345, false, ((mkRat (386687) 1000000))⟩,
    ⟨69, false, ((mkRat (63167) 125000))⟩,
    ⟨56, true, ((mkRat (8649) 50000))⟩,
    ⟨247, false, ((mkRat (725243) 1000000))⟩,
    ⟨24, true, ((mkRat (193447) 250000))⟩,
    ⟨25, false, ((mkRat (194941) 500000))⟩,
    ⟨45, true, ((mkRat (17949) 50000))⟩,
    ⟨47, true, ((mkRat (791277) 1000000))⟩,
    ⟨457, false, ((mkRat (464629) 1000000))⟩,
    ⟨49, true, ((mkRat (142737) 200000))⟩,
    ⟨15, true, ((mkRat (307639) 1000000))⟩,
    ⟨25, true, ((mkRat (42231) 200000))⟩,
    ⟨35, true, ((mkRat (41391) 200000))⟩,
    ⟨37, true, ((mkRat (123007) 500000))⟩,
    ⟨234, true, ((mkRat (166867) 1000000))⟩,
    ⟨246, true, ((mkRat (103331) 500000))⟩,
    ⟨346, true, ((mkRat (242079) 1000000))⟩,
    ⟨467, true, ((mkRat (59471) 250000))⟩,
    ⟨469, true, ((mkRat (205231) 1000000))⟩,
    ⟨56, true, ((mkRat (174291) 1000000))⟩,
    ⟨257, false, ((mkRat (112659) 250000))⟩,
    ⟨249, true, ((mkRat (49941) 250000))⟩,
    ⟨245, true, ((mkRat (27341) 125000))⟩,
    ⟨39, true, ((mkRat (30167) 125000))⟩,
    ⟨27, true, ((mkRat (61419) 200000))⟩,
    ⟨29, true, ((mkRat (71447) 250000))⟩,
    ⟨569, true, ((mkRat (131231) 1000000))⟩,
    ⟨14, true, ((mkRat (28929) 200000))⟩,
    ⟨24, true, ((mkRat (788863) 1000000))⟩,
    ⟨25, false, ((mkRat (388571) 1000000))⟩,
    ⟨27, false, ((mkRat (746207) 1000000))⟩,
    ⟨45, true, ((mkRat (360291) 1000000))⟩,
    ⟨47, true, ((mkRat (198147) 250000))⟩,
    ⟨457, false, ((mkRat (231659) 500000))⟩,
    ⟨49, true, ((mkRat (178749) 250000))⟩,
    ⟨459, false, ((mkRat (21463) 62500))⟩,
    ⟨69, true, ((mkRat (199261) 500000))⟩,
    ⟨234, false, ((mkRat (411553) 1000000))⟩,
    ⟨247, false, ((mkRat (347613) 500000))⟩,
    ⟨247, true, ((mkRat (96441) 250000))⟩,
    ⟨13, true, ((mkRat (788863) 1000000))⟩,
    ⟨359, true, ((mkRat (31581) 250000))⟩,
    ⟨345, true, ((mkRat (36311) 125000))⟩,
    ⟨457, true, ((mkRat (177919) 500000))⟩,
    ⟨459, true, ((mkRat (274583) 1000000))⟩,
    ⟨15, true, ((mkRat (4999) 15625))⟩,
    ⟨35, false, ((mkRat (331151) 1000000))⟩,
    ⟨257, false, ((mkRat (427539) 1000000))⟩,
    ⟨26, false, ((mkRat (129131) 200000))⟩,
    ⟨346, true, ((mkRat (121869) 500000))⟩,
    ⟨469, true, ((mkRat (208217) 1000000))⟩,
    ⟨25, true, ((mkRat (221327) 1000000))⟩,
    ⟨35, true, ((mkRat (52613) 250000))⟩,
    ⟨45, false, ((mkRat (107279) 250000))⟩,
    ⟨145, false, ((mkRat (355679) 1000000))⟩,
    ⟨235, true, ((mkRat (50811) 500000))⟩,
    ⟨345, false, ((mkRat (47649) 125000))⟩,
    ⟨69, false, ((mkRat (247741) 500000))⟩,
    ⟨36, true, ((mkRat (133399) 250000))⟩,
    ⟨56, true, ((mkRat (8893) 50000))⟩,
    ⟨469, false, ((mkRat (282137) 1000000))⟩,
    ⟨247, false, ((mkRat (346431) 500000))⟩,
    ⟨24, true, ((mkRat (400173) 500000))⟩,
    ⟨26, true, ((mkRat (492187) 1000000))⟩,
    ⟨25, false, ((mkRat (74959) 200000))⟩,
    ⟨34, true, ((mkRat (435167) 500000))⟩,
    ⟨45, true, ((mkRat (18193) 50000))⟩,
    ⟨56, false, ((mkRat (60779) 250000))⟩,
    ⟨47, true, ((mkRat (406349) 500000))⟩,
    ⟨457, false, ((mkRat (459749) 1000000))⟩,
    ⟨49, true, ((mkRat (731443) 1000000))⟩,
    ⟨459, false, ((mkRat (339839) 1000000))⟩,
    ⟨15, true, ((mkRat (323319) 1000000))⟩,
    ⟨16, true, ((mkRat (38329) 250000))⟩,
    ⟨25, true, ((mkRat (223947) 1000000))⟩,
    ⟨39, false, ((mkRat (502629) 1000000))⟩,
    ⟨37, true, ((mkRat (129859) 500000))⟩,
    ⟨234, true, ((mkRat (89121) 500000))⟩,
    ⟨346, true, ((mkRat (125789) 500000))⟩,
    ⟨467, true, ((mkRat (1013) 4000))⟩,
    ⟨469, true, ((mkRat (21803) 100000))⟩,
    ⟨56, true, ((mkRat (179677) 1000000))⟩,
    ⟨245, true, ((mkRat (44971) 200000))⟩,
    ⟨257, false, ((mkRat (83219) 200000))⟩,
    ⟨357, false, ((mkRat (172087) 500000))⟩,
    ⟨35, true, ((mkRat (214747) 1000000))⟩,
    ⟨146, true, ((mkRat (5889) 62500))⟩,
    ⟨246, true, ((mkRat (223853) 1000000))⟩,
    ⟨249, true, ((mkRat (6723) 31250))⟩,
    ⟨245, true, ((mkRat (116473) 500000))⟩,
    ⟨259, true, ((mkRat (154161) 1000000))⟩,
    ⟨39, true, ((mkRat (64433) 250000))⟩,
    ⟨27, true, ((mkRat (334299) 1000000))⟩,
    ⟨29, true, ((mkRat (313261) 1000000))⟩,
    ⟨25, true, ((mkRat (113931) 500000))⟩,
    ⟨569, true, ((mkRat (139493) 1000000))⟩,
    ⟨14, true, ((mkRat (173203) 1000000))⟩,
    ⟨24, true, ((mkRat (206167) 250000))⟩,
    ⟨25, false, ((mkRat (186489) 500000))⟩,
    ⟨34, true, ((mkRat (439087) 500000))⟩,
    ⟨45, true, ((mkRat (365677) 1000000))⟩,
    ⟨47, true, ((mkRat (162903) 200000))⟩,
    ⟨457, false, ((mkRat (114483) 250000))⟩,
    ⟨49, true, ((mkRat (36663) 50000))⟩,
    ⟨459, false, ((mkRat (169011) 500000))⟩,
    ⟨145, true, ((mkRat (8757) 31250))⟩,
    ⟨247, false, ((mkRat (641081) 1000000))⟩,
    ⟨247, true, ((mkRat (25071) 62500))⟩,
    ⟨347, false, ((mkRat (255809) 500000))⟩,
    ⟨259, true, ((mkRat (6239) 40000))⟩,
    ⟨13, true, ((mkRat (206167) 250000))⟩,
    ⟨359, true, ((mkRat (132413) 1000000))⟩,
    ⟨345, true, ((mkRat (304941) 1000000))⟩,
    ⟨457, true, ((mkRat (375249) 1000000))⟩,
    ⟨459, true, ((mkRat (290787) 1000000))⟩,
    ⟨15, true, ((mkRat (344991) 1000000))⟩,
    ⟨35, false, ((mkRat (19457) 62500))⟩,
    ⟨26, false, ((mkRat (316217) 500000))⟩,
    ⟨36, false, ((mkRat (311891) 500000))⟩,
    ⟨146, true, ((mkRat (24567) 250000))⟩,
    ⟨346, true, ((mkRat (25641) 100000))⟩,
    ⟨469, true, ((mkRat (13871) 62500))⟩,
    ⟨25, true, ((mkRat (15003) 62500))⟩,
    ⟨35, true, ((mkRat (220807) 1000000))⟩,
    ⟨45, false, ((mkRat (25807) 62500))⟩,
    ⟨145, false, ((mkRat (88913) 250000))⟩,
    ⟨235, true, ((mkRat (2059) 20000))⟩,
    ⟨345, false, ((mkRat (14957) 40000))⟩,
    ⟨36, true, ((mkRat (550607) 1000000))⟩,
    ⟨56, true, ((mkRat (185833) 1000000))⟩,
    ⟨146, false, ((mkRat (42413) 250000))⟩,
    ⟨469, false, ((mkRat (55951) 200000))⟩,
    ⟨49, false, ((mkRat (158313) 200000))⟩,
    ⟨24, true, ((mkRat (838671) 1000000))⟩,
    ⟨26, true, ((mkRat (518881) 1000000))⟩,
    ⟨34, true, ((mkRat (900017) 1000000))⟩,
    ⟨346, false, ((mkRat (338323) 1000000))⟩,
    ⟨45, true, ((mkRat (371833) 1000000))⟩,
    ⟨56, false, ((mkRat (7091) 31250))⟩,
    ⟨47, true, ((mkRat (420041) 500000))⟩,
    ⟨49, true, ((mkRat (37781) 50000))⟩,
    ⟨459, false, ((mkRat (81683) 250000))⟩,
    ⟨45, false, ((mkRat (203889) 500000))⟩,
    ⟨69, false, ((mkRat (476629) 1000000))⟩,
    ⟨69, true, ((mkRat (209163) 500000))⟩,
    ⟨15, true, ((mkRat (35123) 100000))⟩,
    ⟨16, true, ((mkRat (175227) 1000000))⟩,
    ⟨25, true, ((mkRat (122843) 500000))⟩,
    ⟨39, false, ((mkRat (218811) 500000))⟩,
    ⟨234, true, ((mkRat (52757) 250000))⟩,
    ⟨249, true, ((mkRat (241823) 1000000))⟩,
    ⟨249, false, ((mkRat (382137) 1000000))⟩,
    ⟨245, false, ((mkRat (301993) 1000000))⟩,
    ⟨469, true, ((mkRat (238649) 1000000))⟩,
    ⟨145, true, ((mkRat (296347) 1000000))⟩,
    ⟨245, true, ((mkRat (25309) 100000))⟩,
    ⟨56, true, ((mkRat (190167) 1000000))⟩,
    ⟨25, true, ((mkRat (31193) 125000))⟩,
    ⟨35, true, ((mkRat (14843) 62500))⟩,
    ⟨135, true, ((mkRat (194933) 1000000))⟩,
    ⟨356, true, ((mkRat (16339) 125000))⟩,
    ⟨159, true, ((mkRat (256533) 1000000))⟩,
    ⟨569, true, ((mkRat (143119) 1000000))⟩,
    ⟨146, true, ((mkRat (27483) 250000))⟩,
    ⟨16, false, ((mkRat (320937) 1000000))⟩,
    ⟨246, true, ((mkRat (250779) 1000000))⟩,
    ⟨346, true, ((mkRat (139619) 500000))⟩,
    ⟨39, true, ((mkRat (260131) 1000000))⟩,
    ⟨369, true, ((mkRat (137453) 1000000))⟩,
    ⟨245, true, ((mkRat (64373) 250000))⟩,
    ⟨236, true, ((mkRat (150489) 1000000))⟩,
    ⟨259, true, ((mkRat (171071) 1000000))⟩,
    ⟨345, true, ((mkRat (314997) 1000000))⟩,
    ⟨356, false, ((mkRat (83859) 500000))⟩,
    ⟨39, true, ((mkRat (73007) 250000))⟩,
    ⟨29, true, ((mkRat (182949) 500000))⟩,
    ⟨15, true, ((mkRat (1117) 3125))⟩,
    ⟨25, true, ((mkRat (130937) 500000))⟩,
    ⟨134, true, ((mkRat (409813) 1000000))⟩,
    ⟨12, false, ((mkRat (860371) 1000000))⟩,
    ⟨34, true, ((mkRat (462159) 500000))⟩,
    ⟨45, true, ((mkRat (376167) 1000000))⟩,
    ⟨459, false, ((mkRat (161199) 500000))⟩,
    ⟨345, true, ((mkRat (174317) 500000))⟩,
    ⟨359, true, ((mkRat (145637) 1000000))⟩]
theorem bittt_node_rpmmpmmmpmEndRecords_eq : bittt_node_rpmmpmmmpmEndRecords = bittt_node_rpmmpmmmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmmpmEndArea0_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea1_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea2_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea3_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea4_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea5_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea6_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea7_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea8_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea9_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea10_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea11_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea12_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea13_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea14_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea15_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea16_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea17_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea18_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea19_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea20_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea21_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea22_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea23_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea24_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea25_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea26_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea27_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea28_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea29_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea30_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea31_checked :
    bittt_node_rpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 bittt_node_rpmmpmmmpmEndRecords (372,5) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmpmEndArea_checked :
    bittt_node_rpmmpmmmpmEnd.area.check .bittt bittt_node_rpmmpmmmpmEndInput bittt_node_rpmmpmmmpmEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmmpmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 5)] bittt_node_rpmmpmmmpmEndRecords_eq (by decide +kernel) bittt_node_rpmmpmmmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmmpmEndArea0_checked, bittt_node_rpmmpmmmpmEndArea1_checked, bittt_node_rpmmpmmmpmEndArea2_checked, bittt_node_rpmmpmmmpmEndArea3_checked, bittt_node_rpmmpmmmpmEndArea4_checked, bittt_node_rpmmpmmmpmEndArea5_checked, bittt_node_rpmmpmmmpmEndArea6_checked, bittt_node_rpmmpmmmpmEndArea7_checked, bittt_node_rpmmpmmmpmEndArea8_checked, bittt_node_rpmmpmmmpmEndArea9_checked, bittt_node_rpmmpmmmpmEndArea10_checked, bittt_node_rpmmpmmmpmEndArea11_checked, bittt_node_rpmmpmmmpmEndArea12_checked, bittt_node_rpmmpmmmpmEndArea13_checked, bittt_node_rpmmpmmmpmEndArea14_checked, bittt_node_rpmmpmmmpmEndArea15_checked, bittt_node_rpmmpmmmpmEndArea16_checked, bittt_node_rpmmpmmmpmEndArea17_checked, bittt_node_rpmmpmmmpmEndArea18_checked, bittt_node_rpmmpmmmpmEndArea19_checked, bittt_node_rpmmpmmmpmEndArea20_checked, bittt_node_rpmmpmmmpmEndArea21_checked, bittt_node_rpmmpmmmpmEndArea22_checked, bittt_node_rpmmpmmmpmEndArea23_checked, bittt_node_rpmmpmmmpmEndArea24_checked, bittt_node_rpmmpmmmpmEndArea25_checked, bittt_node_rpmmpmmmpmEndArea26_checked, bittt_node_rpmmpmmmpmEndArea27_checked, bittt_node_rpmmpmmmpmEndArea28_checked, bittt_node_rpmmpmmmpmEndArea29_checked, bittt_node_rpmmpmmmpmEndArea30_checked, bittt_node_rpmmpmmmpmEndArea31_checked]

theorem bittt_node_rpmmpmmmpmEnd_checked : bittt_node_rpmmpmmmpmEnd.check .bittt bittt_node_rpmmpmmmpmEndInput (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmmpmmmpmEndSigns_checked bittt_node_rpmmpmmmpmEndArea_checked
  rw [← bittt_node_rpmmpmmmpmEndRecords_eq]
  decide +kernel

def bittt_node_rpmmpmmmpm : Branch :=
  .area bittt_node_rpmmpmmmpmEnd

theorem bittt_node_rpmmpmmmpm_checked : bittt_node_rpmmpmmmpm.check .bittt [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (97361) 100000)), ((mkRat (46903) 500000), (mkRat (10271) 31250)), ((mkRat (602) 3125), (mkRat (40189) 100000)), ((mkRat (77027) 200000), (mkRat (126839) 200000)), ((mkRat (6493) 25000), (mkRat (482817) 1000000)), ((mkRat (92893) 500000), (mkRat (227683) 500000)), ((mkRat (60309) 125000), (mkRat (219843) 250000)), ((mkRat (76861) 100000), 1), ((mkRat (432889) 1000000), (mkRat (173559) 200000)), ((mkRat (242537) 500000), (mkRat (176129) 200000)), ((mkRat (669483) 1000000), 1), ((mkRat (523631) 1000000), (mkRat (86383) 100000)), ((mkRat (174241) 500000), (mkRat (416489) 500000))] (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  change bittt_node_rpmmpmmmpmEnd.check .bittt bittt_node_rpmmpmmmpmEndInput (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmmpmmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
