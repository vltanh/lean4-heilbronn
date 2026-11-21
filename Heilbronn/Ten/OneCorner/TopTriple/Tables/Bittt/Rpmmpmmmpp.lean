module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmmmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmmppEnd : AreaLeaf :=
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
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.floor (0, 1, 4) false, ((mkRat (104447) 781250))),
    (.floor (0, 1, 5) false, ((mkRat (26728369) 100000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 2, 5) true, ((mkRat (2253071) 12500000))),
    (.floor (0, 2, 7) true, ((mkRat (150212483) 500000000))),
    (.floor (0, 3, 4) true, ((mkRat (2712218781) 3125000000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (97361) 100000))),
    (.cap (0, 1, 4) false .box, ((mkRat (40189) 100000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (999994831) 3125000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (97361) 100000))),
    (.cap (0, 3, 4) true .box, ((mkRat (767132197) 781250000))),
    (.cap (0, 3, 7) true .box, ((mkRat (39784738517) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (1432200411) 1562500000))),
    (.cap (0, 4, 8) false .box, ((mkRat (2348986859) 3125000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (3605227) 6250000))),
    (.cap (1, 4, 5) false .box, ((mkRat (230372787) 625000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (41093789979) 100000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (183899607) 390625000))),
    (.cap (2, 3, 5) true .box, ((mkRat (3115715991) 12500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (1952774247) 3125000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [15, 5, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (540529) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [38, 27, 11], ⟨areaIndex (0, 4, 5), false, ((mkRat (544609) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [38, 30, 13], ⟨areaIndex (0, 4, 9), false, ((mkRat (544609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 5⟩), [14, 5, 15, 4, 31], ⟨areaIndex (2, 4, 5), true, ((mkRat (117943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 7, 24, 3, 37], ⟨areaIndex (2, 3, 4), true, ((mkRat (134049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 7, 24, 3, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (56641) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [29, 1, 19, 10, 39], ⟨areaIndex (1, 4, 7), true, ((mkRat (23673) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [50, 8, 49, 7, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (143551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [49, 9, 26, 4, 47], ⟨areaIndex (2, 4, 6), true, ((mkRat (138651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [53, 9, 26, 7, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (172721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [25, 10, 30, 7, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (288747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [25, 10, 30, 7, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (62913) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [56, 13, 30, 51, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (110877) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [14, 11, 17, 6, 15, 10, 33], ⟨areaIndex (2, 4, 5), true, ((mkRat (2911) 15625))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [8, 16, 26, 46, 9, 15, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (147121) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [3, 26, 50, 60, 7, 23, 35], ⟨areaIndex (3, 5, 6), true, ((mkRat (56021) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [56, 60, 10, 61, 51, 26, 36], ⟨areaIndex (5, 6, 7), true, ((mkRat (39657) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [54, 35, 9], ⟨areaIndex (0, 2, 6), false, ((mkRat (741959) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [55, 36, 9], ⟨areaIndex (0, 3, 6), false, ((mkRat (716209) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [45, 36, 10], ⟨areaIndex (0, 3, 7), false, ((mkRat (783817) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [56, 7, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (15003) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 7, 48], ⟨areaIndex (0, 3, 9), true, ((mkRat (416301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 9, 60], ⟨areaIndex (0, 4, 5), true, ((mkRat (333121) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [38, 68, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (61311) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [11, 60, 62], ⟨areaIndex (0, 6, 7), true, ((mkRat (398749) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 58, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (296877) 1000000))⟩⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] false), [42], ⟨areaIndex (1, 5, 7), true, ((mkRat (166531) 500000))⟩⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] true), [41], ⟨areaIndex (4, 5, 7), true, ((mkRat (375403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 3, false⟩, [33, 72, 11, 2, 0, 66], ⟨areaIndex (0, 3, 5), true, ((mkRat (64351) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 4, false⟩, [33, 72, 11, 2, 1, 38], ⟨areaIndex (0, 4, 5), false, ((mkRat (513643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [35, 59, 68, 5, 67, 22, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (9679) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [63, 23, 60, 5, 7, 50, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (58857) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [64, 61, 60, 74, 57, 25, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (117819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 7, true⟩, [75, 26, 60, 9, 10, 73], ⟨areaIndex (4, 6, 7), true, ((mkRat (108491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [38, 73, 11, 68, 7, 66], ⟨areaIndex (0, 3, 5), true, ((mkRat (175299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [38, 73, 11, 68, 38], ⟨areaIndex (0, 4, 5), false, ((mkRat (224103) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 4, false⟩, [38, 73, 11, 68, 32, 42], ⟨areaIndex (1, 4, 5), false, ((mkRat (365539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [38, 73, 11, 68, 33, 52], ⟨areaIndex (1, 5, 7), false, ((mkRat (261551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 7, true⟩, [38, 79, 70, 9, 38], ⟨areaIndex (0, 6, 7), false, ((mkRat (606627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 3, false⟩, [38, 30, 13, 57, 3, 50, 21], ⟨areaIndex (2, 3, 9), true, ((mkRat (52747) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [38, 30, 13, 57, 66, 71], ⟨areaIndex (3, 7, 9), true, ((mkRat (114719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [82, 26, 20, 18, 2, 68], ⟨areaIndex (0, 5, 6), true, ((mkRat (76377) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 4, 7, false⟩, [82, 26, 20, 18, 42, 69], ⟨areaIndex (4, 6, 7), false, ((mkRat (17273) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 5, 7, false⟩, [82, 26, 20, 18, 72, 73], ⟨areaIndex (5, 6, 7), true, ((mkRat (90123) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [72, 2, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (138669) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [59, 5, 68], ⟨areaIndex (0, 2, 4), true, ((mkRat (69967) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [23, 5, 87], ⟨areaIndex (0, 2, 6), true, ((mkRat (425999) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [76, 80, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (423163) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [26, 9, 87], ⟨areaIndex (0, 4, 5), true, ((mkRat (169377) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [81, 26, 9], ⟨areaIndex (0, 5, 6), false, ((mkRat (131103) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [38, 94, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (96971) 200000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [11, 87, 89], ⟨areaIndex (0, 6, 7), true, ((mkRat (213) 500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 86, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (300719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [91, 11, 6, 94, 38], ⟨areaIndex (0, 2, 5), true, ((mkRat (91009) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 11, 66, 94, 38], ⟨areaIndex (0, 3, 5), true, ((mkRat (88387) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 7, 98, 3, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (69329) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [77, 9, 26, 7, 81], ⟨areaIndex (3, 4, 6), true, ((mkRat (45787) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 7, 9⟩), [30, 94, 78, 10, 96], ⟨areaIndex (0, 4, 9), true, ((mkRat (66241) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 5⟩), [23, 9, 26, 92, 95], ⟨areaIndex (2, 4, 6), true, ((mkRat (2301) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [26, 97, 9, 89, 88], ⟨areaIndex (0, 5, 6), true, ((mkRat (32641) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 13, 30, 93, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (3747) 31250))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [26, 6, 23, 10, 104, 11, 84], ⟨areaIndex (2, 4, 5), true, ((mkRat (200449) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [11, 25, 13, 77, 12, 98, 36], ⟨areaIndex (5, 7, 9), true, ((mkRat (52091) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 1 5 7), [72, 9, 11, 18, 90, 26, 88], ⟨areaIndex (0, 1, 5), true, ((mkRat (301351) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [3, 26, 101, 105, 7, 23, 35], ⟨areaIndex (3, 5, 6), true, ((mkRat (115029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [72, 109, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (727413) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [107, 99, 94], ⟨areaIndex (0, 2, 4), true, ((mkRat (721221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [104, 35, 9], ⟨areaIndex (0, 2, 6), false, ((mkRat (69653) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [102, 36, 9], ⟨areaIndex (0, 3, 6), false, ((mkRat (131999) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [98, 7, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (12601) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [76, 100, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (212319) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 9, 105], ⟨areaIndex (0, 4, 5), true, ((mkRat (69841) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [38, 117, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (118601) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [11, 105, 89], ⟨areaIndex (0, 6, 7), true, ((mkRat (436451) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 12, 108], ⟨areaIndex (0, 7, 9), true, ((mkRat (145091) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 106, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (19119) 62500))⟩⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] false), [83], ⟨areaIndex (1, 4, 7), true, ((mkRat (110449) 500000))⟩⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] true), [82], ⟨areaIndex (4, 5, 7), true, ((mkRat (378461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [35, 107, 117, 99, 35], ⟨areaIndex (0, 2, 5), false, ((mkRat (105989) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [35, 107, 117, 99, 115, 21, 121], ⟨areaIndex (3, 5, 7), true, ((mkRat (82771) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [35, 107, 117, 99, 116, 85, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (165759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [113, 23, 105, 99, 7, 101, 102], ⟨areaIndex (3, 4, 5), true, ((mkRat (129809) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [36, 127, 117, 100, 36], ⟨areaIndex (0, 3, 5), false, ((mkRat (373107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [114, 110, 105, 100, 103, 25, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (122971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [81, 26, 105, 9, 35, 124], ⟨areaIndex (0, 2, 6), false, ((mkRat (657543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 3, true⟩, [81, 26, 105, 9, 36, 128], ⟨areaIndex (0, 3, 6), false, ((mkRat (651859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [81, 26, 105, 9, 115, 121, 125], ⟨areaIndex (3, 6, 7), true, ((mkRat (46919) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [81, 26, 105, 9, 116, 25, 126], ⟨areaIndex (3, 6, 9), true, ((mkRat (176909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 7, true⟩, [81, 26, 105, 9, 10, 123], ⟨areaIndex (4, 6, 7), true, ((mkRat (49859) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 5, 7, true⟩, [81, 26, 105, 9, 11, 118], ⟨areaIndex (5, 6, 7), false, ((mkRat (64559) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, false⟩, [38, 123, 11, 117, 32, 33], ⟨areaIndex (0, 1, 5), false, ((mkRat (526423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [38, 123, 11, 117, 112, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (18763) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [38, 123, 11, 117, 7, 115], ⟨areaIndex (0, 3, 5), true, ((mkRat (23009) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [38, 123, 11, 117, 38], ⟨areaIndex (0, 4, 5), false, ((mkRat (111287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 4, false⟩, [38, 123, 11, 117, 32, 42], ⟨areaIndex (1, 4, 5), false, ((mkRat (91377) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [38, 123, 11, 117, 33, 122], ⟨areaIndex (1, 5, 7), false, ((mkRat (30947) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 2, 3, false⟩, [38, 123, 11, 117, 3, 101, 21], ⟨areaIndex (2, 3, 5), true, ((mkRat (3051) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [38, 123, 11, 117, 36, 121], ⟨areaIndex (3, 4, 5), false, ((mkRat (39167) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 7, true⟩, [38, 134, 119, 9, 38], ⟨areaIndex (0, 6, 7), false, ((mkRat (287157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [38, 30, 120, 103, 38], ⟨areaIndex (0, 4, 9), false, ((mkRat (533427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 3, false⟩, [38, 30, 120, 103, 3, 101, 21], ⟨areaIndex (2, 3, 9), true, ((mkRat (53727) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [38, 30, 120, 103, 115, 121], ⟨areaIndex (3, 7, 9), true, ((mkRat (61207) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [140, 26, 20, 18, 32, 136], ⟨areaIndex (0, 1, 6), false, ((mkRat (180397) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [140, 26, 20, 18, 109, 117], ⟨areaIndex (0, 5, 6), true, ((mkRat (165527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 7, false⟩, [140, 26, 20, 18, 111, 10, 11], ⟨areaIndex (0, 6, 7), true, ((mkRat (440161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 4, 7, false⟩, [140, 26, 20, 18, 42, 118], ⟨areaIndex (4, 6, 7), false, ((mkRat (337549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 5, 7, false⟩, [140, 26, 20, 18, 72, 123], ⟨areaIndex (5, 6, 7), true, ((mkRat (2263) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 4, true⟩, [118, 108, 30, 129, 117, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (281787) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [107, 137, 117], ⟨areaIndex (0, 2, 4), true, ((mkRat (184321) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [131, 110, 149], ⟨areaIndex (0, 3, 5), false, ((mkRat (371303) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [126, 138, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (442831) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [26, 9, 149], ⟨areaIndex (0, 4, 5), true, ((mkRat (351527) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [38, 157, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (236041) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 147, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (154207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [154, 11, 6, 157, 38], ⟨areaIndex (0, 2, 5), true, ((mkRat (190021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 11, 115, 157, 38], ⟨areaIndex (0, 3, 5), true, ((mkRat (18471) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [155, 38, 7, 11, 157], ⟨areaIndex (0, 3, 7), false, ((mkRat (2308) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 7, 159, 3, 162], ⟨areaIndex (2, 3, 4), true, ((mkRat (148123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [163, 153, 25, 154, 36], ⟨areaIndex (2, 4, 9), true, ((mkRat (7021) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [107, 9, 26, 154, 139], ⟨areaIndex (2, 4, 6), true, ((mkRat (19591) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [127, 9, 26, 7, 139], ⟨areaIndex (3, 4, 6), true, ((mkRat (117781) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 7, 9⟩), [30, 157, 129, 10, 158], ⟨areaIndex (0, 4, 9), true, ((mkRat (283631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 9⟩), [30, 17, 129, 122, 158], ⟨areaIndex (1, 4, 9), true, ((mkRat (112503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [26, 150, 9, 152, 151], ⟨areaIndex (0, 5, 6), true, ((mkRat (3423) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 120, 30, 156, 145], ⟨areaIndex (3, 7, 9), true, ((mkRat (31949) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [26, 6, 23, 10, 165, 11, 144], ⟨areaIndex (2, 4, 5), true, ((mkRat (106821) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [159, 160, 10, 142, 115, 171, 36], ⟨areaIndex (2, 5, 7), true, ((mkRat (98173) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [11, 25, 120, 127, 12, 159, 36], ⟨areaIndex (5, 7, 9), true, ((mkRat (114741) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 7), [3, 123, 21, 157, 115, 171, 143], ⟨areaIndex (0, 2, 7), true, ((mkRat (310799) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 1 5 7), [72, 9, 11, 18, 111, 26, 151], ⟨areaIndex (0, 1, 5), true, ((mkRat (1589) 5000))⟩⟩,
    ⟨.relation (.six 4 6 0 2 5 7), [172, 9, 11, 165, 174, 26, 151], ⟨areaIndex (0, 2, 5), true, ((mkRat (96851) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [16, 130, 148], ⟨areaIndex (0, 1, 2), false, ((mkRat (925337) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [72, 175, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (371931) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [171, 176, 157], ⟨areaIndex (0, 2, 4), true, ((mkRat (758871) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 130, 169], ⟨areaIndex (0, 2, 5), false, ((mkRat (393393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [159, 7, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (51943) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [126, 161, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (443469) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 9, 169], ⟨areaIndex (0, 4, 5), true, ((mkRat (7143) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [123, 183, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (828611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [38, 183, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (466459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [11, 169, 152], ⟨areaIndex (0, 6, 7), true, ((mkRat (44519) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 12, 173], ⟨areaIndex (0, 7, 9), true, ((mkRat (300741) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 5)), [44, 171, 143], ⟨areaIndex (2, 3, 4), false, ((mkRat (213643) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 170, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (78449) 250000))⟩⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] false), [141], ⟨areaIndex (1, 4, 7), true, ((mkRat (15553) 62500))⟩⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] true), [140], ⟨areaIndex (4, 5, 7), true, ((mkRat (94623) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 3, 2, 5, 6) false)) ⟨areaIndex (3, 6, 7), areaIndex (5, 6, 7), areaIndex (3, 5, 7), (mkRat (1023) 1000)⟩, [132, 135], ⟨areaIndex (3, 5, 7), true, ((mkRat (10961) 62500))⟩⟩,
    ⟨.relation (.contact 0), [179], ⟨areaIndex (0, 1, 3), true, ((mkRat (758871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [177, 15, 176, 175, 167, 168, 164], ⟨areaIndex (4, 5, 9), true, ((mkRat (64793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [130, 23, 169, 176, 7, 163, 166], ⟨areaIndex (3, 4, 5), true, ((mkRat (68921) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [130, 23, 169, 176, 182, 146, 133], ⟨areaIndex (3, 5, 9), true, ((mkRat (87719) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [36, 195, 183, 161, 36], ⟨areaIndex (0, 3, 5), false, ((mkRat (43637) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 3, true⟩, [36, 195, 183, 161, 34, 188], ⟨areaIndex (2, 3, 5), false, ((mkRat (241751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [139, 26, 169, 9, 35, 180], ⟨areaIndex (0, 2, 6), false, ((mkRat (324493) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 3, true⟩, [139, 26, 169, 9, 36, 197], ⟨areaIndex (0, 3, 6), false, ((mkRat (25783) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [139, 26, 169, 9, 181, 189, 192], ⟨areaIndex (3, 6, 7), true, ((mkRat (49243) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [139, 26, 169, 9, 182, 25, 196], ⟨areaIndex (3, 6, 9), true, ((mkRat (91721) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 7, true⟩, [139, 26, 169, 9, 184, 191], ⟨areaIndex (4, 6, 7), true, ((mkRat (252187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 5, 7, true⟩, [139, 26, 169, 9, 11, 185], ⟨areaIndex (5, 6, 7), false, ((mkRat (2017) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, false⟩, [38, 191, 11, 183, 32, 33], ⟨areaIndex (0, 1, 5), false, ((mkRat (526389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [38, 191, 11, 183, 179, 174], ⟨areaIndex (0, 2, 5), true, ((mkRat (12381) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [38, 191, 11, 183, 7, 181], ⟨areaIndex (0, 3, 5), true, ((mkRat (37851) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [38, 191, 11, 183, 38], ⟨areaIndex (0, 4, 5), false, ((mkRat (445117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [38, 191, 11, 183, 33, 190], ⟨areaIndex (1, 5, 7), false, ((mkRat (7557) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 2, 3, false⟩, [38, 191, 11, 183, 3, 163, 21], ⟨areaIndex (2, 3, 5), true, ((mkRat (3081) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [38, 191, 11, 183, 36, 189], ⟨areaIndex (3, 4, 5), false, ((mkRat (47179) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 7, true⟩, [38, 203, 186, 9, 38], ⟨areaIndex (0, 6, 7), false, ((mkRat (285711) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [38, 30, 187, 167, 38], ⟨areaIndex (0, 4, 9), false, ((mkRat (130717) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 3, false⟩, [38, 30, 187, 167, 3, 163, 21], ⟨areaIndex (2, 3, 9), true, ((mkRat (22217) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [38, 30, 187, 167, 181, 189], ⟨areaIndex (3, 7, 9), true, ((mkRat (32327) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [140, 26, 20, 18, 32, 205], ⟨areaIndex (0, 1, 6), false, ((mkRat (360777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [140, 26, 20, 18, 175, 183], ⟨areaIndex (0, 5, 6), true, ((mkRat (85867) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 4, 7, false⟩, [140, 26, 20, 18, 42, 185], ⟨areaIndex (4, 6, 7), false, ((mkRat (333647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 5, 7, false⟩, [140, 26, 20, 18, 72, 191], ⟨areaIndex (5, 6, 7), true, ((mkRat (22631) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 4, true⟩, [185, 173, 30, 194, 183, 184], ⟨areaIndex (0, 4, 9), true, ((mkRat (301401) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [171, 206, 183], ⟨areaIndex (0, 2, 4), true, ((mkRat (96111) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [199, 23, 217], ⟨areaIndex (0, 2, 5), false, ((mkRat (96063) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [196, 207, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (457693) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [26, 9, 217], ⟨areaIndex (0, 4, 5), true, ((mkRat (178867) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [191, 224, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (414613) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [38, 224, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (3727) 8000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [11, 217, 219], ⟨areaIndex (0, 6, 7), true, ((mkRat (222891) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 215, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (78827) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 11, 181, 224, 38], ⟨areaIndex (0, 3, 5), true, ((mkRat (9471) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [197, 38, 7, 11, 224], ⟨areaIndex (0, 3, 7), false, ((mkRat (334423) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 7, 228, 3, 230], ⟨areaIndex (2, 3, 4), true, ((mkRat (164521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [231, 220, 25, 221, 36], ⟨areaIndex (2, 4, 9), true, ((mkRat (123321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [171, 9, 26, 221, 208], ⟨areaIndex (2, 4, 6), true, ((mkRat (205283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [195, 9, 26, 7, 208], ⟨areaIndex (3, 4, 6), true, ((mkRat (47787) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [191, 9, 26, 225, 208], ⟨areaIndex (4, 6, 7), true, ((mkRat (252333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 7, 9⟩), [30, 224, 194, 225, 226], ⟨areaIndex (0, 4, 9), true, ((mkRat (151033) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 9⟩), [30, 17, 194, 190, 226], ⟨areaIndex (1, 4, 9), true, ((mkRat (124913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [210, 224, 171, 229, 211], ⟨areaIndex (0, 2, 5), true, ((mkRat (100333) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 7⟩), [226, 222, 171, 11, 224], ⟨areaIndex (2, 5, 7), false, ((mkRat (444869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [195, 11, 192, 224, 226], ⟨areaIndex (0, 3, 5), true, ((mkRat (1897) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [26, 227, 9, 219, 218], ⟨areaIndex (0, 5, 6), true, ((mkRat (174721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 187, 30, 223, 213], ⟨areaIndex (3, 7, 9), true, ((mkRat (67449) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [26, 174, 23, 225, 233, 11, 212], ⟨areaIndex (2, 4, 5), true, ((mkRat (218951) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [228, 238, 225, 210, 181, 243, 36], ⟨areaIndex (2, 5, 7), true, ((mkRat (102803) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [11, 25, 187, 195, 12, 228, 36], ⟨areaIndex (5, 7, 9), true, ((mkRat (61553) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 7), [3, 191, 21, 224, 181, 243, 211], ⟨areaIndex (0, 2, 7), true, ((mkRat (33207) 100000))⟩⟩,
    ⟨.relation (.six 4 6 0 1 5 7), [72, 9, 11, 18, 178, 26, 218], ⟨areaIndex (0, 1, 5), true, ((mkRat (326101) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 2 5 7), [244, 9, 11, 233, 246, 26, 218], ⟨areaIndex (0, 2, 5), true, ((mkRat (20709) 100000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [193, 30, 181, 237, 178, 25, 213], ⟨areaIndex (1, 3, 7), true, ((mkRat (329329) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [3, 26, 231, 241, 7, 23, 35], ⟨areaIndex (3, 5, 6), true, ((mkRat (121311) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [228, 241, 225, 250, 181, 26, 36], ⟨areaIndex (5, 6, 7), true, ((mkRat (45787) 250000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 7), [228, 20, 190, 250, 249, 26, 204], ⟨areaIndex (1, 3, 4), true, ((mkRat (178759) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [16, 199, 216], ⟨areaIndex (0, 1, 2), false, ((mkRat (916763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [243, 248, 224], ⟨areaIndex (0, 2, 4), true, ((mkRat (31351) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 199, 241], ⟨areaIndex (0, 2, 5), false, ((mkRat (76253) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [239, 255, 11], ⟨areaIndex (0, 2, 7), false, ((mkRat (366567) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [228, 7, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (266609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [196, 240, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (229069) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 9, 241], ⟨areaIndex (0, 4, 5), true, ((mkRat (360721) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [191, 259, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (832213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [38, 259, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (57861) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [11, 241, 251], ⟨areaIndex (0, 6, 7), true, ((mkRat (450869) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 12, 245], ⟨areaIndex (0, 7, 9), true, ((mkRat (154553) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 5)), [198, 243, 211], ⟨areaIndex (2, 3, 4), false, ((mkRat (50029) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 7)), [243, 239, 261], ⟨areaIndex (2, 4, 7), false, ((mkRat (344403) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 242, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (160449) 500000))⟩⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] false), [209], ⟨areaIndex (1, 4, 7), true, ((mkRat (4068) 15625))⟩⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] true), [261], ⟨areaIndex (1, 4, 5), true, ((mkRat (35139) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 3, 2, 5, 6) false)) ⟨areaIndex (3, 6, 7), areaIndex (5, 6, 7), areaIndex (3, 5, 7), (mkRat (1023) 1000)⟩, [201, 204], ⟨areaIndex (3, 5, 7), true, ((mkRat (185533) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [254], ⟨areaIndex (0, 1, 3), true, ((mkRat (31351) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [253, 15, 248, 247, 236, 237, 232], ⟨areaIndex (4, 5, 9), true, ((mkRat (141813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [199, 23, 241, 248, 7, 231, 234], ⟨areaIndex (3, 4, 5), true, ((mkRat (144531) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [199, 23, 241, 248, 258, 214, 202], ⟨areaIndex (3, 5, 9), true, ((mkRat (91953) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [36, 272, 259, 240, 36], ⟨areaIndex (0, 3, 5), false, ((mkRat (332147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 3, true⟩, [36, 272, 259, 240, 34, 264], ⟨areaIndex (2, 3, 5), false, ((mkRat (14349) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 7, true⟩, [36, 272, 259, 240, 256, 21, 265], ⟨areaIndex (2, 5, 7), false, ((mkRat (421083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [200, 250, 241, 240, 260, 266, 235], ⟨areaIndex (4, 5, 7), true, ((mkRat (380053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [208, 26, 241, 9, 35, 255], ⟨areaIndex (0, 2, 6), false, ((mkRat (64643) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 3, true⟩, [208, 26, 241, 9, 36, 274], ⟨areaIndex (0, 3, 6), false, ((mkRat (64101) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [208, 26, 241, 9, 258, 25, 273], ⟨areaIndex (3, 6, 9), true, ((mkRat (188283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 7, true⟩, [208, 26, 241, 9, 260, 277], ⟨areaIndex (4, 6, 7), true, ((mkRat (253283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 5, 7, true⟩, [208, 26, 241, 9, 11, 261], ⟨areaIndex (5, 6, 7), false, ((mkRat (15627) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [38, 277, 11, 259, 254, 246], ⟨areaIndex (0, 2, 5), true, ((mkRat (42041) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [38, 277, 11, 259, 7, 257], ⟨areaIndex (0, 3, 5), true, ((mkRat (9649) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [38, 277, 11, 259, 38], ⟨areaIndex (0, 4, 5), false, ((mkRat (110889) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 4, false⟩, [38, 277, 11, 259, 32, 42], ⟨areaIndex (1, 4, 5), false, ((mkRat (365493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [38, 277, 11, 259, 33, 267], ⟨areaIndex (1, 5, 7), false, ((mkRat (95717) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 2, 3, false⟩, [38, 277, 11, 259, 3, 231, 21], ⟨areaIndex (2, 3, 5), true, ((mkRat (3133) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [38, 277, 11, 259, 36, 266], ⟨areaIndex (3, 4, 5), false, ((mkRat (369589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 7, true⟩, [38, 281, 262, 9, 38], ⟨areaIndex (0, 6, 7), false, ((mkRat (285163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [38, 30, 263, 236, 38], ⟨areaIndex (0, 4, 9), false, ((mkRat (514503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 3, false⟩, [38, 30, 263, 236, 3, 231, 21], ⟨areaIndex (2, 3, 9), true, ((mkRat (58559) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [38, 30, 263, 236, 257, 266], ⟨areaIndex (3, 7, 9), true, ((mkRat (67633) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [286, 26, 20, 18, 247, 259], ⟨areaIndex (0, 5, 6), true, ((mkRat (87381) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [286, 26, 20, 18, 249, 266, 269], ⟨areaIndex (3, 6, 7), true, ((mkRat (51313) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 4, 7, false⟩, [286, 26, 20, 18, 42, 261], ⟨areaIndex (4, 6, 7), false, ((mkRat (20743) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [243, 283, 259], ⟨areaIndex (0, 2, 4), true, ((mkRat (789877) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [273, 284, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (234943) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [26, 9, 294], ⟨areaIndex (0, 4, 5), true, ((mkRat (180381) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [277, 299, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (166763) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [38, 299, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (462847) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [11, 294, 251], ⟨areaIndex (0, 6, 7), true, ((mkRat (45091) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 293, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (160633) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 11, 257, 299, 38], ⟨areaIndex (0, 3, 5), true, ((mkRat (192991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [274, 38, 7, 11, 299], ⟨areaIndex (0, 3, 7), false, ((mkRat (620169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [303, 270, 252, 257, 36], ⟨areaIndex (1, 3, 7), true, ((mkRat (70701) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 7, 303, 3, 305], ⟨areaIndex (2, 3, 4), true, ((mkRat (178327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 7, 303, 3, 264], ⟨areaIndex (0, 3, 7), true, ((mkRat (276323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [307, 300, 303, 297, 36], ⟨areaIndex (2, 4, 7), true, ((mkRat (204929) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [243, 9, 26, 297, 285], ⟨areaIndex (2, 4, 6), true, ((mkRat (661) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [272, 9, 26, 7, 285], ⟨areaIndex (3, 4, 6), true, ((mkRat (242581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [277, 9, 26, 300, 285], ⟨areaIndex (4, 6, 7), true, ((mkRat (25451) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 7, 9⟩), [30, 299, 271, 300, 301], ⟨areaIndex (0, 4, 9), true, ((mkRat (163981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 7⟩), [303, 268, 272, 267, 301], ⟨areaIndex (1, 3, 4), true, ((mkRat (357719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [288, 299, 243, 304, 289], ⟨areaIndex (0, 2, 5), true, ((mkRat (6631) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [272, 11, 269, 299, 301], ⟨areaIndex (0, 3, 5), true, ((mkRat (202693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [26, 302, 9, 251, 296], ⟨areaIndex (0, 5, 6), true, ((mkRat (22209) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 263, 30, 298, 291], ⟨areaIndex (3, 7, 9), true, ((mkRat (17601) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [26, 246, 23, 300, 310, 11, 290], ⟨areaIndex (2, 4, 5), true, ((mkRat (112303) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 268, 307, 247, 7, 15, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (42371) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [303, 315, 300, 288, 308, 319, 36], ⟨areaIndex (2, 5, 7), true, ((mkRat (54441) 250000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 5), [314, 321, 268, 21, 320, 309, 289], ⟨areaIndex (1, 2, 7), true, ((mkRat (29341) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [11, 25, 263, 272, 12, 303, 36], ⟨areaIndex (5, 7, 9), true, ((mkRat (13023) 100000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 7), [3, 277, 21, 299, 308, 319, 289], ⟨areaIndex (0, 2, 7), true, ((mkRat (177169) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 2 5 7), [321, 9, 11, 310, 324, 26, 296], ⟨areaIndex (0, 2, 5), true, ((mkRat (109791) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [3, 26, 307, 317, 7, 23, 35], ⟨areaIndex (3, 5, 6), true, ((mkRat (124329) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [303, 317, 300, 326, 308, 26, 36], ⟨areaIndex (5, 6, 7), true, ((mkRat (47469) 250000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 7), [303, 20, 267, 326, 306, 26, 282], ⟨areaIndex (1, 3, 4), true, ((mkRat (380443) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [328, 36, 270], ⟨areaIndex (0, 1, 4), true, ((mkRat (11393) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [319, 325, 299], ⟨areaIndex (0, 2, 4), true, ((mkRat (16099) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 278, 317], ⟨areaIndex (0, 2, 5), false, ((mkRat (187879) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [276, 331, 11], ⟨areaIndex (0, 2, 7), false, ((mkRat (703841) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [273, 316, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (479599) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 9, 317], ⟨areaIndex (0, 4, 5), true, ((mkRat (45459) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [277, 334, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (33469) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [38, 334, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (459937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [11, 317, 327], ⟨areaIndex (0, 6, 7), true, ((mkRat (115137) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 12, 323], ⟨areaIndex (0, 7, 9), true, ((mkRat (31623) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 5)), [275, 319, 289], ⟨areaIndex (2, 3, 4), false, ((mkRat (374567) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 7)), [319, 276, 336], ⟨areaIndex (2, 4, 7), false, ((mkRat (328207) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 318, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (40851) 125000))⟩⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] false), [287], ⟨areaIndex (1, 4, 7), true, ((mkRat (53083) 200000))⟩⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] true), [336], ⟨areaIndex (1, 4, 5), true, ((mkRat (284063) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 3, 2, 5, 6) false)) ⟨areaIndex (3, 6, 7), areaIndex (5, 6, 7), areaIndex (3, 5, 7), (mkRat (1023) 1000)⟩, [295, 282], ⟨areaIndex (3, 5, 7), true, ((mkRat (193857) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [330], ⟨areaIndex (0, 1, 3), true, ((mkRat (16099) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [278, 23, 317, 325, 7, 307, 311], ⟨areaIndex (3, 4, 5), true, ((mkRat (299361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [278, 23, 317, 325, 333, 292, 280], ⟨areaIndex (3, 5, 9), true, ((mkRat (1209) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [36, 346, 334, 316, 345, 329], ⟨areaIndex (0, 1, 5), true, ((mkRat (335753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [36, 346, 334, 316, 36], ⟨areaIndex (0, 3, 5), false, ((mkRat (318897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 7, true⟩, [36, 346, 334, 316, 332, 21, 340], ⟨areaIndex (2, 5, 7), false, ((mkRat (39893) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [279, 326, 317, 316, 335, 341, 312], ⟨areaIndex (4, 5, 7), true, ((mkRat (193737) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [285, 26, 317, 9, 35, 331], ⟨areaIndex (0, 2, 6), false, ((mkRat (644123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 3, true⟩, [285, 26, 317, 9, 36, 349], ⟨areaIndex (0, 3, 6), false, ((mkRat (79629) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 1, 4, true⟩, [285, 26, 317, 9, 329, 343], ⟨areaIndex (1, 4, 6), true, ((mkRat (97779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 7, true⟩, [285, 26, 317, 9, 335, 351], ⟨areaIndex (4, 6, 7), true, ((mkRat (64169) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 5, 7, true⟩, [285, 26, 317, 9, 11, 336], ⟨areaIndex (5, 6, 7), false, ((mkRat (247569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, false⟩, [38, 351, 11, 334, 32, 33], ⟨areaIndex (0, 1, 5), false, ((mkRat (51659) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [38, 351, 11, 334, 330, 324], ⟨areaIndex (0, 2, 5), true, ((mkRat (222257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [38, 351, 11, 334, 38], ⟨areaIndex (0, 4, 5), false, ((mkRat (87227) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 4, false⟩, [38, 351, 11, 334, 32, 42], ⟨areaIndex (1, 4, 5), false, ((mkRat (365419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [38, 351, 11, 334, 33, 342], ⟨areaIndex (1, 5, 7), false, ((mkRat (118713) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 2, 3, false⟩, [38, 351, 11, 334, 3, 307, 21], ⟨areaIndex (2, 3, 5), true, ((mkRat (101657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [38, 351, 11, 334, 36, 341], ⟨areaIndex (3, 4, 5), false, ((mkRat (7261) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 7, true⟩, [38, 355, 337, 9, 38], ⟨areaIndex (0, 6, 7), false, ((mkRat (566933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [38, 30, 338, 313, 38], ⟨areaIndex (0, 4, 9), false, ((mkRat (507379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 1, false⟩, [360, 26, 20, 354, 32, 357], ⟨areaIndex (0, 1, 6), false, ((mkRat (177963) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [360, 26, 20, 354, 348, 334], ⟨areaIndex (0, 5, 6), true, ((mkRat (35601) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 7, false⟩, [360, 26, 20, 354, 322, 309, 321], ⟨areaIndex (2, 6, 7), true, ((mkRat (82677) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 7, false⟩, [360, 26, 20, 354, 306, 341, 344], ⟨areaIndex (3, 6, 7), true, ((mkRat (67081) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 4, 7, false⟩, [360, 26, 20, 354, 42, 336], ⟨areaIndex (4, 6, 7), false, ((mkRat (82603) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [72, 348, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (152363) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [319, 358, 334], ⟨areaIndex (0, 2, 4), true, ((mkRat (162107) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [347, 316, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (489133) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [26, 9, 367], ⟨areaIndex (0, 4, 5), true, ((mkRat (72801) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [351, 374, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (844479) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [38, 374, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (114901) 250000))⟩⟩,
    ⟨.relation (.fan (0, 6, 7) 5), [11, 367, 327], ⟨areaIndex (0, 6, 7), true, ((mkRat (460881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [316, 329, 374, 345, 36], ⟨areaIndex (0, 1, 5), true, ((mkRat (168013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [349, 38, 7, 11, 374], ⟨areaIndex (0, 3, 7), false, ((mkRat (290639) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [341, 345, 328, 308, 36], ⟨areaIndex (1, 3, 7), true, ((mkRat (74993) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 7, 341, 3, 379], ⟨areaIndex (2, 3, 4), true, ((mkRat (38229) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 7, 341, 3, 339], ⟨areaIndex (0, 3, 7), true, ((mkRat (37079) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 5, 6⟩), [26, 329, 343, 9, 359], ⟨areaIndex (1, 4, 6), true, ((mkRat (99443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [381, 375, 341, 372, 36], ⟨areaIndex (2, 4, 7), true, ((mkRat (54269) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [351, 9, 26, 375, 359], ⟨areaIndex (4, 6, 7), true, ((mkRat (262697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [362, 374, 319, 316, 363], ⟨areaIndex (0, 2, 5), true, ((mkRat (227323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [346, 11, 344, 374, 376], ⟨areaIndex (0, 3, 5), true, ((mkRat (214109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [26, 377, 9, 327, 370], ⟨areaIndex (0, 5, 6), true, ((mkRat (91583) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 5, 7⟩), [23, 385, 368, 26, 356], ⟨areaIndex (2, 4, 6), true, ((mkRat (111457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 338, 30, 373, 365], ⟨areaIndex (3, 7, 9), true, ((mkRat (73809) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [26, 324, 23, 375, 389, 11, 364], ⟨areaIndex (2, 4, 5), true, ((mkRat (233221) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 343, 381, 378, 7, 15, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (22001) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [341, 378, 375, 392, 382, 343, 36], ⟨areaIndex (1, 5, 7), true, ((mkRat (17451) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [341, 386, 375, 362, 382, 391, 36], ⟨areaIndex (2, 5, 7), true, ((mkRat (233539) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 5), [328, 394, 343, 21, 392, 384, 363], ⟨areaIndex (1, 2, 7), true, ((mkRat (131993) 250000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 7), [3, 351, 21, 374, 382, 391, 363], ⟨areaIndex (0, 2, 7), true, ((mkRat (76611) 200000))⟩⟩,
    ⟨.relation (.six 4 6 0 1 5 7), [393, 9, 11, 383, 371, 26, 370], ⟨areaIndex (0, 1, 5), true, ((mkRat (340653) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 2 5 7), [394, 9, 11, 389, 396, 26, 370], ⟨areaIndex (0, 2, 5), true, ((mkRat (236293) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [3, 26, 381, 388, 7, 23, 35], ⟨areaIndex (3, 5, 6), true, ((mkRat (127747) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 4 7), [384, 388, 375, 23, 396, 26, 35], ⟨areaIndex (5, 6, 7), true, ((mkRat (49733) 250000))⟩⟩,
    ⟨.relation (.six 5 6 1 2 4 7), [384, 20, 342, 23, 395, 26, 356], ⟨areaIndex (1, 2, 4), true, ((mkRat (57641) 125000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 7), [341, 20, 342, 399, 380, 26, 356], ⟨areaIndex (1, 3, 4), true, ((mkRat (200289) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [16, 352, 366], ⟨areaIndex (0, 1, 2), false, ((mkRat (907049) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [402, 36, 345], ⟨areaIndex (0, 1, 4), true, ((mkRat (111799) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [391, 398, 374], ⟨areaIndex (0, 2, 4), true, ((mkRat (833519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [346, 387, 374], ⟨areaIndex (0, 3, 4), true, ((mkRat (35099) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [26, 9, 388], ⟨areaIndex (0, 4, 5), true, ((mkRat (184583) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [351, 407, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (21241) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [38, 407, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (454443) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [11, 388, 400], ⟨areaIndex (0, 6, 7), true, ((mkRat (237549) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 7)), [391, 350, 409], ⟨areaIndex (2, 4, 7), false, ((mkRat (77519) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 390, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (166809) 500000))⟩⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] false), [361], ⟨areaIndex (1, 4, 7), true, ((mkRat (67287) 250000))⟩⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] true), [409], ⟨areaIndex (1, 4, 5), true, ((mkRat (289557) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 3, 2, 5, 6) false)) ⟨areaIndex (3, 6, 7), areaIndex (5, 6, 7), areaIndex (3, 5, 7), (mkRat (1023) 1000)⟩, [369, 356], ⟨areaIndex (3, 5, 7), true, ((mkRat (50847) 250000))⟩⟩,
    ⟨.relation (.contact 0), [405], ⟨areaIndex (0, 1, 3), true, ((mkRat (833519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [403, 15, 398, 397, 406, 402, 381], ⟨areaIndex (3, 4, 5), true, ((mkRat (316073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [36, 417, 407, 387, 416, 404], ⟨areaIndex (0, 1, 5), true, ((mkRat (2897) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [36, 417, 407, 387, 36], ⟨areaIndex (0, 3, 5), false, ((mkRat (296691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [353, 399, 388, 387, 408, 412, 385], ⟨areaIndex (4, 5, 7), true, ((mkRat (400791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 1, 4, true⟩, [359, 26, 388, 9, 404, 414], ⟨areaIndex (1, 4, 6), true, ((mkRat (109423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 5, false⟩, [359, 26, 388, 9, 387, 363], ⟨areaIndex (3, 5, 6), false, ((mkRat (162563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 7, true⟩, [359, 26, 388, 9, 408, 420], ⟨areaIndex (4, 6, 7), true, ((mkRat (266637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 5, 7, true⟩, [359, 26, 388, 9, 11, 409], ⟨areaIndex (5, 6, 7), false, ((mkRat (48161) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [38, 420, 11, 407, 405, 396], ⟨areaIndex (0, 2, 5), true, ((mkRat (47769) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [38, 420, 11, 407, 38], ⟨areaIndex (0, 4, 5), false, ((mkRat (211409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 4, false⟩, [38, 420, 11, 407, 32, 42], ⟨areaIndex (1, 4, 5), false, ((mkRat (45661) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 2, 3, false⟩, [38, 420, 11, 407, 3, 381, 21], ⟨areaIndex (2, 3, 5), true, ((mkRat (102957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [38, 420, 11, 407, 36, 412], ⟨areaIndex (3, 4, 5), false, ((mkRat (352463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 7, true⟩, [38, 423, 410, 9, 38], ⟨areaIndex (0, 6, 7), false, ((mkRat (139243) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [427, 26, 20, 421, 416, 406, 387], ⟨areaIndex (0, 3, 6), true, ((mkRat (108139) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [427, 26, 20, 421, 418, 407], ⟨areaIndex (0, 5, 6), true, ((mkRat (93091) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [391, 425, 407], ⟨areaIndex (0, 2, 4), true, ((mkRat (52577) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [417, 387, 407], ⟨areaIndex (0, 3, 4), true, ((mkRat (224837) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [26, 9, 432], ⟨areaIndex (0, 4, 5), true, ((mkRat (186091) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [426, 26, 9], ⟨areaIndex (0, 5, 6), false, ((mkRat (118409) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [420, 435, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (865973) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [38, 435, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (451427) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [26, 421, 20], ⟨areaIndex (1, 4, 5), true, ((mkRat (295423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [431, 404, 9, 416, 36], ⟨areaIndex (0, 1, 6), true, ((mkRat (202067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [433, 11, 396, 435, 38], ⟨areaIndex (0, 2, 5), true, ((mkRat (30111) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [419, 38, 434, 11, 435], ⟨areaIndex (0, 3, 7), false, ((mkRat (505963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 434, 412, 3, 442], ⟨areaIndex (2, 3, 4), true, ((mkRat (56657) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 5⟩), [443, 392, 428, 402, 429], ⟨areaIndex (1, 2, 3), true, ((mkRat (115091) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [429, 35, 443, 435, 434], ⟨areaIndex (2, 4, 5), false, ((mkRat (287781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [443, 437, 412, 433, 36], ⟨areaIndex (2, 4, 7), true, ((mkRat (6071) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [412, 435, 417, 437, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (405199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 7⟩), [412, 439, 417, 413, 438], ⟨areaIndex (1, 3, 4), true, ((mkRat (203387) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 4⟩), [15, 435, 439, 441, 445], ⟨areaIndex (0, 1, 5), true, ((mkRat (367559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [428, 435, 391, 387, 429], ⟨areaIndex (0, 2, 5), true, ((mkRat (25039) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 6⟩), [23, 435, 26, 450, 436], ⟨areaIndex (2, 4, 5), true, ((mkRat (30561) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [417, 11, 415, 435, 438], ⟨areaIndex (0, 3, 5), true, ((mkRat (232799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 4⟩), [428, 439, 417, 15, 445], ⟨areaIndex (1, 3, 5), true, ((mkRat (207833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 4, 6⟩), [417, 20, 26, 453, 422], ⟨areaIndex (1, 4, 5), true, ((mkRat (299719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 4, 7⟩), [415, 454, 447, 453, 429], ⟨areaIndex (1, 5, 7), true, ((mkRat (411881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 7⟩), [447, 20, 26, 455, 424], ⟨areaIndex (1, 4, 5), true, ((mkRat (7889) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 7⟩), [428, 447, 451, 415, 429], ⟨areaIndex (2, 5, 7), true, ((mkRat (129721) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 4, 6, 7⟩), [457, 26, 23, 447, 424], ⟨areaIndex (2, 4, 5), true, ((mkRat (256687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 4, 5⟩), [26, 440, 20, 9, 436], ⟨areaIndex (1, 4, 6), true, ((mkRat (57937) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 4⟩), [21, 437, 412, 396, 411], ⟨areaIndex (0, 3, 7), true, ((mkRat (335933) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [445, 33, 401, 11, 15, 437, 456], ⟨areaIndex (0, 2, 7), false, ((mkRat (260427) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 5), [448, 11, 456, 460, 453, 437, 429], ⟨areaIndex (0, 1, 7), true, ((mkRat (918719) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 5), [429, 33, 448, 11, 456, 460, 437], ⟨areaIndex (1, 3, 5), false, ((mkRat (60229) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 4 5 6), [26, 462, 20, 437, 459, 11, 430], ⟨areaIndex (1, 4, 5), true, ((mkRat (63469) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 5), [434, 15, 435, 444, 452, 401, 429], ⟨areaIndex (0, 1, 2), true, ((mkRat (78493) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [412, 465, 437, 444, 460, 401, 36], ⟨areaIndex (1, 2, 7), true, ((mkRat (156861) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [435, 16, 26, 465, 9, 15, 436], ⟨areaIndex (1, 2, 4), true, ((mkRat (490927) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 7), [435, 466, 11, 467, 437, 15, 438], ⟨areaIndex (0, 1, 2), true, ((mkRat (796839) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 7), [461, 463, 21, 449, 460, 15, 455], ⟨areaIndex (0, 2, 3), false, ((mkRat (145813) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [412, 450, 437, 428, 460, 458, 36], ⟨areaIndex (2, 5, 7), true, ((mkRat (263687) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 5), [448, 470, 464, 21, 453, 446, 429], ⟨areaIndex (1, 2, 7), true, ((mkRat (674437) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 7), [437, 20, 462, 26, 32, 424, 436], ⟨areaIndex (1, 4, 7), true, ((mkRat (73051) 250000))⟩⟩,
    ⟨.relation (.six 5 6 1 2 4 7), [446, 20, 472, 23, 471, 26, 424], ⟨areaIndex (1, 2, 4), true, ((mkRat (560893) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 4)), [473, 468, 32], ⟨areaIndex (0, 2, 4), true, ((mkRat (477921) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [443, 474, 36], ⟨areaIndex (0, 2, 3), true, ((mkRat (10027) 50000))⟩⟩]⟩, .interval 475 469⟩

def bittt_node_rpmmpmmmppEndInput : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (97361) 100000)), ((mkRat (46903) 500000), (mkRat (10271) 31250)), ((mkRat (602) 3125), (mkRat (40189) 100000)), ((mkRat (77027) 200000), (mkRat (126839) 200000)), ((mkRat (6493) 25000), (mkRat (482817) 1000000)), ((mkRat (92893) 500000), (mkRat (227683) 500000)), ((mkRat (60309) 125000), (mkRat (219843) 250000)), ((mkRat (76861) 100000), 1), ((mkRat (432889) 1000000), (mkRat (173559) 200000)), ((mkRat (242537) 500000), (mkRat (176129) 200000)), ((mkRat (669483) 1000000), 1), ((mkRat (523631) 1000000), (mkRat (86383) 100000)), ((mkRat (174241) 500000), (mkRat (416489) 500000))]

def bittt_node_rpmmpmmmppEndFacts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmmpmmmppEndSignData1 : List SignStep := (bittt_node_rpmmpmmmppEnd.signs.drop 0).take 8
def bittt_node_rpmmpmmmppEndFacts1 : List SFact := bittt_node_rpmmpmmmppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmppEndFacts0
theorem bittt_node_rpmmpmmmppEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts0 bittt_node_rpmmpmmmppEndSignData1 = some bittt_node_rpmmpmmmppEndFacts1 := by
  decide +kernel

def bittt_node_rpmmpmmmppEndSignData2 : List SignStep := (bittt_node_rpmmpmmmppEnd.signs.drop 8).take 8
def bittt_node_rpmmpmmmppEndFacts2 : List SFact := bittt_node_rpmmpmmmppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmppEndFacts1
theorem bittt_node_rpmmpmmmppEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts1 bittt_node_rpmmpmmmppEndSignData2 = some bittt_node_rpmmpmmmppEndFacts2 := by
  decide +kernel

def bittt_node_rpmmpmmmppEndSignData3 : List SignStep := (bittt_node_rpmmpmmmppEnd.signs.drop 16).take 8
def bittt_node_rpmmpmmmppEndFacts3 : List SFact := bittt_node_rpmmpmmmppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmppEndFacts2
theorem bittt_node_rpmmpmmmppEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts2 bittt_node_rpmmpmmmppEndSignData3 = some bittt_node_rpmmpmmmppEndFacts3 := by
  decide +kernel

def bittt_node_rpmmpmmmppEndSignData4 : List SignStep := (bittt_node_rpmmpmmmppEnd.signs.drop 24).take 8
def bittt_node_rpmmpmmmppEndFacts4 : List SFact := bittt_node_rpmmpmmmppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmppEndFacts3
theorem bittt_node_rpmmpmmmppEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts3 bittt_node_rpmmpmmmppEndSignData4 = some bittt_node_rpmmpmmmppEndFacts4 := by
  decide +kernel

def bittt_node_rpmmpmmmppEndSignData5 : List SignStep := (bittt_node_rpmmpmmmppEnd.signs.drop 32).take 4
def bittt_node_rpmmpmmmppEndFacts5 : List SFact := bittt_node_rpmmpmmmppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmppEndFacts4
theorem bittt_node_rpmmpmmmppEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts4 bittt_node_rpmmpmmmppEndSignData5 = some bittt_node_rpmmpmmmppEndFacts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndSigns_checked :
    replaySigns .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts0 bittt_node_rpmmpmmmppEnd.signs = some bittt_node_rpmmpmmmppEndFacts5 := by
  let chunks := bittt_node_rpmmpmmmppEndSignData1 ++ (bittt_node_rpmmpmmmppEndSignData2 ++ (bittt_node_rpmmpmmmppEndSignData3 ++ (bittt_node_rpmmpmmmppEndSignData4 ++ (bittt_node_rpmmpmmmppEndSignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts0 steps = some bittt_node_rpmmpmmmppEndFacts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmmppEndSigns1_checked (replaySigns_compose bittt_node_rpmmpmmmppEndSigns2_checked (replaySigns_compose bittt_node_rpmmpmmmppEndSigns3_checked (replaySigns_compose bittt_node_rpmmpmmmppEndSigns4_checked (bittt_node_rpmmpmmmppEndSigns5_checked)))))

theorem bittt_node_rpmmpmmmppEndSeeds0_checked :
    (listSlice bittt_node_rpmmpmmmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndSeeds1_checked :
    (listSlice bittt_node_rpmmpmmmppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndSeeds2_checked :
    (listSlice bittt_node_rpmmpmmmppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndSeeds3_checked :
    (listSlice bittt_node_rpmmpmmmppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndSeeds4_checked :
    (listSlice bittt_node_rpmmpmmmppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndSeeds5_checked :
    (listSlice bittt_node_rpmmpmmmppEnd.area.seeds (40,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndSeeds_checked : bittt_node_rpmmpmmmppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmmppEndSeeds0_checked, bittt_node_rpmmpmmmppEndSeeds1_checked, bittt_node_rpmmpmmmppEndSeeds2_checked, bittt_node_rpmmpmmmppEndSeeds3_checked, bittt_node_rpmmpmmmppEndSeeds4_checked, bittt_node_rpmmpmmmppEndSeeds5_checked]

def bittt_node_rpmmpmmmppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (104447) 781250))⟩,
    ⟨15, true, ((mkRat (26728369) 100000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (2253071) 12500000))⟩,
    ⟨27, true, ((mkRat (150212483) 500000000))⟩,
    ⟨34, true, ((mkRat (2712218781) 3125000000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (823) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (97361) 100000))⟩,
    ⟨14, false, ((mkRat (40189) 100000))⟩,
    ⟨17, false, (1)⟩,
    ⟨23, false, ((mkRat (999994831) 3125000000))⟩,
    ⟨24, false, ((mkRat (97361) 100000))⟩,
    ⟨34, false, ((mkRat (767132197) 781250000))⟩,
    ⟨37, false, ((mkRat (39784738517) 50000000000))⟩,
    ⟨47, false, ((mkRat (1432200411) 1562500000))⟩,
    ⟨48, false, ((mkRat (2348986859) 3125000000))⟩,
    ⟨124, false, ((mkRat (3605227) 6250000))⟩,
    ⟨145, false, ((mkRat (230372787) 625000000))⟩,
    ⟨147, false, ((mkRat (41093789979) 100000000000))⟩,
    ⟨234, false, ((mkRat (183899607) 390625000))⟩,
    ⟨235, false, ((mkRat (3115715991) 12500000000))⟩,
    ⟨347, false, ((mkRat (1952774247) 3125000000))⟩,
    ⟨12, true, ((mkRat (540529) 1000000))⟩,
    ⟨45, false, ((mkRat (544609) 1000000))⟩,
    ⟨49, false, ((mkRat (544609) 1000000))⟩,
    ⟨245, true, ((mkRat (117943) 1000000))⟩,
    ⟨234, true, ((mkRat (134049) 1000000))⟩,
    ⟨37, true, ((mkRat (56641) 250000))⟩,
    ⟨147, true, ((mkRat (23673) 200000))⟩,
    ⟨345, true, ((mkRat (143551) 1000000))⟩,
    ⟨246, true, ((mkRat (138651) 1000000))⟩,
    ⟨346, true, ((mkRat (172721) 1000000))⟩,
    ⟨347, true, ((mkRat (288747) 1000000))⟩,
    ⟨49, true, ((mkRat (62913) 250000))⟩,
    ⟨379, true, ((mkRat (110877) 1000000))⟩,
    ⟨245, true, ((mkRat (2911) 15625))⟩,
    ⟨56, true, ((mkRat (147121) 1000000))⟩,
    ⟨356, true, ((mkRat (56021) 500000))⟩,
    ⟨567, true, ((mkRat (39657) 250000))⟩,
    ⟨26, false, ((mkRat (741959) 1000000))⟩,
    ⟨36, false, ((mkRat (716209) 1000000))⟩,
    ⟨37, false, ((mkRat (783817) 1000000))⟩,
    ⟨37, true, ((mkRat (15003) 62500))⟩,
    ⟨39, true, ((mkRat (416301) 1000000))⟩,
    ⟨45, true, ((mkRat (333121) 1000000))⟩,
    ⟨457, false, ((mkRat (61311) 125000))⟩,
    ⟨67, true, ((mkRat (398749) 1000000))⟩,
    ⟨347, true, ((mkRat (296877) 1000000))⟩,
    ⟨157, true, ((mkRat (166531) 500000))⟩,
    ⟨457, true, ((mkRat (375403) 1000000))⟩,
    ⟨35, true, ((mkRat (64351) 500000))⟩,
    ⟨45, false, ((mkRat (513643) 1000000))⟩,
    ⟨359, true, ((mkRat (9679) 62500))⟩,
    ⟨345, true, ((mkRat (58857) 250000))⟩,
    ⟨459, true, ((mkRat (117819) 1000000))⟩,
    ⟨467, true, ((mkRat (108491) 500000))⟩,
    ⟨35, true, ((mkRat (175299) 1000000))⟩,
    ⟨45, false, ((mkRat (224103) 500000))⟩,
    ⟨145, false, ((mkRat (365539) 1000000))⟩,
    ⟨157, false, ((mkRat (261551) 500000))⟩,
    ⟨67, false, ((mkRat (606627) 1000000))⟩,
    ⟨239, true, ((mkRat (52747) 500000))⟩,
    ⟨379, true, ((mkRat (114719) 1000000))⟩,
    ⟨56, true, ((mkRat (76377) 500000))⟩,
    ⟨467, false, ((mkRat (17273) 50000))⟩,
    ⟨567, true, ((mkRat (90123) 500000))⟩,
    ⟨17, true, ((mkRat (138669) 200000))⟩,
    ⟨24, true, ((mkRat (69967) 100000))⟩,
    ⟨26, true, ((mkRat (425999) 1000000))⟩,
    ⟨39, true, ((mkRat (423163) 1000000))⟩,
    ⟨45, true, ((mkRat (169377) 500000))⟩,
    ⟨56, false, ((mkRat (131103) 500000))⟩,
    ⟨457, false, ((mkRat (96971) 200000))⟩,
    ⟨67, true, ((mkRat (213) 500))⟩,
    ⟨347, true, ((mkRat (300719) 1000000))⟩,
    ⟨25, true, ((mkRat (91009) 500000))⟩,
    ⟨35, true, ((mkRat (88387) 500000))⟩,
    ⟨234, true, ((mkRat (69329) 500000))⟩,
    ⟨346, true, ((mkRat (45787) 200000))⟩,
    ⟨49, true, ((mkRat (66241) 250000))⟩,
    ⟨246, true, ((mkRat (2301) 12500))⟩,
    ⟨56, true, ((mkRat (32641) 200000))⟩,
    ⟨379, true, ((mkRat (3747) 31250))⟩,
    ⟨245, true, ((mkRat (200449) 1000000))⟩,
    ⟨579, true, ((mkRat (52091) 500000))⟩,
    ⟨15, true, ((mkRat (301351) 1000000))⟩,
    ⟨356, true, ((mkRat (115029) 1000000))⟩,
    ⟨17, true, ((mkRat (727413) 1000000))⟩,
    ⟨24, true, ((mkRat (721221) 1000000))⟩,
    ⟨26, false, ((mkRat (69653) 100000))⟩,
    ⟨36, false, ((mkRat (131999) 200000))⟩,
    ⟨37, true, ((mkRat (12601) 50000))⟩,
    ⟨39, true, ((mkRat (212319) 500000))⟩,
    ⟨45, true, ((mkRat (69841) 200000))⟩,
    ⟨457, false, ((mkRat (118601) 250000))⟩,
    ⟨67, true, ((mkRat (436451) 1000000))⟩,
    ⟨79, true, ((mkRat (145091) 500000))⟩,
    ⟨347, true, ((mkRat (19119) 62500))⟩,
    ⟨147, true, ((mkRat (110449) 500000))⟩,
    ⟨457, true, ((mkRat (378461) 1000000))⟩,
    ⟨25, false, ((mkRat (105989) 250000))⟩,
    ⟨357, true, ((mkRat (82771) 500000))⟩,
    ⟨359, true, ((mkRat (165759) 1000000))⟩,
    ⟨345, true, ((mkRat (129809) 500000))⟩,
    ⟨35, false, ((mkRat (373107) 1000000))⟩,
    ⟨459, true, ((mkRat (122971) 1000000))⟩,
    ⟨26, false, ((mkRat (657543) 1000000))⟩,
    ⟨36, false, ((mkRat (651859) 1000000))⟩,
    ⟨367, true, ((mkRat (46919) 200000))⟩,
    ⟨369, true, ((mkRat (176909) 1000000))⟩,
    ⟨467, true, ((mkRat (49859) 200000))⟩,
    ⟨567, false, ((mkRat (64559) 250000))⟩,
    ⟨15, false, ((mkRat (526423) 1000000))⟩,
    ⟨25, true, ((mkRat (18763) 100000))⟩,
    ⟨35, true, ((mkRat (23009) 125000))⟩,
    ⟨45, false, ((mkRat (111287) 250000))⟩,
    ⟨145, false, ((mkRat (91377) 250000))⟩,
    ⟨157, false, ((mkRat (30947) 62500))⟩,
    ⟨235, true, ((mkRat (3051) 31250))⟩,
    ⟨345, false, ((mkRat (39167) 100000))⟩,
    ⟨67, false, ((mkRat (287157) 500000))⟩,
    ⟨49, false, ((mkRat (533427) 1000000))⟩,
    ⟨239, true, ((mkRat (53727) 500000))⟩,
    ⟨379, true, ((mkRat (61207) 500000))⟩,
    ⟨16, false, ((mkRat (180397) 500000))⟩,
    ⟨56, true, ((mkRat (165527) 1000000))⟩,
    ⟨67, true, ((mkRat (440161) 1000000))⟩,
    ⟨467, false, ((mkRat (337549) 1000000))⟩,
    ⟨567, true, ((mkRat (2263) 12500))⟩,
    ⟨49, true, ((mkRat (281787) 1000000))⟩,
    ⟨24, true, ((mkRat (184321) 250000))⟩,
    ⟨35, false, ((mkRat (371303) 1000000))⟩,
    ⟨39, true, ((mkRat (442831) 1000000))⟩,
    ⟨45, true, ((mkRat (351527) 1000000))⟩,
    ⟨457, false, ((mkRat (236041) 500000))⟩,
    ⟨347, true, ((mkRat (154207) 500000))⟩,
    ⟨25, true, ((mkRat (190021) 1000000))⟩,
    ⟨35, true, ((mkRat (18471) 100000))⟩,
    ⟨37, false, ((mkRat (2308) 3125))⟩,
    ⟨234, true, ((mkRat (148123) 1000000))⟩,
    ⟨249, true, ((mkRat (7021) 62500))⟩,
    ⟨246, true, ((mkRat (19591) 100000))⟩,
    ⟨346, true, ((mkRat (117781) 500000))⟩,
    ⟨49, true, ((mkRat (283631) 1000000))⟩,
    ⟨149, true, ((mkRat (112503) 1000000))⟩,
    ⟨56, true, ((mkRat (3423) 20000))⟩,
    ⟨379, true, ((mkRat (31949) 250000))⟩,
    ⟨245, true, ((mkRat (106821) 500000))⟩,
    ⟨257, true, ((mkRat (98173) 500000))⟩,
    ⟨579, true, ((mkRat (114741) 1000000))⟩,
    ⟨27, true, ((mkRat (310799) 1000000))⟩,
    ⟨15, true, ((mkRat (1589) 5000))⟩,
    ⟨25, true, ((mkRat (96851) 500000))⟩,
    ⟨12, false, ((mkRat (925337) 1000000))⟩,
    ⟨17, true, ((mkRat (371931) 500000))⟩,
    ⟨24, true, ((mkRat (758871) 1000000))⟩,
    ⟨25, false, ((mkRat (393393) 1000000))⟩,
    ⟨37, true, ((mkRat (51943) 200000))⟩,
    ⟨39, true, ((mkRat (443469) 1000000))⟩,
    ⟨45, true, ((mkRat (7143) 20000))⟩,
    ⟨47, true, ((mkRat (828611) 1000000))⟩,
    ⟨457, false, ((mkRat (466459) 1000000))⟩,
    ⟨67, true, ((mkRat (44519) 100000))⟩,
    ⟨79, true, ((mkRat (300741) 1000000))⟩,
    ⟨234, false, ((mkRat (213643) 500000))⟩,
    ⟨347, true, ((mkRat (78449) 250000))⟩,
    ⟨147, true, ((mkRat (15553) 62500))⟩,
    ⟨457, true, ((mkRat (94623) 250000))⟩,
    ⟨357, true, ((mkRat (10961) 62500))⟩,
    ⟨13, true, ((mkRat (758871) 1000000))⟩,
    ⟨459, true, ((mkRat (64793) 500000))⟩,
    ⟨345, true, ((mkRat (68921) 250000))⟩,
    ⟨359, true, ((mkRat (87719) 500000))⟩,
    ⟨35, false, ((mkRat (43637) 125000))⟩,
    ⟨235, false, ((mkRat (241751) 1000000))⟩,
    ⟨26, false, ((mkRat (324493) 500000))⟩,
    ⟨36, false, ((mkRat (25783) 40000))⟩,
    ⟨367, true, ((mkRat (49243) 200000))⟩,
    ⟨369, true, ((mkRat (91721) 500000))⟩,
    ⟨467, true, ((mkRat (252187) 1000000))⟩,
    ⟨567, false, ((mkRat (2017) 8000))⟩,
    ⟨15, false, ((mkRat (526389) 1000000))⟩,
    ⟨25, true, ((mkRat (12381) 62500))⟩,
    ⟨35, true, ((mkRat (37851) 200000))⟩,
    ⟨45, false, ((mkRat (445117) 1000000))⟩,
    ⟨157, false, ((mkRat (7557) 15625))⟩,
    ⟨235, true, ((mkRat (3081) 31250))⟩,
    ⟨345, false, ((mkRat (47179) 125000))⟩,
    ⟨67, false, ((mkRat (285711) 500000))⟩,
    ⟨49, false, ((mkRat (130717) 250000))⟩,
    ⟨239, true, ((mkRat (22217) 200000))⟩,
    ⟨379, true, ((mkRat (32327) 250000))⟩,
    ⟨16, false, ((mkRat (360777) 1000000))⟩,
    ⟨56, true, ((mkRat (85867) 500000))⟩,
    ⟨467, false, ((mkRat (333647) 1000000))⟩,
    ⟨567, true, ((mkRat (22631) 125000))⟩,
    ⟨49, true, ((mkRat (301401) 1000000))⟩,
    ⟨24, true, ((mkRat (96111) 125000))⟩,
    ⟨25, false, ((mkRat (96063) 250000))⟩,
    ⟨39, true, ((mkRat (457693) 1000000))⟩,
    ⟨45, true, ((mkRat (178867) 500000))⟩,
    ⟨47, true, ((mkRat (414613) 500000))⟩,
    ⟨457, false, ((mkRat (3727) 8000))⟩,
    ⟨67, true, ((mkRat (222891) 500000))⟩,
    ⟨347, true, ((mkRat (78827) 250000))⟩,
    ⟨35, true, ((mkRat (9471) 50000))⟩,
    ⟨37, false, ((mkRat (334423) 500000))⟩,
    ⟨234, true, ((mkRat (164521) 1000000))⟩,
    ⟨249, true, ((mkRat (123321) 1000000))⟩,
    ⟨246, true, ((mkRat (205283) 1000000))⟩,
    ⟨346, true, ((mkRat (47787) 200000))⟩,
    ⟨467, true, ((mkRat (252333) 1000000))⟩,
    ⟨49, true, ((mkRat (151033) 500000))⟩,
    ⟨149, true, ((mkRat (124913) 1000000))⟩,
    ⟨25, true, ((mkRat (100333) 500000))⟩,
    ⟨257, false, ((mkRat (444869) 1000000))⟩,
    ⟨35, true, ((mkRat (1897) 10000))⟩,
    ⟨56, true, ((mkRat (174721) 1000000))⟩,
    ⟨379, true, ((mkRat (67449) 500000))⟩,
    ⟨245, true, ((mkRat (218951) 1000000))⟩,
    ⟨257, true, ((mkRat (102803) 500000))⟩,
    ⟨579, true, ((mkRat (61553) 500000))⟩,
    ⟨27, true, ((mkRat (33207) 100000))⟩,
    ⟨15, true, ((mkRat (326101) 1000000))⟩,
    ⟨25, true, ((mkRat (20709) 100000))⟩,
    ⟨137, true, ((mkRat (329329) 1000000))⟩,
    ⟨356, true, ((mkRat (121311) 1000000))⟩,
    ⟨567, true, ((mkRat (45787) 250000))⟩,
    ⟨134, true, ((mkRat (178759) 500000))⟩,
    ⟨12, false, ((mkRat (916763) 1000000))⟩,
    ⟨24, true, ((mkRat (31351) 40000))⟩,
    ⟨25, false, ((mkRat (76253) 200000))⟩,
    ⟨27, false, ((mkRat (366567) 500000))⟩,
    ⟨37, true, ((mkRat (266609) 1000000))⟩,
    ⟨39, true, ((mkRat (229069) 500000))⟩,
    ⟨45, true, ((mkRat (360721) 1000000))⟩,
    ⟨47, true, ((mkRat (832213) 1000000))⟩,
    ⟨457, false, ((mkRat (57861) 125000))⟩,
    ⟨67, true, ((mkRat (450869) 1000000))⟩,
    ⟨79, true, ((mkRat (154553) 500000))⟩,
    ⟨234, false, ((mkRat (50029) 125000))⟩,
    ⟨247, false, ((mkRat (344403) 500000))⟩,
    ⟨347, true, ((mkRat (160449) 500000))⟩,
    ⟨147, true, ((mkRat (4068) 15625))⟩,
    ⟨145, true, ((mkRat (35139) 125000))⟩,
    ⟨357, true, ((mkRat (185533) 1000000))⟩,
    ⟨13, true, ((mkRat (31351) 40000))⟩,
    ⟨459, true, ((mkRat (141813) 1000000))⟩,
    ⟨345, true, ((mkRat (144531) 500000))⟩,
    ⟨359, true, ((mkRat (91953) 500000))⟩,
    ⟨35, false, ((mkRat (332147) 1000000))⟩,
    ⟨235, false, ((mkRat (14349) 62500))⟩,
    ⟨257, false, ((mkRat (421083) 1000000))⟩,
    ⟨457, true, ((mkRat (380053) 1000000))⟩,
    ⟨26, false, ((mkRat (64643) 100000))⟩,
    ⟨36, false, ((mkRat (64101) 100000))⟩,
    ⟨369, true, ((mkRat (188283) 1000000))⟩,
    ⟨467, true, ((mkRat (253283) 1000000))⟩,
    ⟨567, false, ((mkRat (15627) 62500))⟩,
    ⟨25, true, ((mkRat (42041) 200000))⟩,
    ⟨35, true, ((mkRat (9649) 50000))⟩,
    ⟨45, false, ((mkRat (110889) 250000))⟩,
    ⟨145, false, ((mkRat (365493) 1000000))⟩,
    ⟨157, false, ((mkRat (95717) 200000))⟩,
    ⟨235, true, ((mkRat (3133) 31250))⟩,
    ⟨345, false, ((mkRat (369589) 1000000))⟩,
    ⟨67, false, ((mkRat (285163) 500000))⟩,
    ⟨49, false, ((mkRat (514503) 1000000))⟩,
    ⟨239, true, ((mkRat (58559) 500000))⟩,
    ⟨379, true, ((mkRat (67633) 500000))⟩,
    ⟨56, true, ((mkRat (87381) 500000))⟩,
    ⟨367, true, ((mkRat (51313) 200000))⟩,
    ⟨467, false, ((mkRat (20743) 62500))⟩,
    ⟨24, true, ((mkRat (789877) 1000000))⟩,
    ⟨39, true, ((mkRat (234943) 500000))⟩,
    ⟨45, true, ((mkRat (180381) 500000))⟩,
    ⟨47, true, ((mkRat (166763) 200000))⟩,
    ⟨457, false, ((mkRat (462847) 1000000))⟩,
    ⟨67, true, ((mkRat (45091) 100000))⟩,
    ⟨347, true, ((mkRat (160633) 500000))⟩,
    ⟨35, true, ((mkRat (192991) 1000000))⟩,
    ⟨37, false, ((mkRat (620169) 1000000))⟩,
    ⟨137, true, ((mkRat (70701) 200000))⟩,
    ⟨234, true, ((mkRat (178327) 1000000))⟩,
    ⟨37, true, ((mkRat (276323) 1000000))⟩,
    ⟨247, true, ((mkRat (204929) 500000))⟩,
    ⟨246, true, ((mkRat (661) 3125))⟩,
    ⟨346, true, ((mkRat (242581) 1000000))⟩,
    ⟨467, true, ((mkRat (25451) 100000))⟩,
    ⟨49, true, ((mkRat (163981) 500000))⟩,
    ⟨134, true, ((mkRat (357719) 1000000))⟩,
    ⟨25, true, ((mkRat (6631) 31250))⟩,
    ⟨35, true, ((mkRat (202693) 1000000))⟩,
    ⟨56, true, ((mkRat (22209) 125000))⟩,
    ⟨379, true, ((mkRat (17601) 125000))⟩,
    ⟨245, true, ((mkRat (112303) 500000))⟩,
    ⟨135, true, ((mkRat (42371) 250000))⟩,
    ⟨257, true, ((mkRat (54441) 250000))⟩,
    ⟨127, true, ((mkRat (29341) 62500))⟩,
    ⟨579, true, ((mkRat (13023) 100000))⟩,
    ⟨27, true, ((mkRat (177169) 500000))⟩,
    ⟨25, true, ((mkRat (109791) 500000))⟩,
    ⟨356, true, ((mkRat (124329) 1000000))⟩,
    ⟨567, true, ((mkRat (47469) 250000))⟩,
    ⟨134, true, ((mkRat (380443) 1000000))⟩,
    ⟨14, true, ((mkRat (11393) 62500))⟩,
    ⟨24, true, ((mkRat (16099) 20000))⟩,
    ⟨25, false, ((mkRat (187879) 500000))⟩,
    ⟨27, false, ((mkRat (703841) 1000000))⟩,
    ⟨39, true, ((mkRat (479599) 1000000))⟩,
    ⟨45, true, ((mkRat (45459) 125000))⟩,
    ⟨47, true, ((mkRat (33469) 40000))⟩,
    ⟨457, false, ((mkRat (459937) 1000000))⟩,
    ⟨67, true, ((mkRat (115137) 250000))⟩,
    ⟨79, true, ((mkRat (31623) 100000))⟩,
    ⟨234, false, ((mkRat (374567) 1000000))⟩,
    ⟨247, false, ((mkRat (328207) 500000))⟩,
    ⟨347, true, ((mkRat (40851) 125000))⟩,
    ⟨147, true, ((mkRat (53083) 200000))⟩,
    ⟨145, true, ((mkRat (284063) 1000000))⟩,
    ⟨357, true, ((mkRat (193857) 1000000))⟩,
    ⟨13, true, ((mkRat (16099) 20000))⟩,
    ⟨345, true, ((mkRat (299361) 1000000))⟩,
    ⟨359, true, ((mkRat (1209) 6250))⟩,
    ⟨15, true, ((mkRat (335753) 1000000))⟩,
    ⟨35, false, ((mkRat (318897) 1000000))⟩,
    ⟨257, false, ((mkRat (39893) 100000))⟩,
    ⟨457, true, ((mkRat (193737) 500000))⟩,
    ⟨26, false, ((mkRat (644123) 1000000))⟩,
    ⟨36, false, ((mkRat (79629) 125000))⟩,
    ⟨146, true, ((mkRat (97779) 1000000))⟩,
    ⟨467, true, ((mkRat (64169) 250000))⟩,
    ⟨567, false, ((mkRat (247569) 1000000))⟩,
    ⟨15, false, ((mkRat (51659) 100000))⟩,
    ⟨25, true, ((mkRat (222257) 1000000))⟩,
    ⟨45, false, ((mkRat (87227) 200000))⟩,
    ⟨145, false, ((mkRat (365419) 1000000))⟩,
    ⟨157, false, ((mkRat (118713) 250000))⟩,
    ⟨235, true, ((mkRat (101657) 1000000))⟩,
    ⟨345, false, ((mkRat (7261) 20000))⟩,
    ⟨67, false, ((mkRat (566933) 1000000))⟩,
    ⟨49, false, ((mkRat (507379) 1000000))⟩,
    ⟨16, false, ((mkRat (177963) 500000))⟩,
    ⟨56, true, ((mkRat (35601) 200000))⟩,
    ⟨267, true, ((mkRat (82677) 250000))⟩,
    ⟨367, true, ((mkRat (67081) 250000))⟩,
    ⟨467, false, ((mkRat (82603) 250000))⟩,
    ⟨17, true, ((mkRat (152363) 200000))⟩,
    ⟨24, true, ((mkRat (162107) 200000))⟩,
    ⟨39, true, ((mkRat (489133) 1000000))⟩,
    ⟨45, true, ((mkRat (72801) 200000))⟩,
    ⟨47, true, ((mkRat (844479) 1000000))⟩,
    ⟨457, false, ((mkRat (114901) 250000))⟩,
    ⟨67, true, ((mkRat (460881) 1000000))⟩,
    ⟨15, true, ((mkRat (168013) 500000))⟩,
    ⟨37, false, ((mkRat (290639) 500000))⟩,
    ⟨137, true, ((mkRat (74993) 200000))⟩,
    ⟨234, true, ((mkRat (38229) 200000))⟩,
    ⟨37, true, ((mkRat (37079) 125000))⟩,
    ⟨146, true, ((mkRat (99443) 1000000))⟩,
    ⟨247, true, ((mkRat (54269) 125000))⟩,
    ⟨467, true, ((mkRat (262697) 1000000))⟩,
    ⟨25, true, ((mkRat (227323) 1000000))⟩,
    ⟨35, true, ((mkRat (214109) 1000000))⟩,
    ⟨56, true, ((mkRat (91583) 500000))⟩,
    ⟨246, true, ((mkRat (111457) 500000))⟩,
    ⟨379, true, ((mkRat (73809) 500000))⟩,
    ⟨245, true, ((mkRat (233221) 1000000))⟩,
    ⟨135, true, ((mkRat (22001) 125000))⟩,
    ⟨157, true, ((mkRat (17451) 50000))⟩,
    ⟨257, true, ((mkRat (233539) 1000000))⟩,
    ⟨127, true, ((mkRat (131993) 250000))⟩,
    ⟨27, true, ((mkRat (76611) 200000))⟩,
    ⟨15, true, ((mkRat (340653) 1000000))⟩,
    ⟨25, true, ((mkRat (236293) 1000000))⟩,
    ⟨356, true, ((mkRat (127747) 1000000))⟩,
    ⟨567, true, ((mkRat (49733) 250000))⟩,
    ⟨124, true, ((mkRat (57641) 125000))⟩,
    ⟨134, true, ((mkRat (200289) 500000))⟩,
    ⟨12, false, ((mkRat (907049) 1000000))⟩,
    ⟨14, true, ((mkRat (111799) 500000))⟩,
    ⟨24, true, ((mkRat (833519) 1000000))⟩,
    ⟨34, true, ((mkRat (35099) 40000))⟩,
    ⟨45, true, ((mkRat (184583) 500000))⟩,
    ⟨47, true, ((mkRat (21241) 25000))⟩,
    ⟨457, false, ((mkRat (454443) 1000000))⟩,
    ⟨67, true, ((mkRat (237549) 500000))⟩,
    ⟨247, false, ((mkRat (77519) 125000))⟩,
    ⟨347, true, ((mkRat (166809) 500000))⟩,
    ⟨147, true, ((mkRat (67287) 250000))⟩,
    ⟨145, true, ((mkRat (289557) 1000000))⟩,
    ⟨357, true, ((mkRat (50847) 250000))⟩,
    ⟨13, true, ((mkRat (833519) 1000000))⟩,
    ⟨345, true, ((mkRat (316073) 1000000))⟩,
    ⟨15, true, ((mkRat (2897) 8000))⟩,
    ⟨35, false, ((mkRat (296691) 1000000))⟩,
    ⟨457, true, ((mkRat (400791) 1000000))⟩,
    ⟨146, true, ((mkRat (109423) 1000000))⟩,
    ⟨356, false, ((mkRat (162563) 1000000))⟩,
    ⟨467, true, ((mkRat (266637) 1000000))⟩,
    ⟨567, false, ((mkRat (48161) 200000))⟩,
    ⟨25, true, ((mkRat (47769) 200000))⟩,
    ⟨45, false, ((mkRat (211409) 500000))⟩,
    ⟨145, false, ((mkRat (45661) 125000))⟩,
    ⟨235, true, ((mkRat (102957) 1000000))⟩,
    ⟨345, false, ((mkRat (352463) 1000000))⟩,
    ⟨67, false, ((mkRat (139243) 250000))⟩,
    ⟨36, true, ((mkRat (108139) 200000))⟩,
    ⟨56, true, ((mkRat (93091) 500000))⟩,
    ⟨24, true, ((mkRat (52577) 62500))⟩,
    ⟨34, true, ((mkRat (224837) 250000))⟩,
    ⟨45, true, ((mkRat (186091) 500000))⟩,
    ⟨56, false, ((mkRat (118409) 500000))⟩,
    ⟨47, true, ((mkRat (865973) 1000000))⟩,
    ⟨457, false, ((mkRat (451427) 1000000))⟩,
    ⟨145, true, ((mkRat (295423) 1000000))⟩,
    ⟨16, true, ((mkRat (202067) 1000000))⟩,
    ⟨25, true, ((mkRat (30111) 125000))⟩,
    ⟨37, false, ((mkRat (505963) 1000000))⟩,
    ⟨234, true, ((mkRat (56657) 250000))⟩,
    ⟨123, true, ((mkRat (115091) 500000))⟩,
    ⟨245, false, ((mkRat (287781) 1000000))⟩,
    ⟨247, true, ((mkRat (6071) 12500))⟩,
    ⟨457, true, ((mkRat (405199) 1000000))⟩,
    ⟨134, true, ((mkRat (203387) 500000))⟩,
    ⟨15, true, ((mkRat (367559) 1000000))⟩,
    ⟨25, true, ((mkRat (25039) 100000))⟩,
    ⟨245, true, ((mkRat (30561) 125000))⟩,
    ⟨35, true, ((mkRat (232799) 1000000))⟩,
    ⟨135, true, ((mkRat (207833) 1000000))⟩,
    ⟨145, true, ((mkRat (299719) 1000000))⟩,
    ⟨157, true, ((mkRat (411881) 1000000))⟩,
    ⟨145, true, ((mkRat (7889) 25000))⟩,
    ⟨257, true, ((mkRat (129721) 500000))⟩,
    ⟨245, true, ((mkRat (256687) 1000000))⟩,
    ⟨146, true, ((mkRat (57937) 500000))⟩,
    ⟨37, true, ((mkRat (335933) 1000000))⟩,
    ⟨27, false, ((mkRat (260427) 500000))⟩,
    ⟨17, true, ((mkRat (918719) 1000000))⟩,
    ⟨135, false, ((mkRat (60229) 250000))⟩,
    ⟨145, true, ((mkRat (63469) 200000))⟩,
    ⟨12, true, ((mkRat (78493) 100000))⟩,
    ⟨127, true, ((mkRat (156861) 250000))⟩,
    ⟨124, true, ((mkRat (490927) 1000000))⟩,
    ⟨12, true, ((mkRat (796839) 1000000))⟩,
    ⟨23, false, ((mkRat (145813) 1000000))⟩,
    ⟨257, true, ((mkRat (263687) 1000000))⟩,
    ⟨127, true, ((mkRat (674437) 1000000))⟩,
    ⟨147, true, ((mkRat (73051) 250000))⟩,
    ⟨124, true, ((mkRat (560893) 1000000))⟩,
    ⟨24, true, ((mkRat (477921) 500000))⟩,
    ⟨23, true, ((mkRat (10027) 50000))⟩]
theorem bittt_node_rpmmpmmmppEndRecords_eq : bittt_node_rpmmpmmmppEndRecords = bittt_node_rpmmpmmmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmmppEndArea0_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea1_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea2_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea3_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea4_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea5_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea6_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea7_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea8_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea9_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea10_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea11_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea12_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea13_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea14_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea15_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea16_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea17_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea18_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea19_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea20_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea21_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea22_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea23_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea24_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea25_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea26_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea27_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea28_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea29_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea30_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea31_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea32_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea33_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea34_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea35_checked :
    bittt_node_rpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 bittt_node_rpmmpmmmppEndRecords (420,10) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmppEndArea_checked :
    bittt_node_rpmmpmmmppEnd.area.check .bittt bittt_node_rpmmpmmmppEndInput bittt_node_rpmmpmmmppEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmmppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 10)] bittt_node_rpmmpmmmppEndRecords_eq (by decide +kernel) bittt_node_rpmmpmmmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmmppEndArea0_checked, bittt_node_rpmmpmmmppEndArea1_checked, bittt_node_rpmmpmmmppEndArea2_checked, bittt_node_rpmmpmmmppEndArea3_checked, bittt_node_rpmmpmmmppEndArea4_checked, bittt_node_rpmmpmmmppEndArea5_checked, bittt_node_rpmmpmmmppEndArea6_checked, bittt_node_rpmmpmmmppEndArea7_checked, bittt_node_rpmmpmmmppEndArea8_checked, bittt_node_rpmmpmmmppEndArea9_checked, bittt_node_rpmmpmmmppEndArea10_checked, bittt_node_rpmmpmmmppEndArea11_checked, bittt_node_rpmmpmmmppEndArea12_checked, bittt_node_rpmmpmmmppEndArea13_checked, bittt_node_rpmmpmmmppEndArea14_checked, bittt_node_rpmmpmmmppEndArea15_checked, bittt_node_rpmmpmmmppEndArea16_checked, bittt_node_rpmmpmmmppEndArea17_checked, bittt_node_rpmmpmmmppEndArea18_checked, bittt_node_rpmmpmmmppEndArea19_checked, bittt_node_rpmmpmmmppEndArea20_checked, bittt_node_rpmmpmmmppEndArea21_checked, bittt_node_rpmmpmmmppEndArea22_checked, bittt_node_rpmmpmmmppEndArea23_checked, bittt_node_rpmmpmmmppEndArea24_checked, bittt_node_rpmmpmmmppEndArea25_checked, bittt_node_rpmmpmmmppEndArea26_checked, bittt_node_rpmmpmmmppEndArea27_checked, bittt_node_rpmmpmmmppEndArea28_checked, bittt_node_rpmmpmmmppEndArea29_checked, bittt_node_rpmmpmmmppEndArea30_checked, bittt_node_rpmmpmmmppEndArea31_checked, bittt_node_rpmmpmmmppEndArea32_checked, bittt_node_rpmmpmmmppEndArea33_checked, bittt_node_rpmmpmmmppEndArea34_checked, bittt_node_rpmmpmmmppEndArea35_checked]

theorem bittt_node_rpmmpmmmppEnd_checked : bittt_node_rpmmpmmmppEnd.check .bittt bittt_node_rpmmpmmmppEndInput (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmmpmmmppEndSigns_checked bittt_node_rpmmpmmmppEndArea_checked
  rw [← bittt_node_rpmmpmmmppEndRecords_eq]
  decide +kernel

def bittt_node_rpmmpmmmpp : Branch :=
  .area bittt_node_rpmmpmmmppEnd

theorem bittt_node_rpmmpmmmpp_checked : bittt_node_rpmmpmmmpp.check .bittt [((mkRat (347) 500), 1), ((mkRat (347) 500), (mkRat (97361) 100000)), ((mkRat (46903) 500000), (mkRat (10271) 31250)), ((mkRat (602) 3125), (mkRat (40189) 100000)), ((mkRat (77027) 200000), (mkRat (126839) 200000)), ((mkRat (6493) 25000), (mkRat (482817) 1000000)), ((mkRat (92893) 500000), (mkRat (227683) 500000)), ((mkRat (60309) 125000), (mkRat (219843) 250000)), ((mkRat (76861) 100000), 1), ((mkRat (432889) 1000000), (mkRat (173559) 200000)), ((mkRat (242537) 500000), (mkRat (176129) 200000)), ((mkRat (669483) 1000000), 1), ((mkRat (523631) 1000000), (mkRat (86383) 100000)), ((mkRat (174241) 500000), (mkRat (416489) 500000))] (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  change bittt_node_rpmmpmmmppEnd.check .bittt bittt_node_rpmmpmmmppEndInput (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmmpmmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
