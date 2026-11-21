module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpppppm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmpppppmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-212433023509) 1000000000000)),
    .box (0, 3, 8) true ((mkRat (-226237041289) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-263857225663) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-67948259) 500000000)),
    .box (0, 4, 8) false ((mkRat (-361039123) 625000000)),
    .box (0, 4, 9) false ((mkRat (-32320173) 156250000)),
    .box (0, 7, 9) true ((mkRat (-2011611363) 125000000000)),
    .box (0, 8, 9) true ((mkRat (-20177174889) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-51769679291) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-73181156331) 500000000000)),
    .box (1, 3, 8) true ((mkRat (-55763520947) 200000000000)),
    .box (1, 3, 9) true ((mkRat (-4123916121) 100000000000)),
    .box (1, 6, 9) true ((mkRat (22340064999) 500000000000)),
    .box (1, 7, 8) false ((mkRat (52001905783) 1000000000000)),
    .box (2, 4, 8) false ((mkRat (-29742529981) 100000000000)),
    .box (2, 4, 9) false ((mkRat (7415970019) 100000000000)),
    .box (2, 6, 7) false ((mkRat (-25581708337) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-983151223) 100000000000)),
    .box (2, 7, 9) true ((mkRat (-81043292441) 500000000000)),
    .box (2, 8, 9) true ((mkRat (-54900799357) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-25824172249) 250000000000)),
    .box (3, 6, 9) false ((mkRat (58885835637) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-49364454089) 500000000000)),
    .box (4, 6, 9) true ((mkRat (23399320611) 500000000000)),
    .box (6, 7, 9) true ((mkRat (1324965537) 15625000000)),
    .box (6, 8, 9) true ((mkRat (19512637263) 500000000000)),
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), true)⟩ 4 1 true,
    .capacity ⟨(0, 7, 9), [6], 8, ((0, 7, 8), false)⟩ true ((mkRat (58980573783) 125000000000)),
    .capacity ⟨(4, 6, 7), [9], 8, ((6, 7, 8), false)⟩ true ((mkRat (297056688357) 500000000000))],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (171285566353) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (408881) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (418913) 1000000))),
    (.floor (0, 2, 6) true, ((mkRat (139908144827) 1000000000000))),
    (.floor (0, 2, 7) true, ((mkRat (92127765873) 250000000000))),
    (.floor (0, 2, 8) true, ((mkRat (136459653011) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (18990108353) 20000000000))),
    (.floor (0, 3, 7) true, ((mkRat (657681) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (226237041289) 500000000000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (489795379) 2500000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494510630679) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (227615742377) 250000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (388703012001) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (113128004657) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (206533699699) 250000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (6609902753) 10000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (898313) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (171811608489) 250000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (270144141651) 500000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (31483053703) 62500000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (534147975739) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (446017) 500000))),
    (.cap (2, 4, 8) false .box, ((mkRat (11449474953) 15625000000))),
    (.cap (2, 8, 9) true .box, ((mkRat (208241447471) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (400662869321) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (137104351007) 250000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (162983622529) 250000000000)))], #[⟨.relation (.fan (0, 4, 8) 6), [46, 34, 14], ⟨areaIndex (0, 4, 6), false, ((mkRat (90827) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [46, 37, 18], ⟨areaIndex (0, 4, 9), false, ((mkRat (90827) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [10, 2, 12, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (16473) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [20, 23, 19, 25, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (53249) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [29, 2, 22, 4, 46], ⟨areaIndex (1, 2, 4), true, ((mkRat (219599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 2, 21, 8, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (364027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [27, 8, 30, 4, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (280231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [27, 12, 34, 4, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (12379) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 12, 37, 8, 60], ⟨areaIndex (3, 4, 8), true, ((mkRat (67313) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 12, 37, 8, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (278703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 22, 37, 64, 57], ⟨areaIndex (1, 4, 9), true, ((mkRat (109043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 8, 9⟩), [65, 37, 29, 32, 57], ⟨areaIndex (2, 4, 9), true, ((mkRat (20651) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [31, 37, 32, 36, 57], ⟨areaIndex (4, 7, 9), true, ((mkRat (66729) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [31, 16, 33, 11, 43], ⟨areaIndex (4, 7, 8), true, ((mkRat (70889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [31, 17, 71, 9, 45], ⟨areaIndex (3, 7, 9), true, ((mkRat (310929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [33, 62, 20, 38, 58], ⟨areaIndex (1, 7, 8), true, ((mkRat (7137) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 6⟩), [29, 14, 34, 7, 46], ⟨areaIndex (2, 6, 8), true, ((mkRat (85147) 500000))⟩⟩,
    ⟨.relation (.six 0 1 2 4 6 8), [27, 61, 34, 0, 75, 2, 54], ⟨areaIndex (0, 1, 6), true, ((mkRat (128643) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 9), [20, 68, 73, 2, 26, 8, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (343239) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 8 9), [55, 45, 37, 6, 70, 16, 29], ⟨areaIndex (0, 7, 9), false, ((mkRat (235801) 500000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [67, 26, 37, 20, 32, 74, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (197047) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [13, 29, 38, 4, 16, 27, 53], ⟨areaIndex (0, 6, 8), true, ((mkRat (125723) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 1 6 7 8), [38, 63, 74, 27, 23, 28, 54], ⟨areaIndex (1, 6, 7), true, ((mkRat (130443) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 1 7 8 9), [74, 70, 40, 63, 26, 29, 53], ⟨areaIndex (1, 8, 9), true, ((mkRat (116397) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [37, 9, 18, 31, 68, 33, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (169893) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 2 6 7), [5, 72, 13, 29, 6, 34, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (56647) 250000))⟩⟩,
    ⟨.relation (.six 4 8 1 6 7 9), [81, 37, 26, 34, 24, 72, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (12721) 125000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [8, 40, 32, 16, 68, 33, 44], ⟨areaIndex (4, 7, 8), true, ((mkRat (79027) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 71, 8, 26, 2, 83, 78], ⟨areaIndex (1, 3, 4), true, ((mkRat (369957) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [23, 76, 80], ⟨areaIndex (0, 1, 8), true, ((mkRat (173683) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 8)), [29, 4, 46], ⟨areaIndex (0, 2, 8), true, ((mkRat (143389) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [31, 8, 43], ⟨areaIndex (0, 4, 7), true, ((mkRat (366521) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [31, 8, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (738481) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [67, 8, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (91987) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [80, 15, 39], ⟨areaIndex (0, 8, 9), true, ((mkRat (311723) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [37, 69, 82], ⟨areaIndex (1, 4, 8), true, ((mkRat (7961) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 79, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (383047) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [71, 35, 85], ⟨areaIndex (4, 6, 7), true, ((mkRat (164113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 3, true⟩, [43, 33, 16, 92, 1, 48], ⟨areaIndex (1, 3, 8), false, ((mkRat (67303) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [43, 33, 16, 92, 8, 56], ⟨areaIndex (3, 4, 8), false, ((mkRat (270317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 8, false⟩, [46, 34, 80, 66, 89, 29], ⟨areaIndex (2, 6, 8), true, ((mkRat (6327) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 8, false⟩, [46, 34, 80, 66, 92, 95], ⟨areaIndex (3, 6, 8), true, ((mkRat (10681) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 1, 4, true⟩, [46, 37, 93, 68, 2, 94], ⟨areaIndex (1, 4, 9), true, ((mkRat (117897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 37, 93, 68, 91, 31, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (98109) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 4, 7, true⟩, [46, 37, 93, 68, 90, 86], ⟨areaIndex (4, 7, 9), true, ((mkRat (135841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [97, 100, 23, 19, 26, 102, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (16797) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 8, false⟩, [50, 103, 26, 101, 23, 34, 38], ⟨areaIndex (6, 8, 9), true, ((mkRat (15627) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 3, 7, true⟩, [53, 96, 84, 27, 52, 56], ⟨areaIndex (3, 6, 7), false, ((mkRat (309737) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 1, true⟩, [54, 34, 99, 27, 0, 2, 88], ⟨areaIndex (0, 1, 6), true, ((mkRat (15509) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [98, 37, 79, 32, 1, 2, 88], ⟨areaIndex (0, 1, 9), true, ((mkRat (95547) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [98, 37, 79, 32, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (70679) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [98, 37, 79, 32, 87, 94], ⟨areaIndex (1, 4, 9), true, ((mkRat (59209) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [98, 37, 79, 32, 31, 86], ⟨areaIndex (4, 7, 9), true, ((mkRat (14657) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 7, true⟩, [106, 38, 33, 100, 20, 81], ⟨areaIndex (1, 7, 8), true, ((mkRat (123771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 9, true⟩, [106, 38, 33, 100, 77, 24, 26], ⟨areaIndex (1, 8, 9), true, ((mkRat (130567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [23, 107, 80], ⟨areaIndex (0, 1, 8), true, ((mkRat (373813) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 15, 104], ⟨areaIndex (0, 7, 9), true, ((mkRat (40047) 125000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [80, 15, 105], ⟨areaIndex (0, 8, 9), true, ((mkRat (343739) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [111, 110, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (89497) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [37, 110, 113], ⟨areaIndex (1, 4, 8), true, ((mkRat (68397) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [111, 35, 104], ⟨areaIndex (4, 6, 7), true, ((mkRat (186973) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [37, 35, 105], ⟨areaIndex (4, 6, 8), true, ((mkRat (38877) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 90, 4, 91, 42], ⟨areaIndex (0, 2, 7), true, ((mkRat (381723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [29, 2, 118, 4, 46], ⟨areaIndex (1, 2, 4), true, ((mkRat (251537) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 2, 117, 8, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (223449) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [27, 12, 120, 4, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (265883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 8⟩), [29, 90, 86, 4, 46], ⟨areaIndex (2, 4, 7), true, ((mkRat (347971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 118, 37, 123, 98], ⟨areaIndex (1, 4, 9), true, ((mkRat (135703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 6, 8⟩), [31, 38, 33, 119, 106], ⟨areaIndex (4, 7, 8), true, ((mkRat (160327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 6⟩), [29, 80, 120, 89, 46], ⟨areaIndex (2, 6, 8), true, ((mkRat (106789) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [95, 115, 37, 91, 32, 16, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (2763) 12500))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 26, 31, 108, 91, 126, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (177419) 500000))⟩⟩,
    ⟨.relation (.six 2 4 1 6 7 8), [38, 122, 112, 27, 23, 125, 54], ⟨areaIndex (1, 6, 7), true, ((mkRat (135959) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 4 8), [4, 38, 29, 13, 89, 119, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (63773) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 8), [2, 105, 118, 15, 114, 35, 46], ⟨areaIndex (1, 6, 9), true, ((mkRat (23663) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [95, 8, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (506417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [120, 46, 80], ⟨areaIndex (0, 4, 6), false, ((mkRat (97349) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [37, 109, 116], ⟨areaIndex (0, 4, 8), true, ((mkRat (143891) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [37, 46, 116], ⟨areaIndex (0, 4, 9), false, ((mkRat (97349) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [37, 126, 113], ⟨areaIndex (1, 4, 8), true, ((mkRat (35927) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [54, 27, 120], ⟨areaIndex (2, 6, 8), false, ((mkRat (328751) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 129, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (1272) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 1, 3, true⟩, [46, 120, 80, 124, 1, 47, 97], ⟨areaIndex (1, 3, 6), false, ((mkRat (26389) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 4, false⟩, [46, 120, 80, 124, 8, 98], ⟨areaIndex (3, 4, 6), true, ((mkRat (20527) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [46, 120, 80, 124, 91, 31, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (213733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 8, false⟩, [46, 120, 80, 124, 134, 140], ⟨areaIndex (3, 6, 8), true, ((mkRat (50519) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 37, 116, 109, 91, 31, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (25983) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [46, 37, 116, 109, 134, 140], ⟨areaIndex (3, 8, 9), true, ((mkRat (22637) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 2, false⟩, [48, 143, 131, 19, 0, 3, 121], ⟨areaIndex (0, 2, 6), true, ((mkRat (160143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [97, 144, 23, 19, 26, 145, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (68797) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 8, false⟩, [50, 111, 26, 126, 23, 120, 38], ⟨areaIndex (6, 8, 9), true, ((mkRat (130527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 3, 7, true⟩, [53, 119, 132, 27, 52, 56], ⟨areaIndex (3, 6, 7), false, ((mkRat (605781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 1, true⟩, [54, 120, 128, 27, 0, 2, 114], ⟨areaIndex (0, 1, 6), true, ((mkRat (161867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [98, 37, 146, 32, 1, 2, 114], ⟨areaIndex (0, 1, 9), true, ((mkRat (195643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [98, 37, 146, 32, 8, 136], ⟨areaIndex (0, 4, 9), true, ((mkRat (57419) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [98, 37, 146, 32, 123, 138], ⟨areaIndex (1, 4, 9), true, ((mkRat (138677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [98, 37, 146, 32, 31, 127], ⟨areaIndex (4, 7, 9), true, ((mkRat (146961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [150, 38, 33, 144, 141, 48], ⟨areaIndex (1, 3, 8), false, ((mkRat (663007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 9, true⟩, [150, 38, 33, 144, 130, 133, 26], ⟨areaIndex (1, 8, 9), true, ((mkRat (133451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 4, false⟩, [150, 38, 33, 144, 142, 56], ⟨areaIndex (3, 4, 8), false, ((mkRat (539529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 4, 7, true⟩, [150, 38, 33, 144, 31, 119], ⟨areaIndex (4, 7, 8), true, ((mkRat (163951) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [23, 151, 80], ⟨areaIndex (0, 1, 8), true, ((mkRat (38059) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [155, 153, 115], ⟨areaIndex (0, 4, 7), true, ((mkRat (11788) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [37, 153, 116], ⟨areaIndex (0, 4, 8), true, ((mkRat (361917) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [13, 15, 148], ⟨areaIndex (0, 7, 9), true, ((mkRat (161797) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [80, 15, 149], ⟨areaIndex (0, 8, 9), true, ((mkRat (1397) 4000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [155, 154, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (189319) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [37, 154, 157], ⟨areaIndex (1, 4, 8), true, ((mkRat (45641) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [32, 146, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (41237) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [155, 35, 148], ⟨areaIndex (4, 6, 7), true, ((mkRat (75511) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [37, 35, 149], ⟨areaIndex (4, 6, 8), true, ((mkRat (316527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 161, 4, 91, 42], ⟨areaIndex (0, 2, 7), true, ((mkRat (191867) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 2, 165, 8, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (468563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [27, 162, 169, 4, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (13641) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 162, 37, 8, 158], ⟨areaIndex (0, 4, 9), true, ((mkRat (288437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 166, 37, 171, 158], ⟨areaIndex (1, 4, 9), true, ((mkRat (28741) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [31, 37, 32, 159, 158], ⟨areaIndex (4, 7, 9), true, ((mkRat (147887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 8⟩), [139, 135, 27, 80, 169], ⟨areaIndex (0, 2, 6), false, ((mkRat (73499) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 6, 8⟩), [31, 38, 33, 168, 150], ⟨areaIndex (4, 7, 8), true, ((mkRat (82253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 6⟩), [29, 80, 169, 89, 46], ⟨areaIndex (2, 6, 8), true, ((mkRat (215491) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [167, 163, 37, 91, 32, 16, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (116443) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 26, 31, 152, 91, 174, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (45607) 125000))⟩⟩,
    ⟨.relation (.six 4 8 0 2 6 7), [147, 177, 13, 29, 170, 169, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (128519) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 8), [2, 149, 166, 15, 160, 35, 46], ⟨areaIndex (1, 6, 9), true, ((mkRat (98641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 176, 135], ⟨areaIndex (0, 2, 4), false, ((mkRat (663891) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [167, 8, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (26787) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 8, 137], ⟨areaIndex (0, 3, 9), true, ((mkRat (653109) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [169, 46, 80], ⟨areaIndex (0, 4, 6), false, ((mkRat (76777) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [37, 173, 164], ⟨areaIndex (0, 4, 8), true, ((mkRat (730687) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [37, 46, 164], ⟨areaIndex (0, 4, 9), false, ((mkRat (76777) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [37, 174, 157], ⟨areaIndex (1, 4, 8), true, ((mkRat (92539) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [54, 27, 169], ⟨areaIndex (2, 6, 8), false, ((mkRat (8081) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 179, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (209443) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [175, 35, 148], ⟨areaIndex (4, 6, 7), true, ((mkRat (378481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 1, 3, true⟩, [46, 169, 80, 172, 1, 47, 156], ⟨areaIndex (1, 3, 6), false, ((mkRat (50403) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 4, false⟩, [46, 169, 80, 172, 8, 158], ⟨areaIndex (3, 4, 6), true, ((mkRat (113089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 8, false⟩, [46, 169, 80, 172, 184, 191], ⟨areaIndex (3, 6, 8), true, ((mkRat (269011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 37, 164, 173, 91, 31, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (419737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [46, 37, 164, 173, 184, 191], ⟨areaIndex (3, 8, 9), true, ((mkRat (118697) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [156, 195, 23, 19, 26, 196, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (138831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 8, false⟩, [50, 175, 26, 174, 23, 169, 38], ⟨areaIndex (6, 8, 9), true, ((mkRat (5259) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 3, 7, true⟩, [53, 192, 181, 27, 52, 56], ⟨areaIndex (3, 6, 7), false, ((mkRat (302211) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 1, true⟩, [54, 169, 178, 27, 0, 2, 160], ⟨areaIndex (0, 1, 6), true, ((mkRat (40829) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [158, 37, 197, 32, 1, 2, 160], ⟨areaIndex (0, 1, 9), true, ((mkRat (197021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [158, 37, 197, 32, 8, 187], ⟨areaIndex (0, 4, 9), true, ((mkRat (289619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [158, 37, 197, 32, 171, 189], ⟨areaIndex (1, 4, 9), true, ((mkRat (36143) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [158, 37, 197, 32, 31, 177], ⟨areaIndex (4, 7, 9), true, ((mkRat (73991) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [200, 38, 33, 195, 193, 48], ⟨areaIndex (1, 3, 8), false, ((mkRat (13213) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 9, true⟩, [200, 38, 33, 195, 180, 182, 26], ⟨areaIndex (1, 8, 9), true, ((mkRat (135697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 4, false⟩, [200, 38, 33, 195, 194, 56], ⟨areaIndex (3, 4, 8), false, ((mkRat (134333) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 4, 7, true⟩, [200, 38, 33, 195, 31, 192], ⟨areaIndex (4, 7, 8), true, ((mkRat (82509) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [23, 201, 80], ⟨areaIndex (0, 1, 8), true, ((mkRat (382039) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [37, 203, 164], ⟨areaIndex (0, 4, 8), true, ((mkRat (731869) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [80, 15, 199], ⟨areaIndex (0, 8, 9), true, ((mkRat (175099) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [37, 204, 207], ⟨areaIndex (1, 4, 8), true, ((mkRat (373269) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [32, 197, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (211697) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 195, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (455011) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [205, 35, 198], ⟨areaIndex (4, 6, 7), true, ((mkRat (379813) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [37, 35, 199], ⟨areaIndex (4, 6, 8), true, ((mkRat (12699) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 211, 4, 184, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (295739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [214, 2, 213, 8, 46], ⟨areaIndex (1, 3, 4), true, ((mkRat (476673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [29, 8, 208, 183, 46], ⟨areaIndex (2, 3, 4), true, ((mkRat (45729) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [27, 211, 217, 4, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (137191) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 211, 37, 8, 208], ⟨areaIndex (0, 4, 9), true, ((mkRat (291007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 213, 37, 219, 208], ⟨areaIndex (1, 4, 9), true, ((mkRat (29421) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [31, 37, 32, 209, 208], ⟨areaIndex (4, 7, 9), true, ((mkRat (37169) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 8⟩), [190, 186, 27, 80, 217], ⟨areaIndex (0, 2, 6), false, ((mkRat (88507) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 6, 8⟩), [31, 38, 33, 216, 200], ⟨areaIndex (4, 7, 8), true, ((mkRat (165223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 6⟩), [29, 80, 217, 218, 46], ⟨areaIndex (2, 6, 8), true, ((mkRat (219263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [32, 212, 37, 185, 188], ⟨areaIndex (3, 8, 9), true, ((mkRat (243061) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 26, 31, 202, 91, 223, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (368687) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [3, 216, 220, 13, 4, 215, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (6571) 25000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 8), [2, 199, 213, 15, 210, 35, 46], ⟨areaIndex (1, 6, 9), true, ((mkRat (99827) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 225, 186], ⟨areaIndex (0, 2, 4), false, ((mkRat (644913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [214, 8, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (136691) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 8, 188], ⟨areaIndex (0, 3, 9), true, ((mkRat (32931) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [217, 46, 80], ⟨areaIndex (0, 4, 6), false, ((mkRat (382937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [37, 222, 212], ⟨areaIndex (0, 4, 8), true, ((mkRat (146841) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [37, 46, 212], ⟨areaIndex (0, 4, 9), false, ((mkRat (382937) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [37, 223, 207], ⟨areaIndex (1, 4, 8), true, ((mkRat (187901) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [54, 27, 217], ⟨areaIndex (2, 6, 8), false, ((mkRat (80573) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 228, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (429061) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 228, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (429061) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [224, 35, 198], ⟨areaIndex (4, 6, 7), true, ((mkRat (380507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 1, 3, true⟩, [46, 217, 80, 221, 1, 47, 206], ⟨areaIndex (1, 3, 6), false, ((mkRat (249737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 4, false⟩, [46, 217, 80, 221, 8, 208], ⟨areaIndex (3, 4, 6), true, ((mkRat (14477) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 8, false⟩, [46, 217, 80, 221, 233, 240], ⟨areaIndex (3, 6, 8), true, ((mkRat (275411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [46, 37, 212, 222, 233, 240], ⟨areaIndex (3, 8, 9), true, ((mkRat (243429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [206, 245, 23, 19, 26, 241, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (140307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 8, false⟩, [50, 224, 26, 223, 23, 217, 38], ⟨areaIndex (6, 8, 9), true, ((mkRat (65819) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 3, 7, true⟩, [53, 242, 230, 27, 52, 56], ⟨areaIndex (3, 6, 7), false, ((mkRat (120763) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 1, true⟩, [54, 217, 227, 27, 0, 2, 210], ⟨areaIndex (0, 1, 6), true, ((mkRat (163601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [208, 37, 246, 32, 8, 236], ⟨areaIndex (0, 4, 9), true, ((mkRat (72853) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [208, 37, 246, 32, 219, 238], ⟨areaIndex (1, 4, 9), true, ((mkRat (18443) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [208, 37, 246, 32, 31, 226], ⟨areaIndex (4, 7, 9), true, ((mkRat (18589) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [249, 38, 33, 245, 243, 48], ⟨areaIndex (1, 3, 8), false, ((mkRat (660061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 9, true⟩, [249, 38, 33, 245, 229, 231, 26], ⟨areaIndex (1, 8, 9), true, ((mkRat (2133) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 4, false⟩, [249, 38, 33, 245, 244, 56], ⟨areaIndex (3, 4, 8), false, ((mkRat (536647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 6, false⟩, [249, 38, 33, 245, 249], ⟨areaIndex (3, 6, 8), false, ((mkRat (83563) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 4, 7, true⟩, [249, 38, 33, 245, 31, 242], ⟨areaIndex (4, 7, 8), true, ((mkRat (20687) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [23, 250, 80], ⟨areaIndex (0, 1, 8), true, ((mkRat (95581) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [37, 251, 212], ⟨areaIndex (0, 4, 8), true, ((mkRat (73461) 100000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [80, 15, 248], ⟨areaIndex (0, 8, 9), true, ((mkRat (350361) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [37, 252, 255], ⟨areaIndex (1, 4, 8), true, ((mkRat (11783) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [32, 246, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (429429) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 245, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (461411) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [253, 35, 247], ⟨areaIndex (4, 6, 7), true, ((mkRat (382019) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [37, 35, 248], ⟨areaIndex (4, 6, 8), true, ((mkRat (158819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 260, 4, 233, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (150333) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [263, 2, 262, 8, 46], ⟨areaIndex (1, 3, 4), true, ((mkRat (96341) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [29, 8, 256, 232, 46], ⟨areaIndex (2, 3, 4), true, ((mkRat (37871) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [27, 260, 266, 4, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (274823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 260, 37, 8, 256], ⟨areaIndex (0, 4, 9), true, ((mkRat (145927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 262, 37, 268, 256], ⟨areaIndex (1, 4, 9), true, ((mkRat (148821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [31, 37, 32, 258, 256], ⟨areaIndex (4, 7, 9), true, ((mkRat (148949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 8⟩), [239, 235, 27, 80, 266], ⟨areaIndex (0, 2, 6), false, ((mkRat (175869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 6⟩), [29, 80, 266, 267, 46], ⟨areaIndex (2, 6, 8), true, ((mkRat (6913) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 7⟩), [263, 38, 33, 266, 257], ⟨areaIndex (4, 7, 8), true, ((mkRat (166287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [32, 261, 37, 234, 237], ⟨areaIndex (3, 8, 9), true, ((mkRat (3063) 12500))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 277, 262, 234, 259, 32, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (46403) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [3, 265, 269, 13, 4, 264, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (266969) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 8), [2, 248, 262, 15, 259, 35, 46], ⟨areaIndex (1, 6, 9), true, ((mkRat (6269) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 232, 8], ⟨areaIndex (2, 3, 4), true, ((mkRat (49699) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 274, 235], ⟨areaIndex (0, 2, 4), false, ((mkRat (25667) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [263, 8, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (552799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 8, 237], ⟨areaIndex (0, 3, 9), true, ((mkRat (41223) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [266, 46, 80], ⟨areaIndex (0, 4, 6), false, ((mkRat (191387) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [37, 271, 261], ⟨areaIndex (0, 4, 8), true, ((mkRat (147043) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [37, 46, 261], ⟨areaIndex (0, 4, 9), false, ((mkRat (191387) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [37, 272, 255], ⟨areaIndex (1, 4, 8), true, ((mkRat (378333) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [54, 27, 266], ⟨areaIndex (2, 6, 8), false, ((mkRat (322129) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 277, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (1347) 3125))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 277, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (1347) 3125))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [273, 35, 247], ⟨areaIndex (4, 6, 7), true, ((mkRat (23891) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 1, 3, true⟩, [46, 266, 80, 270, 1, 47, 254], ⟨areaIndex (1, 3, 6), false, ((mkRat (24933) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 4, false⟩, [46, 266, 80, 270, 8, 256], ⟨areaIndex (3, 4, 6), true, ((mkRat (116427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 8, false⟩, [46, 266, 80, 270, 283, 290], ⟨areaIndex (3, 6, 8), true, ((mkRat (13907) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [254, 295, 23, 19, 26, 291, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (35157) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 8, false⟩, [50, 273, 26, 272, 23, 266, 38], ⟨areaIndex (6, 8, 9), true, ((mkRat (131667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 3, 7, true⟩, [53, 292, 279, 27, 52, 56], ⟨areaIndex (3, 6, 7), false, ((mkRat (150823) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 1, true⟩, [54, 266, 275, 27, 0, 2, 259], ⟨areaIndex (0, 1, 6), true, ((mkRat (81827) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [256, 37, 277, 32, 8, 286], ⟨areaIndex (0, 4, 9), true, ((mkRat (291959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [256, 37, 277, 32, 268, 288], ⟨areaIndex (1, 4, 9), true, ((mkRat (149043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [256, 37, 277, 32, 31, 276], ⟨areaIndex (4, 7, 9), true, ((mkRat (74543) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [298, 38, 33, 295, 293, 48], ⟨areaIndex (1, 3, 8), false, ((mkRat (659791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 9, true⟩, [298, 38, 33, 295, 278, 280, 26], ⟨areaIndex (1, 8, 9), true, ((mkRat (27403) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 4, false⟩, [298, 38, 33, 295, 294, 56], ⟨areaIndex (3, 4, 8), false, ((mkRat (536323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 6, false⟩, [298, 38, 33, 295, 298], ⟨areaIndex (3, 6, 8), false, ((mkRat (104323) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [23, 299, 80], ⟨areaIndex (0, 1, 8), true, ((mkRat (382377) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [37, 300, 261], ⟨areaIndex (0, 4, 8), true, ((mkRat (18383) 25000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [80, 15, 297], ⟨areaIndex (0, 8, 9), true, ((mkRat (35039) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [37, 301, 304], ⟨areaIndex (1, 4, 8), true, ((mkRat (189529) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 295, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (23207) 50000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [302, 35, 296], ⟨areaIndex (4, 6, 7), true, ((mkRat (191357) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [37, 35, 297], ⟨areaIndex (4, 6, 8), true, ((mkRat (317667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 308, 4, 283, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (303289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [290, 2, 310, 8, 46], ⟨areaIndex (1, 3, 4), true, ((mkRat (484187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [27, 308, 313, 4, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (27493) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 308, 37, 8, 305], ⟨areaIndex (0, 4, 9), true, ((mkRat (292153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 310, 37, 315, 305], ⟨areaIndex (1, 4, 9), true, ((mkRat (149689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [31, 37, 32, 276, 305], ⟨areaIndex (4, 7, 9), true, ((mkRat (18647) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 8⟩), [289, 285, 27, 80, 313], ⟨areaIndex (0, 2, 6), false, ((mkRat (21959) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 6⟩), [29, 80, 313, 314, 46], ⟨areaIndex (2, 6, 8), true, ((mkRat (44447) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 7⟩), [290, 38, 33, 313, 306], ⟨areaIndex (4, 7, 8), true, ((mkRat (8343) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [32, 309, 37, 284, 287], ⟨areaIndex (3, 8, 9), true, ((mkRat (122691) 500000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 323, 310, 284, 307, 32, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (373299) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [3, 312, 281, 13, 4, 311, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (134983) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 8), [2, 297, 310, 15, 307, 35, 46], ⟨areaIndex (1, 6, 9), true, ((mkRat (50269) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 282, 8], ⟨areaIndex (2, 3, 4), true, ((mkRat (40083) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 320, 285], ⟨areaIndex (0, 2, 4), false, ((mkRat (320559) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [290, 8, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (55441) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 8, 287], ⟨areaIndex (0, 3, 9), true, ((mkRat (659731) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [313, 46, 80], ⟨areaIndex (0, 4, 6), false, ((mkRat (76549) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [37, 317, 309], ⟨areaIndex (0, 4, 8), true, ((mkRat (735543) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [37, 46, 309], ⟨areaIndex (0, 4, 9), false, ((mkRat (76549) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [37, 318, 304], ⟨areaIndex (1, 4, 8), true, ((mkRat (47463) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [54, 27, 313], ⟨areaIndex (2, 6, 8), false, ((mkRat (3221) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 323, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (215691) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 323, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (215691) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [319, 35, 296], ⟨areaIndex (4, 6, 7), true, ((mkRat (95701) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 1, 3, true⟩, [46, 313, 80, 316, 1, 47, 303], ⟨areaIndex (1, 3, 6), false, ((mkRat (249203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 4, false⟩, [46, 313, 80, 316, 8, 305], ⟨areaIndex (3, 4, 6), true, ((mkRat (116629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 8, false⟩, [46, 313, 80, 316, 329, 336], ⟨areaIndex (3, 6, 8), true, ((mkRat (278831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [303, 341, 23, 19, 26, 337, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (17587) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 8, false⟩, [50, 319, 26, 318, 23, 313, 38], ⟨areaIndex (6, 8, 9), true, ((mkRat (16459) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 3, 7, true⟩, [53, 338, 325, 27, 52, 56], ⟨areaIndex (3, 6, 7), false, ((mkRat (75391) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 1, true⟩, [54, 313, 321, 27, 0, 2, 307], ⟨areaIndex (0, 1, 6), true, ((mkRat (10229) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [305, 37, 323, 32, 8, 332], ⟨areaIndex (0, 4, 9), true, ((mkRat (9131) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [305, 37, 323, 32, 315, 334], ⟨areaIndex (1, 4, 9), true, ((mkRat (149801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [305, 37, 323, 32, 31, 322], ⟨areaIndex (4, 7, 9), true, ((mkRat (5971) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [344, 38, 33, 341, 339, 48], ⟨areaIndex (1, 3, 8), false, ((mkRat (659707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 9, true⟩, [344, 38, 33, 341, 324, 326, 26], ⟨areaIndex (1, 8, 9), true, ((mkRat (137383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 4, false⟩, [344, 38, 33, 341, 340, 56], ⟨areaIndex (3, 4, 8), false, ((mkRat (26811) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 6, false⟩, [344, 38, 33, 341, 344], ⟨areaIndex (3, 6, 8), false, ((mkRat (52141) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [23, 345, 80], ⟨areaIndex (0, 1, 8), true, ((mkRat (382387) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [37, 346, 309], ⟨areaIndex (0, 4, 8), true, ((mkRat (367791) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [80, 15, 343], ⟨areaIndex (0, 8, 9), true, ((mkRat (70079) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [37, 347, 350], ⟨areaIndex (1, 4, 8), true, ((mkRat (47523) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 341, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (464831) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [348, 35, 342], ⟨areaIndex (4, 6, 7), true, ((mkRat (382971) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [37, 35, 343], ⟨areaIndex (4, 6, 8), true, ((mkRat (39709) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 354, 4, 329, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (75999) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [336, 2, 356, 8, 46], ⟨areaIndex (1, 3, 4), true, ((mkRat (6069) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [27, 354, 359, 4, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (137483) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 354, 37, 8, 351], ⟨areaIndex (0, 4, 9), true, ((mkRat (58451) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 356, 37, 361, 351], ⟨areaIndex (1, 4, 9), true, ((mkRat (2346) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [31, 37, 32, 322, 351], ⟨areaIndex (4, 7, 9), true, ((mkRat (18663) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 8⟩), [335, 331, 27, 80, 359], ⟨areaIndex (0, 2, 6), false, ((mkRat (14051) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 6⟩), [29, 80, 359, 360, 46], ⟨areaIndex (2, 6, 8), true, ((mkRat (222509) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 7⟩), [336, 38, 33, 359, 352], ⟨areaIndex (4, 7, 8), true, ((mkRat (167003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [32, 355, 37, 330, 333], ⟨areaIndex (3, 8, 9), true, ((mkRat (122721) 500000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 369, 356, 330, 353, 32, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (374281) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [3, 358, 327, 13, 4, 357, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (270587) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 8), [2, 343, 356, 15, 353, 35, 46], ⟨areaIndex (1, 6, 9), true, ((mkRat (100667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 328, 8], ⟨areaIndex (2, 3, 4), true, ((mkRat (401387) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 366, 331], ⟨areaIndex (0, 2, 4), false, ((mkRat (32051) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [336, 8, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (8668) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 8, 333], ⟨areaIndex (0, 3, 9), true, ((mkRat (8247) 12500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [359, 46, 80], ⟨areaIndex (0, 4, 6), false, ((mkRat (19137) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [37, 363, 355], ⟨areaIndex (0, 4, 8), true, ((mkRat (14713) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [37, 46, 355], ⟨areaIndex (0, 4, 9), false, ((mkRat (19137) 50000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [37, 364, 350], ⟨areaIndex (1, 4, 8), true, ((mkRat (380527) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [54, 27, 359], ⟨areaIndex (2, 6, 8), false, ((mkRat (64419) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 369, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (215721) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 369, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (215721) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [365, 35, 342], ⟨areaIndex (4, 6, 7), true, ((mkRat (383) 1000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 1, 3, true⟩, [46, 359, 80, 362, 1, 47, 349], ⟨areaIndex (1, 3, 6), false, ((mkRat (15573) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 4, false⟩, [46, 359, 80, 362, 8, 351], ⟨areaIndex (3, 4, 6), true, ((mkRat (58343) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 8, false⟩, [46, 359, 80, 362, 375, 382], ⟨areaIndex (3, 6, 8), true, ((mkRat (11159) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [349, 387, 23, 19, 26, 383, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (14071) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 3, 7, true⟩, [53, 384, 371, 27, 52, 56], ⟨areaIndex (3, 6, 7), false, ((mkRat (603069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 1, true⟩, [54, 359, 367, 27, 0, 2, 353], ⟨areaIndex (0, 1, 6), true, ((mkRat (81833) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [351, 37, 369, 32, 8, 378], ⟨areaIndex (0, 4, 9), true, ((mkRat (292267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [351, 37, 369, 32, 361, 380], ⟨areaIndex (1, 4, 9), true, ((mkRat (150203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [351, 37, 369, 32, 31, 368], ⟨areaIndex (4, 7, 9), true, ((mkRat (149329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [389, 38, 33, 387, 385, 48], ⟨areaIndex (1, 3, 8), false, ((mkRat (329839) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 9, true⟩, [389, 38, 33, 387, 370, 372, 26], ⟨areaIndex (1, 8, 9), true, ((mkRat (137559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 4, false⟩, [389, 38, 33, 387, 386, 56], ⟨areaIndex (3, 4, 8), false, ((mkRat (107237) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 6, false⟩, [389, 38, 33, 387, 389], ⟨areaIndex (3, 6, 8), false, ((mkRat (417069) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [23, 390, 80], ⟨areaIndex (0, 1, 8), true, ((mkRat (382389) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [37, 391, 355], ⟨areaIndex (0, 4, 8), true, ((mkRat (367831) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [37, 392, 395], ⟨areaIndex (1, 4, 8), true, ((mkRat (190381) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 387, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (18599) 40000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [393, 35, 388], ⟨areaIndex (4, 6, 7), true, ((mkRat (383039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 399, 4, 375, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (76037) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [382, 2, 400, 8, 46], ⟨areaIndex (1, 3, 4), true, ((mkRat (486191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [27, 399, 359, 4, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (8593) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [359, 8, 396, 377, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (58351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 399, 37, 8, 396], ⟨areaIndex (0, 4, 9), true, ((mkRat (4567) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 400, 37, 404, 396], ⟨areaIndex (1, 4, 9), true, ((mkRat (15037) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [31, 37, 32, 368, 396], ⟨areaIndex (4, 7, 9), true, ((mkRat (74669) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 8⟩), [381, 377, 27, 80, 359], ⟨areaIndex (0, 2, 6), false, ((mkRat (351263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 6⟩), [29, 80, 359, 403, 46], ⟨areaIndex (2, 6, 8), true, ((mkRat (222567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 7⟩), [382, 38, 33, 359, 397], ⟨areaIndex (4, 7, 8), true, ((mkRat (522) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [32, 355, 37, 376, 379], ⟨areaIndex (3, 8, 9), true, ((mkRat (61363) 250000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 413, 400, 376, 398, 32, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (187379) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [3, 402, 373, 13, 4, 401, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (270707) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 8), [2, 343, 400, 15, 398, 35, 46], ⟨areaIndex (1, 6, 9), true, ((mkRat (25183) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 374, 8], ⟨areaIndex (2, 3, 4), true, ((mkRat (80297) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 410, 377], ⟨areaIndex (0, 2, 4), false, ((mkRat (641003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [382, 8, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (138703) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 8, 379], ⟨areaIndex (0, 3, 9), true, ((mkRat (131953) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [37, 407, 355], ⟨areaIndex (0, 4, 8), true, ((mkRat (735683) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [37, 408, 395], ⟨areaIndex (1, 4, 8), true, ((mkRat (380929) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 413, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (107863) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 413, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (107863) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [409, 35, 388], ⟨areaIndex (4, 6, 7), true, ((mkRat (47881) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 8, false⟩, [46, 359, 80, 405, 419, 423], ⟨areaIndex (3, 6, 8), true, ((mkRat (279) 1000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [394, 426, 23, 19, 26, 424, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (70357) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 3, 7, true⟩, [53, 425, 415, 27, 52, 56], ⟨areaIndex (3, 6, 7), false, ((mkRat (301527) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 4, true⟩, [54, 359, 411, 27, 4, 421], ⟨areaIndex (0, 4, 6), true, ((mkRat (274979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [396, 37, 413, 32, 8, 421], ⟨areaIndex (0, 4, 9), true, ((mkRat (292291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [396, 37, 413, 32, 404, 422], ⟨areaIndex (1, 4, 9), true, ((mkRat (150399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [396, 37, 413, 32, 31, 412], ⟨areaIndex (4, 7, 9), true, ((mkRat (29869) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 9, true⟩, [428, 38, 33, 426, 414, 416, 26], ⟨areaIndex (1, 8, 9), true, ((mkRat (137643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 4, false⟩, [428, 38, 33, 426, 406, 56], ⟨areaIndex (3, 4, 8), false, ((mkRat (33511) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 6, false⟩, [428, 38, 33, 426, 428], ⟨areaIndex (3, 6, 8), false, ((mkRat (208527) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [37, 430, 355], ⟨areaIndex (0, 4, 8), true, ((mkRat (367843) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [37, 431, 433], ⟨areaIndex (1, 4, 8), true, ((mkRat (190521) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 426, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (93) 200))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [432, 35, 427], ⟨areaIndex (4, 6, 7), true, ((mkRat (383059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [423, 2, 437, 8, 46], ⟨areaIndex (1, 3, 4), true, ((mkRat (243257) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [359, 8, 434, 377, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (58353) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 436, 37, 8, 434], ⟨areaIndex (0, 4, 9), true, ((mkRat (292297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 437, 37, 440, 434], ⟨areaIndex (1, 4, 9), true, ((mkRat (75239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [31, 37, 32, 412, 434], ⟨areaIndex (4, 7, 9), true, ((mkRat (149347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 7⟩), [423, 38, 33, 359, 435], ⟨areaIndex (4, 7, 8), true, ((mkRat (167049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [32, 355, 37, 420, 379], ⟨areaIndex (3, 8, 9), true, ((mkRat (245453) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 446, 437, 420, 398, 32, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (46873) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [3, 439, 417, 13, 4, 438, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (270729) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 8), [2, 343, 437, 15, 398, 35, 46], ⟨areaIndex (1, 6, 9), true, ((mkRat (100763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 418, 8], ⟨areaIndex (2, 3, 4), true, ((mkRat (200751) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [423, 8, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (277411) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [33, 451, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (370411) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [37, 442, 355], ⟨areaIndex (0, 4, 8), true, ((mkRat (183923) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [37, 443, 433], ⟨areaIndex (1, 4, 8), true, ((mkRat (381121) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 446, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (431453) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 446, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (431453) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [444, 35, 427], ⟨areaIndex (4, 6, 7), true, ((mkRat (383061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 8, false⟩, [46, 359, 80, 429, 451, 455], ⟨areaIndex (3, 6, 8), true, ((mkRat (69751) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 2, 7, true⟩, [53, 457, 448, 27, 53], ⟨areaIndex (2, 6, 7), false, ((mkRat (415973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 3, 7, true⟩, [53, 457, 448, 27, 52, 56], ⟨areaIndex (3, 6, 7), false, ((mkRat (603051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [434, 37, 446, 32, 8, 453], ⟨areaIndex (0, 4, 9), true, ((mkRat (146149) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [434, 37, 446, 32, 440, 454], ⟨areaIndex (1, 4, 9), true, ((mkRat (150491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [434, 37, 446, 32, 31, 445], ⟨areaIndex (4, 7, 9), true, ((mkRat (149349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 9, true⟩, [460, 38, 33, 458, 447, 449, 26], ⟨areaIndex (1, 8, 9), true, ((mkRat (137683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 4, false⟩, [460, 38, 33, 458, 441, 56], ⟨areaIndex (3, 4, 8), false, ((mkRat (268087) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 6, false⟩, [460, 38, 33, 458, 460], ⟨areaIndex (3, 6, 8), false, ((mkRat (417051) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [37, 461, 355], ⟨areaIndex (0, 4, 8), true, ((mkRat (735693) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [37, 462, 464], ⟨areaIndex (1, 4, 8), true, ((mkRat (190587) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 458, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (116251) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [463, 35, 427], ⟨areaIndex (4, 6, 7), true, ((mkRat (383063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 467, 4, 451, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (304181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [455, 2, 468, 8, 46], ⟨areaIndex (1, 3, 4), true, ((mkRat (243333) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 467, 37, 8, 465], ⟨areaIndex (0, 4, 9), true, ((mkRat (292299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [32, 468, 37, 472, 465], ⟨areaIndex (1, 4, 9), true, ((mkRat (150527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [29, 355, 37, 471, 46], ⟨areaIndex (2, 8, 9), true, ((mkRat (164297) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 7⟩), [455, 38, 33, 359, 466], ⟨areaIndex (4, 7, 8), true, ((mkRat (3341) 20000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [469, 4, 13, 450, 452, 27, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (337467) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 446, 468, 420, 398, 32, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (375089) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [3, 470, 450, 13, 4, 469, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (270733) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 8), [2, 343, 468, 15, 398, 35, 46], ⟨areaIndex (1, 6, 9), true, ((mkRat (50389) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [472, 42, 41], ⟨areaIndex (0, 1, 3), false, ((mkRat (349137) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [459, 410, 13], ⟨areaIndex (0, 2, 7), false, ((mkRat (168559) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [37, 473, 355], ⟨areaIndex (0, 4, 8), true, ((mkRat (367847) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [463, 474, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (98219) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [37, 474, 464], ⟨areaIndex (1, 4, 8), true, ((mkRat (38121) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 3, 7, true⟩, [53, 470, 479, 27, 52, 56], ⟨areaIndex (3, 6, 7), false, ((mkRat (12061) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 9, true⟩, [486, 38, 33, 458, 478, 480, 26], ⟨areaIndex (1, 8, 9), true, ((mkRat (68851) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 482 (0, 2, 7) true, [((mkRat (168559) 250000), []), (-1, [1, 9])]⟩,
    ⟨.endpoint 418 (0, 2, 4) true, [((mkRat (641003) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 481 (0, 1, 3) false, [((mkRat (349137) 500000), []), (-1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 31 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 472 (1, 3, 4) true, [((mkRat (256667) 500000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 484 (1, 4, 7) false, [((mkRat (-98219) 250000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 469 (3, 6, 7) false, [((mkRat (-116251) 250000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 470 (4, 6, 7) true, [((mkRat (-383063) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 390 (0, 1, 6) false, [((mkRat (-81833) 500000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 476 (4, 7, 8) false, [((mkRat (-3341) 20000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 455 (3, 4, 8) false, [((mkRat (-1431453) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 485 (1, 4, 8) false, [((mkRat (-38121) 100000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 398 (0, 1, 8) false, [((mkRat (-382389) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 456 (3, 7, 9) true, [((mkRat (-431453) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 32 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 37 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 13 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 80 (0, 6, 8) false, [((mkRat (-125723) 1000000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 15 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 26 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 27 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 477 (0, 3, 6) true, [((mkRat (-337467) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 483 (0, 4, 8) false, [((mkRat (-367847) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 355 (0, 8, 9) true, [((mkRat (-70079) 200000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 29 (2, 4, 8) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 475 (2, 8, 9) true, [((mkRat (-164297) 500000), []), (1, [1, 11]), (-1, [1, 13]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 359 (4, 6, 8) true, [((mkRat (-39709) 125000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 487 (1, 8, 9) true, [((mkRat (-68851) 500000), []), (-1, [0, 10]), (1, [0, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 38 (6, 7, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [6, 11]), (1, [7, 8]), (-1, [7, 10]), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩],
    [⟨0, 1, false, ((mkRat (766453) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (641003) 1000000))⟩,
    ⟨2, 0, false, ((mkRat (349137) 500000))⟩,
    ⟨3, 3, true, ((mkRat (26637) 200000))⟩,
    ⟨4, 2, false, ((mkRat (24921) 125000))⟩,
    ⟨4, 8, true, ((mkRat (56609) 62500))⟩,
    ⟨4, 9, true, ((mkRat (902319) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (634529) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (70221) 125000))⟩,
    ⟨7, 6, false, ((mkRat (482359) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (1744) 3125))⟩,
    ⟨9, 6, true, ((mkRat (14567) 50000))⟩,
    ⟨10, 11, false, ((mkRat (807283) 1000000))⟩,
    ⟨11, 10, true, ((mkRat (799437) 1000000))⟩,
    ⟨11, 11, true, ((mkRat (4417) 6250))⟩,
    ⟨12, 0, false, ((mkRat (8621) 15625))⟩,
    ⟨13, 0, true, ((mkRat (426547) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (129927) 250000))⟩,
    ⟨15, 12, true, ((mkRat (412963) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (706721) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (403777) 500000))⟩,
    ⟨17, 7, true, ((mkRat (355881) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (184957) 500000))⟩,
    ⟨19, 6, true, ((mkRat (304327) 1000000))⟩,
    ⟨20, 13, true, ((mkRat (716023) 1000000))⟩,
    ⟨21, 6, true, ((mkRat (352453) 1000000))⟩,
    ⟨22, 7, true, ((mkRat (186653) 500000))⟩,
    ⟨23, 10, true, ((mkRat (414909) 500000))⟩,
    ⟨24, 13, true, ((mkRat (716411) 1000000))⟩,
    ⟨25, 1, false, ((mkRat (492723) 1000000))⟩,
    ⟨25, 3, false, ((mkRat (75403) 500000))⟩,
    ⟨25, 10, true, ((mkRat (882249) 1000000))⟩,
    ⟨25, 11, true, ((mkRat (303) 400))⟩,
    ⟨26, 12, false, ((mkRat (494243) 1000000))⟩,
    ⟨27, 7, false, ((mkRat (528451) 1000000))⟩,
    ⟨28, 13, true, ((mkRat (146521) 200000))⟩,
    ⟨29, 9, true, ((mkRat (14568) 15625))⟩,
    ⟨30, 1, true, ((mkRat (233237) 500000))⟩,
    ⟨30, 2, true, ((mkRat (188747) 1000000))⟩],
    [((mkRat (426547) 1000000), (mkRat (8621) 15625)), ((mkRat (233237) 500000), (mkRat (492723) 1000000)), ((mkRat (188747) 1000000), (mkRat (24921) 125000)), ((mkRat (26637) 200000), (mkRat (75403) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (352453) 1000000), (mkRat (482359) 1000000)), ((mkRat (186653) 500000), (mkRat (528451) 1000000)), ((mkRat (56609) 62500), 1), ((mkRat (14568) 15625), 1), ((mkRat (882249) 1000000), (mkRat (448237) 500000)), ((mkRat (303) 400), (mkRat (807283) 1000000)), ((mkRat (412963) 1000000), (mkRat (494243) 1000000)), ((mkRat (146521) 200000), (mkRat (403777) 500000))]⟩⟩

def mmmm_node_rmmpppppmEnd : CoordinateLeaf := ⟨mmmm_node_rmmpppppmStage0, 3⟩

def mmmm_node_rmmpppppmStage0Input : Box := [((mkRat (408881) 1000000), (mkRat (107671) 125000)), ((mkRat (418913) 1000000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (222003) 1000000)), ((mkRat (53983) 500000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (547497) 1000000)), ((mkRat (333979) 1000000), (mkRat (15209) 25000)), ((mkRat (220129) 250000), 1), ((mkRat (219921) 250000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (12824) 15625)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))]

def mmmm_node_rmmpppppmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))

def mmmm_node_rmmpppppmStage0SignData1 : List SignStep := (mmmm_node_rmmpppppmStage0.signs.drop 0).take 8
def mmmm_node_rmmpppppmStage0Facts1 : List SFact := mmmm_node_rmmpppppmStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppppmStage0Facts0
theorem mmmm_node_rmmpppppmStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts0 mmmm_node_rmmpppppmStage0SignData1 = some mmmm_node_rmmpppppmStage0Facts1 := by
  decide +kernel

def mmmm_node_rmmpppppmStage0SignData2 : List SignStep := (mmmm_node_rmmpppppmStage0.signs.drop 8).take 8
def mmmm_node_rmmpppppmStage0Facts2 : List SFact := mmmm_node_rmmpppppmStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppppmStage0Facts1
theorem mmmm_node_rmmpppppmStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts1 mmmm_node_rmmpppppmStage0SignData2 = some mmmm_node_rmmpppppmStage0Facts2 := by
  decide +kernel

def mmmm_node_rmmpppppmStage0SignData3 : List SignStep := (mmmm_node_rmmpppppmStage0.signs.drop 16).take 8
def mmmm_node_rmmpppppmStage0Facts3 : List SFact := mmmm_node_rmmpppppmStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppppmStage0Facts2
theorem mmmm_node_rmmpppppmStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts2 mmmm_node_rmmpppppmStage0SignData3 = some mmmm_node_rmmpppppmStage0Facts3 := by
  decide +kernel

def mmmm_node_rmmpppppmStage0SignData4 : List SignStep := (mmmm_node_rmmpppppmStage0.signs.drop 24).take 5
def mmmm_node_rmmpppppmStage0Facts4 : List SFact := mmmm_node_rmmpppppmStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppppmStage0Facts3
theorem mmmm_node_rmmpppppmStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts3 mmmm_node_rmmpppppmStage0SignData4 = some mmmm_node_rmmpppppmStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts0 mmmm_node_rmmpppppmStage0.signs = some mmmm_node_rmmpppppmStage0Facts4 := by
  change replaySigns .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts0 (mmmm_node_rmmpppppmStage0SignData1 ++ (mmmm_node_rmmpppppmStage0SignData2 ++ (mmmm_node_rmmpppppmStage0SignData3 ++ (mmmm_node_rmmpppppmStage0SignData4)))) = some mmmm_node_rmmpppppmStage0Facts4
  simp only [replaySigns_append, mmmm_node_rmmpppppmStage0Signs1_checked, mmmm_node_rmmpppppmStage0Signs2_checked, mmmm_node_rmmpppppmStage0Signs3_checked, mmmm_node_rmmpppppmStage0Signs4_checked, Option.bind_some]

theorem mmmm_node_rmmpppppmStage0Seeds0_checked :
    (listSlice mmmm_node_rmmpppppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Seeds1_checked :
    (listSlice mmmm_node_rmmpppppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Seeds2_checked :
    (listSlice mmmm_node_rmmpppppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Seeds3_checked :
    (listSlice mmmm_node_rmmpppppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Seeds4_checked :
    (listSlice mmmm_node_rmmpppppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Seeds5_checked :
    (listSlice mmmm_node_rmmpppppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Seeds6_checked :
    (listSlice mmmm_node_rmmpppppmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Seeds7_checked :
    (listSlice mmmm_node_rmmpppppmStage0.area.seeds (56,3)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Seeds_checked : mmmm_node_rmmpppppmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpppppmStage0Seeds0_checked, mmmm_node_rmmpppppmStage0Seeds1_checked, mmmm_node_rmmpppppmStage0Seeds2_checked, mmmm_node_rmmpppppmStage0Seeds3_checked, mmmm_node_rmmpppppmStage0Seeds4_checked, mmmm_node_rmmpppppmStage0Seeds5_checked, mmmm_node_rmmpppppmStage0Seeds6_checked, mmmm_node_rmmpppppmStage0Seeds7_checked]

def mmmm_node_rmmpppppmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (171285566353) 1000000000000))⟩,
    ⟨13, true, ((mkRat (408881) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (418913) 1000000))⟩,
    ⟨26, true, ((mkRat (139908144827) 1000000000000))⟩,
    ⟨27, true, ((mkRat (92127765873) 250000000000))⟩,
    ⟨28, true, ((mkRat (136459653011) 500000000000))⟩,
    ⟨34, true, ((mkRat (18990108353) 20000000000))⟩,
    ⟨37, true, ((mkRat (657681) 1000000))⟩,
    ⟨38, true, ((mkRat (226237041289) 500000000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (489795379) 2500000000))⟩,
    ⟨34, false, ((mkRat (494510630679) 500000000000))⟩,
    ⟨37, false, ((mkRat (227615742377) 250000000000))⟩,
    ⟨39, false, ((mkRat (388703012001) 500000000000))⟩,
    ⟨47, false, ((mkRat (113128004657) 125000000000))⟩,
    ⟨48, false, ((mkRat (206533699699) 250000000000))⟩,
    ⟨134, false, ((mkRat (6609902753) 10000000000))⟩,
    ⟨137, false, ((mkRat (898313) 1000000))⟩,
    ⟨138, false, ((mkRat (171811608489) 250000000000))⟩,
    ⟨147, false, ((mkRat (270144141651) 500000000000))⟩,
    ⟨148, false, ((mkRat (31483053703) 62500000000))⟩,
    ⟨237, false, ((mkRat (534147975739) 1000000000000))⟩,
    ⟨247, false, ((mkRat (446017) 500000))⟩,
    ⟨248, false, ((mkRat (11449474953) 15625000000))⟩,
    ⟨289, false, ((mkRat (208241447471) 500000000000))⟩,
    ⟨347, false, ((mkRat (400662869321) 500000000000))⟩,
    ⟨348, false, ((mkRat (137104351007) 250000000000))⟩,
    ⟨367, false, ((mkRat (162983622529) 250000000000))⟩,
    ⟨46, false, ((mkRat (90827) 200000))⟩,
    ⟨49, false, ((mkRat (90827) 200000))⟩,
    ⟨18, true, ((mkRat (16473) 50000))⟩,
    ⟨167, true, ((mkRat (53249) 500000))⟩,
    ⟨124, true, ((mkRat (219599) 1000000))⟩,
    ⟨134, true, ((mkRat (364027) 1000000))⟩,
    ⟨234, true, ((mkRat (280231) 1000000))⟩,
    ⟨46, true, ((mkRat (12379) 50000))⟩,
    ⟨348, true, ((mkRat (67313) 200000))⟩,
    ⟨49, true, ((mkRat (278703) 1000000))⟩,
    ⟨149, true, ((mkRat (109043) 1000000))⟩,
    ⟨249, true, ((mkRat (20651) 125000))⟩,
    ⟨479, true, ((mkRat (66729) 500000))⟩,
    ⟨478, true, ((mkRat (70889) 500000))⟩,
    ⟨379, true, ((mkRat (310929) 1000000))⟩,
    ⟨178, true, ((mkRat (7137) 62500))⟩,
    ⟨268, true, ((mkRat (85147) 500000))⟩,
    ⟨16, true, ((mkRat (128643) 1000000))⟩,
    ⟨139, true, ((mkRat (343239) 1000000))⟩,
    ⟨79, false, ((mkRat (235801) 500000))⟩,
    ⟨389, true, ((mkRat (197047) 1000000))⟩,
    ⟨68, true, ((mkRat (125723) 1000000))⟩,
    ⟨167, true, ((mkRat (130443) 1000000))⟩,
    ⟨189, true, ((mkRat (116397) 1000000))⟩,
    ⟨379, true, ((mkRat (169893) 500000))⟩,
    ⟨267, true, ((mkRat (56647) 250000))⟩,
    ⟨679, true, ((mkRat (12721) 125000))⟩,
    ⟨478, true, ((mkRat (79027) 500000))⟩,
    ⟨134, true, ((mkRat (369957) 1000000))⟩,
    ⟨18, true, ((mkRat (173683) 500000))⟩,
    ⟨28, true, ((mkRat (143389) 500000))⟩,
    ⟨47, true, ((mkRat (366521) 500000))⟩,
    ⟨37, true, ((mkRat (738481) 1000000))⟩,
    ⟨38, true, ((mkRat (91987) 200000))⟩,
    ⟨89, true, ((mkRat (311723) 1000000))⟩,
    ⟨148, true, ((mkRat (7961) 25000))⟩,
    ⟨348, true, ((mkRat (383047) 1000000))⟩,
    ⟨467, true, ((mkRat (164113) 500000))⟩,
    ⟨138, false, ((mkRat (67303) 100000))⟩,
    ⟨348, false, ((mkRat (270317) 500000))⟩,
    ⟨268, true, ((mkRat (6327) 31250))⟩,
    ⟨368, true, ((mkRat (10681) 50000))⟩,
    ⟨149, true, ((mkRat (117897) 1000000))⟩,
    ⟨379, true, ((mkRat (98109) 250000))⟩,
    ⟨479, true, ((mkRat (135841) 1000000))⟩,
    ⟨679, true, ((mkRat (16797) 125000))⟩,
    ⟨689, true, ((mkRat (15627) 125000))⟩,
    ⟨367, false, ((mkRat (309737) 500000))⟩,
    ⟨16, true, ((mkRat (15509) 100000))⟩,
    ⟨19, true, ((mkRat (95547) 500000))⟩,
    ⟨49, true, ((mkRat (70679) 250000))⟩,
    ⟨149, true, ((mkRat (59209) 500000))⟩,
    ⟨479, true, ((mkRat (14657) 100000))⟩,
    ⟨178, true, ((mkRat (123771) 1000000))⟩,
    ⟨189, true, ((mkRat (130567) 1000000))⟩,
    ⟨18, true, ((mkRat (373813) 1000000))⟩,
    ⟨79, true, ((mkRat (40047) 125000))⟩,
    ⟨89, true, ((mkRat (343739) 1000000))⟩,
    ⟨147, true, ((mkRat (89497) 250000))⟩,
    ⟨148, true, ((mkRat (68397) 200000))⟩,
    ⟨467, true, ((mkRat (186973) 500000))⟩,
    ⟨468, true, ((mkRat (38877) 125000))⟩,
    ⟨27, true, ((mkRat (381723) 1000000))⟩,
    ⟨124, true, ((mkRat (251537) 1000000))⟩,
    ⟨134, true, ((mkRat (223449) 500000))⟩,
    ⟨46, true, ((mkRat (265883) 1000000))⟩,
    ⟨247, true, ((mkRat (347971) 500000))⟩,
    ⟨149, true, ((mkRat (135703) 1000000))⟩,
    ⟨478, true, ((mkRat (160327) 1000000))⟩,
    ⟨268, true, ((mkRat (106789) 500000))⟩,
    ⟨389, true, ((mkRat (2763) 12500))⟩,
    ⟨139, true, ((mkRat (177419) 500000))⟩,
    ⟨167, true, ((mkRat (135959) 1000000))⟩,
    ⟨267, true, ((mkRat (63773) 250000))⟩,
    ⟨169, true, ((mkRat (23663) 250000))⟩,
    ⟨38, true, ((mkRat (506417) 1000000))⟩,
    ⟨46, false, ((mkRat (97349) 250000))⟩,
    ⟨48, true, ((mkRat (143891) 200000))⟩,
    ⟨49, false, ((mkRat (97349) 250000))⟩,
    ⟨148, true, ((mkRat (35927) 100000))⟩,
    ⟨268, false, ((mkRat (328751) 1000000))⟩,
    ⟨348, true, ((mkRat (1272) 3125))⟩,
    ⟨136, false, ((mkRat (26389) 100000))⟩,
    ⟨346, true, ((mkRat (20527) 200000))⟩,
    ⟨367, true, ((mkRat (213733) 500000))⟩,
    ⟨368, true, ((mkRat (50519) 200000))⟩,
    ⟨379, true, ((mkRat (25983) 62500))⟩,
    ⟨389, true, ((mkRat (22637) 100000))⟩,
    ⟨26, true, ((mkRat (160143) 1000000))⟩,
    ⟨679, true, ((mkRat (68797) 500000))⟩,
    ⟨689, true, ((mkRat (130527) 1000000))⟩,
    ⟨367, false, ((mkRat (605781) 1000000))⟩,
    ⟨16, true, ((mkRat (161867) 1000000))⟩,
    ⟨19, true, ((mkRat (195643) 1000000))⟩,
    ⟨49, true, ((mkRat (57419) 200000))⟩,
    ⟨149, true, ((mkRat (138677) 1000000))⟩,
    ⟨479, true, ((mkRat (146961) 1000000))⟩,
    ⟨138, false, ((mkRat (663007) 1000000))⟩,
    ⟨189, true, ((mkRat (133451) 1000000))⟩,
    ⟨348, false, ((mkRat (539529) 1000000))⟩,
    ⟨478, true, ((mkRat (163951) 1000000))⟩,
    ⟨18, true, ((mkRat (38059) 100000))⟩,
    ⟨47, true, ((mkRat (11788) 15625))⟩,
    ⟨48, true, ((mkRat (361917) 500000))⟩,
    ⟨79, true, ((mkRat (161797) 500000))⟩,
    ⟨89, true, ((mkRat (1397) 4000))⟩,
    ⟨147, true, ((mkRat (189319) 500000))⟩,
    ⟨148, true, ((mkRat (45641) 125000))⟩,
    ⟨348, true, ((mkRat (41237) 100000))⟩,
    ⟨467, true, ((mkRat (75511) 200000))⟩,
    ⟨468, true, ((mkRat (316527) 1000000))⟩,
    ⟨27, true, ((mkRat (191867) 500000))⟩,
    ⟨134, true, ((mkRat (468563) 1000000))⟩,
    ⟨46, true, ((mkRat (13641) 50000))⟩,
    ⟨49, true, ((mkRat (288437) 1000000))⟩,
    ⟨149, true, ((mkRat (28741) 200000))⟩,
    ⟨479, true, ((mkRat (147887) 1000000))⟩,
    ⟨26, false, ((mkRat (73499) 200000))⟩,
    ⟨478, true, ((mkRat (82253) 500000))⟩,
    ⟨268, true, ((mkRat (215491) 1000000))⟩,
    ⟨389, true, ((mkRat (116443) 500000))⟩,
    ⟨139, true, ((mkRat (45607) 125000))⟩,
    ⟨267, true, ((mkRat (128519) 500000))⟩,
    ⟨169, true, ((mkRat (98641) 1000000))⟩,
    ⟨24, false, ((mkRat (663891) 1000000))⟩,
    ⟨38, true, ((mkRat (26787) 50000))⟩,
    ⟨39, true, ((mkRat (653109) 1000000))⟩,
    ⟨46, false, ((mkRat (76777) 200000))⟩,
    ⟨48, true, ((mkRat (730687) 1000000))⟩,
    ⟨49, false, ((mkRat (76777) 200000))⟩,
    ⟨148, true, ((mkRat (92539) 250000))⟩,
    ⟨268, false, ((mkRat (8081) 25000))⟩,
    ⟨348, true, ((mkRat (209443) 500000))⟩,
    ⟨467, true, ((mkRat (378481) 1000000))⟩,
    ⟨136, false, ((mkRat (50403) 200000))⟩,
    ⟨346, true, ((mkRat (113089) 1000000))⟩,
    ⟨368, true, ((mkRat (269011) 1000000))⟩,
    ⟨379, true, ((mkRat (419737) 1000000))⟩,
    ⟨389, true, ((mkRat (118697) 500000))⟩,
    ⟨679, true, ((mkRat (138831) 1000000))⟩,
    ⟨689, true, ((mkRat (5259) 40000))⟩,
    ⟨367, false, ((mkRat (302211) 500000))⟩,
    ⟨16, true, ((mkRat (40829) 250000))⟩,
    ⟨19, true, ((mkRat (197021) 1000000))⟩,
    ⟨49, true, ((mkRat (289619) 1000000))⟩,
    ⟨149, true, ((mkRat (36143) 250000))⟩,
    ⟨479, true, ((mkRat (73991) 500000))⟩,
    ⟨138, false, ((mkRat (13213) 20000))⟩,
    ⟨189, true, ((mkRat (135697) 1000000))⟩,
    ⟨348, false, ((mkRat (134333) 250000))⟩,
    ⟨478, true, ((mkRat (82509) 500000))⟩,
    ⟨18, true, ((mkRat (382039) 1000000))⟩,
    ⟨48, true, ((mkRat (731869) 1000000))⟩,
    ⟨89, true, ((mkRat (175099) 500000))⟩,
    ⟨148, true, ((mkRat (373269) 1000000))⟩,
    ⟨348, true, ((mkRat (211697) 500000))⟩,
    ⟨367, true, ((mkRat (455011) 1000000))⟩,
    ⟨467, true, ((mkRat (379813) 1000000))⟩,
    ⟨468, true, ((mkRat (12699) 40000))⟩,
    ⟨28, true, ((mkRat (295739) 1000000))⟩,
    ⟨134, true, ((mkRat (476673) 1000000))⟩,
    ⟨234, true, ((mkRat (45729) 125000))⟩,
    ⟨46, true, ((mkRat (137191) 500000))⟩,
    ⟨49, true, ((mkRat (291007) 1000000))⟩,
    ⟨149, true, ((mkRat (29421) 200000))⟩,
    ⟨479, true, ((mkRat (37169) 250000))⟩,
    ⟨26, false, ((mkRat (88507) 250000))⟩,
    ⟨478, true, ((mkRat (165223) 1000000))⟩,
    ⟨268, true, ((mkRat (219263) 1000000))⟩,
    ⟨389, true, ((mkRat (243061) 1000000))⟩,
    ⟨139, true, ((mkRat (368687) 1000000))⟩,
    ⟨267, true, ((mkRat (6571) 25000))⟩,
    ⟨169, true, ((mkRat (99827) 1000000))⟩,
    ⟨24, false, ((mkRat (644913) 1000000))⟩,
    ⟨38, true, ((mkRat (136691) 250000))⟩,
    ⟨39, true, ((mkRat (32931) 50000))⟩,
    ⟨46, false, ((mkRat (382937) 1000000))⟩,
    ⟨48, true, ((mkRat (146841) 200000))⟩,
    ⟨49, false, ((mkRat (382937) 1000000))⟩,
    ⟨148, true, ((mkRat (187901) 500000))⟩,
    ⟨268, false, ((mkRat (80573) 250000))⟩,
    ⟨348, true, ((mkRat (429061) 1000000))⟩,
    ⟨379, true, ((mkRat (429061) 1000000))⟩,
    ⟨467, true, ((mkRat (380507) 1000000))⟩,
    ⟨136, false, ((mkRat (249737) 1000000))⟩,
    ⟨346, true, ((mkRat (14477) 125000))⟩,
    ⟨368, true, ((mkRat (275411) 1000000))⟩,
    ⟨389, true, ((mkRat (243429) 1000000))⟩,
    ⟨679, true, ((mkRat (140307) 1000000))⟩,
    ⟨689, true, ((mkRat (65819) 500000))⟩,
    ⟨367, false, ((mkRat (120763) 200000))⟩,
    ⟨16, true, ((mkRat (163601) 1000000))⟩,
    ⟨49, true, ((mkRat (72853) 250000))⟩,
    ⟨149, true, ((mkRat (18443) 125000))⟩,
    ⟨479, true, ((mkRat (18589) 125000))⟩,
    ⟨138, false, ((mkRat (660061) 1000000))⟩,
    ⟨189, true, ((mkRat (2133) 15625))⟩,
    ⟨348, false, ((mkRat (536647) 1000000))⟩,
    ⟨368, false, ((mkRat (83563) 200000))⟩,
    ⟨478, true, ((mkRat (20687) 125000))⟩,
    ⟨18, true, ((mkRat (95581) 250000))⟩,
    ⟨48, true, ((mkRat (73461) 100000))⟩,
    ⟨89, true, ((mkRat (350361) 1000000))⟩,
    ⟨148, true, ((mkRat (11783) 31250))⟩,
    ⟨348, true, ((mkRat (429429) 1000000))⟩,
    ⟨367, true, ((mkRat (461411) 1000000))⟩,
    ⟨467, true, ((mkRat (382019) 1000000))⟩,
    ⟨468, true, ((mkRat (158819) 500000))⟩,
    ⟨28, true, ((mkRat (150333) 500000))⟩,
    ⟨134, true, ((mkRat (96341) 200000))⟩,
    ⟨234, true, ((mkRat (37871) 100000))⟩,
    ⟨46, true, ((mkRat (274823) 1000000))⟩,
    ⟨49, true, ((mkRat (145927) 500000))⟩,
    ⟨149, true, ((mkRat (148821) 1000000))⟩,
    ⟨479, true, ((mkRat (148949) 1000000))⟩,
    ⟨26, false, ((mkRat (175869) 500000))⟩,
    ⟨268, true, ((mkRat (6913) 31250))⟩,
    ⟨478, true, ((mkRat (166287) 1000000))⟩,
    ⟨389, true, ((mkRat (3063) 12500))⟩,
    ⟨139, true, ((mkRat (46403) 125000))⟩,
    ⟨267, true, ((mkRat (266969) 1000000))⟩,
    ⟨169, true, ((mkRat (6269) 62500))⟩,
    ⟨234, true, ((mkRat (49699) 125000))⟩,
    ⟨24, false, ((mkRat (25667) 40000))⟩,
    ⟨38, true, ((mkRat (552799) 1000000))⟩,
    ⟨39, true, ((mkRat (41223) 62500))⟩,
    ⟨46, false, ((mkRat (191387) 500000))⟩,
    ⟨48, true, ((mkRat (147043) 200000))⟩,
    ⟨49, false, ((mkRat (191387) 500000))⟩,
    ⟨148, true, ((mkRat (378333) 1000000))⟩,
    ⟨268, false, ((mkRat (322129) 1000000))⟩,
    ⟨348, true, ((mkRat (1347) 3125))⟩,
    ⟨379, true, ((mkRat (1347) 3125))⟩,
    ⟨467, true, ((mkRat (23891) 62500))⟩,
    ⟨136, false, ((mkRat (24933) 100000))⟩,
    ⟨346, true, ((mkRat (116427) 1000000))⟩,
    ⟨368, true, ((mkRat (13907) 50000))⟩,
    ⟨679, true, ((mkRat (35157) 250000))⟩,
    ⟨689, true, ((mkRat (131667) 1000000))⟩,
    ⟨367, false, ((mkRat (150823) 250000))⟩,
    ⟨16, true, ((mkRat (81827) 500000))⟩,
    ⟨49, true, ((mkRat (291959) 1000000))⟩,
    ⟨149, true, ((mkRat (149043) 1000000))⟩,
    ⟨479, true, ((mkRat (74543) 500000))⟩,
    ⟨138, false, ((mkRat (659791) 1000000))⟩,
    ⟨189, true, ((mkRat (27403) 200000))⟩,
    ⟨348, false, ((mkRat (536323) 1000000))⟩,
    ⟨368, false, ((mkRat (104323) 250000))⟩,
    ⟨18, true, ((mkRat (382377) 1000000))⟩,
    ⟨48, true, ((mkRat (18383) 25000))⟩,
    ⟨89, true, ((mkRat (35039) 100000))⟩,
    ⟨148, true, ((mkRat (189529) 500000))⟩,
    ⟨367, true, ((mkRat (23207) 50000))⟩,
    ⟨467, true, ((mkRat (191357) 500000))⟩,
    ⟨468, true, ((mkRat (317667) 1000000))⟩,
    ⟨28, true, ((mkRat (303289) 1000000))⟩,
    ⟨134, true, ((mkRat (484187) 1000000))⟩,
    ⟨46, true, ((mkRat (27493) 100000))⟩,
    ⟨49, true, ((mkRat (292153) 1000000))⟩,
    ⟨149, true, ((mkRat (149689) 1000000))⟩,
    ⟨479, true, ((mkRat (18647) 125000))⟩,
    ⟨26, false, ((mkRat (21959) 62500))⟩,
    ⟨268, true, ((mkRat (44447) 200000))⟩,
    ⟨478, true, ((mkRat (8343) 50000))⟩,
    ⟨389, true, ((mkRat (122691) 500000))⟩,
    ⟨139, true, ((mkRat (373299) 1000000))⟩,
    ⟨267, true, ((mkRat (134983) 500000))⟩,
    ⟨169, true, ((mkRat (50269) 500000))⟩,
    ⟨234, true, ((mkRat (40083) 100000))⟩,
    ⟨24, false, ((mkRat (320559) 500000))⟩,
    ⟨38, true, ((mkRat (55441) 100000))⟩,
    ⟨39, true, ((mkRat (659731) 1000000))⟩,
    ⟨46, false, ((mkRat (76549) 200000))⟩,
    ⟨48, true, ((mkRat (735543) 1000000))⟩,
    ⟨49, false, ((mkRat (76549) 200000))⟩,
    ⟨148, true, ((mkRat (47463) 125000))⟩,
    ⟨268, false, ((mkRat (3221) 10000))⟩,
    ⟨348, true, ((mkRat (215691) 500000))⟩,
    ⟨379, true, ((mkRat (215691) 500000))⟩,
    ⟨467, true, ((mkRat (95701) 250000))⟩,
    ⟨136, false, ((mkRat (249203) 1000000))⟩,
    ⟨346, true, ((mkRat (116629) 1000000))⟩,
    ⟨368, true, ((mkRat (278831) 1000000))⟩,
    ⟨679, true, ((mkRat (17587) 125000))⟩,
    ⟨689, true, ((mkRat (16459) 125000))⟩,
    ⟨367, false, ((mkRat (75391) 125000))⟩,
    ⟨16, true, ((mkRat (10229) 62500))⟩,
    ⟨49, true, ((mkRat (9131) 31250))⟩,
    ⟨149, true, ((mkRat (149801) 1000000))⟩,
    ⟨479, true, ((mkRat (5971) 40000))⟩,
    ⟨138, false, ((mkRat (659707) 1000000))⟩,
    ⟨189, true, ((mkRat (137383) 1000000))⟩,
    ⟨348, false, ((mkRat (26811) 50000))⟩,
    ⟨368, false, ((mkRat (52141) 125000))⟩,
    ⟨18, true, ((mkRat (382387) 1000000))⟩,
    ⟨48, true, ((mkRat (367791) 500000))⟩,
    ⟨89, true, ((mkRat (70079) 200000))⟩,
    ⟨148, true, ((mkRat (47523) 125000))⟩,
    ⟨367, true, ((mkRat (464831) 1000000))⟩,
    ⟨467, true, ((mkRat (382971) 1000000))⟩,
    ⟨468, true, ((mkRat (39709) 125000))⟩,
    ⟨28, true, ((mkRat (75999) 250000))⟩,
    ⟨134, true, ((mkRat (6069) 12500))⟩,
    ⟨46, true, ((mkRat (137483) 500000))⟩,
    ⟨49, true, ((mkRat (58451) 200000))⟩,
    ⟨149, true, ((mkRat (2346) 15625))⟩,
    ⟨479, true, ((mkRat (18663) 125000))⟩,
    ⟨26, false, ((mkRat (14051) 40000))⟩,
    ⟨268, true, ((mkRat (222509) 1000000))⟩,
    ⟨478, true, ((mkRat (167003) 1000000))⟩,
    ⟨389, true, ((mkRat (122721) 500000))⟩,
    ⟨139, true, ((mkRat (374281) 1000000))⟩,
    ⟨267, true, ((mkRat (270587) 1000000))⟩,
    ⟨169, true, ((mkRat (100667) 1000000))⟩,
    ⟨234, true, ((mkRat (401387) 1000000))⟩,
    ⟨24, false, ((mkRat (32051) 50000))⟩,
    ⟨38, true, ((mkRat (8668) 15625))⟩,
    ⟨39, true, ((mkRat (8247) 12500))⟩,
    ⟨46, false, ((mkRat (19137) 50000))⟩,
    ⟨48, true, ((mkRat (14713) 20000))⟩,
    ⟨49, false, ((mkRat (19137) 50000))⟩,
    ⟨148, true, ((mkRat (380527) 1000000))⟩,
    ⟨268, false, ((mkRat (64419) 200000))⟩,
    ⟨348, true, ((mkRat (215721) 500000))⟩,
    ⟨379, true, ((mkRat (215721) 500000))⟩,
    ⟨467, true, ((mkRat (383) 1000))⟩,
    ⟨136, false, ((mkRat (15573) 62500))⟩,
    ⟨346, true, ((mkRat (58343) 500000))⟩,
    ⟨368, true, ((mkRat (11159) 40000))⟩,
    ⟨679, true, ((mkRat (14071) 100000))⟩,
    ⟨367, false, ((mkRat (603069) 1000000))⟩,
    ⟨16, true, ((mkRat (81833) 500000))⟩,
    ⟨49, true, ((mkRat (292267) 1000000))⟩,
    ⟨149, true, ((mkRat (150203) 1000000))⟩,
    ⟨479, true, ((mkRat (149329) 1000000))⟩,
    ⟨138, false, ((mkRat (329839) 500000))⟩,
    ⟨189, true, ((mkRat (137559) 1000000))⟩,
    ⟨348, false, ((mkRat (107237) 200000))⟩,
    ⟨368, false, ((mkRat (417069) 1000000))⟩,
    ⟨18, true, ((mkRat (382389) 1000000))⟩,
    ⟨48, true, ((mkRat (367831) 500000))⟩,
    ⟨148, true, ((mkRat (190381) 500000))⟩,
    ⟨367, true, ((mkRat (18599) 40000))⟩,
    ⟨467, true, ((mkRat (383039) 1000000))⟩,
    ⟨28, true, ((mkRat (76037) 250000))⟩,
    ⟨134, true, ((mkRat (486191) 1000000))⟩,
    ⟨46, true, ((mkRat (8593) 31250))⟩,
    ⟨346, true, ((mkRat (58351) 500000))⟩,
    ⟨49, true, ((mkRat (4567) 15625))⟩,
    ⟨149, true, ((mkRat (15037) 100000))⟩,
    ⟨479, true, ((mkRat (74669) 500000))⟩,
    ⟨26, false, ((mkRat (351263) 1000000))⟩,
    ⟨268, true, ((mkRat (222567) 1000000))⟩,
    ⟨478, true, ((mkRat (522) 3125))⟩,
    ⟨389, true, ((mkRat (61363) 250000))⟩,
    ⟨139, true, ((mkRat (187379) 500000))⟩,
    ⟨267, true, ((mkRat (270707) 1000000))⟩,
    ⟨169, true, ((mkRat (25183) 250000))⟩,
    ⟨234, true, ((mkRat (80297) 200000))⟩,
    ⟨24, false, ((mkRat (641003) 1000000))⟩,
    ⟨38, true, ((mkRat (138703) 250000))⟩,
    ⟨39, true, ((mkRat (131953) 200000))⟩,
    ⟨48, true, ((mkRat (735683) 1000000))⟩,
    ⟨148, true, ((mkRat (380929) 1000000))⟩,
    ⟨348, true, ((mkRat (107863) 250000))⟩,
    ⟨379, true, ((mkRat (107863) 250000))⟩,
    ⟨467, true, ((mkRat (47881) 125000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (70357) 500000))⟩,
    ⟨367, false, ((mkRat (301527) 500000))⟩,
    ⟨46, true, ((mkRat (274979) 1000000))⟩,
    ⟨49, true, ((mkRat (292291) 1000000))⟩,
    ⟨149, true, ((mkRat (150399) 1000000))⟩,
    ⟨479, true, ((mkRat (29869) 200000))⟩,
    ⟨189, true, ((mkRat (137643) 1000000))⟩,
    ⟨348, false, ((mkRat (33511) 62500))⟩,
    ⟨368, false, ((mkRat (208527) 500000))⟩,
    ⟨48, true, ((mkRat (367843) 500000))⟩,
    ⟨148, true, ((mkRat (190521) 500000))⟩,
    ⟨367, true, ((mkRat (93) 200))⟩,
    ⟨467, true, ((mkRat (383059) 1000000))⟩,
    ⟨134, true, ((mkRat (243257) 500000))⟩,
    ⟨346, true, ((mkRat (58353) 500000))⟩,
    ⟨49, true, ((mkRat (292297) 1000000))⟩,
    ⟨149, true, ((mkRat (75239) 500000))⟩,
    ⟨479, true, ((mkRat (149347) 1000000))⟩,
    ⟨478, true, ((mkRat (167049) 1000000))⟩,
    ⟨389, true, ((mkRat (245453) 1000000))⟩,
    ⟨139, true, ((mkRat (46873) 125000))⟩,
    ⟨267, true, ((mkRat (270729) 1000000))⟩,
    ⟨169, true, ((mkRat (100763) 1000000))⟩,
    ⟨234, true, ((mkRat (200751) 500000))⟩,
    ⟨38, true, ((mkRat (277411) 500000))⟩,
    ⟨37, true, ((mkRat (370411) 500000))⟩,
    ⟨48, true, ((mkRat (183923) 250000))⟩,
    ⟨148, true, ((mkRat (381121) 1000000))⟩,
    ⟨348, true, ((mkRat (431453) 1000000))⟩,
    ⟨379, true, ((mkRat (431453) 1000000))⟩,
    ⟨467, true, ((mkRat (383061) 1000000))⟩,
    ⟨368, true, ((mkRat (69751) 250000))⟩,
    ⟨267, false, ((mkRat (415973) 1000000))⟩,
    ⟨367, false, ((mkRat (603051) 1000000))⟩,
    ⟨49, true, ((mkRat (146149) 500000))⟩,
    ⟨149, true, ((mkRat (150491) 1000000))⟩,
    ⟨479, true, ((mkRat (149349) 1000000))⟩,
    ⟨189, true, ((mkRat (137683) 1000000))⟩,
    ⟨348, false, ((mkRat (268087) 500000))⟩,
    ⟨368, false, ((mkRat (417051) 1000000))⟩,
    ⟨48, true, ((mkRat (735693) 1000000))⟩,
    ⟨148, true, ((mkRat (190587) 500000))⟩,
    ⟨367, true, ((mkRat (116251) 250000))⟩,
    ⟨467, true, ((mkRat (383063) 1000000))⟩,
    ⟨28, true, ((mkRat (304181) 1000000))⟩,
    ⟨134, true, ((mkRat (243333) 500000))⟩,
    ⟨49, true, ((mkRat (292299) 1000000))⟩,
    ⟨149, true, ((mkRat (150527) 1000000))⟩,
    ⟨289, true, ((mkRat (164297) 500000))⟩,
    ⟨478, true, ((mkRat (3341) 20000))⟩,
    ⟨36, true, ((mkRat (337467) 1000000))⟩,
    ⟨139, true, ((mkRat (375089) 1000000))⟩,
    ⟨267, true, ((mkRat (270733) 1000000))⟩,
    ⟨169, true, ((mkRat (50389) 500000))⟩,
    ⟨13, false, ((mkRat (349137) 500000))⟩,
    ⟨27, false, ((mkRat (168559) 250000))⟩,
    ⟨48, true, ((mkRat (367847) 500000))⟩,
    ⟨147, true, ((mkRat (98219) 250000))⟩,
    ⟨148, true, ((mkRat (38121) 100000))⟩,
    ⟨367, false, ((mkRat (12061) 20000))⟩,
    ⟨189, true, ((mkRat (68851) 500000))⟩]
theorem mmmm_node_rmmpppppmStage0Records_eq : mmmm_node_rmmpppppmStage0Records = mmmm_node_rmmpppppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmpppppmStage0Area0_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area1_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area2_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area3_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area4_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area5_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area6_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area7_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area8_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (96,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area9_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (108,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area10_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (120,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area11_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (132,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area12_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (144,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area13_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (156,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area14_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (168,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area15_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (180,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area16_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (192,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area17_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (204,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area18_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (216,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area19_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (228,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area20_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (240,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area21_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (252,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area22_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (264,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area23_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (276,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area24_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (288,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area25_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (300,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area26_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (312,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area27_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (324,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area28_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (336,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area29_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (348,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area30_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (360,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area31_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (372,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area32_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (384,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area33_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (396,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area34_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (408,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area35_checked :
    mmmm_node_rmmpppppmStage0.area.checkSlice .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records (420,9) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Area_checked :
    mmmm_node_rmmpppppmStage0.area.check .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmpppppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 9)] mmmm_node_rmmpppppmStage0Records_eq (by decide +kernel) mmmm_node_rmmpppppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpppppmStage0Area0_checked, mmmm_node_rmmpppppmStage0Area1_checked, mmmm_node_rmmpppppmStage0Area2_checked, mmmm_node_rmmpppppmStage0Area3_checked, mmmm_node_rmmpppppmStage0Area4_checked, mmmm_node_rmmpppppmStage0Area5_checked, mmmm_node_rmmpppppmStage0Area6_checked, mmmm_node_rmmpppppmStage0Area7_checked, mmmm_node_rmmpppppmStage0Area8_checked, mmmm_node_rmmpppppmStage0Area9_checked, mmmm_node_rmmpppppmStage0Area10_checked, mmmm_node_rmmpppppmStage0Area11_checked, mmmm_node_rmmpppppmStage0Area12_checked, mmmm_node_rmmpppppmStage0Area13_checked, mmmm_node_rmmpppppmStage0Area14_checked, mmmm_node_rmmpppppmStage0Area15_checked, mmmm_node_rmmpppppmStage0Area16_checked, mmmm_node_rmmpppppmStage0Area17_checked, mmmm_node_rmmpppppmStage0Area18_checked, mmmm_node_rmmpppppmStage0Area19_checked, mmmm_node_rmmpppppmStage0Area20_checked, mmmm_node_rmmpppppmStage0Area21_checked, mmmm_node_rmmpppppmStage0Area22_checked, mmmm_node_rmmpppppmStage0Area23_checked, mmmm_node_rmmpppppmStage0Area24_checked, mmmm_node_rmmpppppmStage0Area25_checked, mmmm_node_rmmpppppmStage0Area26_checked, mmmm_node_rmmpppppmStage0Area27_checked, mmmm_node_rmmpppppmStage0Area28_checked, mmmm_node_rmmpppppmStage0Area29_checked, mmmm_node_rmmpppppmStage0Area30_checked, mmmm_node_rmmpppppmStage0Area31_checked, mmmm_node_rmmpppppmStage0Area32_checked, mmmm_node_rmmpppppmStage0Area33_checked, mmmm_node_rmmpppppmStage0Area34_checked, mmmm_node_rmmpppppmStage0Area35_checked]

theorem mmmm_node_rmmpppppmStage0Factors0_checked :
    (listSlice mmmm_node_rmmpppppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Factors1_checked :
    (listSlice mmmm_node_rmmpppppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Factors2_checked :
    (listSlice mmmm_node_rmmpppppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Factors3_checked :
    (listSlice mmmm_node_rmmpppppmStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Factors_checked : mmmm_node_rmmpppppmStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpppppmStage0Factors0_checked, mmmm_node_rmmpppppmStage0Factors1_checked, mmmm_node_rmmpppppmStage0Factors2_checked, mmmm_node_rmmpppppmStage0Factors3_checked]

def mmmm_node_rmmpppppmStage0CutData1 : List Cut := (mmmm_node_rmmpppppmStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rmmpppppmStage0CutBox1 : Box := [((mkRat (408881) 1000000), (mkRat (349137) 500000)), ((mkRat (418913) 1000000), (mkRat (641003) 1000000)), ((mkRat (101687) 1000000), (mkRat (24921) 125000)), ((mkRat (26637) 200000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (547497) 1000000)), ((mkRat (333979) 1000000), (mkRat (15209) 25000)), ((mkRat (220129) 250000), 1), ((mkRat (219921) 250000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (12824) 15625)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))]
theorem mmmm_node_rmmpppppmStage0Cut1_checked : fastRefineBox (mmmm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0CutData1 = some mmmm_node_rmmpppppmStage0CutBox1 := by
  decide +kernel

def mmmm_node_rmmpppppmStage0CutData2 : List Cut := (mmmm_node_rmmpppppmStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rmmpppppmStage0CutBox2 : Box := [((mkRat (408881) 1000000), (mkRat (70221) 125000)), ((mkRat (418913) 1000000), (mkRat (641003) 1000000)), ((mkRat (101687) 1000000), (mkRat (24921) 125000)), ((mkRat (26637) 200000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (482359) 1000000)), ((mkRat (333979) 1000000), (mkRat (15209) 25000)), ((mkRat (56609) 62500), 1), ((mkRat (902319) 1000000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (12824) 15625)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))]
theorem mmmm_node_rmmpppppmStage0Cut2_checked : fastRefineBox (mmmm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppppmStage0CutBox1 mmmm_node_rmmpppppmStage0CutData2 = some mmmm_node_rmmpppppmStage0CutBox2 := by
  decide +kernel

def mmmm_node_rmmpppppmStage0CutData3 : List Cut := (mmmm_node_rmmpppppmStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rmmpppppmStage0CutBox3 : Box := [((mkRat (408881) 1000000), (mkRat (70221) 125000)), ((mkRat (418913) 1000000), (mkRat (641003) 1000000)), ((mkRat (101687) 1000000), (mkRat (24921) 125000)), ((mkRat (26637) 200000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (14567) 50000), (mkRat (482359) 1000000)), ((mkRat (333979) 1000000), (mkRat (1744) 3125)), ((mkRat (56609) 62500), 1), ((mkRat (902319) 1000000), 1), ((mkRat (799437) 1000000), (mkRat (448237) 500000)), ((mkRat (4417) 6250), (mkRat (807283) 1000000)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))]
theorem mmmm_node_rmmpppppmStage0Cut3_checked : fastRefineBox (mmmm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppppmStage0CutBox2 mmmm_node_rmmpppppmStage0CutData3 = some mmmm_node_rmmpppppmStage0CutBox3 := by
  decide +kernel

def mmmm_node_rmmpppppmStage0CutData4 : List Cut := (mmmm_node_rmmpppppmStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rmmpppppmStage0CutBox4 : Box := [((mkRat (426547) 1000000), (mkRat (8621) 15625)), ((mkRat (418913) 1000000), (mkRat (641003) 1000000)), ((mkRat (101687) 1000000), (mkRat (24921) 125000)), ((mkRat (26637) 200000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (14567) 50000), (mkRat (482359) 1000000)), ((mkRat (333979) 1000000), (mkRat (1744) 3125)), ((mkRat (56609) 62500), 1), ((mkRat (902319) 1000000), 1), ((mkRat (799437) 1000000), (mkRat (448237) 500000)), ((mkRat (4417) 6250), (mkRat (807283) 1000000)), ((mkRat (412963) 1000000), (mkRat (129927) 250000)), ((mkRat (706721) 1000000), (mkRat (12771) 15625))]
theorem mmmm_node_rmmpppppmStage0Cut4_checked : fastRefineBox (mmmm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppppmStage0CutBox3 mmmm_node_rmmpppppmStage0CutData4 = some mmmm_node_rmmpppppmStage0CutBox4 := by
  decide +kernel

def mmmm_node_rmmpppppmStage0CutData5 : List Cut := (mmmm_node_rmmpppppmStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rmmpppppmStage0CutBox5 : Box := [((mkRat (426547) 1000000), (mkRat (8621) 15625)), ((mkRat (418913) 1000000), (mkRat (641003) 1000000)), ((mkRat (101687) 1000000), (mkRat (24921) 125000)), ((mkRat (26637) 200000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (304327) 1000000), (mkRat (482359) 1000000)), ((mkRat (184957) 500000), (mkRat (1744) 3125)), ((mkRat (56609) 62500), 1), ((mkRat (902319) 1000000), 1), ((mkRat (799437) 1000000), (mkRat (448237) 500000)), ((mkRat (4417) 6250), (mkRat (807283) 1000000)), ((mkRat (412963) 1000000), (mkRat (129927) 250000)), ((mkRat (716023) 1000000), (mkRat (403777) 500000))]
theorem mmmm_node_rmmpppppmStage0Cut5_checked : fastRefineBox (mmmm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppppmStage0CutBox4 mmmm_node_rmmpppppmStage0CutData5 = some mmmm_node_rmmpppppmStage0CutBox5 := by
  decide +kernel

def mmmm_node_rmmpppppmStage0CutData6 : List Cut := (mmmm_node_rmmpppppmStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rmmpppppmStage0CutBox6 : Box := [((mkRat (426547) 1000000), (mkRat (8621) 15625)), ((mkRat (418913) 1000000), (mkRat (492723) 1000000)), ((mkRat (101687) 1000000), (mkRat (24921) 125000)), ((mkRat (26637) 200000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (352453) 1000000), (mkRat (482359) 1000000)), ((mkRat (186653) 500000), (mkRat (1744) 3125)), ((mkRat (56609) 62500), 1), ((mkRat (902319) 1000000), 1), ((mkRat (414909) 500000), (mkRat (448237) 500000)), ((mkRat (4417) 6250), (mkRat (807283) 1000000)), ((mkRat (412963) 1000000), (mkRat (129927) 250000)), ((mkRat (716411) 1000000), (mkRat (403777) 500000))]
theorem mmmm_node_rmmpppppmStage0Cut6_checked : fastRefineBox (mmmm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppppmStage0CutBox5 mmmm_node_rmmpppppmStage0CutData6 = some mmmm_node_rmmpppppmStage0CutBox6 := by
  decide +kernel

def mmmm_node_rmmpppppmStage0CutData7 : List Cut := (mmmm_node_rmmpppppmStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rmmpppppmStage0CutBox7 : Box := [((mkRat (426547) 1000000), (mkRat (8621) 15625)), ((mkRat (418913) 1000000), (mkRat (492723) 1000000)), ((mkRat (101687) 1000000), (mkRat (24921) 125000)), ((mkRat (26637) 200000), (mkRat (75403) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (352453) 1000000), (mkRat (482359) 1000000)), ((mkRat (186653) 500000), (mkRat (528451) 1000000)), ((mkRat (56609) 62500), 1), ((mkRat (902319) 1000000), 1), ((mkRat (882249) 1000000), (mkRat (448237) 500000)), ((mkRat (303) 400), (mkRat (807283) 1000000)), ((mkRat (412963) 1000000), (mkRat (494243) 1000000)), ((mkRat (716411) 1000000), (mkRat (403777) 500000))]
theorem mmmm_node_rmmpppppmStage0Cut7_checked : fastRefineBox (mmmm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppppmStage0CutBox6 mmmm_node_rmmpppppmStage0CutData7 = some mmmm_node_rmmpppppmStage0CutBox7 := by
  decide +kernel

def mmmm_node_rmmpppppmStage0CutData8 : List Cut := (mmmm_node_rmmpppppmStage0.coordinate.updates.drop 35).take 4
def mmmm_node_rmmpppppmStage0CutBox8 : Box := [((mkRat (426547) 1000000), (mkRat (8621) 15625)), ((mkRat (233237) 500000), (mkRat (492723) 1000000)), ((mkRat (188747) 1000000), (mkRat (24921) 125000)), ((mkRat (26637) 200000), (mkRat (75403) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (352453) 1000000), (mkRat (482359) 1000000)), ((mkRat (186653) 500000), (mkRat (528451) 1000000)), ((mkRat (56609) 62500), 1), ((mkRat (14568) 15625), 1), ((mkRat (882249) 1000000), (mkRat (448237) 500000)), ((mkRat (303) 400), (mkRat (807283) 1000000)), ((mkRat (412963) 1000000), (mkRat (494243) 1000000)), ((mkRat (146521) 200000), (mkRat (403777) 500000))]
theorem mmmm_node_rmmpppppmStage0Cut8_checked : fastRefineBox (mmmm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppppmStage0CutBox7 mmmm_node_rmmpppppmStage0CutData8 = some mmmm_node_rmmpppppmStage0CutBox8 := by
  decide +kernel

theorem mmmm_node_rmmpppppmStage0Cuts_checked :
    fastRefineBox (mmmm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0.coordinate.updates = some mmmm_node_rmmpppppmStage0.coordinate.final := by
  let chunks := (mmmm_node_rmmpppppmStage0CutData1 ++ (mmmm_node_rmmpppppmStage0CutData2 ++ (mmmm_node_rmmpppppmStage0CutData3 ++ (mmmm_node_rmmpppppmStage0CutData4 ++ (mmmm_node_rmmpppppmStage0CutData5 ++ (mmmm_node_rmmpppppmStage0CutData6 ++ (mmmm_node_rmmpppppmStage0CutData7 ++ (mmmm_node_rmmpppppmStage0CutData8))))))))
  have hUpdates : chunks = mmmm_node_rmmpppppmStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rmmpppppmStage0CutBox8 = mmmm_node_rmmpppppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppppmStage0Input updates = some mmmm_node_rmmpppppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rmmpppppmStage0Cut1_checked (fastRefineBox_compose mmmm_node_rmmpppppmStage0Cut2_checked (fastRefineBox_compose mmmm_node_rmmpppppmStage0Cut3_checked (fastRefineBox_compose mmmm_node_rmmpppppmStage0Cut4_checked (fastRefineBox_compose mmmm_node_rmmpppppmStage0Cut5_checked (fastRefineBox_compose mmmm_node_rmmpppppmStage0Cut6_checked (fastRefineBox_compose mmmm_node_rmmpppppmStage0Cut7_checked (mmmm_node_rmmpppppmStage0Cut8_checked)))))))))

theorem mmmm_node_rmmpppppmStage0Coordinate_checked :
    mmmm_node_rmmpppppmStage0.coordinate.check .mmmm mmmm_node_rmmpppppmStage0Input mmmm_node_rmmpppppmStage0Facts4 mmmm_node_rmmpppppmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rmmpppppmStage0Factors_checked mmmm_node_rmmpppppmStage0Cuts_checked

theorem mmmm_node_rmmpppppmStage0_checked : mmmm_node_rmmpppppmStage0.check .mmmm mmmm_node_rmmpppppmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rmmpppppmStage0Signs_checked mmmm_node_rmmpppppmStage0Area_checked (mmmm_node_rmmpppppmStage0Records_eq ▸ mmmm_node_rmmpppppmStage0Coordinate_checked)

theorem mmmm_node_rmmpppppmEnd_checked : mmmm_node_rmmpppppmEnd.check .mmmm [((mkRat (408881) 1000000), (mkRat (107671) 125000)), ((mkRat (418913) 1000000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (222003) 1000000)), ((mkRat (53983) 500000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (547497) 1000000)), ((mkRat (333979) 1000000), (mkRat (15209) 25000)), ((mkRat (220129) 250000), 1), ((mkRat (219921) 250000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (12824) 15625)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true := by
  apply CoordinateLeaf.check_of_parts mmmm_node_rmmpppppmStage0_checked
  decide +kernel

def mmmm_node_rmmpppppm : Branch :=
  .coordinateEnd mmmm_node_rmmpppppmEnd

theorem mmmm_node_rmmpppppm_checked : mmmm_node_rmmpppppm.check .mmmm [((mkRat (408881) 1000000), (mkRat (107671) 125000)), ((mkRat (418913) 1000000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (222003) 1000000)), ((mkRat (53983) 500000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (547497) 1000000)), ((mkRat (333979) 1000000), (mkRat (15209) 25000)), ((mkRat (220129) 250000), 1), ((mkRat (219921) 250000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (12824) 15625)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true := by
  change mmmm_node_rmmpppppmEnd.check .mmmm [((mkRat (408881) 1000000), (mkRat (107671) 125000)), ((mkRat (418913) 1000000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (222003) 1000000)), ((mkRat (53983) 500000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (547497) 1000000)), ((mkRat (333979) 1000000), (mkRat (15209) 25000)), ((mkRat (220129) 250000), 1), ((mkRat (219921) 250000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (12824) 15625)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true
  rw [mmmm_node_rmmpppppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
