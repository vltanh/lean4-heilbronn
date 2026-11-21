module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmppmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmmmppmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-47150107227) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-261024887987) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (3770066789) 50000000000)),
    .box (0, 4, 9) false ((mkRat (-48717934803) 250000000000)),
    .box (1, 2, 9) true ((mkRat (12122511767) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-51242633) 100000000000)),
    .box (2, 7, 9) true ((mkRat (7730296537) 100000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (103051) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (204503) 500000))),
    (.floor (0, 3, 4) true, ((mkRat (948735756037) 1000000000000))),
    (.floor (0, 3, 8) true, ((mkRat (501767976913) 1000000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (16718766411) 125000000000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (25376983441) 125000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (91718380909) 125000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (176383) 200000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989109943763) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (189535495567) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (97004896283) 100000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (7688417971) 10000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (195190319939) 250000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (26697409931) 31250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (502531) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167559624939) 200000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (343697944041) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (660499818327) 1000000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (2224) 3125))),
    (.cap (3, 4, 8) false .box, ((mkRat (124343979) 195312500))),
    (.cap (4, 7, 8) true .box, ((mkRat (9869139) 19531250)))], #[⟨.relation (.fan (2, 4, 8) 6), [57, 25, 36], ⟨areaIndex (2, 6, 8), false, ((mkRat (6571) 12500))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [57, 25, 28], ⟨areaIndex (4, 6, 8), false, ((mkRat (2123) 6250))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [59, 39, 43], ⟨areaIndex (4, 8, 9), false, ((mkRat (3193) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [16, 20, 14, 22, 53], ⟨areaIndex (1, 6, 8), true, ((mkRat (90033) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [25, 12, 28, 11, 57], ⟨areaIndex (1, 2, 6), true, ((mkRat (143123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [23, 0, 13, 3, 47], ⟨areaIndex (1, 2, 3), true, ((mkRat (142503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [24, 5, 31, 3, 56], ⟨areaIndex (0, 3, 7), true, ((mkRat (73339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [32, 66, 34, 5, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (68143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [24, 16, 34, 65, 53], ⟨areaIndex (2, 3, 8), true, ((mkRat (30961) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [23, 1, 13, 4, 47], ⟨areaIndex (1, 2, 4), true, ((mkRat (141601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [25, 5, 30, 4, 56], ⟨areaIndex (0, 4, 6), true, ((mkRat (191173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [67, 7, 38, 5, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (312067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [67, 18, 38, 13, 58], ⟨areaIndex (1, 4, 7), true, ((mkRat (4443) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 8⟩), [25, 33, 28, 30, 61], ⟨areaIndex (2, 3, 6), true, ((mkRat (152773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [29, 2, 12, 10, 46], ⟨areaIndex (1, 8, 9), true, ((mkRat (20521) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [68, 74, 29, 16, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (4707) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 6⟩), [26, 63, 28, 18, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (176647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 6⟩), [61, 52, 28, 18, 26], ⟨areaIndex (1, 6, 8), false, ((mkRat (9519) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [29, 63, 12, 42, 60], ⟨areaIndex (1, 8, 9), true, ((mkRat (77317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [34, 18, 38, 16, 58], ⟨areaIndex (1, 7, 8), true, ((mkRat (158861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [68, 38, 26, 34, 58], ⟨areaIndex (2, 7, 8), true, ((mkRat (8461) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 4, 6, 9⟩), [26, 42, 29, 76, 60], ⟨areaIndex (4, 8, 9), true, ((mkRat (154029) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [14, 9, 20, 6, 15, 8, 45], ⟨areaIndex (3, 6, 7), true, ((mkRat (67161) 500000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [38, 14, 34, 17, 71, 20, 77], ⟨areaIndex (3, 4, 7), true, ((mkRat (83541) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [8, 27, 42, 4, 10, 25, 57], ⟨areaIndex (0, 6, 9), true, ((mkRat (102059) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 1 3 7 8), [15, 26, 34, 69, 79, 23, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (352637) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 6 7), [17, 80, 20, 26, 72, 28, 52], ⟨areaIndex (4, 6, 7), true, ((mkRat (351) 2500))⟩⟩,
    ⟨.relation (.six 4 7 2 6 8 9), [28, 39, 42, 85, 29, 86, 59], ⟨areaIndex (2, 6, 9), true, ((mkRat (35523) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [15, 81, 34, 19, 16, 39, 55], ⟨areaIndex (3, 4, 9), true, ((mkRat (5281) 31250))⟩⟩,
    ⟨.relation (.six 6 7 1 3 4 8), [13, 40, 71, 20, 18, 82, 54], ⟨areaIndex (4, 6, 7), true, ((mkRat (71231) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [5, 40, 83, 8, 66, 76, 49], ⟨areaIndex (3, 6, 8), true, ((mkRat (157799) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [5, 41, 83, 84, 66, 37, 49], ⟨areaIndex (3, 6, 9), true, ((mkRat (122597) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 1 2 4 8), [69, 42, 26, 21, 18, 87, 52], ⟨areaIndex (4, 6, 9), true, ((mkRat (10643) 100000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [13, 43, 18, 35, 16, 39, 58], ⟨areaIndex (1, 7, 9), true, ((mkRat (3893) 25000))⟩⟩,
    ⟨.relation (.six 8 9 2 4 6 7), [25, 43, 89, 29, 85, 42, 62], ⟨areaIndex (2, 6, 7), true, ((mkRat (17129) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [88, 5, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (69777) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [75, 95, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (21441) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [76, 70, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (23041) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [92, 70, 84], ⟨areaIndex (0, 4, 9), true, ((mkRat (199831) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [87, 64, 21], ⟨areaIndex (1, 2, 9), true, ((mkRat (75643) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [82, 14, 20], ⟨areaIndex (1, 3, 7), true, ((mkRat (160161) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [93, 78, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (201677) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [73, 25, 30], ⟨areaIndex (2, 3, 4), true, ((mkRat (338773) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [25, 87, 92], ⟨areaIndex (2, 4, 9), true, ((mkRat (170761) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [57, 29, 81], ⟨areaIndex (2, 4, 9), false, ((mkRat (464651) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 8, 9)), [29, 87, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (82023) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [39, 81, 43], ⟨areaIndex (4, 7, 8), true, ((mkRat (340029) 1000000))⟩⟩,
    ⟨.support (.relation (.supportQuad (2, 8, 4, 1) [6, 9] true 2)) ⟨areaIndex (1, 2, 8), areaIndex (2, 4, 8), areaIndex (1, 2, 4), (mkRat (897) 1000)⟩, [12, 57], ⟨areaIndex (1, 2, 4), true, ((mkRat (7169) 50000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [102, 104], ⟨areaIndex (2, 3, 9), true, ((mkRat (1849) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [48, 75, 10, 95, 1, 13, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (111253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 4, 8, true⟩, [51, 94, 20, 64, 18, 26, 106], ⟨areaIndex (4, 6, 8), true, ((mkRat (209871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 4, 9, true⟩, [51, 94, 20, 64, 109, 103, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (126607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 3, 7, false⟩, [52, 105, 63, 64, 100, 24, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (1803) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 3, 7, false⟩, [52, 29, 78, 99, 100, 24, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (58873) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [53, 112, 20, 14, 16, 101], ⟨areaIndex (1, 6, 8), true, ((mkRat (203079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 3, 8, true⟩, [53, 112, 20, 14, 54, 34], ⟨areaIndex (3, 6, 8), false, ((mkRat (510497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [57, 110, 105, 25, 107, 12], ⟨areaIndex (1, 2, 6), true, ((mkRat (156789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 8, false⟩, [57, 110, 105, 25, 52, 18], ⟨areaIndex (1, 6, 8), false, ((mkRat (61191) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 2, 8, true⟩, [57, 110, 105, 25, 57], ⟨areaIndex (2, 6, 8), false, ((mkRat (408809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 4, 8, false⟩, [57, 110, 105, 25, 57], ⟨areaIndex (4, 6, 8), false, ((mkRat (72647) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 3, true⟩, [57, 81, 29, 103, 3, 47, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (735027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 3, true⟩, [104, 111, 87, 25, 3, 47, 120], ⟨areaIndex (0, 3, 6), false, ((mkRat (128681) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 4, true⟩, [104, 111, 87, 25, 4, 98], ⟨areaIndex (0, 4, 6), true, ((mkRat (191437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 8, true⟩, [104, 111, 87, 25, 26, 81], ⟨areaIndex (4, 6, 8), true, ((mkRat (27491) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 0, 3, true⟩, [118, 42, 29, 87, 3, 121, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (128343) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 1, 6, true⟩, [118, 42, 29, 87, 116, 117], ⟨areaIndex (1, 6, 9), false, ((mkRat (32771) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 1, 8, true⟩, [118, 42, 29, 87, 12, 114], ⟨areaIndex (1, 8, 9), true, ((mkRat (51019) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 3, 4, false⟩, [118, 42, 29, 87, 102, 30, 58], ⟨areaIndex (3, 4, 9), false, ((mkRat (124379) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 3, 8, false⟩, [118, 42, 29, 87, 68, 90], ⟨areaIndex (3, 8, 9), true, ((mkRat (26753) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 4, 6, true⟩, [118, 42, 29, 87, 25, 119], ⟨areaIndex (4, 6, 9), false, ((mkRat (6861) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 4, 8, true⟩, [118, 42, 29, 87, 26, 123], ⟨areaIndex (4, 8, 9), true, ((mkRat (207909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 7, 8, false⟩, [118, 42, 29, 87, 80, 40], ⟨areaIndex (7, 8, 9), true, ((mkRat (20393) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [58, 130, 128, 88, 5, 97], ⟨areaIndex (0, 4, 9), true, ((mkRat (432151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [115, 42, 128, 91, 13, 17, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (31721) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [59, 131, 130, 39, 5, 66, 96], ⟨areaIndex (0, 3, 9), true, ((mkRat (76037) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [59, 131, 130, 39, 17, 20, 114], ⟨areaIndex (1, 6, 9), true, ((mkRat (113259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [59, 131, 130, 39, 30, 112, 90], ⟨areaIndex (3, 6, 9), true, ((mkRat (169889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 8, true⟩, [59, 131, 130, 39, 58, 34], ⟨areaIndex (3, 8, 9), false, ((mkRat (219253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 7, 8, true⟩, [59, 131, 130, 39, 59], ⟨areaIndex (7, 8, 9), false, ((mkRat (204391) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [128, 134, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (580197) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [123, 122, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (100873) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [136, 14, 135], ⟨areaIndex (1, 3, 9), true, ((mkRat (94037) 250000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [93, 126, 131], ⟨areaIndex (1, 7, 8), true, ((mkRat (461761) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [57, 29, 130], ⟨areaIndex (2, 4, 9), false, ((mkRat (410771) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [143, 25, 111], ⟨areaIndex (2, 6, 9), false, ((mkRat (47791) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [88, 128, 130], ⟨areaIndex (3, 4, 8), true, ((mkRat (483913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [16, 20, 14, 142, 53], ⟨areaIndex (1, 6, 8), true, ((mkRat (3342) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [141, 20, 14, 93, 125], ⟨areaIndex (1, 3, 7), true, ((mkRat (377343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [145, 147, 34, 13, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (62231) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [148, 132, 39, 5, 49], ⟨areaIndex (3, 4, 9), true, ((mkRat (4037) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [127, 49, 39, 5, 132], ⟨areaIndex (3, 4, 7), false, ((mkRat (354217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [149, 140, 130, 5, 58], ⟨areaIndex (0, 4, 9), true, ((mkRat (469741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 6, 8, 9⟩), [26, 111, 25, 130, 143], ⟨areaIndex (4, 6, 8), true, ((mkRat (130487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 8⟩), [25, 146, 105, 17, 119], ⟨areaIndex (1, 2, 6), true, ((mkRat (34691) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 8, 9⟩), [105, 135, 153, 42, 144], ⟨areaIndex (1, 6, 8), true, ((mkRat (278769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [30, 154, 152, 14, 115], ⟨areaIndex (1, 4, 6), true, ((mkRat (98327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 4, 8, 9⟩), [152, 135, 155, 42, 129], ⟨areaIndex (1, 6, 8), true, ((mkRat (282043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 4, 8, 9⟩), [129, 117, 155, 42, 135], ⟨areaIndex (4, 6, 8), false, ((mkRat (36243) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 4, 8, 9⟩), [129, 117, 155, 42, 152], ⟨areaIndex (1, 6, 9), false, ((mkRat (15729) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 4, 8, 9⟩), [129, 117, 152, 135, 42], ⟨areaIndex (1, 4, 6), false, ((mkRat (16701) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 8, 9⟩), [144, 157, 25, 42, 111], ⟨areaIndex (2, 6, 8), false, ((mkRat (369473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 6⟩), [26, 156, 105, 18, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (264831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 4, 6, 9⟩), [26, 42, 29, 161, 160], ⟨areaIndex (4, 8, 9), true, ((mkRat (241347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [113, 151, 39, 134, 127], ⟨areaIndex (0, 7, 9), true, ((mkRat (1139) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [113, 133, 39, 141, 127], ⟨areaIndex (1, 7, 9), true, ((mkRat (50171) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 6, 8⟩), [162, 135, 133, 42, 129], ⟨areaIndex (1, 8, 9), true, ((mkRat (142599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 6, 8⟩), [108, 42, 29, 136, 144], ⟨areaIndex (3, 8, 9), true, ((mkRat (86301) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 6, 7⟩), [113, 111, 136, 39, 127], ⟨areaIndex (6, 7, 9), true, ((mkRat (123441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [113, 162, 166, 39, 127], ⟨areaIndex (7, 8, 9), true, ((mkRat (89383) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [127, 138, 166, 39, 162], ⟨areaIndex (3, 7, 9), false, ((mkRat (72079) 500000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [59, 124, 168, 5, 39, 139, 162], ⟨areaIndex (0, 3, 7), false, ((mkRat (104309) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [14, 140, 156, 5, 115, 44, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (251673) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 9), [147, 151, 113, 1, 164, 5, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (390289) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 8 9), [165, 5, 172, 140, 137, 44, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (63099) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 6 7 9), [20, 173, 167, 1, 164, 171, 158], ⟨areaIndex (0, 4, 7), true, ((mkRat (865697) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [5, 20, 174, 14, 170, 159, 150], ⟨areaIndex (0, 1, 6), true, ((mkRat (159501) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 9), [39, 175, 163, 155, 173, 20, 49], ⟨areaIndex (1, 6, 9), true, ((mkRat (115923) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 7 8 9), [169, 117, 168, 14, 166, 20, 34], ⟨areaIndex (1, 6, 9), false, ((mkRat (122889) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 7 8 9), [34, 176, 168, 14, 166, 20, 169], ⟨areaIndex (1, 6, 8), true, ((mkRat (301461) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 4 7 8 9), [168, 155, 162, 20, 39, 178, 177], ⟨areaIndex (4, 7, 8), true, ((mkRat (276911) 500000))⟩⟩]⟩, .interval 179 59⟩

def ppmp_node_rmmmmppmpEndInput : Box := [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]

def ppmp_node_rmmmmppmpEndFacts0 : List SFact := (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmmmmppmpEndSignData1 : List SignStep := (ppmp_node_rmmmmppmpEnd.signs.drop 0).take 8
def ppmp_node_rmmmmppmpEndFacts1 : List SFact := ppmp_node_rmmmmppmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmppmpEndFacts0
theorem ppmp_node_rmmmmppmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts0 ppmp_node_rmmmmppmpEndSignData1 = some ppmp_node_rmmmmppmpEndFacts1 := by
  decide +kernel

def ppmp_node_rmmmmppmpEndSignData2 : List SignStep := (ppmp_node_rmmmmppmpEnd.signs.drop 8).take 8
def ppmp_node_rmmmmppmpEndFacts2 : List SFact := ppmp_node_rmmmmppmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmppmpEndFacts1
theorem ppmp_node_rmmmmppmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts1 ppmp_node_rmmmmppmpEndSignData2 = some ppmp_node_rmmmmppmpEndFacts2 := by
  decide +kernel

def ppmp_node_rmmmmppmpEndSignData3 : List SignStep := (ppmp_node_rmmmmppmpEnd.signs.drop 16).take 6
def ppmp_node_rmmmmppmpEndFacts3 : List SFact := ppmp_node_rmmmmppmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmppmpEndFacts2
theorem ppmp_node_rmmmmppmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts2 ppmp_node_rmmmmppmpEndSignData3 = some ppmp_node_rmmmmppmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts0 ppmp_node_rmmmmppmpEnd.signs = some ppmp_node_rmmmmppmpEndFacts3 := by
  let chunks := ppmp_node_rmmmmppmpEndSignData1 ++ (ppmp_node_rmmmmppmpEndSignData2 ++ (ppmp_node_rmmmmppmpEndSignData3))
  have hSteps : chunks = ppmp_node_rmmmmppmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts0 steps = some ppmp_node_rmmmmppmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmmmmppmpEndSigns1_checked (replaySigns_compose ppmp_node_rmmmmppmpEndSigns2_checked (ppmp_node_rmmmmppmpEndSigns3_checked)))

theorem ppmp_node_rmmmmppmpEndSeeds0_checked :
    (listSlice ppmp_node_rmmmmppmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndSeeds1_checked :
    (listSlice ppmp_node_rmmmmppmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndSeeds2_checked :
    (listSlice ppmp_node_rmmmmppmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndSeeds3_checked :
    (listSlice ppmp_node_rmmmmppmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndSeeds4_checked :
    (listSlice ppmp_node_rmmmmppmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndSeeds5_checked :
    (listSlice ppmp_node_rmmmmppmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndSeeds6_checked :
    (listSlice ppmp_node_rmmmmppmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndSeeds7_checked :
    (listSlice ppmp_node_rmmmmppmpEnd.area.seeds (56,4)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndSeeds_checked : ppmp_node_rmmmmppmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmppmpEndSeeds0_checked, ppmp_node_rmmmmppmpEndSeeds1_checked, ppmp_node_rmmmmppmpEndSeeds2_checked, ppmp_node_rmmmmppmpEndSeeds3_checked, ppmp_node_rmmmmppmpEndSeeds4_checked, ppmp_node_rmmmmppmpEndSeeds5_checked, ppmp_node_rmmmmppmpEndSeeds6_checked, ppmp_node_rmmmmppmpEndSeeds7_checked]

def ppmp_node_rmmmmppmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (103051) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (204503) 500000))⟩,
    ⟨34, true, ((mkRat (948735756037) 1000000000000))⟩,
    ⟨38, true, ((mkRat (501767976913) 1000000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (16718766411) 125000000000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨268, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (25376983441) 125000000000))⟩,
    ⟨18, false, ((mkRat (91718380909) 125000000000))⟩,
    ⟨28, false, ((mkRat (176383) 200000))⟩,
    ⟨34, false, ((mkRat (989109943763) 1000000000000))⟩,
    ⟨38, false, ((mkRat (189535495567) 200000000000))⟩,
    ⟨47, false, ((mkRat (97004896283) 100000000000))⟩,
    ⟨49, false, ((mkRat (7688417971) 10000000000))⟩,
    ⟨127, false, ((mkRat (195190319939) 250000000000))⟩,
    ⟨128, false, ((mkRat (26697409931) 31250000000))⟩,
    ⟨137, false, ((mkRat (502531) 1000000))⟩,
    ⟨138, false, ((mkRat (167559624939) 200000000000))⟩,
    ⟨178, false, ((mkRat (343697944041) 500000000000))⟩,
    ⟨234, false, ((mkRat (660499818327) 1000000000000))⟩,
    ⟨248, false, ((mkRat (2224) 3125))⟩,
    ⟨348, false, ((mkRat (124343979) 195312500))⟩,
    ⟨478, false, ((mkRat (9869139) 19531250))⟩,
    ⟨268, false, ((mkRat (6571) 12500))⟩,
    ⟨468, false, ((mkRat (2123) 6250))⟩,
    ⟨489, false, ((mkRat (3193) 10000))⟩,
    ⟨168, true, ((mkRat (90033) 500000))⟩,
    ⟨126, true, ((mkRat (143123) 1000000))⟩,
    ⟨123, true, ((mkRat (142503) 1000000))⟩,
    ⟨37, true, ((mkRat (73339) 500000))⟩,
    ⟨347, true, ((mkRat (68143) 500000))⟩,
    ⟨238, true, ((mkRat (30961) 200000))⟩,
    ⟨124, true, ((mkRat (141601) 1000000))⟩,
    ⟨46, true, ((mkRat (191173) 1000000))⟩,
    ⟨348, true, ((mkRat (312067) 1000000))⟩,
    ⟨147, true, ((mkRat (4443) 31250))⟩,
    ⟨236, true, ((mkRat (152773) 1000000))⟩,
    ⟨189, true, ((mkRat (20521) 200000))⟩,
    ⟨389, true, ((mkRat (4707) 50000))⟩,
    ⟨468, true, ((mkRat (176647) 1000000))⟩,
    ⟨168, false, ((mkRat (9519) 25000))⟩,
    ⟨189, true, ((mkRat (77317) 500000))⟩,
    ⟨178, true, ((mkRat (158861) 500000))⟩,
    ⟨278, true, ((mkRat (8461) 50000))⟩,
    ⟨489, true, ((mkRat (154029) 1000000))⟩,
    ⟨367, true, ((mkRat (67161) 500000))⟩,
    ⟨347, true, ((mkRat (83541) 500000))⟩,
    ⟨69, true, ((mkRat (102059) 1000000))⟩,
    ⟨247, true, ((mkRat (352637) 1000000))⟩,
    ⟨467, true, ((mkRat (351) 2500))⟩,
    ⟨269, true, ((mkRat (35523) 250000))⟩,
    ⟨349, true, ((mkRat (5281) 31250))⟩,
    ⟨467, true, ((mkRat (71231) 500000))⟩,
    ⟨368, true, ((mkRat (157799) 500000))⟩,
    ⟨369, true, ((mkRat (122597) 1000000))⟩,
    ⟨469, true, ((mkRat (10643) 100000))⟩,
    ⟨179, true, ((mkRat (3893) 25000))⟩,
    ⟨267, true, ((mkRat (17129) 100000))⟩,
    ⟨39, true, ((mkRat (69777) 200000))⟩,
    ⟨38, true, ((mkRat (21441) 40000))⟩,
    ⟨48, true, ((mkRat (23041) 50000))⟩,
    ⟨49, true, ((mkRat (199831) 500000))⟩,
    ⟨129, true, ((mkRat (75643) 200000))⟩,
    ⟨137, true, ((mkRat (160161) 500000))⟩,
    ⟨178, true, ((mkRat (201677) 500000))⟩,
    ⟨234, true, ((mkRat (338773) 1000000))⟩,
    ⟨249, true, ((mkRat (170761) 500000))⟩,
    ⟨249, false, ((mkRat (464651) 1000000))⟩,
    ⟨268, true, ((mkRat (82023) 250000))⟩,
    ⟨478, true, ((mkRat (340029) 1000000))⟩,
    ⟨124, true, ((mkRat (7169) 50000))⟩,
    ⟨239, true, ((mkRat (1849) 10000))⟩,
    ⟨149, true, ((mkRat (111253) 1000000))⟩,
    ⟨468, true, ((mkRat (209871) 1000000))⟩,
    ⟨469, true, ((mkRat (126607) 1000000))⟩,
    ⟨367, true, ((mkRat (1803) 10000))⟩,
    ⟨379, true, ((mkRat (58873) 500000))⟩,
    ⟨168, true, ((mkRat (203079) 1000000))⟩,
    ⟨368, false, ((mkRat (510497) 1000000))⟩,
    ⟨126, true, ((mkRat (156789) 1000000))⟩,
    ⟨168, false, ((mkRat (61191) 200000))⟩,
    ⟨268, false, ((mkRat (408809) 1000000))⟩,
    ⟨468, false, ((mkRat (72647) 250000))⟩,
    ⟨39, false, ((mkRat (735027) 1000000))⟩,
    ⟨36, false, ((mkRat (128681) 200000))⟩,
    ⟨46, true, ((mkRat (191437) 1000000))⟩,
    ⟨468, true, ((mkRat (27491) 125000))⟩,
    ⟨39, false, ((mkRat (128343) 200000))⟩,
    ⟨169, false, ((mkRat (32771) 250000))⟩,
    ⟨189, true, ((mkRat (51019) 250000))⟩,
    ⟨349, false, ((mkRat (124379) 500000))⟩,
    ⟨389, true, ((mkRat (26753) 250000))⟩,
    ⟨469, false, ((mkRat (6861) 50000))⟩,
    ⟨489, true, ((mkRat (207909) 1000000))⟩,
    ⟨789, true, ((mkRat (20393) 200000))⟩,
    ⟨49, true, ((mkRat (432151) 1000000))⟩,
    ⟨149, true, ((mkRat (31721) 250000))⟩,
    ⟨39, true, ((mkRat (76037) 200000))⟩,
    ⟨169, true, ((mkRat (113259) 1000000))⟩,
    ⟨369, true, ((mkRat (169889) 1000000))⟩,
    ⟨389, false, ((mkRat (219253) 1000000))⟩,
    ⟨789, false, ((mkRat (204391) 1000000))⟩,
    ⟨38, true, ((mkRat (580197) 1000000))⟩,
    ⟨48, true, ((mkRat (100873) 200000))⟩,
    ⟨139, true, ((mkRat (94037) 250000))⟩,
    ⟨178, true, ((mkRat (461761) 1000000))⟩,
    ⟨249, false, ((mkRat (410771) 1000000))⟩,
    ⟨269, false, ((mkRat (47791) 250000))⟩,
    ⟨348, true, ((mkRat (483913) 1000000))⟩,
    ⟨168, true, ((mkRat (3342) 15625))⟩,
    ⟨137, true, ((mkRat (377343) 1000000))⟩,
    ⟨347, true, ((mkRat (62231) 250000))⟩,
    ⟨349, true, ((mkRat (4037) 20000))⟩,
    ⟨347, false, ((mkRat (354217) 1000000))⟩,
    ⟨49, true, ((mkRat (469741) 1000000))⟩,
    ⟨468, true, ((mkRat (130487) 500000))⟩,
    ⟨126, true, ((mkRat (34691) 200000))⟩,
    ⟨168, true, ((mkRat (278769) 1000000))⟩,
    ⟨146, true, ((mkRat (98327) 1000000))⟩,
    ⟨168, true, ((mkRat (282043) 1000000))⟩,
    ⟨468, false, ((mkRat (36243) 125000))⟩,
    ⟨169, false, ((mkRat (15729) 125000))⟩,
    ⟨146, false, ((mkRat (16701) 125000))⟩,
    ⟨268, false, ((mkRat (369473) 1000000))⟩,
    ⟨468, true, ((mkRat (264831) 1000000))⟩,
    ⟨489, true, ((mkRat (241347) 1000000))⟩,
    ⟨79, true, ((mkRat (1139) 3125))⟩,
    ⟨179, true, ((mkRat (50171) 250000))⟩,
    ⟨189, true, ((mkRat (142599) 500000))⟩,
    ⟨389, true, ((mkRat (86301) 500000))⟩,
    ⟨679, true, ((mkRat (123441) 1000000))⟩,
    ⟨789, true, ((mkRat (89383) 500000))⟩,
    ⟨379, false, ((mkRat (72079) 500000))⟩,
    ⟨37, false, ((mkRat (104309) 250000))⟩,
    ⟨46, true, ((mkRat (251673) 1000000))⟩,
    ⟨139, true, ((mkRat (390289) 1000000))⟩,
    ⟨49, true, ((mkRat (63099) 125000))⟩,
    ⟨47, true, ((mkRat (865697) 1000000))⟩,
    ⟨16, true, ((mkRat (159501) 500000))⟩,
    ⟨169, true, ((mkRat (115923) 1000000))⟩,
    ⟨169, false, ((mkRat (122889) 1000000))⟩,
    ⟨168, true, ((mkRat (301461) 1000000))⟩,
    ⟨478, true, ((mkRat (276911) 500000))⟩]
theorem ppmp_node_rmmmmppmpEndRecords_eq : ppmp_node_rmmmmppmpEndRecords = ppmp_node_rmmmmppmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmmppmpEndArea0_checked :
    ppmp_node_rmmmmppmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 ppmp_node_rmmmmppmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndArea1_checked :
    ppmp_node_rmmmmppmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 ppmp_node_rmmmmppmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndArea2_checked :
    ppmp_node_rmmmmppmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 ppmp_node_rmmmmppmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndArea3_checked :
    ppmp_node_rmmmmppmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 ppmp_node_rmmmmppmpEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndArea4_checked :
    ppmp_node_rmmmmppmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 ppmp_node_rmmmmppmpEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndArea5_checked :
    ppmp_node_rmmmmppmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 ppmp_node_rmmmmppmpEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndArea6_checked :
    ppmp_node_rmmmmppmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 ppmp_node_rmmmmppmpEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndArea7_checked :
    ppmp_node_rmmmmppmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 ppmp_node_rmmmmppmpEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndArea8_checked :
    ppmp_node_rmmmmppmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 ppmp_node_rmmmmppmpEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndArea9_checked :
    ppmp_node_rmmmmppmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 ppmp_node_rmmmmppmpEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmpEndArea_checked :
    ppmp_node_rmmmmppmpEnd.area.check .ppmp ppmp_node_rmmmmppmpEndInput ppmp_node_rmmmmppmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmmppmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12)] ppmp_node_rmmmmppmpEndRecords_eq (by decide +kernel) ppmp_node_rmmmmppmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmppmpEndArea0_checked, ppmp_node_rmmmmppmpEndArea1_checked, ppmp_node_rmmmmppmpEndArea2_checked, ppmp_node_rmmmmppmpEndArea3_checked, ppmp_node_rmmmmppmpEndArea4_checked, ppmp_node_rmmmmppmpEndArea5_checked, ppmp_node_rmmmmppmpEndArea6_checked, ppmp_node_rmmmmppmpEndArea7_checked, ppmp_node_rmmmmppmpEndArea8_checked, ppmp_node_rmmmmppmpEndArea9_checked]

theorem ppmp_node_rmmmmppmpEnd_checked : ppmp_node_rmmmmppmpEnd.check .ppmp ppmp_node_rmmmmppmpEndInput (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmmmmppmpEndSigns_checked ppmp_node_rmmmmppmpEndArea_checked
  rw [← ppmp_node_rmmmmppmpEndRecords_eq]
  decide +kernel

def ppmp_node_rmmmmppmp : Branch :=
  .area ppmp_node_rmmmmppmpEnd

theorem ppmp_node_rmmmmppmp_checked : ppmp_node_rmmmmppmp.check .ppmp [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))] (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmmmmppmpEnd.check .ppmp ppmp_node_rmmmmppmpEndInput (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmmmmppmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
