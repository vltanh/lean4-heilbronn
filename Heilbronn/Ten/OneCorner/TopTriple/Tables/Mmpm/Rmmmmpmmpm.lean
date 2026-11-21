module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmpmmpm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmmmpmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-24246868421) 125000000000)),
    .box (0, 3, 8) true ((mkRat (-98469104931) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-47346808119) 100000000000)),
    .box (0, 4, 6) false ((mkRat (-1881863291) 125000000000)),
    .box (0, 4, 8) false ((mkRat (-62892683887) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-28132347943) 125000000000)),
    .box (0, 8, 9) true ((mkRat (28351261861) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-179249966073) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-19252866671) 125000000000)),
    .box (1, 3, 8) true ((mkRat (61027863353) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-1277577369) 125000000000)),
    .box (1, 6, 7) true ((mkRat (-6808516407) 200000000000)),
    .box (1, 6, 9) true ((mkRat (3246137973) 62500000000)),
    .box (1, 7, 8) false ((mkRat (-8752651011) 62500000000)),
    .box (2, 4, 8) false ((mkRat (-1187589069) 15625000000)),
    .box (2, 4, 9) false ((mkRat (1471526921) 62500000000)),
    .box (2, 6, 7) false ((mkRat (-2754641127) 50000000000)),
    .box (2, 6, 8) false ((mkRat (-8587974087) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (855342401) 10000000000)),
    .box (2, 7, 9) true ((mkRat (-7237686529) 250000000000)),
    .box (2, 8, 9) true ((mkRat (90647495037) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (78234958307) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (5409457911) 62500000000)),
    .box (4, 6, 8) true ((mkRat (3789884483) 50000000000)),
    .box (4, 6, 9) true ((mkRat (27711549403) 500000000000)),
    .box (6, 8, 9) true ((mkRat (26291739441) 500000000000)),
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .capacity ⟨(1, 4, 9), [], 8, ((1, 8, 9), true)⟩ false ((mkRat (27978127983) 125000000000))],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (146009619) 500000000))),
    (.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (420777) 1000000))),
    (.floor (0, 2, 9) true, ((mkRat (264298870017) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (59448624673) 62500000000))),
    (.floor (0, 3, 7) true, ((mkRat (662949) 1000000))),
    (.floor (0, 3, 9) true, ((mkRat (47346808119) 100000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (697783603527) 1000000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [8], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (894921) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (24187029867) 125000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (894921) 1000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (122587173501) 200000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (458039357) 2500000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988133569283) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (898348760731) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (907935172661) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (53352156429) 62500000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (619838573731) 1000000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (613371114537) 1000000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (12448197) 31250000))),
    (.cap (1, 2, 7) true .box, ((mkRat (4900910503) 5000000000))),
    (.cap (1, 2, 9) true .box, ((mkRat (3106438137) 5000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (885447) 1000000))),
    (.cap (1, 4, 9) false .box, ((mkRat (27978127983) 125000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (131443257103) 250000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (896411) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (793724430717) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (64858107303) 125000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (33670093571) 62500000000)))], #[⟨.relation (.fan (1, 2, 4) 6), [45, 25, 16], ⟨areaIndex (1, 4, 6), false, ((mkRat (212343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [16, 1, 18, 0, 44], ⟨areaIndex (0, 1, 6), true, ((mkRat (149501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [14, 21, 15, 19, 46], ⟨areaIndex (1, 3, 4), true, ((mkRat (56003) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [24, 1, 19, 3, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (14369) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [28, 1, 57, 8, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (172653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [24, 6, 27, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (91813) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 9⟩), [24, 8, 30, 3, 40], ⟨areaIndex (2, 3, 9), true, ((mkRat (175927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [29, 59, 31, 19, 53], ⟨areaIndex (1, 3, 8), true, ((mkRat (19417) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [27, 31, 28, 29, 53], ⟨areaIndex (3, 4, 8), true, ((mkRat (141059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [63, 11, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (14973) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [60, 21, 27, 15, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (127051) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [27, 23, 30, 21, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (20439) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [25, 1, 16, 6, 55, 38, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (286429) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [58, 12, 18, 5, 16, 8, 37], ⟨areaIndex (2, 3, 6), true, ((mkRat (19443) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [27, 56, 10, 18, 7, 20, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (232711) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [15, 30, 21, 61, 17, 64, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (5541) 25000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [3, 66, 60, 13, 4, 30, 39], ⟨areaIndex (2, 7, 9), true, ((mkRat (162989) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [65, 33, 21, 31, 19, 32, 52], ⟨areaIndex (1, 8, 9), true, ((mkRat (24397) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [27, 6, 40], ⟨areaIndex (0, 4, 7), true, ((mkRat (746829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [27, 6, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (368621) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [68, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (42693) 125000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [23, 72, 33], ⟨areaIndex (1, 7, 8), true, ((mkRat (61597) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [34, 18, 67, 56, 11, 22, 64], ⟨areaIndex (4, 6, 9), true, ((mkRat (60903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [43, 77, 12, 9, 35, 49], ⟨areaIndex (1, 4, 6), false, ((mkRat (184283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [45, 25, 20, 16, 75, 60], ⟨areaIndex (2, 3, 6), true, ((mkRat (4137) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [45, 25, 20, 16, 19, 24, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (236389) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [48, 29, 76, 62, 34, 36], ⟨areaIndex (0, 1, 8), false, ((mkRat (400463) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [48, 30, 23, 70, 34, 40], ⟨areaIndex (0, 3, 9), false, ((mkRat (401457) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 30, 23, 70, 65, 52], ⟨areaIndex (3, 4, 9), false, ((mkRat (190097) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [52, 66, 30, 64, 75, 15, 17], ⟨areaIndex (1, 2, 9), true, ((mkRat (366053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [52, 66, 30, 64, 18, 20, 69], ⟨areaIndex (1, 6, 9), true, ((mkRat (23871) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [53, 33, 31, 29, 75, 17, 84], ⟨areaIndex (1, 2, 8), true, ((mkRat (102447) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [53, 33, 31, 29, 19, 70], ⟨areaIndex (1, 3, 8), true, ((mkRat (41029) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [53, 33, 31, 29, 18, 69, 85], ⟨areaIndex (1, 6, 8), true, ((mkRat (24553) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [53, 33, 31, 29, 27, 64], ⟨areaIndex (3, 4, 8), true, ((mkRat (151227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [54, 33, 32, 66, 15, 17, 86], ⟨areaIndex (1, 2, 9), true, ((mkRat (75221) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [54, 33, 32, 66, 65, 19, 87], ⟨areaIndex (1, 3, 9), true, ((mkRat (67781) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [54, 33, 32, 66, 20, 69, 88], ⟨areaIndex (1, 6, 9), true, ((mkRat (30691) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [77, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (153903) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [79, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (8787) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 73, 4, 74, 39], ⟨areaIndex (0, 2, 7), true, ((mkRat (384229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [60, 16, 25, 94, 45], ⟨areaIndex (2, 3, 6), true, ((mkRat (839) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [89, 74, 29, 6, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (125957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [64, 97, 31, 6, 82], ⟨areaIndex (3, 4, 8), true, ((mkRat (3143) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [27, 18, 80, 65, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (208567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [60, 29, 24, 98, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (98269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [98, 93, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (40073) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [30, 32, 31, 66, 83], ⟨areaIndex (7, 8, 9), true, ((mkRat (23311) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [25, 1, 16, 6, 78, 38, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (59867) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [27, 56, 73, 18, 74, 20, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (9787) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 102, 73, 31, 74, 32, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (71407) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [101, 6, 82], ⟨areaIndex (0, 4, 9), true, ((mkRat (61711) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [101, 6, 43], ⟨areaIndex (0, 3, 9), true, ((mkRat (491631) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [96, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (1769) 5000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [100, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (284269) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 31, 102], ⟨areaIndex (3, 7, 9), true, ((mkRat (69811) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [66, 32, 102], ⟨areaIndex (4, 7, 8), true, ((mkRat (288439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [34, 18, 103, 56, 106, 22, 101], ⟨areaIndex (4, 6, 9), true, ((mkRat (126641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 4, false⟩, [37, 92, 12, 56, 35, 49], ⟨areaIndex (1, 4, 6), false, ((mkRat (18379) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [39, 99, 9, 103, 105, 31, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (66829) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [45, 25, 20, 16, 108, 60], ⟨areaIndex (2, 3, 6), true, ((mkRat (84171) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [45, 25, 20, 16, 19, 109, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (237793) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [46, 71, 23, 90, 48, 50], ⟨areaIndex (3, 7, 9), false, ((mkRat (511567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 1, false⟩, [48, 110, 23, 91, 34, 36], ⟨areaIndex (0, 1, 9), false, ((mkRat (61269) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [48, 110, 23, 91, 34, 40], ⟨areaIndex (0, 3, 9), false, ((mkRat (802913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 110, 23, 91, 65, 52], ⟨areaIndex (3, 4, 9), false, ((mkRat (75981) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 110, 23, 91, 21, 27], ⟨areaIndex (4, 7, 9), true, ((mkRat (102221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 111, 29, 98, 6, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (51483) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [52, 111, 29, 98, 60, 109], ⟨areaIndex (2, 3, 8), true, ((mkRat (99313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [52, 121, 110, 101, 3, 4, 95], ⟨areaIndex (0, 2, 9), true, ((mkRat (26713) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [52, 121, 110, 101, 18, 20, 104], ⟨areaIndex (1, 6, 9), true, ((mkRat (12363) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [117, 102, 31, 29, 108, 17, 90], ⟨areaIndex (1, 2, 8), true, ((mkRat (420389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [117, 102, 31, 29, 19, 91], ⟨areaIndex (1, 3, 8), true, ((mkRat (87727) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [117, 102, 31, 29, 18, 104, 125], ⟨areaIndex (1, 6, 8), true, ((mkRat (63071) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [54, 102, 32, 121, 15, 17, 126], ⟨areaIndex (1, 2, 9), true, ((mkRat (378123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [54, 102, 32, 121, 65, 19, 127], ⟨areaIndex (1, 3, 9), true, ((mkRat (278583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [54, 102, 32, 121, 20, 104, 128], ⟨areaIndex (1, 6, 9), true, ((mkRat (3921) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [112, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (312641) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [115, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (177171) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [123, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (285313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [134, 6, 27, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (23371) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [101, 122, 31, 6, 119], ⟨areaIndex (3, 4, 8), true, ((mkRat (161563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [27, 18, 116, 65, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (209373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [135, 29, 134, 136, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (101889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [136, 132, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (81399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [135, 21, 27, 15, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (63699) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [110, 32, 31, 121, 120], ⟨areaIndex (7, 8, 9), true, ((mkRat (93381) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [25, 1, 16, 6, 113, 38, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (149781) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [133, 12, 18, 124, 16, 107, 118], ⟨areaIndex (2, 3, 6), true, ((mkRat (168957) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [114, 0, 105, 16, 12, 126, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (33701) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [3, 121, 135, 13, 4, 110, 39], ⟨areaIndex (2, 7, 9), true, ((mkRat (40931) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 141, 73, 31, 74, 32, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (8931) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [143, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (354957) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [138, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (287889) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 31, 141], ⟨areaIndex (3, 7, 9), true, ((mkRat (279381) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [121, 32, 141], ⟨areaIndex (4, 7, 8), true, ((mkRat (144301) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [81, 128, 144, 56, 132, 22, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (15949) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 4, false⟩, [118, 131, 12, 56, 35, 49], ⟨areaIndex (1, 4, 6), false, ((mkRat (4591) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [39, 137, 9, 142, 146, 31, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (2677) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [45, 25, 20, 16, 147, 135], ⟨areaIndex (2, 3, 6), true, ((mkRat (42543) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [45, 25, 20, 16, 19, 148, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (119379) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [46, 145, 23, 129, 48, 50], ⟨areaIndex (3, 7, 9), false, ((mkRat (31859) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 1, false⟩, [48, 149, 23, 130, 34, 36], ⟨areaIndex (0, 1, 9), false, ((mkRat (612551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 149, 23, 130, 140, 52], ⟨areaIndex (3, 4, 9), false, ((mkRat (94881) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 149, 23, 130, 21, 27], ⟨areaIndex (4, 7, 9), true, ((mkRat (20447) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 150, 29, 136, 6, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (130757) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [52, 150, 29, 136, 135, 148], ⟨areaIndex (2, 3, 8), true, ((mkRat (102413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [156, 141, 31, 29, 147, 17, 129], ⟨areaIndex (1, 2, 8), true, ((mkRat (42173) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [156, 141, 31, 29, 19, 130], ⟨areaIndex (1, 3, 8), true, ((mkRat (88721) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [156, 141, 31, 29, 18, 104, 131], ⟨areaIndex (1, 6, 8), true, ((mkRat (31649) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [54, 141, 32, 159, 15, 17, 162], ⟨areaIndex (1, 2, 9), true, ((mkRat (378381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [54, 141, 32, 159, 140, 19, 163], ⟨areaIndex (1, 3, 9), true, ((mkRat (35003) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [54, 141, 32, 159, 20, 104, 164], ⟨areaIndex (1, 6, 9), true, ((mkRat (125559) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [151, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (39199) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [154, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (89043) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [161, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (288413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [135, 16, 25, 169, 45], ⟨areaIndex (2, 3, 6), true, ((mkRat (21307) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [136, 1, 140, 160, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (22613) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [170, 6, 27, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (188609) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [139, 160, 31, 6, 119], ⟨areaIndex (3, 4, 8), true, ((mkRat (163197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [27, 18, 155, 140, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (210301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [173, 29, 170, 174, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (51749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [174, 168, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (163579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [173, 21, 27, 15, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (7973) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [149, 32, 31, 159, 158], ⟨areaIndex (7, 8, 9), true, ((mkRat (11689) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [25, 1, 16, 6, 152, 38, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (299631) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [153, 0, 146, 16, 12, 162, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (8441) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [3, 159, 173, 13, 4, 149, 39], ⟨areaIndex (2, 7, 9), true, ((mkRat (164093) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 179, 73, 31, 74, 32, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (285949) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [171, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (44557) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [176, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (144749) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [52, 174, 29], ⟨areaIndex (4, 7, 8), false, ((mkRat (67191) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 31, 179], ⟨areaIndex (3, 7, 9), true, ((mkRat (34939) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [159, 32, 179], ⟨areaIndex (4, 7, 8), true, ((mkRat (288747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [81, 164, 181, 56, 168, 22, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (127867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 4, false⟩, [157, 167, 12, 56, 35, 49], ⟨areaIndex (1, 4, 6), false, ((mkRat (183627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [39, 175, 9, 180, 183, 31, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (8379) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [45, 25, 20, 16, 184, 173], ⟨areaIndex (2, 3, 6), true, ((mkRat (171289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [45, 25, 20, 16, 19, 185, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (239187) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [46, 182, 23, 165, 48, 50], ⟨areaIndex (3, 7, 9), false, ((mkRat (509511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 1, false⟩, [48, 187, 23, 166, 34, 36], ⟨areaIndex (0, 1, 9), false, ((mkRat (612419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [48, 187, 23, 166, 34, 40], ⟨areaIndex (0, 3, 9), false, ((mkRat (25091) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 187, 23, 166, 178, 52], ⟨areaIndex (3, 4, 9), false, ((mkRat (379261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 187, 23, 166, 21, 27], ⟨areaIndex (4, 7, 9), true, ((mkRat (102249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 188, 29, 174, 6, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (32879) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [52, 188, 29, 174, 173, 185], ⟨areaIndex (2, 3, 8), true, ((mkRat (103721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [194, 179, 31, 29, 184, 17, 165], ⟨areaIndex (1, 2, 8), true, ((mkRat (422759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [194, 179, 31, 29, 18, 104, 167], ⟨areaIndex (1, 6, 8), true, ((mkRat (126627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [186, 179, 32, 198, 15, 17, 201], ⟨areaIndex (1, 2, 9), true, ((mkRat (378801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [186, 179, 32, 198, 178, 19, 172], ⟨areaIndex (1, 3, 9), true, ((mkRat (28259) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [186, 179, 32, 198, 20, 104, 202], ⟨areaIndex (1, 6, 9), true, ((mkRat (62819) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [189, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (313867) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [192, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (357289) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [200, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (289721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [173, 16, 25, 207, 45], ⟨areaIndex (2, 3, 6), true, ((mkRat (171483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [174, 1, 178, 199, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (182533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [208, 6, 27, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (378603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [177, 199, 31, 6, 196], ⟨areaIndex (3, 4, 8), true, ((mkRat (163761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [27, 18, 193, 178, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (52683) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [211, 29, 208, 212, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (20827) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [212, 206, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (163839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [211, 21, 27, 15, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (3191) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [187, 32, 31, 198, 197], ⟨areaIndex (7, 8, 9), true, ((mkRat (93613) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [25, 1, 16, 6, 190, 38, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (299637) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [191, 0, 183, 16, 12, 201, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (84549) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [3, 198, 211, 13, 4, 187, 39], ⟨areaIndex (2, 7, 9), true, ((mkRat (4107) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 217, 73, 31, 74, 32, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (28607) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [209, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (357483) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [214, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (58027) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [52, 212, 29], ⟨areaIndex (4, 7, 8), false, ((mkRat (134241) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 31, 217], ⟨areaIndex (3, 7, 9), true, ((mkRat (279613) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [198, 32, 217], ⟨areaIndex (4, 7, 8), true, ((mkRat (144431) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [81, 202, 219, 56, 206, 22, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (127919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 4, false⟩, [195, 205, 12, 56, 35, 49], ⟨areaIndex (1, 4, 6), false, ((mkRat (91807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [39, 213, 9, 218, 221, 31, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (67087) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [45, 25, 20, 16, 222, 211], ⟨areaIndex (2, 3, 6), true, ((mkRat (42963) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [45, 25, 20, 16, 19, 223, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (478713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [46, 220, 23, 203, 48, 50], ⟨areaIndex (3, 7, 9), false, ((mkRat (127283) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 1, false⟩, [48, 225, 23, 204, 34, 36], ⟨areaIndex (0, 1, 9), false, ((mkRat (612317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 225, 23, 204, 216, 52], ⟨areaIndex (3, 4, 9), false, ((mkRat (47387) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 225, 23, 204, 21, 27], ⟨areaIndex (4, 7, 9), true, ((mkRat (5113) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 226, 29, 212, 6, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (65889) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [52, 226, 29, 212, 211, 223], ⟨areaIndex (2, 3, 8), true, ((mkRat (104221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [232, 217, 31, 29, 222, 17, 203], ⟨areaIndex (1, 2, 8), true, ((mkRat (423537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [232, 217, 31, 29, 18, 104, 205], ⟨areaIndex (1, 6, 8), true, ((mkRat (126667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [224, 217, 32, 235, 15, 17, 238], ⟨areaIndex (1, 2, 9), true, ((mkRat (379057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [224, 217, 32, 235, 216, 19, 210], ⟨areaIndex (1, 3, 9), true, ((mkRat (283799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [224, 217, 32, 235, 20, 104, 239], ⟨areaIndex (1, 6, 9), true, ((mkRat (125681) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [227, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (313919) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [230, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (89463) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [48, 241, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (63581) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [237, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (290221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [211, 16, 25, 244, 45], ⟨areaIndex (2, 3, 6), true, ((mkRat (85969) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [212, 1, 216, 236, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (183103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [246, 6, 27, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (379133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [215, 236, 31, 6, 196], ⟨areaIndex (3, 4, 8), true, ((mkRat (163953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [27, 18, 231, 216, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (210907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [249, 29, 246, 250, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (104371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [250, 243, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (163919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [249, 21, 27, 15, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (51067) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [225, 32, 31, 235, 234], ⟨areaIndex (7, 8, 9), true, ((mkRat (93681) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [25, 1, 16, 6, 228, 38, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (299643) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [229, 0, 221, 16, 12, 238, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (33857) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 255, 73, 31, 74, 32, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (35769) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [247, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (178969) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [252, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (290371) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [52, 250, 29], ⟨areaIndex (4, 7, 8), false, ((mkRat (134193) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 31, 255], ⟨areaIndex (3, 7, 9), true, ((mkRat (279681) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [235, 32, 255], ⟨areaIndex (4, 7, 8), true, ((mkRat (288941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [81, 239, 257, 56, 243, 22, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (63969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 4, false⟩, [233, 242, 12, 56, 35, 49], ⟨areaIndex (1, 4, 6), false, ((mkRat (36721) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [39, 251, 9, 256, 258, 31, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (67113) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [45, 25, 20, 16, 259, 249], ⟨areaIndex (2, 3, 6), true, ((mkRat (86041) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [45, 25, 20, 16, 19, 260, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (478839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 1, false⟩, [48, 262, 23, 241, 34, 36], ⟨areaIndex (0, 1, 9), false, ((mkRat (76531) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [48, 262, 23, 241, 34, 40], ⟨areaIndex (0, 3, 9), false, ((mkRat (802911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 262, 23, 241, 254, 52], ⟨areaIndex (3, 4, 9), false, ((mkRat (189499) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 262, 23, 241, 21, 27], ⟨areaIndex (4, 7, 9), true, ((mkRat (102267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 263, 29, 250, 6, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (131867) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [52, 263, 29, 250, 249, 260], ⟨areaIndex (2, 3, 8), true, ((mkRat (52201) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [245, 255, 31, 29, 259, 17, 240], ⟨areaIndex (1, 2, 8), true, ((mkRat (84787) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [245, 255, 31, 29, 18, 104, 242], ⟨areaIndex (1, 6, 8), true, ((mkRat (126707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [261, 255, 32, 272, 15, 17, 275], ⟨areaIndex (1, 2, 9), true, ((mkRat (37917) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [261, 255, 32, 272, 254, 19, 248], ⟨areaIndex (1, 3, 9), true, ((mkRat (142113) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [261, 255, 32, 272, 20, 104, 276], ⟨areaIndex (1, 6, 9), true, ((mkRat (1257) 10000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [264, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (156969) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [267, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (179041) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [48, 278, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (508221) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [274, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (145201) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [249, 16, 25, 281, 45], ⟨areaIndex (2, 3, 6), true, ((mkRat (34423) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [250, 1, 254, 273, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (183299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [283, 6, 27, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (94831) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [253, 273, 31, 6, 270], ⟨areaIndex (3, 4, 8), true, ((mkRat (10251) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [27, 18, 268, 254, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (105487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [286, 29, 283, 287, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (52227) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [287, 280, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (81973) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [286, 21, 27, 15, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (51071) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [262, 32, 31, 272, 271], ⟨areaIndex (7, 8, 9), true, ((mkRat (93723) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [25, 1, 16, 6, 265, 38, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (299647) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [266, 0, 258, 16, 12, 275, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (169381) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 292, 73, 31, 74, 32, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (143101) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [284, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (71623) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [289, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (145227) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [52, 287, 29], ⟨areaIndex (4, 7, 8), false, ((mkRat (536709) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 31, 292], ⟨areaIndex (3, 7, 9), true, ((mkRat (279723) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [272, 32, 292], ⟨areaIndex (4, 7, 8), true, ((mkRat (28899) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [81, 276, 294, 56, 280, 22, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (7997) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 4, false⟩, [269, 279, 12, 56, 35, 49], ⟨areaIndex (1, 4, 6), false, ((mkRat (459) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [39, 288, 9, 293, 295, 31, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (537) 4000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [45, 25, 20, 16, 296, 286], ⟨areaIndex (2, 3, 6), true, ((mkRat (21521) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [45, 25, 20, 16, 19, 297, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (478883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 1, false⟩, [48, 299, 23, 278, 34, 36], ⟨areaIndex (0, 1, 9), false, ((mkRat (306103) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 299, 23, 278, 291, 52], ⟨areaIndex (3, 4, 9), false, ((mkRat (189471) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 299, 23, 278, 21, 27], ⟨areaIndex (4, 7, 9), true, ((mkRat (102271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 300, 29, 287, 6, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (263793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [52, 300, 29, 287, 286, 297], ⟨areaIndex (2, 3, 8), true, ((mkRat (6529) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [282, 292, 31, 29, 296, 17, 277], ⟨areaIndex (1, 2, 8), true, ((mkRat (106031) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [282, 292, 31, 29, 18, 104, 279], ⟨areaIndex (1, 6, 8), true, ((mkRat (126739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [298, 292, 32, 308, 15, 17, 311], ⟨areaIndex (1, 2, 9), true, ((mkRat (379219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [298, 292, 32, 308, 291, 19, 285], ⟨areaIndex (1, 3, 9), true, ((mkRat (91) 320))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [298, 292, 32, 308, 20, 104, 312], ⟨areaIndex (1, 6, 9), true, ((mkRat (125711) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [301, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (9811) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [304, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (44771) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [48, 314, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (63509) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [310, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (9077) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [286, 16, 25, 317, 45], ⟨areaIndex (2, 3, 6), true, ((mkRat (8609) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [287, 1, 291, 309, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (183363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [319, 6, 27, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (37939) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [290, 309, 31, 6, 270], ⟨areaIndex (3, 4, 8), true, ((mkRat (164037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [27, 18, 305, 291, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (210997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [322, 29, 319, 323, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (52241) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [323, 316, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (40989) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [322, 21, 27, 15, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (255361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [299, 32, 31, 308, 307], ⟨areaIndex (7, 8, 9), true, ((mkRat (93749) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [25, 1, 16, 6, 302, 38, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (299649) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [303, 0, 295, 16, 12, 311, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (42357) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 328, 73, 31, 74, 32, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (286233) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [320, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (17909) 50000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [325, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (145241) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [52, 323, 29], ⟨areaIndex (4, 7, 8), false, ((mkRat (33543) 62500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 31, 328], ⟨areaIndex (3, 7, 9), true, ((mkRat (279749) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [308, 32, 328], ⟨areaIndex (4, 7, 8), true, ((mkRat (14451) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [81, 312, 330, 56, 316, 22, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (127963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 4, false⟩, [306, 315, 12, 56, 35, 49], ⟨areaIndex (1, 4, 6), false, ((mkRat (183597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [39, 324, 9, 329, 331, 31, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (134261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 335, 23, 314, 327, 52], ⟨areaIndex (3, 4, 9), false, ((mkRat (37891) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 335, 23, 314, 21, 27], ⟨areaIndex (4, 7, 9), true, ((mkRat (51137) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 336, 29, 323, 6, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (65953) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [52, 336, 29, 323, 322, 333], ⟨areaIndex (2, 3, 8), true, ((mkRat (20897) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [318, 328, 31, 29, 332, 17, 313], ⟨areaIndex (1, 2, 8), true, ((mkRat (424193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [318, 328, 31, 29, 18, 104, 315], ⟨areaIndex (1, 6, 8), true, ((mkRat (507) 4000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [334, 328, 32, 341, 327, 19, 321], ⟨areaIndex (1, 3, 9), true, ((mkRat (11377) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [334, 328, 32, 341, 20, 104, 345], ⟨areaIndex (1, 6, 9), true, ((mkRat (62857) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [337, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (313963) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [48, 346, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (254011) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [343, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (58097) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [323, 1, 327, 342, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (36677) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [350, 6, 27, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (94853) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [326, 342, 31, 6, 270], ⟨areaIndex (3, 4, 8), true, ((mkRat (41011) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [352, 29, 350, 353, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (104491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [353, 348, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (163961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [352, 21, 27, 15, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (63841) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [335, 32, 31, 341, 340], ⟨areaIndex (7, 8, 9), true, ((mkRat (23441) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [25, 1, 16, 6, 338, 38, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (299651) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [339, 0, 331, 16, 12, 344, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (21181) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [354, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (290491) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [52, 353, 29], ⟨areaIndex (4, 7, 8), false, ((mkRat (536681) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 31, 357], ⟨areaIndex (3, 7, 9), true, ((mkRat (69941) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [341, 32, 357], ⟨areaIndex (4, 7, 8), true, ((mkRat (144519) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [81, 345, 359, 56, 348, 22, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (3999) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 362, 23, 346, 356, 52], ⟨areaIndex (3, 4, 9), false, ((mkRat (378891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 362, 23, 346, 21, 27], ⟨areaIndex (4, 7, 9), true, ((mkRat (25569) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 363, 29, 353, 6, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (263819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [52, 363, 29, 353, 352, 360], ⟨areaIndex (2, 3, 8), true, ((mkRat (26123) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [349, 357, 31, 29, 18, 104, 347], ⟨areaIndex (1, 6, 8), true, ((mkRat (63377) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [361, 357, 32, 366, 356, 19, 351], ⟨areaIndex (1, 3, 9), true, ((mkRat (284443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [361, 357, 32, 366, 20, 104, 369], ⟨areaIndex (1, 6, 9), true, ((mkRat (25143) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [371, 56, 12], ⟨areaIndex (0, 1, 9), true, ((mkRat (46027) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [364, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (19623) 62500))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [368, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (72623) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [374, 6, 27, 3, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (18971) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [355, 367, 31, 6, 270], ⟨areaIndex (3, 4, 8), true, ((mkRat (164047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [375, 29, 374, 376, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (20899) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [376, 373, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (163963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [375, 21, 27, 15, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (51073) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [362, 32, 31, 366, 365], ⟨areaIndex (7, 8, 9), true, ((mkRat (23443) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [379, 380, 21, 31, 19, 32, 52], ⟨areaIndex (1, 8, 9), true, ((mkRat (122381) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [375, 38, 39], ⟨areaIndex (0, 2, 4), false, ((mkRat (79193) 100000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [23, 381, 380], ⟨areaIndex (1, 7, 8), true, ((mkRat (309153) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [377, 26, 29], ⟨areaIndex (2, 3, 7), true, ((mkRat (58099) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 31, 380], ⟨areaIndex (3, 7, 9), true, ((mkRat (69943) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [366, 32, 380], ⟨areaIndex (4, 7, 8), true, ((mkRat (36131) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [45, 25, 20, 16, 19, 384, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (95781) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 385, 23, 370, 379, 52], ⟨areaIndex (3, 4, 9), false, ((mkRat (378881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 386, 29, 376, 6, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (263821) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 382 (0, 2, 4) true, [((mkRat (79193) 100000), []), (-1, [1])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 384 (2, 3, 7) true, [((mkRat (-58099) 200000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 15 (1, 2, 4) true, [((mkRat (-279) 1000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 27 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 387 (3, 6, 7) false, [((mkRat (-95781) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 56 (0, 1, 6) false, [((mkRat (-149501) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 386 (4, 7, 8) false, [((mkRat (-36131) 125000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 376 (3, 4, 8) false, [((mkRat (-1164047) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 385 (3, 7, 9) true, [((mkRat (-69943) 250000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 378 (3, 4, 9) false, [((mkRat (-1163963) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 372 (0, 1, 9) false, [((mkRat (-46027) 125000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 18 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 23 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 25 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 26 (2, 7, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 9]), (1, [1, 11]), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.endpoint 358 (0, 3, 6) true, [((mkRat (-299651) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 383 (1, 7, 8) false, [((mkRat (-309153) 1000000), []), (1, [0, 8]), (-1, [0, 10]), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (321) 625), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 389, (mkRat (263821) 1000000)⟩, ⟨.record 31, (mkRat (93) 1000)⟩, ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 6, (mkRat (59448624673) 62500000000)⟩, ⟨.record 270, (mkRat (802911) 1000000)⟩, ⟨.record 373, (mkRat (19623) 62500)⟩, ⟨.record 388, (mkRat (378881) 1000000)⟩⟩, true, ⟨.record 39, (mkRat (988133569283) 1000000000000)⟩⟩, [((mkRat (-88143409673) 62500000000), []), ((mkRat (88143409673) 62500000000), [2, 3]), ((mkRat (-88143409673) 62500000000), [2, 12]), ((mkRat (-988133569283) 1000000000000), [3, 13]), ((mkRat (988133569283) 1000000000000), [12]), ((mkRat (88143409673) 62500000000), [13])]⟩,
    ⟨.endpoint 29 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩],
    [⟨0, 2, true, ((mkRat (14327) 125000))⟩,
    ⟨1, 1, false, ((mkRat (79193) 100000))⟩,
    ⟨2, 3, true, ((mkRat (103919) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (8581) 12500))⟩,
    ⟨4, 0, false, ((mkRat (866493) 1000000))⟩,
    ⟨4, 1, true, ((mkRat (26337) 62500))⟩,
    ⟨5, 2, false, ((mkRat (225517) 1000000))⟩,
    ⟨5, 3, false, ((mkRat (1351) 6250))⟩,
    ⟨5, 8, true, ((mkRat (887759) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (889099) 1000000))⟩,
    ⟨6, 6, false, ((mkRat (4591) 10000))⟩,
    ⟨7, 6, true, ((mkRat (34507) 200000))⟩,
    ⟨8, 11, false, ((mkRat (677431) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (50183) 125000))⟩,
    ⟨10, 12, false, ((mkRat (684011) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (20837) 50000))⟩,
    ⟨12, 12, true, ((mkRat (424949) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (662903) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (432407) 500000))⟩,
    ⟨15, 6, false, ((mkRat (224049) 500000))⟩,
    ⟨16, 10, true, ((mkRat (701621) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (159713) 500000))⟩,
    ⟨18, 11, false, ((mkRat (27073) 40000))⟩,
    ⟨19, 13, true, ((mkRat (126669) 200000))⟩,
    ⟨0, 2, true, ((mkRat (135473) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (107329) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (681573) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (864981) 1000000))⟩,
    ⟨4, 1, true, ((mkRat (421519) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (111279) 500000))⟩,
    ⟨5, 3, false, ((mkRat (197249) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (2844) 3125))⟩,
    ⟨5, 9, true, ((mkRat (182583) 200000))⟩,
    ⟨6, 6, false, ((mkRat (8921) 20000))⟩,
    ⟨7, 6, true, ((mkRat (172837) 1000000))⟩,
    ⟨20, 10, false, ((mkRat (892427) 1000000))⟩,
    ⟨8, 11, false, ((mkRat (676199) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (16937) 40000))⟩,
    ⟨10, 12, false, ((mkRat (169097) 250000))⟩,
    ⟨11, 12, true, ((mkRat (109143) 250000))⟩,
    ⟨13, 7, false, ((mkRat (660947) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (863307) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (108467) 250000))⟩,
    ⟨16, 10, true, ((mkRat (721387) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (64613) 200000))⟩,
    ⟨19, 13, true, ((mkRat (652223) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (136449) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (26879) 250000))⟩,
    ⟨3, 1, false, ((mkRat (677813) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (414943) 500000))⟩,
    ⟨4, 1, true, ((mkRat (464409) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (55599) 250000))⟩,
    ⟨5, 3, false, ((mkRat (98171) 500000))⟩,
    ⟨5, 8, true, ((mkRat (455587) 500000))⟩,
    ⟨5, 9, true, ((mkRat (914053) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (90073) 500000))⟩,
    ⟨20, 10, false, ((mkRat (446153) 500000))⟩,
    ⟨8, 11, false, ((mkRat (676131) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (424461) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (338011) 500000))⟩,
    ⟨11, 12, true, ((mkRat (438659) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (221847) 500000))⟩,
    ⟨13, 7, false, ((mkRat (12549) 20000))⟩,
    ⟨14, 13, false, ((mkRat (53377) 62500))⟩,
    ⟨15, 6, false, ((mkRat (429267) 1000000))⟩,
    ⟨16, 10, true, ((mkRat (747043) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (324231) 1000000))⟩,
    ⟨18, 11, false, ((mkRat (672527) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (81639) 125000))⟩],
    [((mkRat (347) 500), (mkRat (414943) 500000)), ((mkRat (464409) 1000000), (mkRat (677813) 1000000)), ((mkRat (136449) 1000000), (mkRat (55599) 250000)), ((mkRat (26879) 250000), (mkRat (98171) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (90073) 500000), (mkRat (429267) 1000000)), ((mkRat (324231) 1000000), (mkRat (12549) 20000)), ((mkRat (455587) 500000), 1), ((mkRat (914053) 1000000), 1), ((mkRat (747043) 1000000), (mkRat (446153) 500000)), ((mkRat (424461) 1000000), (mkRat (672527) 1000000)), ((mkRat (221847) 500000), (mkRat (338011) 500000)), ((mkRat (81639) 125000), (mkRat (53377) 62500))]⟩⟩

def mmpm_node_rmmmmpmmpmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-57190934067) 250000000000)),
    .box (0, 3, 8) true ((mkRat (-28251964353) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-62845926411) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-569512121) 10000000000)),
    .box (0, 4, 8) false ((mkRat (-307498851883) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-8625364033) 31250000000)),
    .box (0, 8, 9) true ((mkRat (-16629850111) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-335750803793) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-124197861811) 500000000000)),
    .box (1, 3, 8) true ((mkRat (-4839615207) 100000000000)),
    .box (1, 3, 9) true ((mkRat (-4638283403) 50000000000)),
    .box (1, 6, 7) true ((mkRat (-50140148719) 500000000000)),
    .box (1, 6, 8) true ((mkRat (65988486263) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-2993991651) 250000000000)),
    .box (1, 7, 8) false ((mkRat (-183954692581) 1000000000000)),
    .box (1, 8, 9) true ((mkRat (43958628349) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-273595662131) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-10041935969) 125000000000)),
    .box (2, 6, 7) false ((mkRat (-176976713241) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-26638778229) 250000000000)),
    .box (2, 6, 9) false ((mkRat (-4977017577) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-2004364567) 25000000000)),
    .box (2, 8, 9) true ((mkRat (-42276200957) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-12863918967) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (-1280616519) 62500000000)),
    .box (4, 6, 8) true ((mkRat (-53075535061) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (-56760501) 5000000000)),
    .box (6, 7, 8) false ((mkRat (1419093137) 125000000000)),
    .box (6, 8, 9) true ((mkRat (3902445819) 500000000000))],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (161149923) 500000000))),
    (.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (464409) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (119541790571) 125000000000))),
    (.floor (0, 3, 7) true, ((mkRat (691657) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (28251964353) 125000000000))),
    (.floor (0, 3, 9) true, ((mkRat (62845926411) 125000000000))),
    (.floor (0, 4, 7) false, ((mkRat (44677) 62500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (734549349677) 1000000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 7) false, ((mkRat (3800091589) 31250000000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (387883236479) 1000000000000))),
    (.floor (2, 3, 6) true, ((mkRat (138376866351) 1000000000000))),
    (.cost (2, 3, 7) true [8], ((mkRat (279) 1000))),
    (.floor (2, 3, 9) true, ((mkRat (210668576103) 1000000000000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (414943) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (40735369253) 250000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (414943) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (37685724987) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (246332387329) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (437835609437) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (396745198697) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (225431169413) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (211667412781) 250000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (54776217659) 100000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (171836063) 500000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (472595740341) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (207735339221) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (863551) 1000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (70585195413) 250000000000))),
    (.cap (1, 7, 8) false .box, ((mkRat (139304685721) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (153740643907) 250000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (94926072503) 200000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (223121) 250000))),
    (.cap (3, 4, 7) false .box, ((mkRat (192676362671) 250000000000))),
    (.cap (3, 4, 9) false .box, ((mkRat (180329910147) 500000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (240199301303) 500000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (128414837219) 250000000000)))], #[⟨.relation (.fan (1, 2, 3) 6), [24, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (40547) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [44, 15, 17], ⟨areaIndex (2, 3, 6), false, ((mkRat (361763) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [45, 27, 15], ⟨areaIndex (1, 4, 6), false, ((mkRat (157673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [23, 15, 27, 58, 45], ⟨areaIndex (2, 3, 6), true, ((mkRat (96371) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 8, 33, 6, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (5543) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [23, 31, 25, 62, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (9697) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [29, 33, 30, 31, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (76177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [64, 11, 34, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (621) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [23, 20, 29, 14, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (269801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [29, 22, 32, 20, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (28507) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [32, 34, 33, 67, 55], ⟨areaIndex (7, 8, 9), true, ((mkRat (50673) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [27, 1, 15, 6, 60, 38, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (47179) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 6), [17, 5, 15, 6, 59, 36, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (133603) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [6, 15, 5, 17, 38, 60, 51], ⟨areaIndex (0, 1, 6), true, ((mkRat (176207) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [29, 71, 10, 17, 7, 19, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (256859) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [6, 22, 65, 3, 9, 20, 48], ⟨areaIndex (0, 4, 9), true, ((mkRat (149279) 500000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [64, 22, 34, 18, 33, 20, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (10097) 62500))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 27, 6, 15, 36, 59, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (14221) 62500))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [14, 32, 20, 26, 16, 74, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (124443) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 6), [17, 73, 69, 21, 71, 74, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (22011) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [29, 6, 40], ⟨areaIndex (0, 4, 7), true, ((mkRat (774663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [29, 6, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (748609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [77, 70, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (168329) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [61, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (189371) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [63, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (28297) 100000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 68], ⟨areaIndex (3, 7, 9), true, ((mkRat (143673) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [67, 34, 68], ⟨areaIndex (4, 7, 8), true, ((mkRat (154187) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [35, 17, 69, 71, 78, 20, 29], ⟨areaIndex (4, 6, 7), true, ((mkRat (158161) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [35, 17, 69, 71, 80, 21, 74], ⟨areaIndex (4, 6, 9), true, ((mkRat (6743) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [44, 61, 17, 15, 14, 66], ⟨areaIndex (1, 4, 6), true, ((mkRat (11647) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [45, 27, 87, 15, 81, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (207453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [48, 83, 22, 76, 35, 40], ⟨areaIndex (0, 3, 9), false, ((mkRat (766131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 83, 22, 76, 66, 54], ⟨areaIndex (3, 4, 9), false, ((mkRat (341477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 83, 22, 76, 20, 29], ⟨areaIndex (4, 7, 9), true, ((mkRat (115203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 84, 31, 64, 23, 82], ⟨areaIndex (2, 3, 8), true, ((mkRat (102743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [54, 91, 83, 74, 17, 87, 72], ⟨areaIndex (1, 6, 9), true, ((mkRat (127413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [56, 68, 33, 31, 18, 76], ⟨areaIndex (1, 3, 8), true, ((mkRat (45633) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [56, 68, 33, 31, 17, 72, 93], ⟨areaIndex (1, 6, 8), true, ((mkRat (131383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [56, 68, 33, 31, 29, 74], ⟨areaIndex (3, 4, 8), true, ((mkRat (53) 320))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [57, 68, 34, 91, 66, 18, 94], ⟨areaIndex (1, 3, 9), true, ((mkRat (292353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [57, 68, 34, 91, 87, 72, 95], ⟨areaIndex (1, 6, 9), true, ((mkRat (6569) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [57, 68, 34, 91, 29, 96], ⟨areaIndex (3, 4, 9), true, ((mkRat (162797) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [98, 71, 12], ⟨areaIndex (0, 1, 9), true, ((mkRat (400587) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [86, 70, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (361463) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [88, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (393453) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [27, 15, 87], ⟨areaIndex (1, 2, 4), true, ((mkRat (34897) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [92, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (288743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 78, 5, 79, 39], ⟨areaIndex (0, 2, 7), true, ((mkRat (425953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 6⟩), [103, 17, 15, 66, 44], ⟨areaIndex (1, 4, 6), true, ((mkRat (46603) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [23, 15, 27, 102, 45], ⟨areaIndex (2, 3, 6), true, ((mkRat (105717) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [96, 79, 31, 6, 54], ⟨areaIndex (0, 3, 8), true, ((mkRat (69069) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [99, 108, 33, 6, 89], ⟨areaIndex (3, 4, 8), true, ((mkRat (34959) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [104, 66, 29, 102, 48], ⟨areaIndex (2, 3, 4), true, ((mkRat (203207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [110, 31, 104, 109, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (114527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [109, 101, 34, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (179669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [110, 20, 29, 103, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (272463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [83, 34, 33, 91, 90], ⟨areaIndex (7, 8, 9), true, ((mkRat (1713) 15625))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [29, 71, 78, 17, 79, 106, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (134019) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [112, 6, 89], ⟨areaIndex (0, 4, 9), true, ((mkRat (23117) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [107, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (198717) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 15, 106], ⟨areaIndex (1, 2, 4), true, ((mkRat (139603) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [111, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (300527) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [54, 109, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (502911) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 114], ⟨areaIndex (3, 7, 9), true, ((mkRat (18477) 62500))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [91, 34, 114], ⟨areaIndex (4, 7, 8), true, ((mkRat (63567) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 7, true⟩, [37, 22, 13, 100, 40, 48], ⟨areaIndex (3, 7, 9), false, ((mkRat (225813) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [44, 107, 17, 15, 118, 113], ⟨areaIndex (1, 4, 6), true, ((mkRat (93663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 7, true⟩, [44, 107, 17, 15, 46, 119], ⟨areaIndex (2, 6, 7), false, ((mkRat (17913) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [45, 27, 124, 15, 117, 110], ⟨areaIndex (2, 3, 6), true, ((mkRat (108763) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [48, 121, 22, 97, 35, 40], ⟨areaIndex (0, 3, 9), false, ((mkRat (191423) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 121, 22, 97, 113, 54], ⟨areaIndex (3, 4, 9), false, ((mkRat (165291) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 121, 22, 97, 20, 29], ⟨areaIndex (4, 7, 9), true, ((mkRat (11637) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 122, 31, 109, 110, 119], ⟨areaIndex (2, 3, 8), true, ((mkRat (293) 2500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [54, 129, 121, 112, 17, 124, 115], ⟨areaIndex (1, 6, 9), true, ((mkRat (134059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [123, 114, 33, 31, 18, 97], ⟨areaIndex (1, 3, 8), true, ((mkRat (25389) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [123, 114, 33, 31, 17, 115, 131], ⟨areaIndex (1, 6, 8), true, ((mkRat (137499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [123, 114, 33, 31, 29, 112], ⟨areaIndex (3, 4, 8), true, ((mkRat (44977) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [120, 114, 34, 129, 113, 18, 132], ⟨areaIndex (1, 3, 9), true, ((mkRat (154503) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [120, 114, 34, 129, 124, 115, 133], ⟨areaIndex (1, 6, 9), true, ((mkRat (34013) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [136, 71, 12], ⟨areaIndex (0, 1, 9), true, ((mkRat (405259) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [126, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (201763) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [27, 15, 124], ⟨areaIndex (1, 2, 4), true, ((mkRat (279663) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [121, 135, 22], ⟨areaIndex (1, 3, 7), true, ((mkRat (348819) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [130, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (379) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [110, 15, 27, 138, 45], ⟨areaIndex (2, 3, 6), true, ((mkRat (8767) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [134, 79, 31, 6, 54], ⟨areaIndex (0, 3, 8), true, ((mkRat (290149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [112, 143, 33, 6, 127], ⟨areaIndex (3, 4, 8), true, ((mkRat (92119) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [141, 113, 29, 138, 48], ⟨areaIndex (2, 3, 4), true, ((mkRat (419961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [145, 31, 141, 144, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (30789) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [144, 116, 34, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (185531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [145, 20, 29, 139, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (274687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [27, 115, 85, 15, 125], ⟨areaIndex (1, 4, 6), true, ((mkRat (11851) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [121, 34, 33, 129, 128], ⟨areaIndex (7, 8, 9), true, ((mkRat (23181) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [29, 71, 78, 17, 79, 149, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (53851) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [29, 75, 78, 142, 79, 27, 39], ⟨areaIndex (2, 6, 7), true, ((mkRat (12601) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [147, 6, 127], ⟨areaIndex (0, 4, 9), true, ((mkRat (376173) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [142, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (16207) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 15, 149], ⟨areaIndex (1, 2, 4), true, ((mkRat (35101) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [152, 15, 151], ⟨areaIndex (1, 2, 7), true, ((mkRat (765487) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [146, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (77289) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [54, 144, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (123367) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 150], ⟨areaIndex (3, 7, 9), true, ((mkRat (60381) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [129, 34, 150], ⟨areaIndex (4, 7, 8), true, ((mkRat (13011) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 7, true⟩, [37, 22, 13, 137, 40, 48], ⟨areaIndex (3, 7, 9), false, ((mkRat (55837) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 7, true⟩, [44, 142, 17, 15, 46, 157], ⟨areaIndex (2, 6, 7), false, ((mkRat (2287) 4000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [45, 27, 149, 15, 154, 145], ⟨areaIndex (2, 3, 6), true, ((mkRat (223287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [48, 159, 22, 135, 35, 40], ⟨areaIndex (0, 3, 9), false, ((mkRat (9567) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 159, 22, 135, 148, 54], ⟨areaIndex (3, 4, 9), false, ((mkRat (322227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 159, 22, 135, 20, 29], ⟨areaIndex (4, 7, 9), true, ((mkRat (117253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [54, 160, 31, 144, 6, 79], ⟨areaIndex (0, 3, 8), true, ((mkRat (58871) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [54, 160, 31, 144, 39, 42], ⟨areaIndex (0, 4, 8), false, ((mkRat (423223) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 160, 31, 144, 145, 157], ⟨areaIndex (2, 3, 8), true, ((mkRat (6229) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [54, 166, 159, 147, 154, 155, 156], ⟨areaIndex (1, 2, 9), true, ((mkRat (83281) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [54, 166, 159, 147, 17, 149, 151], ⟨areaIndex (1, 6, 9), true, ((mkRat (136137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [161, 150, 33, 31, 154, 156, 170], ⟨areaIndex (1, 2, 8), true, ((mkRat (15079) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [161, 150, 33, 31, 140, 135], ⟨areaIndex (1, 3, 8), true, ((mkRat (104789) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [161, 150, 33, 31, 17, 151, 171], ⟨areaIndex (1, 6, 8), true, ((mkRat (34669) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [158, 150, 34, 166, 155, 156, 172], ⟨areaIndex (1, 2, 9), true, ((mkRat (210041) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [158, 150, 34, 166, 148, 140, 173], ⟨areaIndex (1, 3, 9), true, ((mkRat (316851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [158, 150, 34, 166, 149, 151, 174], ⟨areaIndex (1, 6, 9), true, ((mkRat (34527) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (11) 20), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (37913886351) 125000000000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (31829812999) 62500000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (115504696513) 250000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (335241) 250000)⟩, [159, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (97523) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [163, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (409287) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [159, 176, 22], ⟨areaIndex (1, 3, 7), true, ((mkRat (177939) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [169, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (15529) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [145, 15, 27, 179, 45], ⟨areaIndex (2, 3, 6), true, ((mkRat (561) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [147, 167, 33, 6, 164], ⟨areaIndex (3, 4, 8), true, ((mkRat (4689) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [181, 148, 29, 179, 48], ⟨areaIndex (2, 3, 4), true, ((mkRat (427719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [184, 31, 181, 183, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (25439) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [183, 153, 34, 6, 168], ⟨areaIndex (3, 4, 9), true, ((mkRat (188427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [184, 20, 29, 155, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (55327) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [27, 151, 85, 15, 162], ⟨areaIndex (1, 4, 6), true, ((mkRat (95249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [159, 34, 33, 166, 165], ⟨areaIndex (7, 8, 9), true, ((mkRat (4839) 40000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [29, 71, 78, 17, 79, 188, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (26959) 100000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [29, 75, 78, 182, 79, 27, 39], ⟨areaIndex (2, 6, 7), true, ((mkRat (20367) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [186, 6, 164], ⟨areaIndex (0, 4, 9), true, ((mkRat (379401) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [182, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (513) 1250))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 15, 188], ⟨areaIndex (1, 2, 4), true, ((mkRat (281249) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [191, 15, 190], ⟨areaIndex (1, 2, 7), true, ((mkRat (76993) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [185, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (62639) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [54, 183, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (245073) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 189], ⟨areaIndex (3, 7, 9), true, ((mkRat (12279) 40000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [166, 34, 189], ⟨areaIndex (4, 7, 8), true, ((mkRat (82807) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 7, true⟩, [44, 182, 17, 15, 46, 196], ⟨areaIndex (2, 6, 7), false, ((mkRat (114213) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [45, 27, 188, 15, 193, 184], ⟨areaIndex (2, 3, 6), true, ((mkRat (567) 2500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [46, 178, 22, 175, 48, 52], ⟨areaIndex (3, 7, 9), false, ((mkRat (441487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [48, 198, 22, 176, 35, 40], ⟨areaIndex (0, 3, 9), false, ((mkRat (765091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [48, 198, 22, 176, 2, 39, 42], ⟨areaIndex (0, 4, 9), false, ((mkRat (57133) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 198, 22, 176, 187, 54], ⟨areaIndex (3, 4, 9), false, ((mkRat (78849) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 198, 22, 176, 20, 29], ⟨areaIndex (4, 7, 9), true, ((mkRat (117967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [54, 199, 31, 183, 6, 79], ⟨areaIndex (0, 3, 8), true, ((mkRat (148791) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [54, 199, 31, 183, 39, 42], ⟨areaIndex (0, 4, 8), false, ((mkRat (169217) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 199, 31, 183, 184, 196], ⟨areaIndex (2, 3, 8), true, ((mkRat (127831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [54, 206, 198, 186, 193, 194, 195], ⟨areaIndex (1, 2, 9), true, ((mkRat (420493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [202, 189, 33, 31, 193, 195, 210], ⟨areaIndex (1, 2, 8), true, ((mkRat (488261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [202, 189, 33, 31, 180, 176], ⟨areaIndex (1, 3, 8), true, ((mkRat (216677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [202, 189, 33, 31, 17, 190, 177], ⟨areaIndex (1, 6, 8), true, ((mkRat (139701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [197, 189, 34, 206, 194, 195, 211], ⟨areaIndex (1, 2, 9), true, ((mkRat (211897) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [197, 189, 34, 206, 187, 180, 212], ⟨areaIndex (1, 3, 9), true, ((mkRat (325411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [197, 189, 34, 206, 188, 190, 213], ⟨areaIndex (1, 6, 9), true, ((mkRat (69513) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (11) 20), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (37913886351) 125000000000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (31829812999) 62500000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (115504696513) 250000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (335241) 250000)⟩, [198, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (99161) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [201, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (258) 625))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [198, 215, 22], ⟨areaIndex (1, 3, 7), true, ((mkRat (362693) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [209, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (313831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [184, 15, 27, 218, 45], ⟨areaIndex (2, 3, 6), true, ((mkRat (4549) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [186, 207, 33, 6, 203], ⟨areaIndex (3, 4, 8), true, ((mkRat (37907) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [220, 187, 29, 218, 48], ⟨areaIndex (2, 3, 4), true, ((mkRat (108071) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [223, 31, 220, 222, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (129341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [222, 192, 34, 6, 208], ⟨areaIndex (3, 4, 9), true, ((mkRat (190109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [27, 190, 85, 15, 200], ⟨areaIndex (1, 4, 6), true, ((mkRat (95417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [198, 34, 33, 206, 205], ⟨areaIndex (7, 8, 9), true, ((mkRat (125301) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [29, 71, 78, 17, 79, 226, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (134859) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [29, 75, 78, 221, 79, 27, 39], ⟨areaIndex (2, 6, 7), true, ((mkRat (204869) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [29, 15, 20, 221, 219, 27, 200], ⟨areaIndex (1, 3, 4), true, ((mkRat (55917) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [222, 6, 208], ⟨areaIndex (0, 3, 8), true, ((mkRat (37473) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [225, 6, 203], ⟨areaIndex (0, 4, 9), true, ((mkRat (47669) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [225, 6, 204], ⟨areaIndex (0, 3, 9), true, ((mkRat (575113) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [221, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (8269) 20000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 15, 226], ⟨areaIndex (1, 2, 4), true, ((mkRat (281417) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [229, 15, 228], ⟨areaIndex (1, 2, 7), true, ((mkRat (96557) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [224, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (315341) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [54, 222, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (488171) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 227], ⟨areaIndex (3, 7, 9), true, ((mkRat (311301) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [206, 34, 227], ⟨areaIndex (4, 7, 8), true, ((mkRat (84067) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 7, true⟩, [44, 221, 17, 15, 46, 237], ⟨areaIndex (2, 6, 7), false, ((mkRat (5707) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [45, 27, 226, 15, 234, 223], ⟨areaIndex (2, 3, 6), true, ((mkRat (228861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [46, 217, 22, 214, 48, 52], ⟨areaIndex (3, 7, 9), false, ((mkRat (27381) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 1, false⟩, [48, 239, 22, 215, 35, 37], ⟨areaIndex (0, 1, 9), false, ((mkRat (530721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [48, 239, 22, 215, 35, 40], ⟨areaIndex (0, 3, 9), false, ((mkRat (764861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [48, 239, 22, 215, 2, 39, 42], ⟨areaIndex (0, 4, 9), false, ((mkRat (565099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 239, 22, 215, 230, 54], ⟨areaIndex (3, 4, 9), false, ((mkRat (154543) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 239, 22, 215, 20, 29], ⟨areaIndex (4, 7, 9), true, ((mkRat (7411) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [54, 240, 31, 222, 39, 42], ⟨areaIndex (0, 4, 8), false, ((mkRat (845871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 240, 31, 222, 223, 237], ⟨areaIndex (2, 3, 8), true, ((mkRat (129713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [54, 248, 239, 225, 4, 5, 105], ⟨areaIndex (0, 2, 9), true, ((mkRat (325147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [243, 227, 33, 31, 234, 236, 214], ⟨areaIndex (1, 2, 8), true, ((mkRat (30741) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [243, 227, 33, 31, 219, 215], ⟨areaIndex (1, 3, 8), true, ((mkRat (44613) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [243, 227, 33, 31, 17, 228, 216], ⟨areaIndex (1, 6, 8), true, ((mkRat (35071) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [238, 227, 34, 248, 235, 236, 252], ⟨areaIndex (1, 2, 9), true, ((mkRat (213039) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [238, 227, 34, 248, 230, 219, 253], ⟨areaIndex (1, 3, 9), true, ((mkRat (333267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [238, 227, 34, 248, 226, 228, 254], ⟨areaIndex (1, 6, 9), true, ((mkRat (436) 3125))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (11) 20), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (37913886351) 125000000000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (31829812999) 62500000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (115504696513) 250000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (335241) 250000)⟩, [239, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (50279) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [242, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (414861) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [239, 256, 22], ⟨areaIndex (1, 3, 7), true, ((mkRat (23049) 31250))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [250, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (315713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [225, 231, 33, 6, 245], ⟨areaIndex (3, 4, 8), true, ((mkRat (190793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [261, 230, 29, 259, 48], ⟨areaIndex (2, 3, 4), true, ((mkRat (217811) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [263, 31, 261, 262, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (65361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [262, 232, 34, 6, 249], ⟨areaIndex (3, 4, 9), true, ((mkRat (191161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [27, 228, 85, 15, 241], ⟨areaIndex (1, 4, 6), true, ((mkRat (95499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [239, 34, 33, 248, 247], ⟨areaIndex (7, 8, 9), true, ((mkRat (2021) 15625))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [259, 12, 17, 251, 15, 233, 244], ⟨areaIndex (2, 3, 6), true, ((mkRat (230453) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [29, 71, 78, 17, 79, 266, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (13489) 50000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [29, 75, 78, 268, 79, 27, 39], ⟨areaIndex (2, 6, 7), true, ((mkRat (412099) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [29, 15, 20, 268, 260, 27, 241], ⟨areaIndex (1, 3, 4), true, ((mkRat (282389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [262, 6, 249], ⟨areaIndex (0, 3, 8), true, ((mkRat (37657) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [265, 6, 245], ⟨areaIndex (0, 4, 9), true, ((mkRat (191317) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [265, 6, 246], ⟨areaIndex (0, 3, 9), true, ((mkRat (145599) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [268, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (416453) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 15, 266], ⟨areaIndex (1, 2, 4), true, ((mkRat (281499) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [270, 15, 269], ⟨areaIndex (1, 2, 7), true, ((mkRat (774879) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [264, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (158361) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [54, 262, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (486913) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 267], ⟨areaIndex (3, 7, 9), true, ((mkRat (19709) 62500))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [248, 34, 267], ⟨areaIndex (4, 7, 8), true, ((mkRat (8523) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [44, 268, 17, 15, 276, 271], ⟨areaIndex (1, 4, 6), true, ((mkRat (95737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 7, true⟩, [44, 268, 17, 15, 46, 278], ⟨areaIndex (2, 6, 7), false, ((mkRat (285233) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [45, 27, 282, 15, 275, 263], ⟨areaIndex (2, 3, 6), true, ((mkRat (230577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [46, 258, 22, 255, 48, 52], ⟨areaIndex (3, 7, 9), false, ((mkRat (436009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 1, false⟩, [48, 280, 22, 256, 35, 37], ⟨areaIndex (0, 1, 9), false, ((mkRat (131709) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [48, 280, 22, 256, 35, 40], ⟨areaIndex (0, 3, 9), false, ((mkRat (764647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [48, 280, 22, 256, 2, 39, 42], ⟨areaIndex (0, 4, 9), false, ((mkRat (55929) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 280, 22, 256, 271, 54], ⟨areaIndex (3, 4, 9), false, ((mkRat (60629) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 280, 22, 256, 20, 29], ⟨areaIndex (4, 7, 9), true, ((mkRat (59573) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [54, 281, 31, 262, 39, 42], ⟨areaIndex (0, 4, 8), false, ((mkRat (169147) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 281, 31, 262, 263, 278], ⟨areaIndex (2, 3, 8), true, ((mkRat (32743) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [54, 290, 280, 265, 4, 5, 105], ⟨areaIndex (0, 2, 9), true, ((mkRat (6551) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [285, 267, 33, 31, 275, 277, 255], ⟨areaIndex (1, 2, 8), true, ((mkRat (494957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [285, 267, 33, 31, 260, 256], ⟨areaIndex (1, 3, 8), true, ((mkRat (228407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [285, 267, 33, 31, 17, 269, 257], ⟨areaIndex (1, 6, 8), true, ((mkRat (140629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [279, 267, 34, 290, 276, 277, 294], ⟨areaIndex (1, 2, 9), true, ((mkRat (213983) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [279, 267, 34, 290, 271, 260, 295], ⟨areaIndex (1, 3, 9), true, ((mkRat (84999) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [279, 267, 34, 290, 282, 269, 296], ⟨areaIndex (1, 6, 9), true, ((mkRat (139963) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [284, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (416577) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [27, 15, 282], ⟨areaIndex (1, 2, 4), true, ((mkRat (281737) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [280, 298, 22], ⟨areaIndex (1, 3, 7), true, ((mkRat (37417) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [48, 298, 22], ⟨areaIndex (3, 7, 9), false, ((mkRat (86111) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [292, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (79243) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 6⟩), [301, 17, 15, 271, 44], ⟨areaIndex (1, 4, 6), true, ((mkRat (47889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [265, 272, 33, 6, 287], ⟨areaIndex (3, 4, 8), true, ((mkRat (191627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [304, 271, 29, 300, 48], ⟨areaIndex (2, 3, 4), true, ((mkRat (219219) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [31, 298, 33, 302, 303], ⟨areaIndex (1, 3, 8), true, ((mkRat (5877) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [307, 31, 304, 306, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (131717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [306, 273, 34, 6, 291], ⟨areaIndex (3, 4, 9), true, ((mkRat (191859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [280, 34, 33, 290, 289], ⟨areaIndex (7, 8, 9), true, ((mkRat (66647) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [300, 12, 17, 293, 15, 274, 286], ⟨areaIndex (2, 3, 6), true, ((mkRat (46833) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [29, 71, 78, 17, 79, 305, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (33749) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [29, 75, 78, 312, 79, 27, 39], ⟨areaIndex (2, 6, 7), true, ((mkRat (207509) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [29, 15, 20, 312, 302, 27, 283], ⟨areaIndex (1, 3, 4), true, ((mkRat (71263) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [306, 6, 291], ⟨areaIndex (0, 3, 8), true, ((mkRat (151113) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [310, 6, 287], ⟨areaIndex (0, 4, 9), true, ((mkRat (191773) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [310, 6, 288], ⟨areaIndex (0, 3, 9), true, ((mkRat (588903) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [312, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (84033) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 15, 305], ⟨areaIndex (1, 2, 4), true, ((mkRat (140889) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [314, 15, 313], ⟨areaIndex (1, 2, 7), true, ((mkRat (77801) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [309, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (317717) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [54, 306, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (486079) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 311], ⟨areaIndex (3, 7, 9), true, ((mkRat (159647) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [290, 34, 311], ⟨areaIndex (4, 7, 8), true, ((mkRat (2159) 6250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [44, 312, 17, 15, 320, 315], ⟨areaIndex (1, 4, 6), true, ((mkRat (96237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 7, true⟩, [44, 312, 17, 15, 46, 322], ⟨areaIndex (2, 6, 7), false, ((mkRat (570297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 1, false⟩, [48, 324, 22, 298, 35, 37], ⟨areaIndex (0, 1, 9), false, ((mkRat (3269) 6250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [48, 324, 22, 298, 35, 40], ⟨areaIndex (0, 3, 9), false, ((mkRat (382219) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [48, 324, 22, 298, 2, 39, 42], ⟨areaIndex (0, 4, 9), false, ((mkRat (276853) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 324, 22, 298, 315, 54], ⟨areaIndex (3, 4, 9), false, ((mkRat (297343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 324, 22, 298, 20, 29], ⟨areaIndex (4, 7, 9), true, ((mkRat (59851) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [54, 325, 31, 306, 39, 42], ⟨areaIndex (0, 4, 8), false, ((mkRat (211411) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 325, 31, 306, 307, 322], ⟨areaIndex (2, 3, 8), true, ((mkRat (65951) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [54, 332, 324, 310, 4, 5, 105], ⟨areaIndex (0, 2, 9), true, ((mkRat (65951) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [303, 311, 33, 31, 319, 321, 297], ⟨areaIndex (1, 2, 8), true, ((mkRat (62393) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [303, 311, 33, 31, 17, 313, 299], ⟨areaIndex (1, 6, 8), true, ((mkRat (70687) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [323, 311, 34, 332, 320, 321, 336], ⟨areaIndex (1, 2, 9), true, ((mkRat (430249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [323, 311, 34, 332, 315, 302, 308], ⟨areaIndex (1, 3, 9), true, ((mkRat (346983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [323, 311, 34, 332, 326, 313, 337], ⟨areaIndex (1, 6, 9), true, ((mkRat (35149) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [27, 15, 326], ⟨areaIndex (1, 2, 4), true, ((mkRat (282237) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [324, 339, 22], ⟨areaIndex (1, 3, 7), true, ((mkRat (759277) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [48, 339, 22], ⟨areaIndex (3, 7, 9), false, ((mkRat (26473) 62500))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [334, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (158951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 6⟩), [341, 17, 15, 315, 44], ⟨areaIndex (1, 4, 6), true, ((mkRat (19263) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [310, 316, 33, 6, 329], ⟨areaIndex (3, 4, 8), true, ((mkRat (96099) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [344, 315, 29, 319, 48], ⟨areaIndex (2, 3, 4), true, ((mkRat (221303) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [31, 339, 33, 342, 343], ⟨areaIndex (1, 3, 8), true, ((mkRat (121447) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [347, 31, 344, 346, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (66343) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [29, 33, 310, 31, 343], ⟨areaIndex (3, 4, 8), true, ((mkRat (97251) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [350, 317, 34, 6, 333], ⟨areaIndex (3, 4, 9), true, ((mkRat (19339) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [324, 34, 33, 332, 331], ⟨areaIndex (7, 8, 9), true, ((mkRat (17163) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [319, 12, 17, 335, 15, 318, 328], ⟨areaIndex (2, 3, 6), true, ((mkRat (238051) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [29, 71, 78, 17, 79, 345, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (169) 625))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [29, 75, 78, 353, 79, 27, 39], ⟨areaIndex (2, 6, 7), true, ((mkRat (418073) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [29, 15, 20, 353, 342, 27, 327], ⟨areaIndex (1, 3, 4), true, ((mkRat (287749) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [356, 352, 20, 33, 342, 34, 54], ⟨areaIndex (1, 8, 9), true, ((mkRat (78779) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [351, 6, 329], ⟨areaIndex (0, 4, 9), true, ((mkRat (192643) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [351, 6, 330], ⟨areaIndex (0, 3, 9), true, ((mkRat (298009) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [353, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (424051) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 15, 345], ⟨areaIndex (1, 2, 4), true, ((mkRat (56463) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [355, 15, 354], ⟨areaIndex (1, 2, 7), true, ((mkRat (781473) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [22, 357, 352], ⟨areaIndex (1, 7, 8), true, ((mkRat (193931) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [349, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (159343) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [54, 350, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (120801) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 352], ⟨areaIndex (3, 7, 9), true, ((mkRat (40413) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [332, 34, 352], ⟨areaIndex (4, 7, 8), true, ((mkRat (175003) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [44, 353, 17, 15, 361, 356], ⟨areaIndex (1, 4, 6), true, ((mkRat (48393) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 7, true⟩, [44, 353, 17, 15, 46, 364], ⟨areaIndex (2, 6, 7), false, ((mkRat (142533) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [45, 27, 368, 15, 342, 364, 29], ⟨areaIndex (3, 6, 7), true, ((mkRat (21579) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 3, false⟩, [48, 31, 363, 348, 360, 364], ⟨areaIndex (2, 3, 8), true, ((mkRat (67653) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 1, false⟩, [48, 366, 22, 339, 35, 37], ⟨areaIndex (0, 1, 9), false, ((mkRat (259593) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [48, 366, 22, 339, 2, 39, 42], ⟨areaIndex (0, 4, 9), false, ((mkRat (274011) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 4, false⟩, [48, 366, 22, 339, 47, 49], ⟨areaIndex (1, 4, 9), false, ((mkRat (206431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 366, 22, 339, 356, 54], ⟨areaIndex (3, 4, 9), false, ((mkRat (291431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 366, 22, 339, 20, 29], ⟨areaIndex (4, 7, 9), true, ((mkRat (120267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [54, 367, 31, 350, 39, 42], ⟨areaIndex (0, 4, 8), false, ((mkRat (211333) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [54, 376, 366, 351, 4, 5, 105], ⟨areaIndex (0, 2, 9), true, ((mkRat (332349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [343, 352, 33, 31, 360, 362, 338], ⟨areaIndex (1, 2, 8), true, ((mkRat (31493) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [343, 352, 33, 31, 17, 354, 340], ⟨areaIndex (1, 6, 8), true, ((mkRat (89) 625))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [365, 352, 34, 376, 361, 362, 379], ⟨areaIndex (1, 2, 9), true, ((mkRat (433533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [365, 352, 34, 376, 356, 342, 348], ⟨areaIndex (1, 3, 9), true, ((mkRat (14201) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [365, 352, 34, 376, 368, 354, 380], ⟨areaIndex (1, 6, 9), true, ((mkRat (141553) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [27, 15, 368], ⟨areaIndex (1, 2, 4), true, ((mkRat (141393) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [366, 382, 22], ⟨areaIndex (1, 3, 7), true, ((mkRat (771329) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [48, 382, 22], ⟨areaIndex (3, 7, 9), false, ((mkRat (207763) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [371, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (160653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 6⟩), [384, 17, 15, 356, 44], ⟨areaIndex (1, 4, 6), true, ((mkRat (48433) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [387, 356, 29, 360, 48], ⟨areaIndex (2, 3, 4), true, ((mkRat (27991) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 9⟩), [387, 382, 366, 360, 48], ⟨areaIndex (2, 3, 9), true, ((mkRat (36357) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [31, 382, 33, 385, 386], ⟨areaIndex (1, 3, 8), true, ((mkRat (63023) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 7, 8, 9⟩), [387, 33, 390, 31, 386], ⟨areaIndex (2, 3, 8), true, ((mkRat (137009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [29, 33, 351, 31, 386], ⟨areaIndex (3, 4, 8), true, ((mkRat (198609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [389, 78, 29, 5, 39], ⟨areaIndex (2, 4, 7), true, ((mkRat (679201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [393, 358, 34, 6, 377], ⟨areaIndex (3, 4, 9), true, ((mkRat (97867) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [366, 34, 33, 376, 375], ⟨areaIndex (7, 8, 9), true, ((mkRat (2831) 20000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [360, 12, 17, 378, 15, 359, 372], ⟨areaIndex (2, 3, 6), true, ((mkRat (242253) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [29, 71, 78, 17, 79, 388, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (270819) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [29, 75, 78, 397, 79, 27, 39], ⟨areaIndex (2, 6, 7), true, ((mkRat (6584) 15625))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [29, 15, 20, 397, 385, 27, 369], ⟨areaIndex (1, 3, 4), true, ((mkRat (145347) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [384, 370, 394, 17, 20, 397, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (259397) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 396, 78, 33, 79, 34, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (179727) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [400, 396, 20, 33, 385, 34, 54], ⟨areaIndex (1, 8, 9), true, ((mkRat (80569) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [395, 6, 373], ⟨areaIndex (0, 3, 9), true, ((mkRat (302023) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [397, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (428253) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 15, 388], ⟨areaIndex (1, 2, 4), true, ((mkRat (141433) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [399, 15, 398], ⟨areaIndex (1, 2, 7), true, ((mkRat (157039) 200000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [22, 403, 396], ⟨areaIndex (1, 7, 8), true, ((mkRat (49461) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [392, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (323009) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [54, 393, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (479097) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 396], ⟨areaIndex (3, 7, 9), true, ((mkRat (6551) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 4, false⟩, [372, 383, 12, 71, 36, 374], ⟨areaIndex (1, 4, 6), false, ((mkRat (157597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [39, 401, 70, 69, 402, 33, 34], ⟨areaIndex (6, 8, 9), true, ((mkRat (81573) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [44, 397, 17, 15, 406, 400], ⟨areaIndex (1, 4, 6), true, ((mkRat (97379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 7, true⟩, [44, 397, 17, 15, 46, 409], ⟨areaIndex (2, 6, 7), false, ((mkRat (569399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 3, false⟩, [48, 31, 408, 391, 405, 409], ⟨areaIndex (2, 3, 8), true, ((mkRat (28083) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 1, false⟩, [48, 411, 22, 382, 35, 37], ⟨areaIndex (0, 1, 9), false, ((mkRat (257553) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 2, true⟩, [48, 411, 22, 382, 44, 46], ⟨areaIndex (1, 2, 9), false, ((mkRat (271937) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 7, false⟩, [48, 411, 22, 382, 48], ⟨areaIndex (1, 7, 9), false, ((mkRat (11311) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [48, 411, 22, 382, 400, 54], ⟨areaIndex (3, 4, 9), false, ((mkRat (28511) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [48, 411, 22, 382, 20, 29], ⟨areaIndex (4, 7, 9), true, ((mkRat (3777) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [54, 421, 411, 395, 4, 5, 105], ⟨areaIndex (0, 2, 9), true, ((mkRat (20963) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [386, 396, 33, 31, 405, 407, 381], ⟨areaIndex (1, 2, 8), true, ((mkRat (254661) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [386, 396, 33, 31, 17, 398, 383], ⟨areaIndex (1, 6, 8), true, ((mkRat (8979) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, false⟩, [386, 396, 33, 31, 48, 419], ⟨areaIndex (1, 7, 8), false, ((mkRat (517509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [410, 396, 34, 421, 400, 385, 391], ⟨areaIndex (1, 3, 9), true, ((mkRat (5692) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [410, 396, 34, 421, 414, 398, 424], ⟨areaIndex (1, 6, 9), true, ((mkRat (71361) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [27, 15, 414], ⟨areaIndex (1, 2, 4), true, ((mkRat (283379) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [411, 426, 22], ⟨areaIndex (1, 3, 7), true, ((mkRat (392419) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [48, 426, 22], ⟨areaIndex (3, 7, 9), false, ((mkRat (406263) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [416, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (65283) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 6⟩), [428, 17, 15, 400, 44], ⟨areaIndex (1, 4, 6), true, ((mkRat (97467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 9⟩), [431, 426, 411, 405, 48], ⟨areaIndex (2, 3, 9), true, ((mkRat (37517) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 7, 8, 9⟩), [431, 33, 433, 31, 430], ⟨areaIndex (2, 3, 8), true, ((mkRat (143427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [29, 33, 395, 31, 430], ⟨areaIndex (3, 4, 8), true, ((mkRat (101837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [411, 34, 33, 421, 420], ⟨areaIndex (7, 8, 9), true, ((mkRat (36567) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [405, 12, 17, 422, 15, 404, 417], ⟨areaIndex (2, 3, 6), true, ((mkRat (246933) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [413, 0, 402, 15, 12, 423, 418], ⟨areaIndex (0, 6, 8), true, ((mkRat (245237) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [6, 15, 5, 17, 38, 412, 51], ⟨areaIndex (0, 1, 6), true, ((mkRat (88113) 500000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [435, 22, 34, 429, 33, 20, 425], ⟨areaIndex (3, 4, 9), true, ((mkRat (39899) 200000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [29, 15, 20, 437, 429, 27, 415], ⟨areaIndex (1, 3, 4), true, ((mkRat (147137) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [441, 436, 20, 33, 429, 34, 54], ⟨areaIndex (1, 8, 9), true, ((mkRat (165227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [427, 439, 12], ⟨areaIndex (0, 1, 9), true, ((mkRat (102987) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [437, 15, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (432933) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 15, 432], ⟨areaIndex (1, 2, 4), true, ((mkRat (283467) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [22, 442, 436], ⟨areaIndex (1, 7, 8), true, ((mkRat (80899) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [434, 28, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (329427) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 436], ⟨areaIndex (3, 7, 9), true, ((mkRat (83067) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [421, 34, 436], ⟨areaIndex (4, 7, 8), true, ((mkRat (90033) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 7, false⟩, [417, 427, 12, 439, 3, 13], ⟨areaIndex (0, 6, 7), true, ((mkRat (31423) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [44, 437, 17, 15, 445, 441], ⟨areaIndex (1, 4, 6), true, ((mkRat (98089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [45, 27, 451, 15, 429, 447, 29], ⟨areaIndex (3, 6, 7), true, ((mkRat (13783) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [430, 436, 33, 31, 29, 440], ⟨areaIndex (3, 4, 8), true, ((mkRat (40907) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 447 (2, 3, 7) true, [((mkRat (-329427) 1000000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 445 (1, 2, 4) true, [((mkRat (-283467) 1000000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 29 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 437 (2, 3, 6) true, [((mkRat (-246933) 1000000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 75 (0, 2, 6) true, [((mkRat (-14221) 62500), []), (1, [1, 7])]⟩,
    ⟨.endpoint 452 (3, 6, 7) false, [((mkRat (-13783) 25000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 439 (0, 1, 6) false, [((mkRat (-88113) 500000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 31 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 449 (4, 7, 8) false, [((mkRat (-90033) 250000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 453 (3, 4, 8) false, [((mkRat (-240907) 200000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 448 (3, 7, 9) true, [((mkRat (-83067) 250000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 440 (3, 4, 9) false, [((mkRat (-239899) 200000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 443 (0, 1, 9) false, [((mkRat (-102987) 250000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 34 (4, 8, 9) true, [((mkRat (-93) 1000), []), (1, [3, 11]), (-1, [3, 13]), (-1, [10]), (1, [10, 13]), (-1, [11, 12]), (1, [12])]⟩,
    ⟨.endpoint 33 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 450 (0, 6, 7) false, [((mkRat (-31423) 200000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 438 (0, 6, 8) false, [((mkRat (-245237) 1000000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 12 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 17 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 22 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 27 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 446 (1, 7, 8) false, [((mkRat (-80899) 200000), []), (1, [0, 8]), (-1, [0, 10]), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.endpoint 444 (1, 2, 3) true, [((mkRat (-432933) 1000000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 15 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩],
    [⟨0, 2, true, ((mkRat (27441) 200000))⟩,
    ⟨1, 3, true, ((mkRat (112063) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (79039) 125000))⟩,
    ⟨3, 0, false, ((mkRat (800159) 1000000))⟩,
    ⟨3, 1, true, ((mkRat (60133) 125000))⟩,
    ⟨3, 3, true, ((mkRat (129653) 1000000))⟩,
    ⟨4, 2, false, ((mkRat (202617) 1000000))⟩,
    ⟨4, 3, false, ((mkRat (97819) 500000))⟩,
    ⟨4, 8, true, ((mkRat (186803) 200000))⟩,
    ⟨4, 9, true, ((mkRat (233647) 250000))⟩,
    ⟨5, 7, true, ((mkRat (22397) 62500))⟩,
    ⟨6, 7, true, ((mkRat (359847) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (361007) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (110119) 500000))⟩,
    ⟨9, 10, false, ((mkRat (892211) 1000000))⟩,
    ⟨10, 11, false, ((mkRat (586221) 1000000))⟩,
    ⟨11, 10, true, ((mkRat (392057) 500000))⟩,
    ⟨11, 11, true, ((mkRat (239531) 500000))⟩,
    ⟨12, 12, false, ((mkRat (307447) 500000))⟩,
    ⟨13, 12, true, ((mkRat (254059) 500000))⟩,
    ⟨13, 13, true, ((mkRat (374091) 500000))⟩,
    ⟨14, 12, true, ((mkRat (32177) 62500))⟩,
    ⟨15, 13, true, ((mkRat (755859) 1000000))⟩,
    ⟨16, 10, true, ((mkRat (798193) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (181473) 500000))⟩,
    ⟨18, 7, true, ((mkRat (196559) 500000))⟩,
    ⟨19, 7, true, ((mkRat (421973) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (287779) 500000))⟩,
    ⟨21, 13, false, ((mkRat (104019) 125000))⟩,
    ⟨22, 6, false, ((mkRat (44381) 125000))⟩,
    ⟨23, 11, false, ((mkRat (114793) 200000))⟩,
    ⟨0, 2, true, ((mkRat (147079) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (125029) 200000))⟩,
    ⟨24, 1, false, ((mkRat (614561) 1000000))⟩,
    ⟨3, 0, false, ((mkRat (395173) 500000))⟩,
    ⟨3, 1, true, ((mkRat (24133) 50000))⟩,
    ⟨3, 3, true, ((mkRat (3437) 25000))⟩,
    ⟨4, 2, false, ((mkRat (195381) 1000000))⟩,
    ⟨4, 3, false, ((mkRat (93163) 500000))⟩,
    ⟨4, 8, true, ((mkRat (475577) 500000))⟩,
    ⟨4, 9, true, ((mkRat (475849) 500000))⟩,
    ⟨7, 6, false, ((mkRat (35361) 100000))⟩,
    ⟨8, 6, true, ((mkRat (222973) 1000000))⟩,
    ⟨9, 10, false, ((mkRat (890963) 1000000))⟩,
    ⟨11, 10, true, ((mkRat (161623) 200000))⟩,
    ⟨11, 11, true, ((mkRat (492039) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (152609) 250000))⟩,
    ⟨13, 12, true, ((mkRat (541113) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (1909) 2500))⟩,
    ⟨15, 11, false, ((mkRat (282681) 500000))⟩,
    ⟨15, 12, true, ((mkRat (271083) 500000))⟩,
    ⟨15, 13, true, ((mkRat (390221) 500000))⟩,
    ⟨16, 10, true, ((mkRat (422237) 500000))⟩,
    ⟨16, 11, true, ((mkRat (10021) 20000))⟩,
    ⟨19, 6, false, ((mkRat (16551) 50000))⟩,
    ⟨19, 7, true, ((mkRat (21871) 50000))⟩,
    ⟨20, 7, false, ((mkRat (112937) 200000))⟩,
    ⟨21, 13, false, ((mkRat (827123) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (151327) 1000000))⟩,
    ⟨24, 1, false, ((mkRat (60073) 100000))⟩,
    ⟨3, 0, false, ((mkRat (765589) 1000000))⟩,
    ⟨3, 1, true, ((mkRat (25189) 50000))⟩,
    ⟨3, 3, true, ((mkRat (71789) 500000))⟩,
    ⟨4, 2, false, ((mkRat (47413) 250000))⟩,
    ⟨4, 3, false, ((mkRat (182253) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (38453) 40000))⟩,
    ⟨4, 9, true, ((mkRat (38467) 40000))⟩,
    ⟨25, 6, true, ((mkRat (56969) 250000))⟩,
    ⟨8, 6, true, ((mkRat (230183) 1000000))⟩,
    ⟨9, 10, false, ((mkRat (445209) 500000))⟩,
    ⟨12, 12, false, ((mkRat (304243) 500000))⟩,
    ⟨13, 12, true, ((mkRat (5531) 10000))⟩,
    ⟨15, 11, false, ((mkRat (539331) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (35801) 62500))⟩,
    ⟨15, 13, true, ((mkRat (801731) 1000000))⟩,
    ⟨16, 2, false, ((mkRat (19497) 125000))⟩,
    ⟨16, 10, true, ((mkRat (888147) 1000000))⟩,
    ⟨16, 11, true, ((mkRat (267937) 500000))⟩,
    ⟨16, 12, false, ((mkRat (288311) 500000))⟩,
    ⟨16, 13, false, ((mkRat (407603) 500000))⟩,
    ⟨19, 6, false, ((mkRat (58027) 200000))⟩,
    ⟨19, 7, true, ((mkRat (30083) 62500))⟩,
    ⟨20, 0, true, ((mkRat (699419) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (532267) 1000000))⟩,
    ⟨21, 0, true, ((mkRat (149259) 200000))⟩,
    ⟨21, 9, true, ((mkRat (987127) 1000000))⟩,
    ⟨21, 13, false, ((mkRat (202363) 250000))⟩],
    [((mkRat (149259) 200000), (mkRat (765589) 1000000)), ((mkRat (25189) 50000), (mkRat (60073) 100000)), ((mkRat (151327) 1000000), (mkRat (19497) 125000)), ((mkRat (71789) 500000), (mkRat (182253) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (230183) 1000000), (mkRat (58027) 200000)), ((mkRat (30083) 62500), (mkRat (532267) 1000000)), ((mkRat (38453) 40000), 1), ((mkRat (987127) 1000000), 1), ((mkRat (888147) 1000000), (mkRat (445209) 500000)), ((mkRat (267937) 500000), (mkRat (539331) 1000000)), ((mkRat (35801) 62500), (mkRat (288311) 500000)), ((mkRat (801731) 1000000), (mkRat (202363) 250000))]⟩⟩

def mmpm_node_rmmmmpmmpmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-10901847581) 25000000000)),
    .box (0, 3, 8) true ((mkRat (-24811885127) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-44486987933) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-133175742449) 1000000000000)),
    .box (0, 4, 8) false ((mkRat (-789852307257) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-106322736161) 250000000000)),
    .box (0, 8, 9) true ((mkRat (-16042594503) 40000000000)),
    .box (1, 2, 8) true ((mkRat (-107282691607) 200000000000)),
    .box (1, 2, 9) true ((mkRat (-569271581) 1250000000)),
    .box (1, 3, 8) true ((mkRat (-311710957111) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-24083630013) 62500000000)),
    .box (1, 6, 7) true ((mkRat (-65296474839) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-129037829281) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-33839771909) 250000000000)),
    .box (1, 7, 8) false ((mkRat (-103213471401) 250000000000)),
    .box (1, 8, 9) true ((mkRat (-80851805701) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-255833971949) 500000000000)),
    .box (2, 4, 9) false ((mkRat (-307591983687) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-17244958707) 40000000000)),
    .box (2, 6, 8) false ((mkRat (-149746700053) 500000000000)),
    .box (2, 6, 9) false ((mkRat (-204514779303) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-58797202079) 200000000000)),
    .box (2, 8, 9) true ((mkRat (-243349969219) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-227587016547) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (-297653378531) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-28009907717) 100000000000)),
    .box (4, 6, 9) true ((mkRat (-161289547421) 1000000000000)),
    .box (6, 7, 8) false ((mkRat (-261299571993) 1000000000000))],
   .unsigned (6, 7, 9) ((mkRat (89943976141) 1000000000000)) ((mkRat (-34975495101) 1000000000000))⟩

def mmpm_node_rmmmmpmmpmStage0Input : Box := [((mkRat (347) 500), (mkRat (894921) 1000000)), ((mkRat (420777) 1000000), (mkRat (4057) 5000)), ((mkRat (114553) 1000000), (mkRat (112901) 500000)), ((mkRat (103589) 1000000), (mkRat (27027) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (82313) 500000), (mkRat (127479) 250000)), ((mkRat (61823) 200000), (mkRat (691767) 1000000)), ((mkRat (887373) 1000000), 1), ((mkRat (888751) 1000000), 1), ((mkRat (649913) 1000000), (mkRat (894969) 1000000)), ((mkRat (24939) 62500), (mkRat (678819) 1000000)), ((mkRat (51751) 125000), (mkRat (136981) 200000)), ((mkRat (628121) 1000000), (mkRat (873891) 1000000))]

def mmpm_node_rmmmmpmmpmStage0Facts0 : List SFact := (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))))

def mmpm_node_rmmmmpmmpmStage0SignData1 : List SignStep := (mmpm_node_rmmmmpmmpmStage0.signs.drop 0).take 8
def mmpm_node_rmmmmpmmpmStage0Facts1 : List SFact := mmpm_node_rmmmmpmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpmStage0Facts0
theorem mmpm_node_rmmmmpmmpmStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts0 mmpm_node_rmmmmpmmpmStage0SignData1 = some mmpm_node_rmmmmpmmpmStage0Facts1 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0SignData2 : List SignStep := (mmpm_node_rmmmmpmmpmStage0.signs.drop 8).take 8
def mmpm_node_rmmmmpmmpmStage0Facts2 : List SFact := mmpm_node_rmmmmpmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpmStage0Facts1
theorem mmpm_node_rmmmmpmmpmStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts1 mmpm_node_rmmmmpmmpmStage0SignData2 = some mmpm_node_rmmmmpmmpmStage0Facts2 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0SignData3 : List SignStep := (mmpm_node_rmmmmpmmpmStage0.signs.drop 16).take 8
def mmpm_node_rmmmmpmmpmStage0Facts3 : List SFact := mmpm_node_rmmmmpmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpmStage0Facts2
theorem mmpm_node_rmmmmpmmpmStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts2 mmpm_node_rmmmmpmmpmStage0SignData3 = some mmpm_node_rmmmmpmmpmStage0Facts3 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0SignData4 : List SignStep := (mmpm_node_rmmmmpmmpmStage0.signs.drop 24).take 5
def mmpm_node_rmmmmpmmpmStage0Facts4 : List SFact := mmpm_node_rmmmmpmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpmStage0Facts3
theorem mmpm_node_rmmmmpmmpmStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts3 mmpm_node_rmmmmpmmpmStage0SignData4 = some mmpm_node_rmmmmpmmpmStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts0 mmpm_node_rmmmmpmmpmStage0.signs = some mmpm_node_rmmmmpmmpmStage0Facts4 := by
  let chunks := mmpm_node_rmmmmpmmpmStage0SignData1 ++ (mmpm_node_rmmmmpmmpmStage0SignData2 ++ (mmpm_node_rmmmmpmmpmStage0SignData3 ++ (mmpm_node_rmmmmpmmpmStage0SignData4)))
  have hSteps : chunks = mmpm_node_rmmmmpmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts0 steps = some mmpm_node_rmmmmpmmpmStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmpmmpmStage0Signs1_checked (replaySigns_compose mmpm_node_rmmmmpmmpmStage0Signs2_checked (replaySigns_compose mmpm_node_rmmmmpmmpmStage0Signs3_checked (mmpm_node_rmmmmpmmpmStage0Signs4_checked))))

theorem mmpm_node_rmmmmpmmpmStage0Seeds0_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Seeds1_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Seeds2_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Seeds3_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Seeds4_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Seeds5_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Seeds6_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage0.area.seeds (48,7)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Seeds_checked : mmpm_node_rmmmmpmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmpmStage0Seeds0_checked, mmpm_node_rmmmmpmmpmStage0Seeds1_checked, mmpm_node_rmmmmpmmpmStage0Seeds2_checked, mmpm_node_rmmmmpmmpmStage0Seeds3_checked, mmpm_node_rmmmmpmmpmStage0Seeds4_checked, mmpm_node_rmmmmpmmpmStage0Seeds5_checked, mmpm_node_rmmmmpmmpmStage0Seeds6_checked]

def mmpm_node_rmmmmpmmpmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (146009619) 500000000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (420777) 1000000))⟩,
    ⟨29, true, ((mkRat (264298870017) 1000000000000))⟩,
    ⟨34, true, ((mkRat (59448624673) 62500000000))⟩,
    ⟨37, true, ((mkRat (662949) 1000000))⟩,
    ⟨39, true, ((mkRat (47346808119) 100000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (697783603527) 1000000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (894921) 1000000))⟩,
    ⟨14, false, ((mkRat (24187029867) 125000000000))⟩,
    ⟨17, false, ((mkRat (894921) 1000000))⟩,
    ⟨19, false, ((mkRat (122587173501) 200000000000))⟩,
    ⟨23, false, ((mkRat (458039357) 2500000000))⟩,
    ⟨34, false, ((mkRat (988133569283) 1000000000000))⟩,
    ⟨37, false, ((mkRat (898348760731) 1000000000000))⟩,
    ⟨47, false, ((mkRat (907935172661) 1000000000000))⟩,
    ⟨48, false, ((mkRat (53352156429) 62500000000))⟩,
    ⟨49, false, ((mkRat (619838573731) 1000000000000))⟩,
    ⟨123, false, ((mkRat (613371114537) 1000000000000))⟩,
    ⟨124, false, ((mkRat (12448197) 31250000))⟩,
    ⟨127, false, ((mkRat (4900910503) 5000000000))⟩,
    ⟨129, false, ((mkRat (3106438137) 5000000000))⟩,
    ⟨137, false, ((mkRat (885447) 1000000))⟩,
    ⟨149, false, ((mkRat (27978127983) 125000000000))⟩,
    ⟨237, false, ((mkRat (131443257103) 250000000000))⟩,
    ⟨247, false, ((mkRat (896411) 1000000))⟩,
    ⟨347, false, ((mkRat (793724430717) 1000000000000))⟩,
    ⟨379, false, ((mkRat (64858107303) 125000000000))⟩,
    ⟨478, false, ((mkRat (33670093571) 62500000000))⟩,
    ⟨146, false, ((mkRat (212343) 1000000))⟩,
    ⟨16, true, ((mkRat (149501) 1000000))⟩,
    ⟨134, true, ((mkRat (56003) 250000))⟩,
    ⟨123, true, ((mkRat (14369) 50000))⟩,
    ⟨139, true, ((mkRat (172653) 1000000))⟩,
    ⟨234, true, ((mkRat (91813) 250000))⟩,
    ⟨239, true, ((mkRat (175927) 1000000))⟩,
    ⟨138, true, ((mkRat (19417) 125000))⟩,
    ⟨348, true, ((mkRat (141059) 1000000))⟩,
    ⟨349, true, ((mkRat (14973) 100000))⟩,
    ⟨134, true, ((mkRat (127051) 500000))⟩,
    ⟨479, true, ((mkRat (20439) 200000))⟩,
    ⟨36, true, ((mkRat (286429) 1000000))⟩,
    ⟨236, true, ((mkRat (19443) 125000))⟩,
    ⟨167, true, ((mkRat (232711) 1000000))⟩,
    ⟨139, true, ((mkRat (5541) 25000))⟩,
    ⟨279, true, ((mkRat (162989) 1000000))⟩,
    ⟨189, true, ((mkRat (24397) 200000))⟩,
    ⟨47, true, ((mkRat (746829) 1000000))⟩,
    ⟨37, true, ((mkRat (368621) 500000))⟩,
    ⟨123, true, ((mkRat (42693) 125000))⟩,
    ⟨178, true, ((mkRat (61597) 200000))⟩,
    ⟨469, true, ((mkRat (60903) 500000))⟩,
    ⟨146, false, ((mkRat (184283) 1000000))⟩,
    ⟨236, true, ((mkRat (4137) 25000))⟩,
    ⟨367, true, ((mkRat (236389) 500000))⟩,
    ⟨18, false, ((mkRat (400463) 500000))⟩,
    ⟨39, false, ((mkRat (401457) 500000))⟩,
    ⟨349, false, ((mkRat (190097) 500000))⟩,
    ⟨129, true, ((mkRat (366053) 1000000))⟩,
    ⟨169, true, ((mkRat (23871) 200000))⟩,
    ⟨128, true, ((mkRat (102447) 250000))⟩,
    ⟨138, true, ((mkRat (41029) 250000))⟩,
    ⟨168, true, ((mkRat (24553) 200000))⟩,
    ⟨348, true, ((mkRat (151227) 1000000))⟩,
    ⟨129, true, ((mkRat (75221) 200000))⟩,
    ⟨139, true, ((mkRat (67781) 250000))⟩,
    ⟨169, true, ((mkRat (30691) 250000))⟩,
    ⟨49, true, ((mkRat (153903) 500000))⟩,
    ⟨123, true, ((mkRat (8787) 25000))⟩,
    ⟨27, true, ((mkRat (384229) 1000000))⟩,
    ⟨236, true, ((mkRat (839) 5000))⟩,
    ⟨38, true, ((mkRat (125957) 500000))⟩,
    ⟨348, true, ((mkRat (3143) 20000))⟩,
    ⟨346, true, ((mkRat (208567) 1000000))⟩,
    ⟨238, true, ((mkRat (98269) 1000000))⟩,
    ⟨349, true, ((mkRat (40073) 250000))⟩,
    ⟨789, true, ((mkRat (23311) 250000))⟩,
    ⟨36, true, ((mkRat (59867) 200000))⟩,
    ⟨167, true, ((mkRat (9787) 40000))⟩,
    ⟨89, true, ((mkRat (71407) 250000))⟩,
    ⟨49, true, ((mkRat (61711) 200000))⟩,
    ⟨39, true, ((mkRat (491631) 1000000))⟩,
    ⟨123, true, ((mkRat (1769) 5000))⟩,
    ⟨237, true, ((mkRat (284269) 1000000))⟩,
    ⟨379, true, ((mkRat (69811) 250000))⟩,
    ⟨478, true, ((mkRat (288439) 1000000))⟩,
    ⟨469, true, ((mkRat (126641) 1000000))⟩,
    ⟨146, false, ((mkRat (18379) 100000))⟩,
    ⟨689, true, ((mkRat (66829) 500000))⟩,
    ⟨236, true, ((mkRat (84171) 500000))⟩,
    ⟨367, true, ((mkRat (237793) 500000))⟩,
    ⟨379, false, ((mkRat (511567) 1000000))⟩,
    ⟨19, false, ((mkRat (61269) 100000))⟩,
    ⟨39, false, ((mkRat (802913) 1000000))⟩,
    ⟨349, false, ((mkRat (75981) 200000))⟩,
    ⟨479, true, ((mkRat (102221) 1000000))⟩,
    ⟨38, true, ((mkRat (51483) 200000))⟩,
    ⟨238, true, ((mkRat (99313) 1000000))⟩,
    ⟨29, true, ((mkRat (26713) 100000))⟩,
    ⟨169, true, ((mkRat (12363) 100000))⟩,
    ⟨128, true, ((mkRat (420389) 1000000))⟩,
    ⟨138, true, ((mkRat (87727) 500000))⟩,
    ⟨168, true, ((mkRat (63071) 500000))⟩,
    ⟨129, true, ((mkRat (378123) 1000000))⟩,
    ⟨139, true, ((mkRat (278583) 1000000))⟩,
    ⟨169, true, ((mkRat (3921) 31250))⟩,
    ⟨49, true, ((mkRat (312641) 1000000))⟩,
    ⟨123, true, ((mkRat (177171) 500000))⟩,
    ⟨237, true, ((mkRat (285313) 1000000))⟩,
    ⟨234, true, ((mkRat (23371) 62500))⟩,
    ⟨348, true, ((mkRat (161563) 1000000))⟩,
    ⟨346, true, ((mkRat (209373) 1000000))⟩,
    ⟨238, true, ((mkRat (101889) 1000000))⟩,
    ⟨349, true, ((mkRat (81399) 500000))⟩,
    ⟨134, true, ((mkRat (63699) 250000))⟩,
    ⟨789, true, ((mkRat (93381) 1000000))⟩,
    ⟨36, true, ((mkRat (149781) 500000))⟩,
    ⟨236, true, ((mkRat (168957) 1000000))⟩,
    ⟨68, true, ((mkRat (33701) 200000))⟩,
    ⟨279, true, ((mkRat (40931) 250000))⟩,
    ⟨89, true, ((mkRat (8931) 31250))⟩,
    ⟨123, true, ((mkRat (354957) 1000000))⟩,
    ⟨237, true, ((mkRat (287889) 1000000))⟩,
    ⟨379, true, ((mkRat (279381) 1000000))⟩,
    ⟨478, true, ((mkRat (144301) 500000))⟩,
    ⟨469, true, ((mkRat (15949) 125000))⟩,
    ⟨146, false, ((mkRat (4591) 25000))⟩,
    ⟨689, true, ((mkRat (2677) 20000))⟩,
    ⟨236, true, ((mkRat (42543) 250000))⟩,
    ⟨367, true, ((mkRat (119379) 250000))⟩,
    ⟨379, false, ((mkRat (31859) 62500))⟩,
    ⟨19, false, ((mkRat (612551) 1000000))⟩,
    ⟨349, false, ((mkRat (94881) 250000))⟩,
    ⟨479, true, ((mkRat (20447) 200000))⟩,
    ⟨38, true, ((mkRat (130757) 500000))⟩,
    ⟨238, true, ((mkRat (102413) 1000000))⟩,
    ⟨128, true, ((mkRat (42173) 100000))⟩,
    ⟨138, true, ((mkRat (88721) 500000))⟩,
    ⟨168, true, ((mkRat (31649) 250000))⟩,
    ⟨129, true, ((mkRat (378381) 1000000))⟩,
    ⟨139, true, ((mkRat (35003) 125000))⟩,
    ⟨169, true, ((mkRat (125559) 1000000))⟩,
    ⟨49, true, ((mkRat (39199) 125000))⟩,
    ⟨123, true, ((mkRat (89043) 250000))⟩,
    ⟨237, true, ((mkRat (288413) 1000000))⟩,
    ⟨236, true, ((mkRat (21307) 125000))⟩,
    ⟨138, true, ((mkRat (22613) 125000))⟩,
    ⟨234, true, ((mkRat (188609) 500000))⟩,
    ⟨348, true, ((mkRat (163197) 1000000))⟩,
    ⟨346, true, ((mkRat (210301) 1000000))⟩,
    ⟨238, true, ((mkRat (51749) 500000))⟩,
    ⟨349, true, ((mkRat (163579) 1000000))⟩,
    ⟨134, true, ((mkRat (7973) 31250))⟩,
    ⟨789, true, ((mkRat (11689) 125000))⟩,
    ⟨36, true, ((mkRat (299631) 1000000))⟩,
    ⟨68, true, ((mkRat (8441) 50000))⟩,
    ⟨279, true, ((mkRat (164093) 1000000))⟩,
    ⟨89, true, ((mkRat (285949) 1000000))⟩,
    ⟨123, true, ((mkRat (44557) 125000))⟩,
    ⟨237, true, ((mkRat (144749) 500000))⟩,
    ⟨478, false, ((mkRat (67191) 125000))⟩,
    ⟨379, true, ((mkRat (34939) 125000))⟩,
    ⟨478, true, ((mkRat (288747) 1000000))⟩,
    ⟨469, true, ((mkRat (127867) 1000000))⟩,
    ⟨146, false, ((mkRat (183627) 1000000))⟩,
    ⟨689, true, ((mkRat (8379) 62500))⟩,
    ⟨236, true, ((mkRat (171289) 1000000))⟩,
    ⟨367, true, ((mkRat (239187) 500000))⟩,
    ⟨379, false, ((mkRat (509511) 1000000))⟩,
    ⟨19, false, ((mkRat (612419) 1000000))⟩,
    ⟨39, false, ((mkRat (25091) 31250))⟩,
    ⟨349, false, ((mkRat (379261) 1000000))⟩,
    ⟨479, true, ((mkRat (102249) 1000000))⟩,
    ⟨38, true, ((mkRat (32879) 125000))⟩,
    ⟨238, true, ((mkRat (103721) 1000000))⟩,
    ⟨128, true, ((mkRat (422759) 1000000))⟩,
    ⟨168, true, ((mkRat (126627) 1000000))⟩,
    ⟨129, true, ((mkRat (378801) 1000000))⟩,
    ⟨139, true, ((mkRat (28259) 100000))⟩,
    ⟨169, true, ((mkRat (62819) 500000))⟩,
    ⟨49, true, ((mkRat (313867) 1000000))⟩,
    ⟨123, true, ((mkRat (357289) 1000000))⟩,
    ⟨237, true, ((mkRat (289721) 1000000))⟩,
    ⟨236, true, ((mkRat (171483) 1000000))⟩,
    ⟨138, true, ((mkRat (182533) 1000000))⟩,
    ⟨234, true, ((mkRat (378603) 1000000))⟩,
    ⟨348, true, ((mkRat (163761) 1000000))⟩,
    ⟨346, true, ((mkRat (52683) 250000))⟩,
    ⟨238, true, ((mkRat (20827) 200000))⟩,
    ⟨349, true, ((mkRat (163839) 1000000))⟩,
    ⟨134, true, ((mkRat (3191) 12500))⟩,
    ⟨789, true, ((mkRat (93613) 1000000))⟩,
    ⟨36, true, ((mkRat (299637) 1000000))⟩,
    ⟨68, true, ((mkRat (84549) 500000))⟩,
    ⟨279, true, ((mkRat (4107) 25000))⟩,
    ⟨89, true, ((mkRat (28607) 100000))⟩,
    ⟨123, true, ((mkRat (357483) 1000000))⟩,
    ⟨237, true, ((mkRat (58027) 200000))⟩,
    ⟨478, false, ((mkRat (134241) 250000))⟩,
    ⟨379, true, ((mkRat (279613) 1000000))⟩,
    ⟨478, true, ((mkRat (144431) 500000))⟩,
    ⟨469, true, ((mkRat (127919) 1000000))⟩,
    ⟨146, false, ((mkRat (91807) 500000))⟩,
    ⟨689, true, ((mkRat (67087) 500000))⟩,
    ⟨236, true, ((mkRat (42963) 250000))⟩,
    ⟨367, true, ((mkRat (478713) 1000000))⟩,
    ⟨379, false, ((mkRat (127283) 250000))⟩,
    ⟨19, false, ((mkRat (612317) 1000000))⟩,
    ⟨349, false, ((mkRat (47387) 125000))⟩,
    ⟨479, true, ((mkRat (5113) 50000))⟩,
    ⟨38, true, ((mkRat (65889) 250000))⟩,
    ⟨238, true, ((mkRat (104221) 1000000))⟩,
    ⟨128, true, ((mkRat (423537) 1000000))⟩,
    ⟨168, true, ((mkRat (126667) 1000000))⟩,
    ⟨129, true, ((mkRat (379057) 1000000))⟩,
    ⟨139, true, ((mkRat (283799) 1000000))⟩,
    ⟨169, true, ((mkRat (125681) 1000000))⟩,
    ⟨49, true, ((mkRat (313919) 1000000))⟩,
    ⟨123, true, ((mkRat (89463) 250000))⟩,
    ⟨379, false, ((mkRat (63581) 125000))⟩,
    ⟨237, true, ((mkRat (290221) 1000000))⟩,
    ⟨236, true, ((mkRat (85969) 500000))⟩,
    ⟨138, true, ((mkRat (183103) 1000000))⟩,
    ⟨234, true, ((mkRat (379133) 1000000))⟩,
    ⟨348, true, ((mkRat (163953) 1000000))⟩,
    ⟨346, true, ((mkRat (210907) 1000000))⟩,
    ⟨238, true, ((mkRat (104371) 1000000))⟩,
    ⟨349, true, ((mkRat (163919) 1000000))⟩,
    ⟨134, true, ((mkRat (51067) 200000))⟩,
    ⟨789, true, ((mkRat (93681) 1000000))⟩,
    ⟨36, true, ((mkRat (299643) 1000000))⟩,
    ⟨68, true, ((mkRat (33857) 200000))⟩,
    ⟨89, true, ((mkRat (35769) 125000))⟩,
    ⟨123, true, ((mkRat (178969) 500000))⟩,
    ⟨237, true, ((mkRat (290371) 1000000))⟩,
    ⟨478, false, ((mkRat (134193) 250000))⟩,
    ⟨379, true, ((mkRat (279681) 1000000))⟩,
    ⟨478, true, ((mkRat (288941) 1000000))⟩,
    ⟨469, true, ((mkRat (63969) 500000))⟩,
    ⟨146, false, ((mkRat (36721) 200000))⟩,
    ⟨689, true, ((mkRat (67113) 500000))⟩,
    ⟨236, true, ((mkRat (86041) 500000))⟩,
    ⟨367, true, ((mkRat (478839) 1000000))⟩,
    ⟨19, false, ((mkRat (76531) 125000))⟩,
    ⟨39, false, ((mkRat (802911) 1000000))⟩,
    ⟨349, false, ((mkRat (189499) 500000))⟩,
    ⟨479, true, ((mkRat (102267) 1000000))⟩,
    ⟨38, true, ((mkRat (131867) 500000))⟩,
    ⟨238, true, ((mkRat (52201) 500000))⟩,
    ⟨128, true, ((mkRat (84787) 200000))⟩,
    ⟨168, true, ((mkRat (126707) 1000000))⟩,
    ⟨129, true, ((mkRat (37917) 100000))⟩,
    ⟨139, true, ((mkRat (142113) 500000))⟩,
    ⟨169, true, ((mkRat (1257) 10000))⟩,
    ⟨49, true, ((mkRat (156969) 500000))⟩,
    ⟨123, true, ((mkRat (179041) 500000))⟩,
    ⟨379, false, ((mkRat (508221) 1000000))⟩,
    ⟨237, true, ((mkRat (145201) 500000))⟩,
    ⟨236, true, ((mkRat (34423) 200000))⟩,
    ⟨138, true, ((mkRat (183299) 1000000))⟩,
    ⟨234, true, ((mkRat (94831) 250000))⟩,
    ⟨348, true, ((mkRat (10251) 62500))⟩,
    ⟨346, true, ((mkRat (105487) 500000))⟩,
    ⟨238, true, ((mkRat (52227) 500000))⟩,
    ⟨349, true, ((mkRat (81973) 500000))⟩,
    ⟨134, true, ((mkRat (51071) 200000))⟩,
    ⟨789, true, ((mkRat (93723) 1000000))⟩,
    ⟨36, true, ((mkRat (299647) 1000000))⟩,
    ⟨68, true, ((mkRat (169381) 1000000))⟩,
    ⟨89, true, ((mkRat (143101) 500000))⟩,
    ⟨123, true, ((mkRat (71623) 200000))⟩,
    ⟨237, true, ((mkRat (145227) 500000))⟩,
    ⟨478, false, ((mkRat (536709) 1000000))⟩,
    ⟨379, true, ((mkRat (279723) 1000000))⟩,
    ⟨478, true, ((mkRat (28899) 100000))⟩,
    ⟨469, true, ((mkRat (7997) 62500))⟩,
    ⟨146, false, ((mkRat (459) 2500))⟩,
    ⟨689, true, ((mkRat (537) 4000))⟩,
    ⟨236, true, ((mkRat (21521) 125000))⟩,
    ⟨367, true, ((mkRat (478883) 1000000))⟩,
    ⟨19, false, ((mkRat (306103) 500000))⟩,
    ⟨349, false, ((mkRat (189471) 500000))⟩,
    ⟨479, true, ((mkRat (102271) 1000000))⟩,
    ⟨38, true, ((mkRat (263793) 1000000))⟩,
    ⟨238, true, ((mkRat (6529) 62500))⟩,
    ⟨128, true, ((mkRat (106031) 250000))⟩,
    ⟨168, true, ((mkRat (126739) 1000000))⟩,
    ⟨129, true, ((mkRat (379219) 1000000))⟩,
    ⟨139, true, ((mkRat (91) 320))⟩,
    ⟨169, true, ((mkRat (125711) 1000000))⟩,
    ⟨49, true, ((mkRat (9811) 31250))⟩,
    ⟨123, true, ((mkRat (44771) 125000))⟩,
    ⟨379, false, ((mkRat (63509) 125000))⟩,
    ⟨237, true, ((mkRat (9077) 31250))⟩,
    ⟨236, true, ((mkRat (8609) 50000))⟩,
    ⟨138, true, ((mkRat (183363) 1000000))⟩,
    ⟨234, true, ((mkRat (37939) 100000))⟩,
    ⟨348, true, ((mkRat (164037) 1000000))⟩,
    ⟨346, true, ((mkRat (210997) 1000000))⟩,
    ⟨238, true, ((mkRat (52241) 500000))⟩,
    ⟨349, true, ((mkRat (40989) 250000))⟩,
    ⟨134, true, ((mkRat (255361) 1000000))⟩,
    ⟨789, true, ((mkRat (93749) 1000000))⟩,
    ⟨36, true, ((mkRat (299649) 1000000))⟩,
    ⟨68, true, ((mkRat (42357) 250000))⟩,
    ⟨89, true, ((mkRat (286233) 1000000))⟩,
    ⟨123, true, ((mkRat (17909) 50000))⟩,
    ⟨237, true, ((mkRat (145241) 500000))⟩,
    ⟨478, false, ((mkRat (33543) 62500))⟩,
    ⟨379, true, ((mkRat (279749) 1000000))⟩,
    ⟨478, true, ((mkRat (14451) 50000))⟩,
    ⟨469, true, ((mkRat (127963) 1000000))⟩,
    ⟨146, false, ((mkRat (183597) 1000000))⟩,
    ⟨689, true, ((mkRat (134261) 1000000))⟩,
    ⟨349, false, ((mkRat (37891) 100000))⟩,
    ⟨479, true, ((mkRat (51137) 500000))⟩,
    ⟨38, true, ((mkRat (65953) 250000))⟩,
    ⟨238, true, ((mkRat (20897) 200000))⟩,
    ⟨128, true, ((mkRat (424193) 1000000))⟩,
    ⟨168, true, ((mkRat (507) 4000))⟩,
    ⟨139, true, ((mkRat (11377) 40000))⟩,
    ⟨169, true, ((mkRat (62857) 500000))⟩,
    ⟨49, true, ((mkRat (313963) 1000000))⟩,
    ⟨379, false, ((mkRat (254011) 500000))⟩,
    ⟨237, true, ((mkRat (58097) 200000))⟩,
    ⟨138, true, ((mkRat (36677) 200000))⟩,
    ⟨234, true, ((mkRat (94853) 250000))⟩,
    ⟨348, true, ((mkRat (41011) 250000))⟩,
    ⟨238, true, ((mkRat (104491) 1000000))⟩,
    ⟨349, true, ((mkRat (163961) 1000000))⟩,
    ⟨134, true, ((mkRat (63841) 250000))⟩,
    ⟨789, true, ((mkRat (23441) 250000))⟩,
    ⟨36, true, ((mkRat (299651) 1000000))⟩,
    ⟨68, true, ((mkRat (21181) 125000))⟩,
    ⟨237, true, ((mkRat (290491) 1000000))⟩,
    ⟨478, false, ((mkRat (536681) 1000000))⟩,
    ⟨379, true, ((mkRat (69941) 250000))⟩,
    ⟨478, true, ((mkRat (144519) 500000))⟩,
    ⟨469, true, ((mkRat (3999) 31250))⟩,
    ⟨349, false, ((mkRat (378891) 1000000))⟩,
    ⟨479, true, ((mkRat (25569) 250000))⟩,
    ⟨38, true, ((mkRat (263819) 1000000))⟩,
    ⟨238, true, ((mkRat (26123) 250000))⟩,
    ⟨168, true, ((mkRat (63377) 500000))⟩,
    ⟨139, true, ((mkRat (284443) 1000000))⟩,
    ⟨169, true, ((mkRat (25143) 200000))⟩,
    ⟨19, true, ((mkRat (46027) 125000))⟩,
    ⟨49, true, ((mkRat (19623) 62500))⟩,
    ⟨237, true, ((mkRat (72623) 250000))⟩,
    ⟨234, true, ((mkRat (18971) 50000))⟩,
    ⟨348, true, ((mkRat (164047) 1000000))⟩,
    ⟨238, true, ((mkRat (20899) 200000))⟩,
    ⟨349, true, ((mkRat (163963) 1000000))⟩,
    ⟨134, true, ((mkRat (51073) 200000))⟩,
    ⟨789, true, ((mkRat (23443) 250000))⟩,
    ⟨189, true, ((mkRat (122381) 1000000))⟩,
    ⟨24, false, ((mkRat (79193) 100000))⟩,
    ⟨178, true, ((mkRat (309153) 1000000))⟩,
    ⟨237, true, ((mkRat (58099) 200000))⟩,
    ⟨379, true, ((mkRat (69943) 250000))⟩,
    ⟨478, true, ((mkRat (36131) 125000))⟩,
    ⟨367, true, ((mkRat (95781) 200000))⟩,
    ⟨349, false, ((mkRat (378881) 1000000))⟩,
    ⟨38, true, ((mkRat (263821) 1000000))⟩]
theorem mmpm_node_rmmmmpmmpmStage0Records_eq : mmpm_node_rmmmmpmmpmStage0Records = mmpm_node_rmmmmpmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmpmmpmStage0Area0_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area1_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area2_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area3_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area4_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area5_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area6_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area7_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area8_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area9_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area10_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area11_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area12_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area13_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area14_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area15_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area16_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area17_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area18_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area19_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area20_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area21_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area22_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area23_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area24_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area25_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area26_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area27_checked :
    mmpm_node_rmmmmpmmpmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records (324,11) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Area_checked :
    mmpm_node_rmmmmpmmpmStage0.area.check .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmpmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 11)] mmpm_node_rmmmmpmmpmStage0Records_eq (by decide +kernel) mmpm_node_rmmmmpmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmpmStage0Area0_checked, mmpm_node_rmmmmpmmpmStage0Area1_checked, mmpm_node_rmmmmpmmpmStage0Area2_checked, mmpm_node_rmmmmpmmpmStage0Area3_checked, mmpm_node_rmmmmpmmpmStage0Area4_checked, mmpm_node_rmmmmpmmpmStage0Area5_checked, mmpm_node_rmmmmpmmpmStage0Area6_checked, mmpm_node_rmmmmpmmpmStage0Area7_checked, mmpm_node_rmmmmpmmpmStage0Area8_checked, mmpm_node_rmmmmpmmpmStage0Area9_checked, mmpm_node_rmmmmpmmpmStage0Area10_checked, mmpm_node_rmmmmpmmpmStage0Area11_checked, mmpm_node_rmmmmpmmpmStage0Area12_checked, mmpm_node_rmmmmpmmpmStage0Area13_checked, mmpm_node_rmmmmpmmpmStage0Area14_checked, mmpm_node_rmmmmpmmpmStage0Area15_checked, mmpm_node_rmmmmpmmpmStage0Area16_checked, mmpm_node_rmmmmpmmpmStage0Area17_checked, mmpm_node_rmmmmpmmpmStage0Area18_checked, mmpm_node_rmmmmpmmpmStage0Area19_checked, mmpm_node_rmmmmpmmpmStage0Area20_checked, mmpm_node_rmmmmpmmpmStage0Area21_checked, mmpm_node_rmmmmpmmpmStage0Area22_checked, mmpm_node_rmmmmpmmpmStage0Area23_checked, mmpm_node_rmmmmpmmpmStage0Area24_checked, mmpm_node_rmmmmpmmpmStage0Area25_checked, mmpm_node_rmmmmpmmpmStage0Area26_checked, mmpm_node_rmmmmpmmpmStage0Area27_checked]

theorem mmpm_node_rmmmmpmmpmStage0Factors0_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Factors1_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Factors2_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage0.coordinate.factors (16,5)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Factors_checked : mmpm_node_rmmmmpmmpmStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmpmStage0Factors0_checked, mmpm_node_rmmmmpmmpmStage0Factors1_checked, mmpm_node_rmmmmpmmpmStage0Factors2_checked]

def mmpm_node_rmmmmpmmpmStage0CutData1 : List Cut := (mmpm_node_rmmmmpmmpmStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rmmmmpmmpmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (866493) 1000000)), ((mkRat (420777) 1000000), (mkRat (8581) 12500)), ((mkRat (14327) 125000), (mkRat (112901) 500000)), ((mkRat (103919) 1000000), (mkRat (27027) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (82313) 500000), (mkRat (127479) 250000)), ((mkRat (61823) 200000), (mkRat (691767) 1000000)), ((mkRat (887373) 1000000), 1), ((mkRat (888751) 1000000), 1), ((mkRat (649913) 1000000), (mkRat (894969) 1000000)), ((mkRat (24939) 62500), (mkRat (678819) 1000000)), ((mkRat (51751) 125000), (mkRat (136981) 200000)), ((mkRat (628121) 1000000), (mkRat (873891) 1000000))]
theorem mmpm_node_rmmmmpmmpmStage0Cut1_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0CutData1 = some mmpm_node_rmmmmpmmpmStage0CutBox1 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0CutData2 : List Cut := (mmpm_node_rmmmmpmmpmStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rmmmmpmmpmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (866493) 1000000)), ((mkRat (26337) 62500), (mkRat (8581) 12500)), ((mkRat (14327) 125000), (mkRat (225517) 1000000)), ((mkRat (103919) 1000000), (mkRat (1351) 6250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (82313) 500000), (mkRat (127479) 250000)), ((mkRat (61823) 200000), (mkRat (691767) 1000000)), ((mkRat (887759) 1000000), 1), ((mkRat (889099) 1000000), 1), ((mkRat (649913) 1000000), (mkRat (894969) 1000000)), ((mkRat (24939) 62500), (mkRat (678819) 1000000)), ((mkRat (51751) 125000), (mkRat (136981) 200000)), ((mkRat (628121) 1000000), (mkRat (873891) 1000000))]
theorem mmpm_node_rmmmmpmmpmStage0Cut2_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0CutBox1 mmpm_node_rmmmmpmmpmStage0CutData2 = some mmpm_node_rmmmmpmmpmStage0CutBox2 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0CutData3 : List Cut := (mmpm_node_rmmmmpmmpmStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rmmmmpmmpmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (866493) 1000000)), ((mkRat (26337) 62500), (mkRat (8581) 12500)), ((mkRat (14327) 125000), (mkRat (225517) 1000000)), ((mkRat (103919) 1000000), (mkRat (1351) 6250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (34507) 200000), (mkRat (4591) 10000)), ((mkRat (61823) 200000), (mkRat (691767) 1000000)), ((mkRat (887759) 1000000), 1), ((mkRat (889099) 1000000), 1), ((mkRat (649913) 1000000), (mkRat (894969) 1000000)), ((mkRat (50183) 125000), (mkRat (677431) 1000000)), ((mkRat (51751) 125000), (mkRat (684011) 1000000)), ((mkRat (628121) 1000000), (mkRat (873891) 1000000))]
theorem mmpm_node_rmmmmpmmpmStage0Cut3_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0CutBox2 mmpm_node_rmmmmpmmpmStage0CutData3 = some mmpm_node_rmmmmpmmpmStage0CutBox3 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0CutData4 : List Cut := (mmpm_node_rmmmmpmmpmStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rmmmmpmmpmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (866493) 1000000)), ((mkRat (26337) 62500), (mkRat (8581) 12500)), ((mkRat (14327) 125000), (mkRat (225517) 1000000)), ((mkRat (103919) 1000000), (mkRat (1351) 6250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (34507) 200000), (mkRat (224049) 500000)), ((mkRat (61823) 200000), (mkRat (662903) 1000000)), ((mkRat (887759) 1000000), 1), ((mkRat (889099) 1000000), 1), ((mkRat (649913) 1000000), (mkRat (894969) 1000000)), ((mkRat (50183) 125000), (mkRat (677431) 1000000)), ((mkRat (424949) 1000000), (mkRat (684011) 1000000)), ((mkRat (628121) 1000000), (mkRat (432407) 500000))]
theorem mmpm_node_rmmmmpmmpmStage0Cut4_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0CutBox3 mmpm_node_rmmmmpmmpmStage0CutData4 = some mmpm_node_rmmmmpmmpmStage0CutBox4 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0CutData5 : List Cut := (mmpm_node_rmmmmpmmpmStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rmmmmpmmpmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (866493) 1000000)), ((mkRat (26337) 62500), (mkRat (8581) 12500)), ((mkRat (135473) 1000000), (mkRat (225517) 1000000)), ((mkRat (103919) 1000000), (mkRat (1351) 6250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (34507) 200000), (mkRat (224049) 500000)), ((mkRat (159713) 500000), (mkRat (662903) 1000000)), ((mkRat (887759) 1000000), 1), ((mkRat (889099) 1000000), 1), ((mkRat (701621) 1000000), (mkRat (894969) 1000000)), ((mkRat (50183) 125000), (mkRat (27073) 40000)), ((mkRat (424949) 1000000), (mkRat (684011) 1000000)), ((mkRat (126669) 200000), (mkRat (432407) 500000))]
theorem mmpm_node_rmmmmpmmpmStage0Cut5_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0CutBox4 mmpm_node_rmmmmpmmpmStage0CutData5 = some mmpm_node_rmmmmpmmpmStage0CutBox5 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0CutData6 : List Cut := (mmpm_node_rmmmmpmmpmStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rmmmmpmmpmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (864981) 1000000)), ((mkRat (421519) 1000000), (mkRat (681573) 1000000)), ((mkRat (135473) 1000000), (mkRat (111279) 500000)), ((mkRat (107329) 1000000), (mkRat (1351) 6250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (34507) 200000), (mkRat (224049) 500000)), ((mkRat (159713) 500000), (mkRat (662903) 1000000)), ((mkRat (887759) 1000000), 1), ((mkRat (889099) 1000000), 1), ((mkRat (701621) 1000000), (mkRat (894969) 1000000)), ((mkRat (50183) 125000), (mkRat (27073) 40000)), ((mkRat (424949) 1000000), (mkRat (684011) 1000000)), ((mkRat (126669) 200000), (mkRat (432407) 500000))]
theorem mmpm_node_rmmmmpmmpmStage0Cut6_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0CutBox5 mmpm_node_rmmmmpmmpmStage0CutData6 = some mmpm_node_rmmmmpmmpmStage0CutBox6 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0CutData7 : List Cut := (mmpm_node_rmmmmpmmpmStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rmmmmpmmpmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (864981) 1000000)), ((mkRat (421519) 1000000), (mkRat (681573) 1000000)), ((mkRat (135473) 1000000), (mkRat (111279) 500000)), ((mkRat (107329) 1000000), (mkRat (197249) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (172837) 1000000), (mkRat (8921) 20000)), ((mkRat (159713) 500000), (mkRat (662903) 1000000)), ((mkRat (2844) 3125), 1), ((mkRat (182583) 200000), 1), ((mkRat (701621) 1000000), (mkRat (894969) 1000000)), ((mkRat (50183) 125000), (mkRat (27073) 40000)), ((mkRat (424949) 1000000), (mkRat (684011) 1000000)), ((mkRat (126669) 200000), (mkRat (432407) 500000))]
theorem mmpm_node_rmmmmpmmpmStage0Cut7_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0CutBox6 mmpm_node_rmmmmpmmpmStage0CutData7 = some mmpm_node_rmmmmpmmpmStage0CutBox7 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0CutData8 : List Cut := (mmpm_node_rmmmmpmmpmStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rmmmmpmmpmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (864981) 1000000)), ((mkRat (421519) 1000000), (mkRat (681573) 1000000)), ((mkRat (135473) 1000000), (mkRat (111279) 500000)), ((mkRat (107329) 1000000), (mkRat (197249) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (172837) 1000000), (mkRat (8921) 20000)), ((mkRat (159713) 500000), (mkRat (662903) 1000000)), ((mkRat (2844) 3125), 1), ((mkRat (182583) 200000), 1), ((mkRat (701621) 1000000), (mkRat (892427) 1000000)), ((mkRat (16937) 40000), (mkRat (676199) 1000000)), ((mkRat (109143) 250000), (mkRat (169097) 250000)), ((mkRat (126669) 200000), (mkRat (432407) 500000))]
theorem mmpm_node_rmmmmpmmpmStage0Cut8_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0CutBox7 mmpm_node_rmmmmpmmpmStage0CutData8 = some mmpm_node_rmmmmpmmpmStage0CutBox8 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0CutData9 : List Cut := (mmpm_node_rmmmmpmmpmStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rmmmmpmmpmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (864981) 1000000)), ((mkRat (421519) 1000000), (mkRat (681573) 1000000)), ((mkRat (135473) 1000000), (mkRat (111279) 500000)), ((mkRat (107329) 1000000), (mkRat (197249) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (172837) 1000000), (mkRat (108467) 250000)), ((mkRat (64613) 200000), (mkRat (660947) 1000000)), ((mkRat (2844) 3125), 1), ((mkRat (182583) 200000), 1), ((mkRat (721387) 1000000), (mkRat (892427) 1000000)), ((mkRat (16937) 40000), (mkRat (676199) 1000000)), ((mkRat (109143) 250000), (mkRat (169097) 250000)), ((mkRat (126669) 200000), (mkRat (863307) 1000000))]
theorem mmpm_node_rmmmmpmmpmStage0Cut9_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0CutBox8 mmpm_node_rmmmmpmmpmStage0CutData9 = some mmpm_node_rmmmmpmmpmStage0CutBox9 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0CutData10 : List Cut := (mmpm_node_rmmmmpmmpmStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rmmmmpmmpmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (414943) 500000)), ((mkRat (421519) 1000000), (mkRat (677813) 1000000)), ((mkRat (136449) 1000000), (mkRat (111279) 500000)), ((mkRat (26879) 250000), (mkRat (197249) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (172837) 1000000), (mkRat (108467) 250000)), ((mkRat (64613) 200000), (mkRat (660947) 1000000)), ((mkRat (2844) 3125), 1), ((mkRat (182583) 200000), 1), ((mkRat (721387) 1000000), (mkRat (892427) 1000000)), ((mkRat (16937) 40000), (mkRat (676199) 1000000)), ((mkRat (109143) 250000), (mkRat (169097) 250000)), ((mkRat (652223) 1000000), (mkRat (863307) 1000000))]
theorem mmpm_node_rmmmmpmmpmStage0Cut10_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0CutBox9 mmpm_node_rmmmmpmmpmStage0CutData10 = some mmpm_node_rmmmmpmmpmStage0CutBox10 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0CutData11 : List Cut := (mmpm_node_rmmmmpmmpmStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rmmmmpmmpmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (414943) 500000)), ((mkRat (464409) 1000000), (mkRat (677813) 1000000)), ((mkRat (136449) 1000000), (mkRat (55599) 250000)), ((mkRat (26879) 250000), (mkRat (98171) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (172837) 1000000), (mkRat (108467) 250000)), ((mkRat (64613) 200000), (mkRat (660947) 1000000)), ((mkRat (455587) 500000), 1), ((mkRat (914053) 1000000), 1), ((mkRat (721387) 1000000), (mkRat (892427) 1000000)), ((mkRat (16937) 40000), (mkRat (676199) 1000000)), ((mkRat (109143) 250000), (mkRat (169097) 250000)), ((mkRat (652223) 1000000), (mkRat (863307) 1000000))]
theorem mmpm_node_rmmmmpmmpmStage0Cut11_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0CutBox10 mmpm_node_rmmmmpmmpmStage0CutData11 = some mmpm_node_rmmmmpmmpmStage0CutBox11 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0CutData12 : List Cut := (mmpm_node_rmmmmpmmpmStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rmmmmpmmpmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (414943) 500000)), ((mkRat (464409) 1000000), (mkRat (677813) 1000000)), ((mkRat (136449) 1000000), (mkRat (55599) 250000)), ((mkRat (26879) 250000), (mkRat (98171) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (90073) 500000), (mkRat (108467) 250000)), ((mkRat (64613) 200000), (mkRat (660947) 1000000)), ((mkRat (455587) 500000), 1), ((mkRat (914053) 1000000), 1), ((mkRat (721387) 1000000), (mkRat (446153) 500000)), ((mkRat (424461) 1000000), (mkRat (676131) 1000000)), ((mkRat (109143) 250000), (mkRat (338011) 500000)), ((mkRat (652223) 1000000), (mkRat (863307) 1000000))]
theorem mmpm_node_rmmmmpmmpmStage0Cut12_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0CutBox11 mmpm_node_rmmmmpmmpmStage0CutData12 = some mmpm_node_rmmmmpmmpmStage0CutBox12 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0CutData13 : List Cut := (mmpm_node_rmmmmpmmpmStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rmmmmpmmpmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (414943) 500000)), ((mkRat (464409) 1000000), (mkRat (677813) 1000000)), ((mkRat (136449) 1000000), (mkRat (55599) 250000)), ((mkRat (26879) 250000), (mkRat (98171) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (90073) 500000), (mkRat (429267) 1000000)), ((mkRat (64613) 200000), (mkRat (12549) 20000)), ((mkRat (455587) 500000), 1), ((mkRat (914053) 1000000), 1), ((mkRat (721387) 1000000), (mkRat (446153) 500000)), ((mkRat (424461) 1000000), (mkRat (676131) 1000000)), ((mkRat (221847) 500000), (mkRat (338011) 500000)), ((mkRat (652223) 1000000), (mkRat (53377) 62500))]
theorem mmpm_node_rmmmmpmmpmStage0Cut13_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0CutBox12 mmpm_node_rmmmmpmmpmStage0CutData13 = some mmpm_node_rmmmmpmmpmStage0CutBox13 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage0CutData14 : List Cut := (mmpm_node_rmmmmpmmpmStage0.coordinate.updates.drop 65).take 4
def mmpm_node_rmmmmpmmpmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (414943) 500000)), ((mkRat (464409) 1000000), (mkRat (677813) 1000000)), ((mkRat (136449) 1000000), (mkRat (55599) 250000)), ((mkRat (26879) 250000), (mkRat (98171) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (90073) 500000), (mkRat (429267) 1000000)), ((mkRat (324231) 1000000), (mkRat (12549) 20000)), ((mkRat (455587) 500000), 1), ((mkRat (914053) 1000000), 1), ((mkRat (747043) 1000000), (mkRat (446153) 500000)), ((mkRat (424461) 1000000), (mkRat (672527) 1000000)), ((mkRat (221847) 500000), (mkRat (338011) 500000)), ((mkRat (81639) 125000), (mkRat (53377) 62500))]
theorem mmpm_node_rmmmmpmmpmStage0Cut14_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0CutBox13 mmpm_node_rmmmmpmmpmStage0CutData14 = some mmpm_node_rmmmmpmmpmStage0CutBox14 := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage0Cuts_checked :
    fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0.coordinate.updates = some mmpm_node_rmmmmpmmpmStage0.coordinate.final := by
  let chunks := mmpm_node_rmmmmpmmpmStage0CutData1 ++ (mmpm_node_rmmmmpmmpmStage0CutData2 ++ (mmpm_node_rmmmmpmmpmStage0CutData3 ++ (mmpm_node_rmmmmpmmpmStage0CutData4 ++ (mmpm_node_rmmmmpmmpmStage0CutData5 ++ (mmpm_node_rmmmmpmmpmStage0CutData6 ++ (mmpm_node_rmmmmpmmpmStage0CutData7 ++ (mmpm_node_rmmmmpmmpmStage0CutData8 ++ (mmpm_node_rmmmmpmmpmStage0CutData9 ++ (mmpm_node_rmmmmpmmpmStage0CutData10 ++ (mmpm_node_rmmmmpmmpmStage0CutData11 ++ (mmpm_node_rmmmmpmmpmStage0CutData12 ++ (mmpm_node_rmmmmpmmpmStage0CutData13 ++ (mmpm_node_rmmmmpmmpmStage0CutData14)))))))))))))
  have hUpdates : chunks = mmpm_node_rmmmmpmmpmStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmmmpmmpmStage0CutBox14 = mmpm_node_rmmmmpmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0Input updates = some mmpm_node_rmmmmpmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage0Cut1_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage0Cut2_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage0Cut3_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage0Cut4_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage0Cut5_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage0Cut6_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage0Cut7_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage0Cut8_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage0Cut9_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage0Cut10_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage0Cut11_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage0Cut12_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage0Cut13_checked (mmpm_node_rmmmmpmmpmStage0Cut14_checked)))))))))))))))

theorem mmpm_node_rmmmmpmmpmStage0Coordinate_checked :
    mmpm_node_rmmmmpmmpmStage0.coordinate.check .mmpm mmpm_node_rmmmmpmmpmStage0Input mmpm_node_rmmmmpmmpmStage0Facts4 mmpm_node_rmmmmpmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmmmpmmpmStage0Factors_checked mmpm_node_rmmmmpmmpmStage0Cuts_checked

theorem mmpm_node_rmmmmpmmpmStage0_checked : mmpm_node_rmmmmpmmpmStage0.check .mmpm mmpm_node_rmmmmpmmpmStage0Input (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmmmpmmpmStage0Signs_checked mmpm_node_rmmmmpmmpmStage0Area_checked (mmpm_node_rmmmmpmmpmStage0Records_eq ▸ mmpm_node_rmmmmpmmpmStage0Coordinate_checked)

def mmpm_node_rmmmmpmmpmStage1Input : Box := [((mkRat (347) 500), (mkRat (414943) 500000)), ((mkRat (464409) 1000000), (mkRat (677813) 1000000)), ((mkRat (136449) 1000000), (mkRat (55599) 250000)), ((mkRat (26879) 250000), (mkRat (98171) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (90073) 500000), (mkRat (429267) 1000000)), ((mkRat (324231) 1000000), (mkRat (12549) 20000)), ((mkRat (455587) 500000), 1), ((mkRat (914053) 1000000), 1), ((mkRat (747043) 1000000), (mkRat (446153) 500000)), ((mkRat (424461) 1000000), (mkRat (672527) 1000000)), ((mkRat (221847) 500000), (mkRat (338011) 500000)), ((mkRat (81639) 125000), (mkRat (53377) 62500))]

def mmpm_node_rmmmmpmmpmStage1Facts0 : List SFact := (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))))

def mmpm_node_rmmmmpmmpmStage1SignData1 : List SignStep := (mmpm_node_rmmmmpmmpmStage1.signs.drop 0).take 8
def mmpm_node_rmmmmpmmpmStage1Facts1 : List SFact := mmpm_node_rmmmmpmmpmStage1SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpmStage1Facts0
theorem mmpm_node_rmmmmpmmpmStage1Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts0 mmpm_node_rmmmmpmmpmStage1SignData1 = some mmpm_node_rmmmmpmmpmStage1Facts1 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1SignData2 : List SignStep := (mmpm_node_rmmmmpmmpmStage1.signs.drop 8).take 8
def mmpm_node_rmmmmpmmpmStage1Facts2 : List SFact := mmpm_node_rmmmmpmmpmStage1SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpmStage1Facts1
theorem mmpm_node_rmmmmpmmpmStage1Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts1 mmpm_node_rmmmmpmmpmStage1SignData2 = some mmpm_node_rmmmmpmmpmStage1Facts2 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1SignData3 : List SignStep := (mmpm_node_rmmmmpmmpmStage1.signs.drop 16).take 8
def mmpm_node_rmmmmpmmpmStage1Facts3 : List SFact := mmpm_node_rmmmmpmmpmStage1SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpmStage1Facts2
theorem mmpm_node_rmmmmpmmpmStage1Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts2 mmpm_node_rmmmmpmmpmStage1SignData3 = some mmpm_node_rmmmmpmmpmStage1Facts3 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1SignData4 : List SignStep := (mmpm_node_rmmmmpmmpmStage1.signs.drop 24).take 5
def mmpm_node_rmmmmpmmpmStage1Facts4 : List SFact := mmpm_node_rmmmmpmmpmStage1SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpmStage1Facts3
theorem mmpm_node_rmmmmpmmpmStage1Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts3 mmpm_node_rmmmmpmmpmStage1SignData4 = some mmpm_node_rmmmmpmmpmStage1Facts4 := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Signs_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts0 mmpm_node_rmmmmpmmpmStage1.signs = some mmpm_node_rmmmmpmmpmStage1Facts4 := by
  let chunks := mmpm_node_rmmmmpmmpmStage1SignData1 ++ (mmpm_node_rmmmmpmmpmStage1SignData2 ++ (mmpm_node_rmmmmpmmpmStage1SignData3 ++ (mmpm_node_rmmmmpmmpmStage1SignData4)))
  have hSteps : chunks = mmpm_node_rmmmmpmmpmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts0 steps = some mmpm_node_rmmmmpmmpmStage1Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmpmmpmStage1Signs1_checked (replaySigns_compose mmpm_node_rmmmmpmmpmStage1Signs2_checked (replaySigns_compose mmpm_node_rmmmmpmmpmStage1Signs3_checked (mmpm_node_rmmmmpmmpmStage1Signs4_checked))))

theorem mmpm_node_rmmmmpmmpmStage1Seeds0_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Seeds1_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Seeds2_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Seeds3_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Seeds4_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Seeds5_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Seeds6_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Seeds7_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage1.area.seeds (56,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Seeds_checked : mmpm_node_rmmmmpmmpmStage1.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmpmStage1Seeds0_checked, mmpm_node_rmmmmpmmpmStage1Seeds1_checked, mmpm_node_rmmmmpmmpmStage1Seeds2_checked, mmpm_node_rmmmmpmmpmStage1Seeds3_checked, mmpm_node_rmmmmpmmpmStage1Seeds4_checked, mmpm_node_rmmmmpmmpmStage1Seeds5_checked, mmpm_node_rmmmmpmmpmStage1Seeds6_checked, mmpm_node_rmmmmpmmpmStage1Seeds7_checked]

def mmpm_node_rmmmmpmmpmStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (161149923) 500000000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (464409) 1000000))⟩,
    ⟨34, true, ((mkRat (119541790571) 125000000000))⟩,
    ⟨37, true, ((mkRat (691657) 1000000))⟩,
    ⟨38, true, ((mkRat (28251964353) 125000000000))⟩,
    ⟨39, true, ((mkRat (62845926411) 125000000000))⟩,
    ⟨47, true, ((mkRat (44677) 62500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (734549349677) 1000000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (3800091589) 31250000000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (387883236479) 1000000000000))⟩,
    ⟨236, true, ((mkRat (138376866351) 1000000000000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (210668576103) 1000000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (414943) 500000))⟩,
    ⟨14, false, ((mkRat (40735369253) 250000000000))⟩,
    ⟨17, false, ((mkRat (414943) 500000))⟩,
    ⟨23, false, ((mkRat (37685724987) 250000000000))⟩,
    ⟨34, false, ((mkRat (246332387329) 250000000000))⟩,
    ⟨37, false, ((mkRat (437835609437) 500000000000))⟩,
    ⟨39, false, ((mkRat (396745198697) 500000000000))⟩,
    ⟨47, false, ((mkRat (225431169413) 250000000000))⟩,
    ⟨48, false, ((mkRat (211667412781) 250000000000))⟩,
    ⟨123, false, ((mkRat (54776217659) 100000000000))⟩,
    ⟨124, false, ((mkRat (171836063) 500000000))⟩,
    ⟨127, false, ((mkRat (472595740341) 500000000000))⟩,
    ⟨134, false, ((mkRat (207735339221) 500000000000))⟩,
    ⟨137, false, ((mkRat (863551) 1000000))⟩,
    ⟨147, false, ((mkRat (70585195413) 250000000000))⟩,
    ⟨178, false, ((mkRat (139304685721) 250000000000))⟩,
    ⟨234, false, ((mkRat (153740643907) 250000000000))⟩,
    ⟨237, false, ((mkRat (94926072503) 200000000000))⟩,
    ⟨247, false, ((mkRat (223121) 250000))⟩,
    ⟨347, false, ((mkRat (192676362671) 250000000000))⟩,
    ⟨349, false, ((mkRat (180329910147) 500000000000))⟩,
    ⟨379, false, ((mkRat (240199301303) 500000000000))⟩,
    ⟨478, false, ((mkRat (128414837219) 250000000000))⟩,
    ⟨123, true, ((mkRat (40547) 125000))⟩,
    ⟨236, false, ((mkRat (361763) 1000000))⟩,
    ⟨146, false, ((mkRat (157673) 1000000))⟩,
    ⟨236, true, ((mkRat (96371) 500000))⟩,
    ⟨348, true, ((mkRat (5543) 40000))⟩,
    ⟨238, true, ((mkRat (9697) 100000))⟩,
    ⟨348, true, ((mkRat (76177) 500000))⟩,
    ⟨349, true, ((mkRat (621) 4000))⟩,
    ⟨134, true, ((mkRat (269801) 1000000))⟩,
    ⟨479, true, ((mkRat (28507) 250000))⟩,
    ⟨789, true, ((mkRat (50673) 500000))⟩,
    ⟨36, true, ((mkRat (47179) 125000))⟩,
    ⟨46, true, ((mkRat (133603) 1000000))⟩,
    ⟨16, true, ((mkRat (176207) 1000000))⟩,
    ⟨167, true, ((mkRat (256859) 1000000))⟩,
    ⟨49, true, ((mkRat (149279) 500000))⟩,
    ⟨349, true, ((mkRat (10097) 62500))⟩,
    ⟨26, true, ((mkRat (14221) 62500))⟩,
    ⟨139, true, ((mkRat (124443) 500000))⟩,
    ⟨469, true, ((mkRat (22011) 200000))⟩,
    ⟨47, true, ((mkRat (774663) 1000000))⟩,
    ⟨37, true, ((mkRat (748609) 1000000))⟩,
    ⟨49, true, ((mkRat (168329) 500000))⟩,
    ⟨123, true, ((mkRat (189371) 500000))⟩,
    ⟨237, true, ((mkRat (28297) 100000))⟩,
    ⟨379, true, ((mkRat (143673) 500000))⟩,
    ⟨478, true, ((mkRat (154187) 500000))⟩,
    ⟨467, true, ((mkRat (158161) 500000))⟩,
    ⟨469, true, ((mkRat (6743) 50000))⟩,
    ⟨146, true, ((mkRat (11647) 125000))⟩,
    ⟨236, true, ((mkRat (207453) 1000000))⟩,
    ⟨39, false, ((mkRat (766131) 1000000))⟩,
    ⟨349, false, ((mkRat (341477) 1000000))⟩,
    ⟨479, true, ((mkRat (115203) 1000000))⟩,
    ⟨238, true, ((mkRat (102743) 1000000))⟩,
    ⟨169, true, ((mkRat (127413) 1000000))⟩,
    ⟨138, true, ((mkRat (45633) 250000))⟩,
    ⟨168, true, ((mkRat (131383) 1000000))⟩,
    ⟨348, true, ((mkRat (53) 320))⟩,
    ⟨139, true, ((mkRat (292353) 1000000))⟩,
    ⟨169, true, ((mkRat (6569) 50000))⟩,
    ⟨349, true, ((mkRat (162797) 1000000))⟩,
    ⟨19, true, ((mkRat (400587) 1000000))⟩,
    ⟨49, true, ((mkRat (361463) 1000000))⟩,
    ⟨123, true, ((mkRat (393453) 1000000))⟩,
    ⟨124, true, ((mkRat (34897) 125000))⟩,
    ⟨237, true, ((mkRat (288743) 1000000))⟩,
    ⟨27, true, ((mkRat (425953) 1000000))⟩,
    ⟨146, true, ((mkRat (46603) 500000))⟩,
    ⟨236, true, ((mkRat (105717) 500000))⟩,
    ⟨38, true, ((mkRat (69069) 250000))⟩,
    ⟨348, true, ((mkRat (34959) 200000))⟩,
    ⟨234, true, ((mkRat (203207) 500000))⟩,
    ⟨238, true, ((mkRat (114527) 1000000))⟩,
    ⟨349, true, ((mkRat (179669) 1000000))⟩,
    ⟨134, true, ((mkRat (272463) 1000000))⟩,
    ⟨789, true, ((mkRat (1713) 15625))⟩,
    ⟨167, true, ((mkRat (134019) 500000))⟩,
    ⟨49, true, ((mkRat (23117) 62500))⟩,
    ⟨123, true, ((mkRat (198717) 500000))⟩,
    ⟨124, true, ((mkRat (139603) 500000))⟩,
    ⟨237, true, ((mkRat (300527) 1000000))⟩,
    ⟨478, false, ((mkRat (502911) 1000000))⟩,
    ⟨379, true, ((mkRat (18477) 62500))⟩,
    ⟨478, true, ((mkRat (63567) 200000))⟩,
    ⟨379, false, ((mkRat (225813) 500000))⟩,
    ⟨146, true, ((mkRat (93663) 1000000))⟩,
    ⟨267, false, ((mkRat (17913) 31250))⟩,
    ⟨236, true, ((mkRat (108763) 500000))⟩,
    ⟨39, false, ((mkRat (191423) 250000))⟩,
    ⟨349, false, ((mkRat (165291) 500000))⟩,
    ⟨479, true, ((mkRat (11637) 100000))⟩,
    ⟨238, true, ((mkRat (293) 2500))⟩,
    ⟨169, true, ((mkRat (134059) 1000000))⟩,
    ⟨138, true, ((mkRat (25389) 125000))⟩,
    ⟨168, true, ((mkRat (137499) 1000000))⟩,
    ⟨348, true, ((mkRat (44977) 250000))⟩,
    ⟨139, true, ((mkRat (154503) 500000))⟩,
    ⟨169, true, ((mkRat (34013) 250000))⟩,
    ⟨19, true, ((mkRat (405259) 1000000))⟩,
    ⟨123, true, ((mkRat (201763) 500000))⟩,
    ⟨124, true, ((mkRat (279663) 1000000))⟩,
    ⟨137, true, ((mkRat (348819) 500000))⟩,
    ⟨237, true, ((mkRat (379) 1250))⟩,
    ⟨236, true, ((mkRat (8767) 40000))⟩,
    ⟨38, true, ((mkRat (290149) 1000000))⟩,
    ⟨348, true, ((mkRat (92119) 500000))⟩,
    ⟨234, true, ((mkRat (419961) 1000000))⟩,
    ⟨238, true, ((mkRat (30789) 250000))⟩,
    ⟨349, true, ((mkRat (185531) 1000000))⟩,
    ⟨134, true, ((mkRat (274687) 1000000))⟩,
    ⟨146, true, ((mkRat (11851) 125000))⟩,
    ⟨789, true, ((mkRat (23181) 200000))⟩,
    ⟨167, true, ((mkRat (53851) 200000))⟩,
    ⟨267, true, ((mkRat (12601) 31250))⟩,
    ⟨49, true, ((mkRat (376173) 1000000))⟩,
    ⟨123, true, ((mkRat (16207) 40000))⟩,
    ⟨124, true, ((mkRat (35101) 125000))⟩,
    ⟨127, true, ((mkRat (765487) 1000000))⟩,
    ⟨237, true, ((mkRat (77289) 250000))⟩,
    ⟨478, false, ((mkRat (123367) 250000))⟩,
    ⟨379, true, ((mkRat (60381) 200000))⟩,
    ⟨478, true, ((mkRat (13011) 40000))⟩,
    ⟨379, false, ((mkRat (55837) 125000))⟩,
    ⟨267, false, ((mkRat (2287) 4000))⟩,
    ⟨236, true, ((mkRat (223287) 1000000))⟩,
    ⟨39, false, ((mkRat (9567) 12500))⟩,
    ⟨349, false, ((mkRat (322227) 1000000))⟩,
    ⟨479, true, ((mkRat (117253) 1000000))⟩,
    ⟨38, true, ((mkRat (58871) 200000))⟩,
    ⟨48, false, ((mkRat (423223) 500000))⟩,
    ⟨238, true, ((mkRat (6229) 50000))⟩,
    ⟨129, true, ((mkRat (83281) 200000))⟩,
    ⟨169, true, ((mkRat (136137) 1000000))⟩,
    ⟨128, true, ((mkRat (15079) 31250))⟩,
    ⟨138, true, ((mkRat (104789) 500000))⟩,
    ⟨168, true, ((mkRat (34669) 250000))⟩,
    ⟨129, true, ((mkRat (210041) 500000))⟩,
    ⟨139, true, ((mkRat (316851) 1000000))⟩,
    ⟨169, true, ((mkRat (34527) 250000))⟩,
    ⟨279, true, ((mkRat (97523) 500000))⟩,
    ⟨123, true, ((mkRat (409287) 1000000))⟩,
    ⟨137, true, ((mkRat (177939) 250000))⟩,
    ⟨237, true, ((mkRat (15529) 50000))⟩,
    ⟨236, true, ((mkRat (561) 2500))⟩,
    ⟨348, true, ((mkRat (4689) 25000))⟩,
    ⟨234, true, ((mkRat (427719) 1000000))⟩,
    ⟨238, true, ((mkRat (25439) 200000))⟩,
    ⟨349, true, ((mkRat (188427) 1000000))⟩,
    ⟨134, true, ((mkRat (55327) 200000))⟩,
    ⟨146, true, ((mkRat (95249) 1000000))⟩,
    ⟨789, true, ((mkRat (4839) 40000))⟩,
    ⟨167, true, ((mkRat (26959) 100000))⟩,
    ⟨267, true, ((mkRat (20367) 50000))⟩,
    ⟨49, true, ((mkRat (379401) 1000000))⟩,
    ⟨123, true, ((mkRat (513) 1250))⟩,
    ⟨124, true, ((mkRat (281249) 1000000))⟩,
    ⟨127, true, ((mkRat (76993) 100000))⟩,
    ⟨237, true, ((mkRat (62639) 200000))⟩,
    ⟨478, false, ((mkRat (245073) 500000))⟩,
    ⟨379, true, ((mkRat (12279) 40000))⟩,
    ⟨478, true, ((mkRat (82807) 250000))⟩,
    ⟨267, false, ((mkRat (114213) 200000))⟩,
    ⟨236, true, ((mkRat (567) 2500))⟩,
    ⟨379, false, ((mkRat (441487) 1000000))⟩,
    ⟨39, false, ((mkRat (765091) 1000000))⟩,
    ⟨49, false, ((mkRat (57133) 100000))⟩,
    ⟨349, false, ((mkRat (78849) 250000))⟩,
    ⟨479, true, ((mkRat (117967) 1000000))⟩,
    ⟨38, true, ((mkRat (148791) 500000))⟩,
    ⟨48, false, ((mkRat (169217) 200000))⟩,
    ⟨238, true, ((mkRat (127831) 1000000))⟩,
    ⟨129, true, ((mkRat (420493) 1000000))⟩,
    ⟨128, true, ((mkRat (488261) 1000000))⟩,
    ⟨138, true, ((mkRat (216677) 1000000))⟩,
    ⟨168, true, ((mkRat (139701) 1000000))⟩,
    ⟨129, true, ((mkRat (211897) 500000))⟩,
    ⟨139, true, ((mkRat (325411) 1000000))⟩,
    ⟨169, true, ((mkRat (69513) 500000))⟩,
    ⟨279, true, ((mkRat (99161) 500000))⟩,
    ⟨123, true, ((mkRat (258) 625))⟩,
    ⟨137, true, ((mkRat (362693) 500000))⟩,
    ⟨237, true, ((mkRat (313831) 1000000))⟩,
    ⟨236, true, ((mkRat (4549) 20000))⟩,
    ⟨348, true, ((mkRat (37907) 200000))⟩,
    ⟨234, true, ((mkRat (108071) 250000))⟩,
    ⟨238, true, ((mkRat (129341) 1000000))⟩,
    ⟨349, true, ((mkRat (190109) 1000000))⟩,
    ⟨146, true, ((mkRat (95417) 1000000))⟩,
    ⟨789, true, ((mkRat (125301) 1000000))⟩,
    ⟨167, true, ((mkRat (134859) 500000))⟩,
    ⟨267, true, ((mkRat (204869) 500000))⟩,
    ⟨134, true, ((mkRat (55917) 200000))⟩,
    ⟨38, true, ((mkRat (37473) 125000))⟩,
    ⟨49, true, ((mkRat (47669) 125000))⟩,
    ⟨39, true, ((mkRat (575113) 1000000))⟩,
    ⟨123, true, ((mkRat (8269) 20000))⟩,
    ⟨124, true, ((mkRat (281417) 1000000))⟩,
    ⟨127, true, ((mkRat (96557) 125000))⟩,
    ⟨237, true, ((mkRat (315341) 1000000))⟩,
    ⟨478, false, ((mkRat (488171) 1000000))⟩,
    ⟨379, true, ((mkRat (311301) 1000000))⟩,
    ⟨478, true, ((mkRat (84067) 250000))⟩,
    ⟨267, false, ((mkRat (5707) 10000))⟩,
    ⟨236, true, ((mkRat (228861) 1000000))⟩,
    ⟨379, false, ((mkRat (27381) 62500))⟩,
    ⟨19, false, ((mkRat (530721) 1000000))⟩,
    ⟨39, false, ((mkRat (764861) 1000000))⟩,
    ⟨49, false, ((mkRat (565099) 1000000))⟩,
    ⟨349, false, ((mkRat (154543) 500000))⟩,
    ⟨479, true, ((mkRat (7411) 62500))⟩,
    ⟨48, false, ((mkRat (845871) 1000000))⟩,
    ⟨238, true, ((mkRat (129713) 1000000))⟩,
    ⟨29, true, ((mkRat (325147) 1000000))⟩,
    ⟨128, true, ((mkRat (30741) 62500))⟩,
    ⟨138, true, ((mkRat (44613) 200000))⟩,
    ⟨168, true, ((mkRat (35071) 250000))⟩,
    ⟨129, true, ((mkRat (213039) 500000))⟩,
    ⟨139, true, ((mkRat (333267) 1000000))⟩,
    ⟨169, true, ((mkRat (436) 3125))⟩,
    ⟨279, true, ((mkRat (50279) 250000))⟩,
    ⟨123, true, ((mkRat (414861) 1000000))⟩,
    ⟨137, true, ((mkRat (23049) 31250))⟩,
    ⟨237, true, ((mkRat (315713) 1000000))⟩,
    ⟨348, true, ((mkRat (190793) 1000000))⟩,
    ⟨234, true, ((mkRat (217811) 500000))⟩,
    ⟨238, true, ((mkRat (65361) 500000))⟩,
    ⟨349, true, ((mkRat (191161) 1000000))⟩,
    ⟨146, true, ((mkRat (95499) 1000000))⟩,
    ⟨789, true, ((mkRat (2021) 15625))⟩,
    ⟨236, true, ((mkRat (230453) 1000000))⟩,
    ⟨167, true, ((mkRat (13489) 50000))⟩,
    ⟨267, true, ((mkRat (412099) 1000000))⟩,
    ⟨134, true, ((mkRat (282389) 1000000))⟩,
    ⟨38, true, ((mkRat (37657) 125000))⟩,
    ⟨49, true, ((mkRat (191317) 500000))⟩,
    ⟨39, true, ((mkRat (145599) 250000))⟩,
    ⟨123, true, ((mkRat (416453) 1000000))⟩,
    ⟨124, true, ((mkRat (281499) 1000000))⟩,
    ⟨127, true, ((mkRat (774879) 1000000))⟩,
    ⟨237, true, ((mkRat (158361) 500000))⟩,
    ⟨478, false, ((mkRat (486913) 1000000))⟩,
    ⟨379, true, ((mkRat (19709) 62500))⟩,
    ⟨478, true, ((mkRat (8523) 25000))⟩,
    ⟨146, true, ((mkRat (95737) 1000000))⟩,
    ⟨267, false, ((mkRat (285233) 500000))⟩,
    ⟨236, true, ((mkRat (230577) 1000000))⟩,
    ⟨379, false, ((mkRat (436009) 1000000))⟩,
    ⟨19, false, ((mkRat (131709) 250000))⟩,
    ⟨39, false, ((mkRat (764647) 1000000))⟩,
    ⟨49, false, ((mkRat (55929) 100000))⟩,
    ⟨349, false, ((mkRat (60629) 200000))⟩,
    ⟨479, true, ((mkRat (59573) 500000))⟩,
    ⟨48, false, ((mkRat (169147) 200000))⟩,
    ⟨238, true, ((mkRat (32743) 250000))⟩,
    ⟨29, true, ((mkRat (6551) 20000))⟩,
    ⟨128, true, ((mkRat (494957) 1000000))⟩,
    ⟨138, true, ((mkRat (228407) 1000000))⟩,
    ⟨168, true, ((mkRat (140629) 1000000))⟩,
    ⟨129, true, ((mkRat (213983) 500000))⟩,
    ⟨139, true, ((mkRat (84999) 250000))⟩,
    ⟨169, true, ((mkRat (139963) 1000000))⟩,
    ⟨123, true, ((mkRat (416577) 1000000))⟩,
    ⟨124, true, ((mkRat (281737) 1000000))⟩,
    ⟨137, true, ((mkRat (37417) 50000))⟩,
    ⟨379, false, ((mkRat (86111) 200000))⟩,
    ⟨237, true, ((mkRat (79243) 250000))⟩,
    ⟨146, true, ((mkRat (47889) 500000))⟩,
    ⟨348, true, ((mkRat (191627) 1000000))⟩,
    ⟨234, true, ((mkRat (219219) 500000))⟩,
    ⟨138, true, ((mkRat (5877) 25000))⟩,
    ⟨238, true, ((mkRat (131717) 1000000))⟩,
    ⟨349, true, ((mkRat (191859) 1000000))⟩,
    ⟨789, true, ((mkRat (66647) 500000))⟩,
    ⟨236, true, ((mkRat (46833) 200000))⟩,
    ⟨167, true, ((mkRat (33749) 125000))⟩,
    ⟨267, true, ((mkRat (207509) 500000))⟩,
    ⟨134, true, ((mkRat (71263) 250000))⟩,
    ⟨38, true, ((mkRat (151113) 500000))⟩,
    ⟨49, true, ((mkRat (191773) 500000))⟩,
    ⟨39, true, ((mkRat (588903) 1000000))⟩,
    ⟨123, true, ((mkRat (84033) 200000))⟩,
    ⟨124, true, ((mkRat (140889) 500000))⟩,
    ⟨127, true, ((mkRat (77801) 100000))⟩,
    ⟨237, true, ((mkRat (317717) 1000000))⟩,
    ⟨478, false, ((mkRat (486079) 1000000))⟩,
    ⟨379, true, ((mkRat (159647) 500000))⟩,
    ⟨478, true, ((mkRat (2159) 6250))⟩,
    ⟨146, true, ((mkRat (96237) 1000000))⟩,
    ⟨267, false, ((mkRat (570297) 1000000))⟩,
    ⟨19, false, ((mkRat (3269) 6250))⟩,
    ⟨39, false, ((mkRat (382219) 500000))⟩,
    ⟨49, false, ((mkRat (276853) 500000))⟩,
    ⟨349, false, ((mkRat (297343) 1000000))⟩,
    ⟨479, true, ((mkRat (59851) 500000))⟩,
    ⟨48, false, ((mkRat (211411) 250000))⟩,
    ⟨238, true, ((mkRat (65951) 500000))⟩,
    ⟨29, true, ((mkRat (65951) 200000))⟩,
    ⟨128, true, ((mkRat (62393) 125000))⟩,
    ⟨168, true, ((mkRat (70687) 500000))⟩,
    ⟨129, true, ((mkRat (430249) 1000000))⟩,
    ⟨139, true, ((mkRat (346983) 1000000))⟩,
    ⟨169, true, ((mkRat (35149) 250000))⟩,
    ⟨124, true, ((mkRat (282237) 1000000))⟩,
    ⟨137, true, ((mkRat (759277) 1000000))⟩,
    ⟨379, false, ((mkRat (26473) 62500))⟩,
    ⟨237, true, ((mkRat (158951) 500000))⟩,
    ⟨146, true, ((mkRat (19263) 200000))⟩,
    ⟨348, true, ((mkRat (96099) 500000))⟩,
    ⟨234, true, ((mkRat (221303) 500000))⟩,
    ⟨138, true, ((mkRat (121447) 500000))⟩,
    ⟨238, true, ((mkRat (66343) 500000))⟩,
    ⟨348, true, ((mkRat (97251) 500000))⟩,
    ⟨349, true, ((mkRat (19339) 100000))⟩,
    ⟨789, true, ((mkRat (17163) 125000))⟩,
    ⟨236, true, ((mkRat (238051) 1000000))⟩,
    ⟨167, true, ((mkRat (169) 625))⟩,
    ⟨267, true, ((mkRat (418073) 1000000))⟩,
    ⟨134, true, ((mkRat (287749) 1000000))⟩,
    ⟨189, true, ((mkRat (78779) 500000))⟩,
    ⟨49, true, ((mkRat (192643) 500000))⟩,
    ⟨39, true, ((mkRat (298009) 500000))⟩,
    ⟨123, true, ((mkRat (424051) 1000000))⟩,
    ⟨124, true, ((mkRat (56463) 200000))⟩,
    ⟨127, true, ((mkRat (781473) 1000000))⟩,
    ⟨178, true, ((mkRat (193931) 500000))⟩,
    ⟨237, true, ((mkRat (159343) 500000))⟩,
    ⟨478, false, ((mkRat (120801) 250000))⟩,
    ⟨379, true, ((mkRat (40413) 125000))⟩,
    ⟨478, true, ((mkRat (175003) 500000))⟩,
    ⟨146, true, ((mkRat (48393) 500000))⟩,
    ⟨267, false, ((mkRat (142533) 250000))⟩,
    ⟨367, true, ((mkRat (21579) 40000))⟩,
    ⟨238, true, ((mkRat (67653) 500000))⟩,
    ⟨19, false, ((mkRat (259593) 500000))⟩,
    ⟨49, false, ((mkRat (274011) 500000))⟩,
    ⟨149, false, ((mkRat (206431) 1000000))⟩,
    ⟨349, false, ((mkRat (291431) 1000000))⟩,
    ⟨479, true, ((mkRat (120267) 1000000))⟩,
    ⟨48, false, ((mkRat (211333) 250000))⟩,
    ⟨29, true, ((mkRat (332349) 1000000))⟩,
    ⟨128, true, ((mkRat (31493) 62500))⟩,
    ⟨168, true, ((mkRat (89) 625))⟩,
    ⟨129, true, ((mkRat (433533) 1000000))⟩,
    ⟨139, true, ((mkRat (14201) 40000))⟩,
    ⟨169, true, ((mkRat (141553) 1000000))⟩,
    ⟨124, true, ((mkRat (141393) 500000))⟩,
    ⟨137, true, ((mkRat (771329) 1000000))⟩,
    ⟨379, false, ((mkRat (207763) 500000))⟩,
    ⟨237, true, ((mkRat (160653) 500000))⟩,
    ⟨146, true, ((mkRat (48433) 500000))⟩,
    ⟨234, true, ((mkRat (27991) 62500))⟩,
    ⟨239, true, ((mkRat (36357) 125000))⟩,
    ⟨138, true, ((mkRat (63023) 250000))⟩,
    ⟨238, true, ((mkRat (137009) 1000000))⟩,
    ⟨348, true, ((mkRat (198609) 1000000))⟩,
    ⟨247, true, ((mkRat (679201) 1000000))⟩,
    ⟨349, true, ((mkRat (97867) 500000))⟩,
    ⟨789, true, ((mkRat (2831) 20000))⟩,
    ⟨236, true, ((mkRat (242253) 1000000))⟩,
    ⟨167, true, ((mkRat (270819) 1000000))⟩,
    ⟨267, true, ((mkRat (6584) 15625))⟩,
    ⟨134, true, ((mkRat (145347) 500000))⟩,
    ⟨346, true, ((mkRat (259397) 1000000))⟩,
    ⟨89, true, ((mkRat (179727) 500000))⟩,
    ⟨189, true, ((mkRat (80569) 500000))⟩,
    ⟨39, true, ((mkRat (302023) 500000))⟩,
    ⟨123, true, ((mkRat (428253) 1000000))⟩,
    ⟨124, true, ((mkRat (141433) 500000))⟩,
    ⟨127, true, ((mkRat (157039) 200000))⟩,
    ⟨178, true, ((mkRat (49461) 125000))⟩,
    ⟨237, true, ((mkRat (323009) 1000000))⟩,
    ⟨478, false, ((mkRat (479097) 1000000))⟩,
    ⟨379, true, ((mkRat (6551) 20000))⟩,
    ⟨146, false, ((mkRat (157597) 1000000))⟩,
    ⟨689, true, ((mkRat (81573) 500000))⟩,
    ⟨146, true, ((mkRat (97379) 1000000))⟩,
    ⟨267, false, ((mkRat (569399) 1000000))⟩,
    ⟨238, true, ((mkRat (28083) 200000))⟩,
    ⟨19, false, ((mkRat (257553) 500000))⟩,
    ⟨129, false, ((mkRat (271937) 500000))⟩,
    ⟨179, false, ((mkRat (11311) 62500))⟩,
    ⟨349, false, ((mkRat (28511) 100000))⟩,
    ⟨479, true, ((mkRat (3777) 31250))⟩,
    ⟨29, true, ((mkRat (20963) 62500))⟩,
    ⟨128, true, ((mkRat (254661) 500000))⟩,
    ⟨168, true, ((mkRat (8979) 62500))⟩,
    ⟨178, false, ((mkRat (517509) 1000000))⟩,
    ⟨139, true, ((mkRat (5692) 15625))⟩,
    ⟨169, true, ((mkRat (71361) 500000))⟩,
    ⟨124, true, ((mkRat (283379) 1000000))⟩,
    ⟨137, true, ((mkRat (392419) 500000))⟩,
    ⟨379, false, ((mkRat (406263) 1000000))⟩,
    ⟨237, true, ((mkRat (65283) 200000))⟩,
    ⟨146, true, ((mkRat (97467) 1000000))⟩,
    ⟨239, true, ((mkRat (37517) 125000))⟩,
    ⟨238, true, ((mkRat (143427) 1000000))⟩,
    ⟨348, true, ((mkRat (101837) 500000))⟩,
    ⟨789, true, ((mkRat (36567) 250000))⟩,
    ⟨236, true, ((mkRat (246933) 1000000))⟩,
    ⟨68, true, ((mkRat (245237) 1000000))⟩,
    ⟨16, true, ((mkRat (88113) 500000))⟩,
    ⟨349, true, ((mkRat (39899) 200000))⟩,
    ⟨134, true, ((mkRat (147137) 500000))⟩,
    ⟨189, true, ((mkRat (165227) 1000000))⟩,
    ⟨19, true, ((mkRat (102987) 250000))⟩,
    ⟨123, true, ((mkRat (432933) 1000000))⟩,
    ⟨124, true, ((mkRat (283467) 1000000))⟩,
    ⟨178, true, ((mkRat (80899) 200000))⟩,
    ⟨237, true, ((mkRat (329427) 1000000))⟩,
    ⟨379, true, ((mkRat (83067) 250000))⟩,
    ⟨478, true, ((mkRat (90033) 250000))⟩,
    ⟨67, true, ((mkRat (31423) 200000))⟩,
    ⟨146, true, ((mkRat (98089) 1000000))⟩,
    ⟨367, true, ((mkRat (13783) 25000))⟩,
    ⟨348, true, ((mkRat (40907) 200000))⟩]
theorem mmpm_node_rmmmmpmmpmStage1Records_eq : mmpm_node_rmmmmpmmpmStage1Records = mmpm_node_rmmmmpmmpmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmpmmpmStage1Area0_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area1_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area2_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area3_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area4_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area5_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area6_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area7_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area8_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area9_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area10_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area11_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area12_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area13_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area14_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area15_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area16_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area17_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area18_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area19_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area20_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area21_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area22_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area23_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area24_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area25_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area26_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area27_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (324,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area28_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (336,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area29_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (348,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area30_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (360,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area31_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (372,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area32_checked :
    mmpm_node_rmmmmpmmpmStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records (384,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Area_checked :
    mmpm_node_rmmmmpmmpmStage1.area.check .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmpmmpmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12)] mmpm_node_rmmmmpmmpmStage1Records_eq (by decide +kernel) mmpm_node_rmmmmpmmpmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmpmStage1Area0_checked, mmpm_node_rmmmmpmmpmStage1Area1_checked, mmpm_node_rmmmmpmmpmStage1Area2_checked, mmpm_node_rmmmmpmmpmStage1Area3_checked, mmpm_node_rmmmmpmmpmStage1Area4_checked, mmpm_node_rmmmmpmmpmStage1Area5_checked, mmpm_node_rmmmmpmmpmStage1Area6_checked, mmpm_node_rmmmmpmmpmStage1Area7_checked, mmpm_node_rmmmmpmmpmStage1Area8_checked, mmpm_node_rmmmmpmmpmStage1Area9_checked, mmpm_node_rmmmmpmmpmStage1Area10_checked, mmpm_node_rmmmmpmmpmStage1Area11_checked, mmpm_node_rmmmmpmmpmStage1Area12_checked, mmpm_node_rmmmmpmmpmStage1Area13_checked, mmpm_node_rmmmmpmmpmStage1Area14_checked, mmpm_node_rmmmmpmmpmStage1Area15_checked, mmpm_node_rmmmmpmmpmStage1Area16_checked, mmpm_node_rmmmmpmmpmStage1Area17_checked, mmpm_node_rmmmmpmmpmStage1Area18_checked, mmpm_node_rmmmmpmmpmStage1Area19_checked, mmpm_node_rmmmmpmmpmStage1Area20_checked, mmpm_node_rmmmmpmmpmStage1Area21_checked, mmpm_node_rmmmmpmmpmStage1Area22_checked, mmpm_node_rmmmmpmmpmStage1Area23_checked, mmpm_node_rmmmmpmmpmStage1Area24_checked, mmpm_node_rmmmmpmmpmStage1Area25_checked, mmpm_node_rmmmmpmmpmStage1Area26_checked, mmpm_node_rmmmmpmmpmStage1Area27_checked, mmpm_node_rmmmmpmmpmStage1Area28_checked, mmpm_node_rmmmmpmmpmStage1Area29_checked, mmpm_node_rmmmmpmmpmStage1Area30_checked, mmpm_node_rmmmmpmmpmStage1Area31_checked, mmpm_node_rmmmmpmmpmStage1Area32_checked]

theorem mmpm_node_rmmmmpmmpmStage1Factors0_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Factors1_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Factors2_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Factors3_checked :
    (listSlice mmpm_node_rmmmmpmmpmStage1.coordinate.factors (24,2)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Factors_checked : mmpm_node_rmmmmpmmpmStage1.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmpmStage1Factors0_checked, mmpm_node_rmmmmpmmpmStage1Factors1_checked, mmpm_node_rmmmmpmmpmStage1Factors2_checked, mmpm_node_rmmmmpmmpmStage1Factors3_checked]

def mmpm_node_rmmmmpmmpmStage1CutData1 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 0).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (800159) 1000000)), ((mkRat (60133) 125000), (mkRat (79039) 125000)), ((mkRat (27441) 200000), (mkRat (55599) 250000)), ((mkRat (112063) 1000000), (mkRat (98171) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (90073) 500000), (mkRat (429267) 1000000)), ((mkRat (324231) 1000000), (mkRat (12549) 20000)), ((mkRat (455587) 500000), 1), ((mkRat (914053) 1000000), 1), ((mkRat (747043) 1000000), (mkRat (446153) 500000)), ((mkRat (424461) 1000000), (mkRat (672527) 1000000)), ((mkRat (221847) 500000), (mkRat (338011) 500000)), ((mkRat (81639) 125000), (mkRat (53377) 62500))]
theorem mmpm_node_rmmmmpmmpmStage1Cut1_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1CutData1 = some mmpm_node_rmmmmpmmpmStage1CutBox1 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData2 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 5).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (800159) 1000000)), ((mkRat (60133) 125000), (mkRat (79039) 125000)), ((mkRat (27441) 200000), (mkRat (202617) 1000000)), ((mkRat (129653) 1000000), (mkRat (97819) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (90073) 500000), (mkRat (429267) 1000000)), ((mkRat (324231) 1000000), (mkRat (12549) 20000)), ((mkRat (186803) 200000), 1), ((mkRat (233647) 250000), 1), ((mkRat (747043) 1000000), (mkRat (446153) 500000)), ((mkRat (424461) 1000000), (mkRat (672527) 1000000)), ((mkRat (221847) 500000), (mkRat (338011) 500000)), ((mkRat (81639) 125000), (mkRat (53377) 62500))]
theorem mmpm_node_rmmmmpmmpmStage1Cut2_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox1 mmpm_node_rmmmmpmmpmStage1CutData2 = some mmpm_node_rmmmmpmmpmStage1CutBox2 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData3 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 10).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (800159) 1000000)), ((mkRat (60133) 125000), (mkRat (79039) 125000)), ((mkRat (27441) 200000), (mkRat (202617) 1000000)), ((mkRat (129653) 1000000), (mkRat (97819) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (110119) 500000), (mkRat (361007) 1000000)), ((mkRat (359847) 1000000), (mkRat (12549) 20000)), ((mkRat (186803) 200000), 1), ((mkRat (233647) 250000), 1), ((mkRat (747043) 1000000), (mkRat (892211) 1000000)), ((mkRat (424461) 1000000), (mkRat (672527) 1000000)), ((mkRat (221847) 500000), (mkRat (338011) 500000)), ((mkRat (81639) 125000), (mkRat (53377) 62500))]
theorem mmpm_node_rmmmmpmmpmStage1Cut3_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox2 mmpm_node_rmmmmpmmpmStage1CutData3 = some mmpm_node_rmmmmpmmpmStage1CutBox3 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData4 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 15).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (800159) 1000000)), ((mkRat (60133) 125000), (mkRat (79039) 125000)), ((mkRat (27441) 200000), (mkRat (202617) 1000000)), ((mkRat (129653) 1000000), (mkRat (97819) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (110119) 500000), (mkRat (361007) 1000000)), ((mkRat (359847) 1000000), (mkRat (12549) 20000)), ((mkRat (186803) 200000), 1), ((mkRat (233647) 250000), 1), ((mkRat (392057) 500000), (mkRat (892211) 1000000)), ((mkRat (239531) 500000), (mkRat (586221) 1000000)), ((mkRat (254059) 500000), (mkRat (307447) 500000)), ((mkRat (81639) 125000), (mkRat (53377) 62500))]
theorem mmpm_node_rmmmmpmmpmStage1Cut4_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox3 mmpm_node_rmmmmpmmpmStage1CutData4 = some mmpm_node_rmmmmpmmpmStage1CutBox4 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData5 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 20).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (800159) 1000000)), ((mkRat (60133) 125000), (mkRat (79039) 125000)), ((mkRat (27441) 200000), (mkRat (202617) 1000000)), ((mkRat (129653) 1000000), (mkRat (97819) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (110119) 500000), (mkRat (361007) 1000000)), ((mkRat (181473) 500000), (mkRat (12549) 20000)), ((mkRat (186803) 200000), 1), ((mkRat (233647) 250000), 1), ((mkRat (798193) 1000000), (mkRat (892211) 1000000)), ((mkRat (239531) 500000), (mkRat (586221) 1000000)), ((mkRat (32177) 62500), (mkRat (307447) 500000)), ((mkRat (755859) 1000000), (mkRat (53377) 62500))]
theorem mmpm_node_rmmmmpmmpmStage1Cut5_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox4 mmpm_node_rmmmmpmmpmStage1CutData5 = some mmpm_node_rmmmmpmmpmStage1CutBox5 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData6 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 25).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (800159) 1000000)), ((mkRat (60133) 125000), (mkRat (79039) 125000)), ((mkRat (27441) 200000), (mkRat (202617) 1000000)), ((mkRat (129653) 1000000), (mkRat (97819) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (110119) 500000), (mkRat (44381) 125000)), ((mkRat (421973) 1000000), (mkRat (287779) 500000)), ((mkRat (186803) 200000), 1), ((mkRat (233647) 250000), 1), ((mkRat (798193) 1000000), (mkRat (892211) 1000000)), ((mkRat (239531) 500000), (mkRat (586221) 1000000)), ((mkRat (32177) 62500), (mkRat (307447) 500000)), ((mkRat (755859) 1000000), (mkRat (104019) 125000))]
theorem mmpm_node_rmmmmpmmpmStage1Cut6_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox5 mmpm_node_rmmmmpmmpmStage1CutData6 = some mmpm_node_rmmmmpmmpmStage1CutBox6 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData7 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 30).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (395173) 500000)), ((mkRat (60133) 125000), (mkRat (614561) 1000000)), ((mkRat (147079) 1000000), (mkRat (202617) 1000000)), ((mkRat (129653) 1000000), (mkRat (97819) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (110119) 500000), (mkRat (44381) 125000)), ((mkRat (421973) 1000000), (mkRat (287779) 500000)), ((mkRat (186803) 200000), 1), ((mkRat (233647) 250000), 1), ((mkRat (798193) 1000000), (mkRat (892211) 1000000)), ((mkRat (239531) 500000), (mkRat (114793) 200000)), ((mkRat (32177) 62500), (mkRat (307447) 500000)), ((mkRat (755859) 1000000), (mkRat (104019) 125000))]
theorem mmpm_node_rmmmmpmmpmStage1Cut7_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox6 mmpm_node_rmmmmpmmpmStage1CutData7 = some mmpm_node_rmmmmpmmpmStage1CutBox7 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData8 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 35).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (395173) 500000)), ((mkRat (24133) 50000), (mkRat (614561) 1000000)), ((mkRat (147079) 1000000), (mkRat (195381) 1000000)), ((mkRat (3437) 25000), (mkRat (93163) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (110119) 500000), (mkRat (44381) 125000)), ((mkRat (421973) 1000000), (mkRat (287779) 500000)), ((mkRat (475577) 500000), 1), ((mkRat (233647) 250000), 1), ((mkRat (798193) 1000000), (mkRat (892211) 1000000)), ((mkRat (239531) 500000), (mkRat (114793) 200000)), ((mkRat (32177) 62500), (mkRat (307447) 500000)), ((mkRat (755859) 1000000), (mkRat (104019) 125000))]
theorem mmpm_node_rmmmmpmmpmStage1Cut8_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox7 mmpm_node_rmmmmpmmpmStage1CutData8 = some mmpm_node_rmmmmpmmpmStage1CutBox8 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData9 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 40).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (395173) 500000)), ((mkRat (24133) 50000), (mkRat (614561) 1000000)), ((mkRat (147079) 1000000), (mkRat (195381) 1000000)), ((mkRat (3437) 25000), (mkRat (93163) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (222973) 1000000), (mkRat (35361) 100000)), ((mkRat (421973) 1000000), (mkRat (287779) 500000)), ((mkRat (475577) 500000), 1), ((mkRat (475849) 500000), 1), ((mkRat (161623) 200000), (mkRat (890963) 1000000)), ((mkRat (239531) 500000), (mkRat (114793) 200000)), ((mkRat (32177) 62500), (mkRat (307447) 500000)), ((mkRat (755859) 1000000), (mkRat (104019) 125000))]
theorem mmpm_node_rmmmmpmmpmStage1Cut9_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox8 mmpm_node_rmmmmpmmpmStage1CutData9 = some mmpm_node_rmmmmpmmpmStage1CutBox9 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData10 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 45).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (395173) 500000)), ((mkRat (24133) 50000), (mkRat (614561) 1000000)), ((mkRat (147079) 1000000), (mkRat (195381) 1000000)), ((mkRat (3437) 25000), (mkRat (93163) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (222973) 1000000), (mkRat (35361) 100000)), ((mkRat (421973) 1000000), (mkRat (287779) 500000)), ((mkRat (475577) 500000), 1), ((mkRat (475849) 500000), 1), ((mkRat (161623) 200000), (mkRat (890963) 1000000)), ((mkRat (492039) 1000000), (mkRat (282681) 500000)), ((mkRat (541113) 1000000), (mkRat (152609) 250000)), ((mkRat (1909) 2500), (mkRat (104019) 125000))]
theorem mmpm_node_rmmmmpmmpmStage1Cut10_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox9 mmpm_node_rmmmmpmmpmStage1CutData10 = some mmpm_node_rmmmmpmmpmStage1CutBox10 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData11 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 50).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (395173) 500000)), ((mkRat (24133) 50000), (mkRat (614561) 1000000)), ((mkRat (147079) 1000000), (mkRat (195381) 1000000)), ((mkRat (3437) 25000), (mkRat (93163) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (222973) 1000000), (mkRat (16551) 50000)), ((mkRat (421973) 1000000), (mkRat (287779) 500000)), ((mkRat (475577) 500000), 1), ((mkRat (475849) 500000), 1), ((mkRat (422237) 500000), (mkRat (890963) 1000000)), ((mkRat (10021) 20000), (mkRat (282681) 500000)), ((mkRat (271083) 500000), (mkRat (152609) 250000)), ((mkRat (390221) 500000), (mkRat (104019) 125000))]
theorem mmpm_node_rmmmmpmmpmStage1Cut11_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox10 mmpm_node_rmmmmpmmpmStage1CutData11 = some mmpm_node_rmmmmpmmpmStage1CutBox11 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData12 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 55).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (395173) 500000)), ((mkRat (24133) 50000), (mkRat (60073) 100000)), ((mkRat (151327) 1000000), (mkRat (195381) 1000000)), ((mkRat (3437) 25000), (mkRat (93163) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (222973) 1000000), (mkRat (16551) 50000)), ((mkRat (21871) 50000), (mkRat (112937) 200000)), ((mkRat (475577) 500000), 1), ((mkRat (475849) 500000), 1), ((mkRat (422237) 500000), (mkRat (890963) 1000000)), ((mkRat (10021) 20000), (mkRat (282681) 500000)), ((mkRat (271083) 500000), (mkRat (152609) 250000)), ((mkRat (390221) 500000), (mkRat (827123) 1000000))]
theorem mmpm_node_rmmmmpmmpmStage1Cut12_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox11 mmpm_node_rmmmmpmmpmStage1CutData12 = some mmpm_node_rmmmmpmmpmStage1CutBox12 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData13 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 60).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox13 : Box := [((mkRat (347) 500), (mkRat (765589) 1000000)), ((mkRat (25189) 50000), (mkRat (60073) 100000)), ((mkRat (151327) 1000000), (mkRat (47413) 250000)), ((mkRat (71789) 500000), (mkRat (182253) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (222973) 1000000), (mkRat (16551) 50000)), ((mkRat (21871) 50000), (mkRat (112937) 200000)), ((mkRat (475577) 500000), 1), ((mkRat (475849) 500000), 1), ((mkRat (422237) 500000), (mkRat (890963) 1000000)), ((mkRat (10021) 20000), (mkRat (282681) 500000)), ((mkRat (271083) 500000), (mkRat (152609) 250000)), ((mkRat (390221) 500000), (mkRat (827123) 1000000))]
theorem mmpm_node_rmmmmpmmpmStage1Cut13_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox12 mmpm_node_rmmmmpmmpmStage1CutData13 = some mmpm_node_rmmmmpmmpmStage1CutBox13 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData14 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 65).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox14 : Box := [((mkRat (347) 500), (mkRat (765589) 1000000)), ((mkRat (25189) 50000), (mkRat (60073) 100000)), ((mkRat (151327) 1000000), (mkRat (47413) 250000)), ((mkRat (71789) 500000), (mkRat (182253) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (230183) 1000000), (mkRat (16551) 50000)), ((mkRat (21871) 50000), (mkRat (112937) 200000)), ((mkRat (38453) 40000), 1), ((mkRat (38467) 40000), 1), ((mkRat (422237) 500000), (mkRat (445209) 500000)), ((mkRat (10021) 20000), (mkRat (282681) 500000)), ((mkRat (271083) 500000), (mkRat (152609) 250000)), ((mkRat (390221) 500000), (mkRat (827123) 1000000))]
theorem mmpm_node_rmmmmpmmpmStage1Cut14_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox13 mmpm_node_rmmmmpmmpmStage1CutData14 = some mmpm_node_rmmmmpmmpmStage1CutBox14 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData15 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 70).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox15 : Box := [((mkRat (347) 500), (mkRat (765589) 1000000)), ((mkRat (25189) 50000), (mkRat (60073) 100000)), ((mkRat (151327) 1000000), (mkRat (47413) 250000)), ((mkRat (71789) 500000), (mkRat (182253) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (230183) 1000000), (mkRat (16551) 50000)), ((mkRat (21871) 50000), (mkRat (112937) 200000)), ((mkRat (38453) 40000), 1), ((mkRat (38467) 40000), 1), ((mkRat (422237) 500000), (mkRat (445209) 500000)), ((mkRat (10021) 20000), (mkRat (539331) 1000000)), ((mkRat (35801) 62500), (mkRat (304243) 500000)), ((mkRat (801731) 1000000), (mkRat (827123) 1000000))]
theorem mmpm_node_rmmmmpmmpmStage1Cut15_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox14 mmpm_node_rmmmmpmmpmStage1CutData15 = some mmpm_node_rmmmmpmmpmStage1CutBox15 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData16 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 75).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox16 : Box := [((mkRat (347) 500), (mkRat (765589) 1000000)), ((mkRat (25189) 50000), (mkRat (60073) 100000)), ((mkRat (151327) 1000000), (mkRat (19497) 125000)), ((mkRat (71789) 500000), (mkRat (182253) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (230183) 1000000), (mkRat (16551) 50000)), ((mkRat (21871) 50000), (mkRat (112937) 200000)), ((mkRat (38453) 40000), 1), ((mkRat (38467) 40000), 1), ((mkRat (888147) 1000000), (mkRat (445209) 500000)), ((mkRat (267937) 500000), (mkRat (539331) 1000000)), ((mkRat (35801) 62500), (mkRat (288311) 500000)), ((mkRat (801731) 1000000), (mkRat (407603) 500000))]
theorem mmpm_node_rmmmmpmmpmStage1Cut16_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox15 mmpm_node_rmmmmpmmpmStage1CutData16 = some mmpm_node_rmmmmpmmpmStage1CutBox16 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData17 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 80).take 5
def mmpm_node_rmmmmpmmpmStage1CutBox17 : Box := [((mkRat (149259) 200000), (mkRat (765589) 1000000)), ((mkRat (25189) 50000), (mkRat (60073) 100000)), ((mkRat (151327) 1000000), (mkRat (19497) 125000)), ((mkRat (71789) 500000), (mkRat (182253) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (230183) 1000000), (mkRat (58027) 200000)), ((mkRat (30083) 62500), (mkRat (532267) 1000000)), ((mkRat (38453) 40000), 1), ((mkRat (38467) 40000), 1), ((mkRat (888147) 1000000), (mkRat (445209) 500000)), ((mkRat (267937) 500000), (mkRat (539331) 1000000)), ((mkRat (35801) 62500), (mkRat (288311) 500000)), ((mkRat (801731) 1000000), (mkRat (407603) 500000))]
theorem mmpm_node_rmmmmpmmpmStage1Cut17_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox16 mmpm_node_rmmmmpmmpmStage1CutData17 = some mmpm_node_rmmmmpmmpmStage1CutBox17 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmStage1CutData18 : List Cut := (mmpm_node_rmmmmpmmpmStage1.coordinate.updates.drop 85).take 2
def mmpm_node_rmmmmpmmpmStage1CutBox18 : Box := [((mkRat (149259) 200000), (mkRat (765589) 1000000)), ((mkRat (25189) 50000), (mkRat (60073) 100000)), ((mkRat (151327) 1000000), (mkRat (19497) 125000)), ((mkRat (71789) 500000), (mkRat (182253) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (230183) 1000000), (mkRat (58027) 200000)), ((mkRat (30083) 62500), (mkRat (532267) 1000000)), ((mkRat (38453) 40000), 1), ((mkRat (987127) 1000000), 1), ((mkRat (888147) 1000000), (mkRat (445209) 500000)), ((mkRat (267937) 500000), (mkRat (539331) 1000000)), ((mkRat (35801) 62500), (mkRat (288311) 500000)), ((mkRat (801731) 1000000), (mkRat (202363) 250000))]
theorem mmpm_node_rmmmmpmmpmStage1Cut18_checked : fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1CutBox17 mmpm_node_rmmmmpmmpmStage1CutData18 = some mmpm_node_rmmmmpmmpmStage1CutBox18 := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmStage1Cuts_checked :
    fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1.coordinate.updates = some mmpm_node_rmmmmpmmpmStage1.coordinate.final := by
  let chunks := mmpm_node_rmmmmpmmpmStage1CutData1 ++ (mmpm_node_rmmmmpmmpmStage1CutData2 ++ (mmpm_node_rmmmmpmmpmStage1CutData3 ++ (mmpm_node_rmmmmpmmpmStage1CutData4 ++ (mmpm_node_rmmmmpmmpmStage1CutData5 ++ (mmpm_node_rmmmmpmmpmStage1CutData6 ++ (mmpm_node_rmmmmpmmpmStage1CutData7 ++ (mmpm_node_rmmmmpmmpmStage1CutData8 ++ (mmpm_node_rmmmmpmmpmStage1CutData9 ++ (mmpm_node_rmmmmpmmpmStage1CutData10 ++ (mmpm_node_rmmmmpmmpmStage1CutData11 ++ (mmpm_node_rmmmmpmmpmStage1CutData12 ++ (mmpm_node_rmmmmpmmpmStage1CutData13 ++ (mmpm_node_rmmmmpmmpmStage1CutData14 ++ (mmpm_node_rmmmmpmmpmStage1CutData15 ++ (mmpm_node_rmmmmpmmpmStage1CutData16 ++ (mmpm_node_rmmmmpmmpmStage1CutData17 ++ (mmpm_node_rmmmmpmmpmStage1CutData18)))))))))))))))))
  have hUpdates : chunks = mmpm_node_rmmmmpmmpmStage1.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmmmpmmpmStage1CutBox18 = mmpm_node_rmmmmpmmpmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1Input updates = some mmpm_node_rmmmmpmmpmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmmmpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut1_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut2_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut3_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut4_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut5_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut6_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut7_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut8_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut9_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut10_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut11_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut12_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut13_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut14_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut15_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut16_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpmStage1Cut17_checked (mmpm_node_rmmmmpmmpmStage1Cut18_checked)))))))))))))))))))

theorem mmpm_node_rmmmmpmmpmStage1Coordinate_checked :
    mmpm_node_rmmmmpmmpmStage1.coordinate.check .mmpm mmpm_node_rmmmmpmmpmStage1Input mmpm_node_rmmmmpmmpmStage1Facts4 mmpm_node_rmmmmpmmpmStage1Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmmmpmmpmStage1Factors_checked mmpm_node_rmmmmpmmpmStage1Cuts_checked

theorem mmpm_node_rmmmmpmmpmStage1_checked : mmpm_node_rmmmmpmmpmStage1.check .mmpm mmpm_node_rmmmmpmmpmStage1Input (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmmmpmmpmStage1Signs_checked mmpm_node_rmmmmpmmpmStage1Area_checked (mmpm_node_rmmmmpmmpmStage1Records_eq ▸ mmpm_node_rmmmmpmmpmStage1Coordinate_checked)

def mmpm_node_rmmmmpmmpmEndInput : Box := [((mkRat (149259) 200000), (mkRat (765589) 1000000)), ((mkRat (25189) 50000), (mkRat (60073) 100000)), ((mkRat (151327) 1000000), (mkRat (19497) 125000)), ((mkRat (71789) 500000), (mkRat (182253) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (230183) 1000000), (mkRat (58027) 200000)), ((mkRat (30083) 62500), (mkRat (532267) 1000000)), ((mkRat (38453) 40000), 1), ((mkRat (987127) 1000000), 1), ((mkRat (888147) 1000000), (mkRat (445209) 500000)), ((mkRat (267937) 500000), (mkRat (539331) 1000000)), ((mkRat (35801) 62500), (mkRat (288311) 500000)), ((mkRat (801731) 1000000), (mkRat (202363) 250000))]

def mmpm_node_rmmmmpmmpmEndFacts0 : List SFact := (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))))

def mmpm_node_rmmmmpmmpmEndSignData1 : List SignStep := (mmpm_node_rmmmmpmmpmEnd.signs.drop 0).take 8
def mmpm_node_rmmmmpmmpmEndFacts1 : List SFact := mmpm_node_rmmmmpmmpmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpmEndFacts0
theorem mmpm_node_rmmmmpmmpmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpmEndInput mmpm_node_rmmmmpmmpmEndFacts0 mmpm_node_rmmmmpmmpmEndSignData1 = some mmpm_node_rmmmmpmmpmEndFacts1 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmEndSignData2 : List SignStep := (mmpm_node_rmmmmpmmpmEnd.signs.drop 8).take 8
def mmpm_node_rmmmmpmmpmEndFacts2 : List SFact := mmpm_node_rmmmmpmmpmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpmEndFacts1
theorem mmpm_node_rmmmmpmmpmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpmEndInput mmpm_node_rmmmmpmmpmEndFacts1 mmpm_node_rmmmmpmmpmEndSignData2 = some mmpm_node_rmmmmpmmpmEndFacts2 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmEndSignData3 : List SignStep := (mmpm_node_rmmmmpmmpmEnd.signs.drop 16).take 8
def mmpm_node_rmmmmpmmpmEndFacts3 : List SFact := mmpm_node_rmmmmpmmpmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpmEndFacts2
theorem mmpm_node_rmmmmpmmpmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpmEndInput mmpm_node_rmmmmpmmpmEndFacts2 mmpm_node_rmmmmpmmpmEndSignData3 = some mmpm_node_rmmmmpmmpmEndFacts3 := by
  decide +kernel

def mmpm_node_rmmmmpmmpmEndSignData4 : List SignStep := (mmpm_node_rmmmmpmmpmEnd.signs.drop 24).take 4
def mmpm_node_rmmmmpmmpmEndFacts4 : List SFact := mmpm_node_rmmmmpmmpmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpmEndFacts3
theorem mmpm_node_rmmmmpmmpmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpmEndInput mmpm_node_rmmmmpmmpmEndFacts3 mmpm_node_rmmmmpmmpmEndSignData4 = some mmpm_node_rmmmmpmmpmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpmEndInput mmpm_node_rmmmmpmmpmEndFacts0 mmpm_node_rmmmmpmmpmEnd.signs = some mmpm_node_rmmmmpmmpmEndFacts4 := by
  let chunks := mmpm_node_rmmmmpmmpmEndSignData1 ++ (mmpm_node_rmmmmpmmpmEndSignData2 ++ (mmpm_node_rmmmmpmmpmEndSignData3 ++ (mmpm_node_rmmmmpmmpmEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmmmpmmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmpmmpmEndInput mmpm_node_rmmmmpmmpmEndFacts0 steps = some mmpm_node_rmmmmpmmpmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmpmmpmEndSigns1_checked (replaySigns_compose mmpm_node_rmmmmpmmpmEndSigns2_checked (replaySigns_compose mmpm_node_rmmmmpmmpmEndSigns3_checked (mmpm_node_rmmmmpmmpmEndSigns4_checked))))

theorem mmpm_node_rmmmmpmmpmEnd_checked : mmpm_node_rmmmmpmmpmEnd.check .mmpm mmpm_node_rmmmmpmmpmEndInput (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true := by
  apply GeometricLeaf.check_of_parts mmpm_node_rmmmmpmmpmEndSigns_checked
  decide +kernel

def mmpm_node_rmmmmpmmpm : Branch :=
  .refine mmpm_node_rmmmmpmmpmStage0 (.refine mmpm_node_rmmmmpmmpmStage1 (.geometry mmpm_node_rmmmmpmmpmEnd))

theorem mmpm_node_rmmmmpmmpm_checked : mmpm_node_rmmmmpmmpm.check .mmpm [((mkRat (347) 500), (mkRat (894921) 1000000)), ((mkRat (420777) 1000000), (mkRat (4057) 5000)), ((mkRat (114553) 1000000), (mkRat (112901) 500000)), ((mkRat (103589) 1000000), (mkRat (27027) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (82313) 500000), (mkRat (127479) 250000)), ((mkRat (61823) 200000), (mkRat (691767) 1000000)), ((mkRat (887373) 1000000), 1), ((mkRat (888751) 1000000), 1), ((mkRat (649913) 1000000), (mkRat (894969) 1000000)), ((mkRat (24939) 62500), (mkRat (678819) 1000000)), ((mkRat (51751) 125000), (mkRat (136981) 200000)), ((mkRat (628121) 1000000), (mkRat (873891) 1000000))] (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true := by
  change mmpm_node_rmmmmpmmpmStage0.check .mmpm mmpm_node_rmmmmpmmpmStage0Input (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) && (mmpm_node_rmmmmpmmpmStage1.check .mmpm mmpm_node_rmmmmpmmpmStage1Input (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) && (mmpm_node_rmmmmpmmpmEnd.check .mmpm mmpm_node_rmmmmpmmpmEndInput (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))))) = true
  rw [mmpm_node_rmmmmpmmpmStage0_checked, mmpm_node_rmmmmpmmpmStage1_checked, mmpm_node_rmmmmpmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
