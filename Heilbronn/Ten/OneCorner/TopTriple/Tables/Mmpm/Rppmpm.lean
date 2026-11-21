module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmpm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmpmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (9024186031) 100000000000)),
    .box (0, 3, 8) true ((mkRat (-15819592657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 6) false ((mkRat (9023686031) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-15819592657) 100000000000)),
    .box (1, 2, 8) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (572249491) 6250000000)),
    .box (1, 7, 8) false ((mkRat (3299690539) 250000000000)),
    .box (2, 4, 8) false ((mkRat (572249491) 6250000000)),
    .box (2, 7, 9) true ((mkRat (3299690539) 250000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(0, 3, 8), [6], 9, ((0, 8, 9), true)⟩ true ((mkRat (78889992371) 125000000000)),
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (98612401) 97656250))⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 0, 1, 3, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true),
    .mesh (1, 3, 7, 8, 6, 9) false],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (5577356889) 15625000000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (40383) 62500))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8, 9], ((mkRat (823) 1000))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (78889992371) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 4, 7) false .box, ((mkRat (272145920151) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000)))], #[⟨.relation (.fan (0, 3, 8) 6), [32, 20, 6], ⟨areaIndex (0, 3, 6), false, ((mkRat (1391) 3125))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [34, 8, 13], ⟨areaIndex (3, 6, 7), false, ((mkRat (263281) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [34, 19, 8], ⟨areaIndex (1, 6, 7), false, ((mkRat (263281) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [34, 22, 14], ⟨areaIndex (1, 3, 8), false, ((mkRat (263281) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [34, 22, 10], ⟨areaIndex (1, 7, 8), false, ((mkRat (263281) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [34, 11, 15], ⟨areaIndex (3, 7, 9), false, ((mkRat (263281) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 7, 8⟩), [10, 2, 14, 0, 34], ⟨areaIndex (0, 1, 8), true, ((mkRat (237673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [40, 39, 8, 14, 9], ⟨areaIndex (1, 6, 8), false, ((mkRat (76343) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [16, 0, 8, 3, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (56691) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [19, 0, 8, 4, 34], ⟨areaIndex (0, 3, 6), true, ((mkRat (198669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 8⟩), [38, 40, 22, 8, 9], ⟨areaIndex (3, 6, 8), false, ((mkRat (32639) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [17, 24, 18, 22, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (138997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [19, 6, 46, 26, 47], ⟨areaIndex (0, 6, 7), true, ((mkRat (17013) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 7⟩), [14, 6, 43, 26, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (3147) 20000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [45, 49, 16, 2, 8, 5, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (14469) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [26, 0, 50, 8, 6, 9, 40], ⟨areaIndex (0, 6, 7), true, ((mkRat (245297) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [48, 15, 25, 9, 24, 12, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (18633) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [2, 53, 15, 3, 7, 45, 36], ⟨areaIndex (0, 1, 9), true, ((mkRat (224237) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 9), [13, 53, 27, 45, 15, 16, 36], ⟨areaIndex (1, 6, 9), true, ((mkRat (53873) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 7), [0, 26, 9, 6, 2, 20, 31], ⟨areaIndex (1, 6, 8), true, ((mkRat (81047) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [45, 28, 12, 24, 9, 25, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (34539) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [15, 54, 7], ⟨areaIndex (0, 1, 7), true, ((mkRat (410237) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [17, 3, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [17, 3, 33], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [19, 31, 52], ⟨areaIndex (0, 3, 6), false, ((mkRat (387069) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [16, 8, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (33069) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [17, 62, 34], ⟨areaIndex (1, 4, 7), true, ((mkRat (7883) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [20, 8, 56], ⟨areaIndex (1, 3, 8), true, ((mkRat (174047) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [21, 8, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (146873) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [22, 34, 64], ⟨areaIndex (1, 7, 8), false, ((mkRat (114367) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [15, 57, 28], ⟨areaIndex (1, 7, 8), true, ((mkRat (81039) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [31, 19, 52, 46, 1, 62, 63], ⟨areaIndex (1, 4, 6), true, ((mkRat (41049) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 7, true⟩, [32, 20, 6, 46, 58, 9, 67], ⟨areaIndex (1, 6, 7), true, ((mkRat (102587) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [32, 20, 6, 46, 7, 23, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (15051) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 1, true⟩, [34, 19, 69, 8, 0, 58], ⟨areaIndex (0, 1, 6), true, ((mkRat (114507) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [34, 19, 69, 8, 0, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (202479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 7, false⟩, [34, 19, 69, 8, 58, 31], ⟨areaIndex (0, 6, 7), false, ((mkRat (12709) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 3, 7, true⟩, [34, 19, 69, 8, 34], ⟨areaIndex (3, 6, 7), false, ((mkRat (197607) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [34, 22, 67, 64, 34], ⟨areaIndex (1, 3, 8), false, ((mkRat (240703) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 6, true⟩, [34, 22, 67, 64, 8, 39], ⟨areaIndex (1, 6, 8), false, ((mkRat (248557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [34, 22, 67, 64, 35, 36], ⟨areaIndex (4, 7, 8), false, ((mkRat (467397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [34, 23, 15, 65, 62, 36], ⟨areaIndex (3, 4, 9), false, ((mkRat (370471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [34, 23, 15, 65, 63, 17], ⟨areaIndex (4, 7, 9), true, ((mkRat (11099) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 0, 1, true⟩, [74, 26, 22, 20, 0, 71, 58], ⟨areaIndex (0, 1, 8), true, ((mkRat (313897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 0, 3, true⟩, [74, 26, 22, 20, 61, 31], ⟨areaIndex (0, 3, 8), false, ((mkRat (143383) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 7, 9, false⟩, [74, 26, 22, 20, 23, 70], ⟨areaIndex (7, 8, 9), true, ((mkRat (46993) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [77, 82, 25, 79, 62, 9, 64], ⟨areaIndex (1, 3, 9), true, ((mkRat (432779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [77, 82, 25, 79, 68, 69, 56], ⟨areaIndex (1, 6, 9), true, ((mkRat (26489) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [77, 82, 25, 79, 16, 19, 20], ⟨areaIndex (3, 6, 9), true, ((mkRat (130009) 1000000))⟩⟩,
    ⟨.relation (.mesh (1, 3, 7, 8, 6, 9) false 1), [8], ⟨areaIndex (1, 3, 7), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [34, 83, 15], ⟨areaIndex (3, 7, 9), false, ((mkRat (372783) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [85, 8, 84], ⟨areaIndex (1, 3, 9), true, ((mkRat (434921) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [15, 84, 70], ⟨areaIndex (1, 6, 7), true, ((mkRat (10633) 25000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [15, 57, 82], ⟨areaIndex (1, 7, 8), true, ((mkRat (162571) 500000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [22, 24, 82], ⟨areaIndex (3, 7, 9), true, ((mkRat (139993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [8, 58, 89, 0, 34], ⟨areaIndex (0, 1, 6), true, ((mkRat (235821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [17, 8, 16, 86, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (22317) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [17, 24, 53, 22, 87], ⟨areaIndex (3, 4, 8), true, ((mkRat (10981) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 8⟩), [89, 6, 92, 26, 76], ⟨areaIndex (0, 6, 7), true, ((mkRat (61843) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [19, 6, 72, 26, 73], ⟨areaIndex (3, 6, 8), true, ((mkRat (55051) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [17, 15, 91, 63, 34], ⟨areaIndex (4, 7, 9), true, ((mkRat (13891) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 7⟩), [90, 6, 80, 26, 76], ⟨areaIndex (0, 7, 8), true, ((mkRat (119551) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [91, 25, 24, 97, 78], ⟨areaIndex (7, 8, 9), true, ((mkRat (49091) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [8, 59, 89, 3, 74, 29, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (216321) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [93, 95, 16, 58, 8, 59, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (213357) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [26, 0, 98, 8, 6, 86, 75], ⟨areaIndex (0, 6, 7), true, ((mkRat (14209) 50000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [94, 15, 25, 86, 24, 63, 66], ⟨areaIndex (3, 4, 9), true, ((mkRat (237683) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [58, 103, 15, 3, 7, 93, 36], ⟨areaIndex (0, 1, 9), true, ((mkRat (54221) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 7), [0, 26, 86, 6, 58, 96, 31], ⟨areaIndex (1, 6, 8), true, ((mkRat (175273) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 99, 59, 24, 60, 25, 36], ⟨areaIndex (0, 8, 9), true, ((mkRat (283651) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [93, 99, 63, 24, 86, 25, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (152791) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [15, 104, 7], ⟨areaIndex (0, 1, 7), true, ((mkRat (91421) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [19, 72, 102], ⟨areaIndex (0, 3, 7), true, ((mkRat (765659) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [16, 8, 101], ⟨areaIndex (1, 3, 4), true, ((mkRat (399357) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [17, 110, 34], ⟨areaIndex (1, 4, 7), true, ((mkRat (38959) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [96, 8, 105], ⟨areaIndex (1, 3, 8), true, ((mkRat (3027) 8000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [15, 107, 99], ⟨areaIndex (1, 7, 8), true, ((mkRat (343973) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [22, 96, 26], ⟨areaIndex (3, 6, 7), true, ((mkRat (148051) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [22, 24, 99], ⟨areaIndex (3, 7, 9), true, ((mkRat (142091) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [30, 16, 100, 72, 106, 24, 25], ⟨areaIndex (6, 8, 9), true, ((mkRat (55457) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 7, true⟩, [81, 96, 6, 72, 108, 86, 113], ⟨areaIndex (1, 6, 7), true, ((mkRat (88687) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [81, 96, 6, 72, 104, 88, 107], ⟨areaIndex (1, 6, 9), true, ((mkRat (55313) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [81, 96, 6, 72, 7, 115, 99], ⟨areaIndex (6, 7, 9), true, ((mkRat (12583) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [34, 114, 117, 8, 0, 109], ⟨areaIndex (0, 3, 6), true, ((mkRat (213861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 4, true⟩, [34, 114, 117, 8, 110, 111], ⟨areaIndex (1, 4, 6), true, ((mkRat (217241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 3, 7, true⟩, [34, 114, 117, 8, 34], ⟨areaIndex (3, 6, 7), false, ((mkRat (362127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [34, 22, 113, 112, 35, 36], ⟨areaIndex (4, 7, 8), false, ((mkRat (110047) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [34, 115, 15, 88, 34], ⟨areaIndex (1, 3, 9), false, ((mkRat (26069) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [34, 115, 15, 88, 110, 36], ⟨areaIndex (3, 4, 9), false, ((mkRat (342191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [34, 115, 15, 88, 111, 17], ⟨areaIndex (4, 7, 9), true, ((mkRat (66717) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 8, false⟩, [124, 85, 118, 8, 112, 24], ⟨areaIndex (3, 6, 8), true, ((mkRat (55469) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 7, 9, false⟩, [122, 26, 22, 127, 115, 119], ⟨areaIndex (7, 8, 9), true, ((mkRat (105297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [123, 128, 25, 126, 110, 86, 112], ⟨areaIndex (1, 3, 9), true, ((mkRat (23871) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [114, 120, 102], ⟨areaIndex (0, 3, 7), true, ((mkRat (794143) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [16, 8, 121], ⟨areaIndex (1, 3, 4), true, ((mkRat (403241) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [115, 129, 15], ⟨areaIndex (1, 3, 7), true, ((mkRat (427301) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [34, 129, 15], ⟨areaIndex (3, 7, 9), false, ((mkRat (164071) 500000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [22, 24, 128], ⟨areaIndex (3, 7, 9), true, ((mkRat (291297) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [133, 22, 24], ⟨areaIndex (7, 8, 9), false, ((mkRat (71071) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [132, 7, 15, 130, 133], ⟨areaIndex (0, 1, 7), true, ((mkRat (467277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [17, 15, 134, 111, 34], ⟨areaIndex (4, 7, 9), true, ((mkRat (2109) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 6, 7, 9⟩), [22, 116, 24, 26, 135], ⟨areaIndex (3, 6, 8), true, ((mkRat (26683) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [134, 25, 24, 137, 125], ⟨areaIndex (7, 8, 9), true, ((mkRat (115851) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 7), [0, 26, 132, 6, 136, 138, 31], ⟨areaIndex (1, 6, 8), true, ((mkRat (98649) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [131, 139, 111, 24, 132, 25, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (17873) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [138, 8, 140], ⟨areaIndex (1, 3, 8), true, ((mkRat (423713) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [22, 34, 142], ⟨areaIndex (1, 7, 8), false, ((mkRat (381849) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [15, 141, 139], ⟨areaIndex (1, 7, 8), true, ((mkRat (387581) 1000000))⟩⟩]⟩, .interval 144 143⟩

def mmpm_node_rppmpmEndInput : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rppmpmEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rppmpmEndSignData1 : List SignStep := (mmpm_node_rppmpmEnd.signs.drop 0).take 8
def mmpm_node_rppmpmEndFacts1 : List SFact := mmpm_node_rppmpmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmpmEndFacts0
theorem mmpm_node_rppmpmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts0 mmpm_node_rppmpmEndSignData1 = some mmpm_node_rppmpmEndFacts1 := by
  decide +kernel

def mmpm_node_rppmpmEndSignData2 : List SignStep := (mmpm_node_rppmpmEnd.signs.drop 8).take 8
def mmpm_node_rppmpmEndFacts2 : List SFact := mmpm_node_rppmpmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmpmEndFacts1
theorem mmpm_node_rppmpmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts1 mmpm_node_rppmpmEndSignData2 = some mmpm_node_rppmpmEndFacts2 := by
  decide +kernel

def mmpm_node_rppmpmEndSignData3 : List SignStep := (mmpm_node_rppmpmEnd.signs.drop 16).take 8
def mmpm_node_rppmpmEndFacts3 : List SFact := mmpm_node_rppmpmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmpmEndFacts2
theorem mmpm_node_rppmpmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts2 mmpm_node_rppmpmEndSignData3 = some mmpm_node_rppmpmEndFacts3 := by
  decide +kernel

def mmpm_node_rppmpmEndSignData4 : List SignStep := (mmpm_node_rppmpmEnd.signs.drop 24).take 5
def mmpm_node_rppmpmEndFacts4 : List SFact := mmpm_node_rppmpmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmpmEndFacts3
theorem mmpm_node_rppmpmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts3 mmpm_node_rppmpmEndSignData4 = some mmpm_node_rppmpmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rppmpmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts0 mmpm_node_rppmpmEnd.signs = some mmpm_node_rppmpmEndFacts4 := by
  let chunks := mmpm_node_rppmpmEndSignData1 ++ (mmpm_node_rppmpmEndSignData2 ++ (mmpm_node_rppmpmEndSignData3 ++ (mmpm_node_rppmpmEndSignData4)))
  have hSteps : chunks = mmpm_node_rppmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts0 steps = some mmpm_node_rppmpmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rppmpmEndSigns1_checked (replaySigns_compose mmpm_node_rppmpmEndSigns2_checked (replaySigns_compose mmpm_node_rppmpmEndSigns3_checked (mmpm_node_rppmpmEndSigns4_checked))))

theorem mmpm_node_rppmpmEndSeeds0_checked :
    (listSlice mmpm_node_rppmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmpmEndSeeds1_checked :
    (listSlice mmpm_node_rppmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmpmEndSeeds2_checked :
    (listSlice mmpm_node_rppmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmpmEndSeeds3_checked :
    (listSlice mmpm_node_rppmpmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmpmEndSeeds4_checked :
    (listSlice mmpm_node_rppmpmEnd.area.seeds (32,5)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmpmEndSeeds_checked : mmpm_node_rppmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmpmEndSeeds0_checked, mmpm_node_rppmpmEndSeeds1_checked, mmpm_node_rppmpmEndSeeds2_checked, mmpm_node_rppmpmEndSeeds3_checked, mmpm_node_rppmpmEndSeeds4_checked]

def mmpm_node_rppmpmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (40383) 62500))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (823) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨38, false, ((mkRat (78889992371) 125000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨147, false, ((mkRat (272145920151) 500000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨36, false, ((mkRat (1391) 3125))⟩,
    ⟨367, false, ((mkRat (263281) 500000))⟩,
    ⟨167, false, ((mkRat (263281) 500000))⟩,
    ⟨138, false, ((mkRat (263281) 500000))⟩,
    ⟨178, false, ((mkRat (263281) 500000))⟩,
    ⟨379, false, ((mkRat (263281) 500000))⟩,
    ⟨18, true, ((mkRat (237673) 1000000))⟩,
    ⟨168, false, ((mkRat (76343) 250000))⟩,
    ⟨134, true, ((mkRat (56691) 200000))⟩,
    ⟨36, true, ((mkRat (198669) 1000000))⟩,
    ⟨368, false, ((mkRat (32639) 100000))⟩,
    ⟨348, true, ((mkRat (138997) 1000000))⟩,
    ⟨67, true, ((mkRat (17013) 125000))⟩,
    ⟨78, true, ((mkRat (3147) 20000))⟩,
    ⟨146, true, ((mkRat (14469) 100000))⟩,
    ⟨67, true, ((mkRat (245297) 1000000))⟩,
    ⟨349, true, ((mkRat (18633) 100000))⟩,
    ⟨19, true, ((mkRat (224237) 1000000))⟩,
    ⟨169, true, ((mkRat (53873) 500000))⟩,
    ⟨168, true, ((mkRat (81047) 500000))⟩,
    ⟨189, true, ((mkRat (34539) 250000))⟩,
    ⟨17, true, ((mkRat (410237) 1000000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨36, false, ((mkRat (387069) 1000000))⟩,
    ⟨134, true, ((mkRat (33069) 100000))⟩,
    ⟨147, true, ((mkRat (7883) 62500))⟩,
    ⟨138, true, ((mkRat (174047) 500000))⟩,
    ⟨139, true, ((mkRat (146873) 500000))⟩,
    ⟨178, false, ((mkRat (114367) 250000))⟩,
    ⟨178, true, ((mkRat (81039) 250000))⟩,
    ⟨146, true, ((mkRat (41049) 250000))⟩,
    ⟨167, true, ((mkRat (102587) 250000))⟩,
    ⟨679, true, ((mkRat (15051) 125000))⟩,
    ⟨16, true, ((mkRat (114507) 500000))⟩,
    ⟨36, true, ((mkRat (202479) 1000000))⟩,
    ⟨67, false, ((mkRat (12709) 31250))⟩,
    ⟨367, false, ((mkRat (197607) 500000))⟩,
    ⟨138, false, ((mkRat (240703) 500000))⟩,
    ⟨168, false, ((mkRat (248557) 1000000))⟩,
    ⟨478, false, ((mkRat (467397) 1000000))⟩,
    ⟨349, false, ((mkRat (370471) 1000000))⟩,
    ⟨479, true, ((mkRat (11099) 100000))⟩,
    ⟨18, true, ((mkRat (313897) 1000000))⟩,
    ⟨38, false, ((mkRat (143383) 250000))⟩,
    ⟨789, true, ((mkRat (46993) 500000))⟩,
    ⟨139, true, ((mkRat (432779) 1000000))⟩,
    ⟨169, true, ((mkRat (26489) 125000))⟩,
    ⟨369, true, ((mkRat (130009) 1000000))⟩,
    ⟨137, true, ((mkRat (411711) 500000))⟩,
    ⟨379, false, ((mkRat (372783) 1000000))⟩,
    ⟨139, true, ((mkRat (434921) 1000000))⟩,
    ⟨167, true, ((mkRat (10633) 25000))⟩,
    ⟨178, true, ((mkRat (162571) 500000))⟩,
    ⟨379, true, ((mkRat (139993) 500000))⟩,
    ⟨16, true, ((mkRat (235821) 1000000))⟩,
    ⟨134, true, ((mkRat (22317) 62500))⟩,
    ⟨348, true, ((mkRat (10981) 50000))⟩,
    ⟨67, true, ((mkRat (61843) 250000))⟩,
    ⟨368, true, ((mkRat (55051) 500000))⟩,
    ⟨479, true, ((mkRat (13891) 125000))⟩,
    ⟨78, true, ((mkRat (119551) 500000))⟩,
    ⟨789, true, ((mkRat (49091) 500000))⟩,
    ⟨46, true, ((mkRat (216321) 500000))⟩,
    ⟨146, true, ((mkRat (213357) 1000000))⟩,
    ⟨67, true, ((mkRat (14209) 50000))⟩,
    ⟨349, true, ((mkRat (237683) 1000000))⟩,
    ⟨19, true, ((mkRat (54221) 200000))⟩,
    ⟨168, true, ((mkRat (175273) 1000000))⟩,
    ⟨89, true, ((mkRat (283651) 1000000))⟩,
    ⟨189, true, ((mkRat (152791) 1000000))⟩,
    ⟨17, true, ((mkRat (91421) 200000))⟩,
    ⟨37, true, ((mkRat (765659) 1000000))⟩,
    ⟨134, true, ((mkRat (399357) 1000000))⟩,
    ⟨147, true, ((mkRat (38959) 200000))⟩,
    ⟨138, true, ((mkRat (3027) 8000))⟩,
    ⟨178, true, ((mkRat (343973) 1000000))⟩,
    ⟨367, true, ((mkRat (148051) 500000))⟩,
    ⟨379, true, ((mkRat (142091) 500000))⟩,
    ⟨689, true, ((mkRat (55457) 500000))⟩,
    ⟨167, true, ((mkRat (88687) 200000))⟩,
    ⟨169, true, ((mkRat (55313) 250000))⟩,
    ⟨679, true, ((mkRat (12583) 100000))⟩,
    ⟨36, true, ((mkRat (213861) 1000000))⟩,
    ⟨146, true, ((mkRat (217241) 1000000))⟩,
    ⟨367, false, ((mkRat (362127) 1000000))⟩,
    ⟨478, false, ((mkRat (110047) 250000))⟩,
    ⟨139, false, ((mkRat (26069) 50000))⟩,
    ⟨349, false, ((mkRat (342191) 1000000))⟩,
    ⟨479, true, ((mkRat (66717) 500000))⟩,
    ⟨368, true, ((mkRat (55469) 500000))⟩,
    ⟨789, true, ((mkRat (105297) 1000000))⟩,
    ⟨139, true, ((mkRat (23871) 50000))⟩,
    ⟨37, true, ((mkRat (794143) 1000000))⟩,
    ⟨134, true, ((mkRat (403241) 1000000))⟩,
    ⟨137, true, ((mkRat (427301) 500000))⟩,
    ⟨379, false, ((mkRat (164071) 500000))⟩,
    ⟨379, true, ((mkRat (291297) 1000000))⟩,
    ⟨789, false, ((mkRat (71071) 500000))⟩,
    ⟨17, true, ((mkRat (467277) 1000000))⟩,
    ⟨479, true, ((mkRat (2109) 15625))⟩,
    ⟨368, true, ((mkRat (26683) 200000))⟩,
    ⟨789, true, ((mkRat (115851) 1000000))⟩,
    ⟨168, true, ((mkRat (98649) 500000))⟩,
    ⟨189, true, ((mkRat (17873) 100000))⟩,
    ⟨138, true, ((mkRat (423713) 1000000))⟩,
    ⟨178, false, ((mkRat (381849) 1000000))⟩,
    ⟨178, true, ((mkRat (387581) 1000000))⟩]
theorem mmpm_node_rppmpmEndRecords_eq : mmpm_node_rppmpmEndRecords = mmpm_node_rppmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmpmEndArea0_checked :
    mmpm_node_rppmpmEnd.area.checkSlice .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 mmpm_node_rppmpmEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmpmEndArea1_checked :
    mmpm_node_rppmpmEnd.area.checkSlice .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 mmpm_node_rppmpmEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmpmEndArea2_checked :
    mmpm_node_rppmpmEnd.area.checkSlice .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 mmpm_node_rppmpmEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rppmpmEndArea3_checked :
    mmpm_node_rppmpmEnd.area.checkSlice .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 mmpm_node_rppmpmEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rppmpmEndArea4_checked :
    mmpm_node_rppmpmEnd.area.checkSlice .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 mmpm_node_rppmpmEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rppmpmEndArea5_checked :
    mmpm_node_rppmpmEnd.area.checkSlice .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 mmpm_node_rppmpmEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rppmpmEndArea6_checked :
    mmpm_node_rppmpmEnd.area.checkSlice .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 mmpm_node_rppmpmEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rppmpmEndArea7_checked :
    mmpm_node_rppmpmEnd.area.checkSlice .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 mmpm_node_rppmpmEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rppmpmEndArea8_checked :
    mmpm_node_rppmpmEnd.area.checkSlice .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 mmpm_node_rppmpmEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rppmpmEndArea_checked :
    mmpm_node_rppmpmEnd.area.check .mmpm mmpm_node_rppmpmEndInput mmpm_node_rppmpmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmpmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12)] mmpm_node_rppmpmEndRecords_eq (by decide +kernel) mmpm_node_rppmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmpmEndArea0_checked, mmpm_node_rppmpmEndArea1_checked, mmpm_node_rppmpmEndArea2_checked, mmpm_node_rppmpmEndArea3_checked, mmpm_node_rppmpmEndArea4_checked, mmpm_node_rppmpmEndArea5_checked, mmpm_node_rppmpmEndArea6_checked, mmpm_node_rppmpmEndArea7_checked, mmpm_node_rppmpmEndArea8_checked]

theorem mmpm_node_rppmpmEnd_checked : mmpm_node_rppmpmEnd.check .mmpm mmpm_node_rppmpmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rppmpmEndSigns_checked mmpm_node_rppmpmEndArea_checked
  rw [← mmpm_node_rppmpmEndRecords_eq]
  decide +kernel

def mmpm_node_rppmpm : Branch :=
  .area mmpm_node_rppmpmEnd

theorem mmpm_node_rppmpm_checked : mmpm_node_rppmpm.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))] (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  change mmpm_node_rppmpmEnd.check .mmpm mmpm_node_rppmpmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true
  rw [mmpm_node_rppmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
