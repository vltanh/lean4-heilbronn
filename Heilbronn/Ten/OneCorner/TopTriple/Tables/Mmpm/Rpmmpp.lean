module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rpmmppStage0 : Stage :=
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
    .support ⟨(0, 1, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), true)⟩ 4 1 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨2, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨2, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 8⟩ ((0, 7, 8), false),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨6, 0, 1, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 2, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40742689) 244140625))),
    (.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (5577356889) 15625000000))),
    (.cost (0, 1, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (40383) 62500))),
    (.floor (0, 4, 8) false, ((mkRat (2616218543) 6250000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (4273590841) 7812500000))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (34946707593) 62500000000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (410954316123) 500000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (916791) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 7, 8) false .box, ((mkRat (57994315693) 100000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (993076262319) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 4, 7) false .box, ((mkRat (272145920151) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449281) 500000))),
    (.cap (2, 7, 9) true .box, ((mkRat (314549183877) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (28651098651) 50000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (28651098651) 50000000000)))], #[⟨.relation (.plucker ⟨0, 1, 6, 7, 8⟩), [3, 13, 4, 12, 47], ⟨areaIndex (0, 1, 6), true, ((mkRat (101981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 8⟩), [10, 13, 11, 12, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (170739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [15, 22, 16, 21, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (235473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [27, 59, 30, 15, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (47971) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [30, 35, 31, 33, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (7983) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [30, 2, 22, 8, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (361087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [30, 38, 61, 37, 56], ⟨areaIndex (3, 4, 9), true, ((mkRat (33341) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [34, 3, 25, 9, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (182659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 64, 34, 14, 43], ⟨areaIndex (7, 8, 9), true, ((mkRat (2081) 20000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [30, 13, 33, 58, 61, 12, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (80537) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [16, 12, 29, 3, 17, 10, 41], ⟨areaIndex (1, 4, 6), true, ((mkRat (26011) 200000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [60, 12, 29, 9, 26, 10, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (80137) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [30, 57, 10, 20, 9, 67, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (223421) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 17, 22, 26, 21, 29, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (107719) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 61, 14, 68, 13, 30, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (30599) 250000))⟩⟩,
    ⟨.relation (.six 3 8 1 2 7 9), [18, 35, 25, 28, 19, 33, 53], ⟨areaIndex (1, 3, 8), true, ((mkRat (135859) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 36, 62, 14, 2, 33, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (225689) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 37, 8, 25, 2, 34, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (57499) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [62, 42, 39], ⟨areaIndex (0, 1, 3), false, ((mkRat (104667) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [22, 45, 39], ⟨areaIndex (0, 1, 7), false, ((mkRat (420539) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [70, 7, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (200719) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [30, 8, 43], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [30, 8, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [61, 8, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (43229) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 8, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (221781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 71], ⟨areaIndex (0, 7, 8), true, ((mkRat (77099) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [33, 32, 71], ⟨areaIndex (3, 6, 7), true, ((mkRat (77099) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 35, 65], ⟨areaIndex (3, 7, 9), true, ((mkRat (5801) 20000))⟩⟩,
    ⟨.relation (.contact 0), [75], ⟨areaIndex (0, 2, 4), false, ((mkRat (104667) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [40, 24, 13, 57, 5, 15, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (57023) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [85, 29, 58, 7, 80, 28, 61], ⟨areaIndex (3, 6, 8), true, ((mkRat (55267) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 1, true⟩, [43, 83, 12, 66, 1, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (104773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [43, 83, 12, 66, 8, 78], ⟨areaIndex (0, 4, 6), true, ((mkRat (112959) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [43, 83, 12, 66, 2, 62, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (15323) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [43, 33, 82, 80, 78, 30], ⟨areaIndex (4, 7, 8), true, ((mkRat (309417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [43, 33, 82, 80, 74, 84], ⟨areaIndex (7, 8, 9), true, ((mkRat (121619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [45, 37, 74, 81, 85, 41], ⟨areaIndex (0, 2, 9), false, ((mkRat (401593) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [50, 33, 73, 72, 75, 76], ⟨areaIndex (0, 1, 8), false, ((mkRat (11767) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [51, 37, 25, 23, 88, 89, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (58861) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [54, 91, 33, 61, 5, 6, 77], ⟨areaIndex (0, 2, 8), true, ((mkRat (89067) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [54, 91, 33, 61, 43, 78], ⟨areaIndex (0, 7, 8), false, ((mkRat (578043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [54, 37, 84, 63, 20, 90, 69], ⟨areaIndex (1, 6, 9), true, ((mkRat (68089) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [54, 37, 84, 63, 86, 29, 70], ⟨areaIndex (2, 6, 9), true, ((mkRat (115647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [55, 92, 35, 33, 20, 69, 98], ⟨areaIndex (1, 6, 8), true, ((mkRat (60587) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [55, 92, 35, 33, 86, 70, 99], ⟨areaIndex (2, 6, 8), true, ((mkRat (130761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [55, 92, 35, 33, 30, 63], ⟨areaIndex (3, 4, 8), true, ((mkRat (134279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [56, 92, 38, 37, 29, 70, 101], ⟨areaIndex (2, 6, 9), true, ((mkRat (118999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [56, 92, 38, 37, 30, 102], ⟨areaIndex (3, 4, 9), true, ((mkRat (134427) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 3, 0, 1, 4), false, ((mkRat (833) 1000), (mkRat (639) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 7) true [6, 8]), ((mkRat (347) 500))⟩, ⟨.seed (.floor (0, 1, 3) false), ((mkRat (6383) 15625))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [8, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 7) true .box), ((mkRat (449281) 500000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (66139493147) 100000000000))⟩⟩) ⟨areaIndex (3, 4, 7), areaIndex (1, 4, 7), areaIndex (1, 3, 7), (mkRat (49284) 15625)⟩, [30, 51], ⟨areaIndex (1, 3, 7), true, ((mkRat (574241) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [100, 88, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (318947) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [86, 17, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (150023) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [29, 17, 90], ⟨areaIndex (1, 2, 4), true, ((mkRat (33923) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 87, 71], ⟨areaIndex (3, 6, 7), true, ((mkRat (32593) 100000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 35, 92], ⟨areaIndex (3, 7, 9), true, ((mkRat (307619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [79, 2, 78, 1, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (370319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 8⟩), [111, 13, 106, 12, 97], ⟨areaIndex (0, 1, 6), true, ((mkRat (55447) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [77, 13, 96, 12, 97], ⟨areaIndex (0, 2, 6), true, ((mkRat (18649) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [102, 79, 33, 8, 54], ⟨areaIndex (0, 3, 8), true, ((mkRat (230751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [104, 114, 35, 8, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (138643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [27, 62, 30, 107, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (269111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [30, 20, 109, 62, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (202803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [104, 78, 37, 8, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (46177) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [115, 118, 38, 8, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (34949) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 74, 110, 82, 43], ⟨areaIndex (7, 8, 9), true, ((mkRat (31891) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [30, 13, 33, 89, 115, 12, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (171801) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [30, 0, 78, 107, 79, 108, 42], ⟨areaIndex (1, 2, 7), true, ((mkRat (117813) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [30, 112, 78, 20, 79, 90, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (129789) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 17, 22, 86, 105, 29, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (113219) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 115, 82, 117, 13, 30, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (70717) 500000))⟩⟩,
    ⟨.relation (.six 3 8 1 2 4 7), [108, 33, 22, 28, 122, 115, 52], ⟨areaIndex (1, 3, 8), true, ((mkRat (1239) 8000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [107, 37, 27, 23, 122, 119, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (33081) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 91, 62, 82, 2, 33, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (248969) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 37, 8, 25, 2, 110, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (11701) 50000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [107, 37, 116, 25, 108, 110, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (14863) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [100, 112, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (81267) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [29, 113, 89], ⟨areaIndex (0, 2, 4), true, ((mkRat (412163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [124, 113, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (412683) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 125], ⟨areaIndex (0, 7, 8), true, ((mkRat (163717) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [33, 87, 125], ⟨areaIndex (3, 6, 7), true, ((mkRat (43121) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 35, 120], ⟨areaIndex (3, 7, 9), true, ((mkRat (78391) 250000))⟩⟩,
    ⟨.relation (.contact 0), [132], ⟨areaIndex (0, 1, 3), true, ((mkRat (412163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [94, 100, 13, 112, 5, 107, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (14821) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [93, 103, 95, 113, 114, 28, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (113409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [43, 135, 12, 121, 8, 78], ⟨areaIndex (0, 4, 6), true, ((mkRat (5863) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [43, 135, 12, 121, 2, 62, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (155419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [43, 33, 134, 114, 78, 30], ⟨areaIndex (4, 7, 8), true, ((mkRat (161957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [43, 33, 134, 114, 129, 136], ⟨areaIndex (7, 8, 9), true, ((mkRat (136537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 1, true⟩, [97, 125, 13, 12, 111, 131], ⟨areaIndex (0, 1, 6), true, ((mkRat (111879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [97, 125, 13, 12, 133, 96], ⟨areaIndex (0, 2, 6), true, ((mkRat (19011) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [50, 33, 128, 126, 75, 76], ⟨areaIndex (0, 1, 8), false, ((mkRat (752991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [51, 37, 25, 23, 144, 140, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (60203) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [52, 37, 130, 127, 85, 41], ⟨areaIndex (0, 2, 9), false, ((mkRat (800877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [54, 142, 33, 115, 5, 132, 133], ⟨areaIndex (0, 2, 8), true, ((mkRat (36931) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [54, 142, 33, 115, 8, 79], ⟨areaIndex (0, 3, 8), true, ((mkRat (234701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [54, 142, 33, 115, 43, 78], ⟨areaIndex (0, 7, 8), false, ((mkRat (565723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 6, false⟩, [54, 142, 33, 115, 20, 141, 123], ⟨areaIndex (1, 6, 8), true, ((mkRat (128793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [54, 37, 136, 119, 8, 78], ⟨areaIndex (0, 4, 9), true, ((mkRat (47149) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [54, 37, 136, 119, 107, 108, 122], ⟨areaIndex (1, 2, 9), true, ((mkRat (45663) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [54, 37, 136, 119, 138, 29, 124], ⟨areaIndex (2, 6, 9), true, ((mkRat (14881) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 7, true⟩, [54, 37, 136, 119, 27, 52], ⟨areaIndex (2, 7, 9), false, ((mkRat (314387) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [55, 143, 35, 33, 107, 122, 154], ⟨areaIndex (1, 2, 8), true, ((mkRat (44693) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [55, 143, 35, 33, 138, 124, 155], ⟨areaIndex (2, 6, 8), true, ((mkRat (17019) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [56, 143, 38, 37, 108, 122, 157], ⟨areaIndex (1, 2, 9), true, ((mkRat (382749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [56, 143, 38, 37, 141, 123, 152], ⟨areaIndex (1, 6, 9), true, ((mkRat (156363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [56, 143, 38, 37, 29, 124, 158], ⟨areaIndex (2, 6, 9), true, ((mkRat (6083) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [152, 144, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (41709) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [124, 145, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (414493) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [138, 17, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (38071) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [29, 17, 141], ⟨areaIndex (1, 2, 4), true, ((mkRat (341419) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 139, 125], ⟨areaIndex (3, 6, 7), true, ((mkRat (347843) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 35, 143], ⟨areaIndex (3, 7, 9), true, ((mkRat (322537) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [79, 2, 78, 137, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (74603) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 8⟩), [168, 13, 162, 12, 151], ⟨areaIndex (0, 1, 6), true, ((mkRat (116173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [163, 13, 149, 12, 151], ⟨areaIndex (0, 2, 6), true, ((mkRat (49247) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [119, 150, 35, 8, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (70363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [27, 62, 30, 164, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (272603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [30, 20, 166, 62, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (26451) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [171, 153, 38, 8, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (141151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 129, 167, 134, 43], ⟨areaIndex (7, 8, 9), true, ((mkRat (139761) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [30, 13, 33, 140, 171, 12, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (34707) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [30, 0, 78, 164, 79, 165, 42], ⟨areaIndex (1, 2, 7), true, ((mkRat (29701) 50000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [30, 169, 78, 20, 79, 141, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (4139) 15625))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 17, 22, 138, 105, 29, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (45669) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 171, 134, 173, 13, 30, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (37111) 250000))⟩⟩,
    ⟨.relation (.six 3 8 1 2 7 9), [177, 35, 25, 28, 159, 33, 156], ⟨areaIndex (1, 3, 8), true, ((mkRat (79113) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [164, 37, 27, 23, 177, 174, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (134459) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [137, 142, 62, 134, 2, 33, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (263093) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [137, 37, 8, 25, 2, 167, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (29579) 125000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [164, 37, 172, 25, 165, 167, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (123827) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [29, 170, 140], ⟨areaIndex (0, 2, 4), true, ((mkRat (213007) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [179, 170, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (419839) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 180], ⟨areaIndex (0, 7, 8), true, ((mkRat (83611) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [33, 139, 180], ⟨areaIndex (3, 6, 7), true, ((mkRat (354853) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 35, 175], ⟨areaIndex (3, 7, 9), true, ((mkRat (325761) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [186], ⟨areaIndex (0, 1, 3), true, ((mkRat (213007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [146, 152, 13, 169, 5, 164, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (11913) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [148, 161, 147, 170, 150, 28, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (4581) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, true⟩, [42, 173, 140, 176, 191, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (58627) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [43, 189, 12, 176, 8, 78], ⟨areaIndex (0, 4, 6), true, ((mkRat (23591) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [43, 189, 12, 176, 2, 62, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (155773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [43, 33, 188, 150, 78, 30], ⟨areaIndex (4, 7, 8), true, ((mkRat (82313) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [43, 33, 188, 150, 184, 190], ⟨areaIndex (7, 8, 9), true, ((mkRat (143691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [151, 180, 13, 12, 187, 149], ⟨areaIndex (0, 2, 6), true, ((mkRat (99373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [50, 33, 183, 181, 75, 76], ⟨areaIndex (0, 1, 8), false, ((mkRat (188233) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [51, 37, 25, 23, 194, 195, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (60781) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [52, 37, 185, 182, 85, 41], ⟨areaIndex (0, 2, 9), false, ((mkRat (400003) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [54, 197, 33, 171, 5, 186, 187], ⟨areaIndex (0, 2, 8), true, ((mkRat (94161) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [54, 197, 33, 171, 8, 79], ⟨areaIndex (0, 3, 8), true, ((mkRat (236587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [54, 197, 33, 171, 43, 78], ⟨areaIndex (0, 7, 8), false, ((mkRat (140843) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [54, 37, 190, 174, 8, 78], ⟨areaIndex (0, 4, 9), true, ((mkRat (236971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 7, true⟩, [54, 37, 190, 174, 27, 52], ⟨areaIndex (2, 7, 9), false, ((mkRat (313633) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [55, 198, 35, 33, 164, 177, 159], ⟨areaIndex (1, 2, 8), true, ((mkRat (364233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [55, 198, 35, 33, 20, 178, 160], ⟨areaIndex (1, 6, 8), true, ((mkRat (131181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [55, 198, 35, 33, 192, 179, 161], ⟨areaIndex (2, 6, 8), true, ((mkRat (27453) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [56, 198, 38, 37, 165, 177, 208], ⟨areaIndex (1, 2, 9), true, ((mkRat (193059) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [56, 198, 38, 37, 196, 178, 209], ⟨areaIndex (1, 6, 9), true, ((mkRat (159049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [56, 198, 38, 37, 29, 179, 210], ⟨areaIndex (2, 6, 9), true, ((mkRat (2443) 20000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [209, 194, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (68287) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [179, 199, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (210359) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [192, 17, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (30513) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [29, 17, 196], ⟨areaIndex (1, 2, 4), true, ((mkRat (341773) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 193, 180], ⟨areaIndex (3, 6, 7), true, ((mkRat (355969) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 35, 198], ⟨areaIndex (3, 7, 9), true, ((mkRat (329691) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [37, 38, 198], ⟨areaIndex (4, 7, 8), true, ((mkRat (329691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [79, 2, 78, 191, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (383243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 8⟩), [221, 13, 214, 12, 205], ⟨areaIndex (0, 1, 6), true, ((mkRat (119627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [215, 13, 203, 12, 205], ⟨areaIndex (0, 2, 6), true, ((mkRat (50269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [174, 204, 35, 8, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (28281) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [27, 62, 30, 216, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (273037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [30, 20, 218, 62, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (107437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [224, 206, 38, 8, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (70769) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 184, 219, 188, 43], ⟨areaIndex (7, 8, 9), true, ((mkRat (145133) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [30, 13, 33, 195, 224, 12, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (173871) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [30, 0, 78, 216, 79, 217, 42], ⟨areaIndex (1, 2, 7), true, ((mkRat (594697) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [30, 222, 78, 20, 79, 196, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (267579) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 17, 22, 192, 105, 29, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (228583) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 224, 188, 226, 13, 30, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (15111) 100000))⟩⟩,
    ⟨.relation (.six 3 8 1 2 7 9), [230, 35, 25, 28, 211, 33, 207], ⟨areaIndex (1, 3, 8), true, ((mkRat (79603) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [216, 37, 27, 23, 230, 227, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (843) 6250))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [191, 220, 62, 188, 2, 33, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (272671) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [191, 37, 8, 25, 2, 219, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (47917) 200000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [216, 37, 225, 25, 217, 219, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (251663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [209, 222, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (5372) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [29, 223, 195], ⟨areaIndex (0, 2, 4), true, ((mkRat (53681) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [232, 223, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (422121) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 233], ⟨areaIndex (0, 7, 8), true, ((mkRat (33711) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [54, 224, 33], ⟨areaIndex (4, 7, 8), false, ((mkRat (573009) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [54, 227, 37], ⟨areaIndex (3, 7, 9), false, ((mkRat (143219) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [33, 193, 233], ⟨areaIndex (3, 6, 7), true, ((mkRat (71727) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 35, 228], ⟨areaIndex (3, 7, 9), true, ((mkRat (331133) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [240], ⟨areaIndex (0, 1, 3), true, ((mkRat (53681) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [200, 209, 13, 222, 5, 216, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (119201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [202, 213, 201, 223, 204, 28, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (114923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [43, 245, 12, 229, 8, 78], ⟨areaIndex (0, 4, 6), true, ((mkRat (11809) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [43, 245, 12, 229, 2, 62, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (77921) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [43, 33, 242, 204, 78, 30], ⟨areaIndex (4, 7, 8), true, ((mkRat (165641) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [43, 33, 242, 204, 237, 246], ⟨areaIndex (7, 8, 9), true, ((mkRat (146933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 1, true⟩, [205, 233, 13, 12, 221, 239], ⟨areaIndex (0, 1, 6), true, ((mkRat (120019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [205, 233, 13, 12, 241, 203], ⟨areaIndex (0, 2, 6), true, ((mkRat (10077) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [50, 33, 236, 234, 75, 76], ⟨areaIndex (0, 1, 8), false, ((mkRat (188223) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [51, 37, 25, 23, 254, 250, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (763) 6250))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [52, 37, 238, 235, 85, 41], ⟨areaIndex (0, 2, 9), false, ((mkRat (199913) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [54, 252, 33, 224, 5, 240, 241], ⟨areaIndex (0, 2, 8), true, ((mkRat (11837) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [54, 252, 33, 224, 8, 79], ⟨areaIndex (0, 3, 8), true, ((mkRat (237201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [54, 252, 33, 224, 43, 78], ⟨areaIndex (0, 7, 8), false, ((mkRat (281303) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [54, 37, 246, 227, 8, 78], ⟨areaIndex (0, 4, 9), true, ((mkRat (118661) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 7, true⟩, [54, 37, 246, 227, 27, 52], ⟨areaIndex (2, 7, 9), false, ((mkRat (156709) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [244, 253, 35, 33, 216, 230, 211], ⟨areaIndex (1, 2, 8), true, ((mkRat (73057) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [244, 253, 35, 33, 20, 231, 212], ⟨areaIndex (1, 6, 8), true, ((mkRat (132063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [244, 253, 35, 33, 248, 232, 213], ⟨areaIndex (2, 6, 8), true, ((mkRat (34359) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [243, 253, 38, 37, 217, 230, 264], ⟨areaIndex (1, 2, 9), true, ((mkRat (193319) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [243, 253, 38, 37, 251, 231, 265], ⟨areaIndex (1, 6, 9), true, ((mkRat (80077) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [243, 253, 38, 37, 29, 232, 266], ⟨areaIndex (2, 6, 9), true, ((mkRat (122217) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [265, 254, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (172541) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [232, 255, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (422353) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [248, 17, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (305201) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [29, 17, 251], ⟨areaIndex (1, 2, 4), true, ((mkRat (170921) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 249, 233], ⟨areaIndex (3, 6, 7), true, ((mkRat (359033) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 35, 253], ⟨areaIndex (3, 7, 9), true, ((mkRat (332933) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [37, 38, 253], ⟨areaIndex (4, 7, 8), true, ((mkRat (332933) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [79, 2, 78, 247, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (192889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 8⟩), [277, 13, 270, 12, 261], ⟨areaIndex (0, 1, 6), true, ((mkRat (30203) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [271, 13, 259, 12, 261], ⟨areaIndex (0, 2, 6), true, ((mkRat (50561) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [227, 260, 35, 8, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (141613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [27, 62, 30, 272, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (68273) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [30, 20, 274, 62, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (43221) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [280, 262, 38, 8, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (70827) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 237, 275, 242, 43], ⟨areaIndex (7, 8, 9), true, ((mkRat (73799) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [30, 13, 33, 250, 280, 12, 243], ⟨areaIndex (0, 3, 6), true, ((mkRat (173953) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [30, 0, 78, 272, 79, 273, 42], ⟨areaIndex (1, 2, 7), true, ((mkRat (1487) 2500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [30, 278, 78, 20, 79, 251, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (268461) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 17, 22, 248, 105, 29, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (228613) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 280, 242, 282, 13, 30, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (2377) 15625))⟩⟩,
    ⟨.relation (.six 3 8 1 2 7 9), [286, 35, 25, 28, 267, 33, 263], ⟨areaIndex (1, 3, 8), true, ((mkRat (9963) 62500))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [272, 37, 27, 23, 286, 283, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (6749) 50000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [247, 276, 62, 242, 2, 33, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (138097) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [247, 37, 8, 25, 2, 275, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (60131) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [272, 37, 281, 25, 273, 275, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (253391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [265, 278, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (2767) 8000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [29, 279, 250], ⟨areaIndex (0, 2, 4), true, ((mkRat (215151) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [288, 279, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (84547) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 289], ⟨areaIndex (0, 7, 8), true, ((mkRat (21133) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [54, 280, 33], ⟨areaIndex (4, 7, 8), false, ((mkRat (572801) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [54, 283, 37], ⟨areaIndex (3, 7, 9), false, ((mkRat (14319) 25000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [33, 249, 289], ⟨areaIndex (3, 6, 7), true, ((mkRat (360051) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 35, 284], ⟨areaIndex (3, 7, 9), true, ((mkRat (166799) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [37, 38, 284], ⟨areaIndex (4, 7, 8), true, ((mkRat (166799) 500000))⟩⟩,
    ⟨.relation (.contact 0), [296], ⟨areaIndex (0, 1, 3), true, ((mkRat (215151) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [256, 265, 13, 278, 5, 272, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (119211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [258, 269, 257, 279, 260, 28, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (115039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [43, 301, 12, 285, 8, 78], ⟨areaIndex (0, 4, 6), true, ((mkRat (47249) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [43, 301, 12, 285, 2, 62, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (77929) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [43, 33, 298, 260, 293, 302], ⟨areaIndex (7, 8, 9), true, ((mkRat (148313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 1, true⟩, [261, 289, 13, 12, 277, 295], ⟨areaIndex (0, 1, 6), true, ((mkRat (120943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [261, 289, 13, 12, 297, 259], ⟨areaIndex (0, 2, 6), true, ((mkRat (20237) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [50, 33, 292, 290, 75, 76], ⟨areaIndex (0, 1, 8), false, ((mkRat (376439) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [51, 37, 25, 23, 310, 307, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (122249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [52, 37, 294, 291, 85, 41], ⟨areaIndex (0, 2, 9), false, ((mkRat (799499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [54, 303, 33, 280, 5, 296, 297], ⟨areaIndex (0, 2, 8), true, ((mkRat (189683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [54, 303, 33, 280, 8, 79], ⟨areaIndex (0, 3, 8), true, ((mkRat (23739) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [54, 303, 33, 280, 43, 78], ⟨areaIndex (0, 7, 8), false, ((mkRat (562371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [54, 37, 302, 283, 8, 78], ⟨areaIndex (0, 4, 9), true, ((mkRat (237427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [300, 309, 35, 33, 20, 287, 268], ⟨areaIndex (1, 6, 8), true, ((mkRat (132393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [300, 309, 35, 33, 305, 288, 269], ⟨areaIndex (2, 6, 8), true, ((mkRat (68731) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [299, 309, 38, 37, 308, 287, 319], ⟨areaIndex (1, 6, 9), true, ((mkRat (2007) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [299, 309, 38, 37, 29, 288, 320], ⟨areaIndex (2, 6, 9), true, ((mkRat (30559) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [319, 310, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (10823) 31250))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [288, 311, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (211399) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [305, 17, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (305211) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [29, 17, 308], ⟨areaIndex (1, 2, 4), true, ((mkRat (170929) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 306, 289], ⟨areaIndex (3, 6, 7), true, ((mkRat (360167) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 35, 309], ⟨areaIndex (3, 7, 9), true, ((mkRat (334313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [79, 2, 78, 304, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (386409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 8⟩), [329, 13, 323, 12, 317], ⟨areaIndex (0, 1, 6), true, ((mkRat (60587) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [324, 13, 315, 12, 317], ⟨areaIndex (0, 2, 6), true, ((mkRat (50643) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [283, 316, 35, 8, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (35419) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [27, 62, 30, 325, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (2731) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [30, 20, 327, 62, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (216561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [332, 318, 38, 8, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (17711) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 293, 328, 298, 43], ⟨areaIndex (7, 8, 9), true, ((mkRat (74289) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [30, 13, 33, 307, 332, 12, 299], ⟨areaIndex (0, 3, 6), true, ((mkRat (174037) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [30, 0, 78, 325, 79, 326, 42], ⟨areaIndex (1, 2, 7), true, ((mkRat (594819) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [30, 330, 78, 20, 79, 308, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (268727) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 17, 22, 305, 105, 29, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (228617) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 332, 298, 334, 13, 30, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (2383) 15625))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [325, 37, 27, 23, 338, 335, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (135007) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [304, 37, 8, 25, 2, 328, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (120419) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [325, 37, 333, 25, 326, 328, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (50823) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [319, 330, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (346567) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [29, 331, 307], ⟨areaIndex (0, 2, 4), true, ((mkRat (430531) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [340, 331, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (422903) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 341], ⟨areaIndex (0, 7, 8), true, ((mkRat (21157) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [54, 332, 33], ⟨areaIndex (4, 7, 8), false, ((mkRat (286369) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [54, 335, 37], ⟨areaIndex (3, 7, 9), false, ((mkRat (286363) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [33, 306, 341], ⟨areaIndex (3, 6, 7), true, ((mkRat (360551) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 35, 336], ⟨areaIndex (3, 7, 9), true, ((mkRat (167289) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [37, 38, 336], ⟨areaIndex (4, 7, 8), true, ((mkRat (167289) 500000))⟩⟩,
    ⟨.relation (.contact 0), [346], ⟨areaIndex (0, 1, 3), true, ((mkRat (430531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [312, 319, 13, 330, 5, 325, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (119213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [314, 322, 313, 331, 316, 28, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (4603) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [43, 351, 12, 337, 8, 78], ⟨areaIndex (0, 4, 6), true, ((mkRat (236313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [43, 351, 12, 337, 2, 62, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (1247) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [43, 33, 348, 316, 343, 352], ⟨areaIndex (7, 8, 9), true, ((mkRat (148849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 1, true⟩, [317, 341, 13, 12, 329, 345], ⟨areaIndex (0, 1, 6), true, ((mkRat (121213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [317, 341, 13, 12, 347, 315], ⟨areaIndex (0, 2, 6), true, ((mkRat (12663) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [51, 37, 25, 23, 360, 357, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (122307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [52, 37, 344, 342, 85, 41], ⟨areaIndex (0, 2, 9), false, ((mkRat (159887) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [54, 353, 33, 332, 5, 346, 347], ⟨areaIndex (0, 2, 8), true, ((mkRat (37953) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [54, 353, 33, 332, 8, 79], ⟨areaIndex (0, 3, 8), true, ((mkRat (237447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [54, 353, 33, 332, 43, 78], ⟨areaIndex (0, 7, 8), false, ((mkRat (5623) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [54, 37, 352, 335, 8, 78], ⟨areaIndex (0, 4, 9), true, ((mkRat (237457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [350, 359, 35, 33, 20, 339, 321], ⟨areaIndex (1, 6, 8), true, ((mkRat (26501) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [350, 359, 35, 33, 355, 340, 322], ⟨areaIndex (2, 6, 8), true, ((mkRat (137469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [349, 359, 38, 37, 358, 339, 368], ⟨areaIndex (1, 6, 9), true, ((mkRat (80349) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [349, 359, 38, 37, 29, 340, 369], ⟨areaIndex (2, 6, 9), true, ((mkRat (122241) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [368, 360, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (173359) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [340, 361, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (422921) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [355, 17, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (305213) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [29, 17, 358], ⟨areaIndex (1, 2, 4), true, ((mkRat (547) 1600))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 356, 341], ⟨areaIndex (3, 6, 7), true, ((mkRat (360587) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 35, 359], ⟨areaIndex (3, 7, 9), true, ((mkRat (334849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [79, 2, 78, 354, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (193289) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 8⟩), [378, 13, 372, 12, 366], ⟨areaIndex (0, 1, 6), true, ((mkRat (121281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [373, 13, 364, 12, 366], ⟨areaIndex (0, 2, 6), true, ((mkRat (101333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [335, 365, 35, 8, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (28339) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [27, 62, 30, 374, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (273101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [30, 20, 376, 62, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (216729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [381, 367, 38, 8, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (141699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 343, 377, 348, 43], ⟨areaIndex (7, 8, 9), true, ((mkRat (2979) 20000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [30, 13, 33, 357, 381, 12, 349], ⟨areaIndex (0, 3, 6), true, ((mkRat (17407) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [30, 0, 78, 374, 79, 375, 42], ⟨areaIndex (1, 2, 7), true, ((mkRat (594833) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [30, 379, 78, 20, 79, 358, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (134407) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [30, 17, 22, 355, 105, 29, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (114309) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 381, 348, 383, 13, 30, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (30531) 200000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [374, 37, 27, 23, 387, 384, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (16877) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [354, 37, 8, 25, 2, 377, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (48189) 200000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [374, 37, 382, 25, 375, 377, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (254401) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [368, 379, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (173393) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [29, 380, 357], ⟨areaIndex (0, 2, 4), true, ((mkRat (215323) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [389, 380, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (422951) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 390], ⟨areaIndex (0, 7, 8), true, ((mkRat (67731) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [54, 381, 33], ⟨areaIndex (4, 7, 8), false, ((mkRat (572719) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [54, 384, 37], ⟨areaIndex (3, 7, 9), false, ((mkRat (114543) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [33, 356, 390], ⟨areaIndex (3, 6, 7), true, ((mkRat (36073) 100000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 35, 385], ⟨areaIndex (3, 7, 9), true, ((mkRat (6699) 20000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [37, 38, 385], ⟨areaIndex (4, 7, 8), true, ((mkRat (6699) 20000))⟩⟩,
    ⟨.relation (.contact 0), [395], ⟨areaIndex (0, 1, 3), true, ((mkRat (215323) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [363, 371, 362, 380, 365, 28, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (115087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [43, 400, 12, 386, 8, 78], ⟨areaIndex (0, 4, 6), true, ((mkRat (236339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [43, 400, 12, 386, 2, 62, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (77941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [43, 33, 397, 365, 392, 401], ⟨areaIndex (7, 8, 9), true, ((mkRat (149051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 1, true⟩, [366, 390, 13, 12, 378, 394], ⟨areaIndex (0, 1, 6), true, ((mkRat (30323) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [366, 390, 13, 12, 396, 364], ⟨areaIndex (0, 2, 6), true, ((mkRat (50669) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [51, 37, 25, 23, 408, 405, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (4893) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [52, 37, 393, 391, 85, 41], ⟨areaIndex (0, 2, 9), false, ((mkRat (79941) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [54, 402, 33, 381, 5, 395, 396], ⟨areaIndex (0, 2, 8), true, ((mkRat (94897) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [54, 402, 33, 381, 8, 79], ⟨areaIndex (0, 3, 8), true, ((mkRat (29683) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [54, 402, 33, 381, 43, 78], ⟨areaIndex (0, 7, 8), false, ((mkRat (281139) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [54, 37, 401, 384, 8, 78], ⟨areaIndex (0, 4, 9), true, ((mkRat (237467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [399, 407, 35, 33, 20, 388, 370], ⟨areaIndex (1, 6, 8), true, ((mkRat (66271) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [399, 407, 35, 33, 355, 389, 371], ⟨areaIndex (2, 6, 8), true, ((mkRat (13747) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [398, 407, 38, 37, 406, 388, 416], ⟨areaIndex (1, 6, 9), true, ((mkRat (20093) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [398, 407, 38, 37, 29, 389, 417], ⟨areaIndex (2, 6, 9), true, ((mkRat (122243) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [416, 408, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (173417) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [389, 409, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (105739) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [29, 17, 406], ⟨areaIndex (1, 2, 4), true, ((mkRat (170941) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 404, 390], ⟨areaIndex (3, 6, 7), true, ((mkRat (180371) 500000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 35, 407], ⟨areaIndex (3, 7, 9), true, ((mkRat (335051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [79, 2, 78, 403, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (386663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 8⟩), [425, 13, 420, 12, 414], ⟨areaIndex (0, 1, 6), true, ((mkRat (121319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [421, 13, 412, 12, 414], ⟨areaIndex (0, 2, 6), true, ((mkRat (101347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [384, 413, 35, 8, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (141701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [30, 20, 423, 62, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (27099) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [428, 415, 38, 8, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (70851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 392, 424, 397, 43], ⟨areaIndex (7, 8, 9), true, ((mkRat (149089) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [30, 13, 33, 405, 428, 12, 398], ⟨areaIndex (0, 3, 6), true, ((mkRat (174081) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [30, 0, 78, 374, 79, 422, 42], ⟨areaIndex (1, 2, 7), true, ((mkRat (594839) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [30, 426, 78, 20, 79, 406, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (134423) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 428, 397, 429, 13, 30, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (152709) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [374, 37, 27, 23, 433, 430, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (135019) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [403, 37, 8, 25, 2, 424, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (24099) 100000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [374, 37, 382, 25, 422, 424, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (254509) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [416, 426, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (346861) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [29, 427, 405], ⟨areaIndex (0, 2, 4), true, ((mkRat (215343) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [389, 427, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (84593) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 435], ⟨areaIndex (0, 7, 8), true, ((mkRat (338709) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [54, 428, 33], ⟨areaIndex (4, 7, 8), false, ((mkRat (572713) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [54, 430, 37], ⟨areaIndex (3, 7, 9), false, ((mkRat (71589) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [33, 404, 435], ⟨areaIndex (3, 6, 7), true, ((mkRat (90199) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 35, 431], ⟨areaIndex (3, 7, 9), true, ((mkRat (335089) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [37, 38, 431], ⟨areaIndex (4, 7, 8), true, ((mkRat (335089) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [440], ⟨areaIndex (0, 1, 3), true, ((mkRat (215343) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [411, 419, 410, 427, 413, 28, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (11509) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [43, 445, 12, 432, 8, 78], ⟨areaIndex (0, 4, 6), true, ((mkRat (59087) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [43, 445, 12, 432, 2, 62, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (38971) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [43, 33, 442, 413, 437, 446], ⟨areaIndex (7, 8, 9), true, ((mkRat (149127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 1, true⟩, [414, 435, 13, 12, 425, 439], ⟨areaIndex (0, 1, 6), true, ((mkRat (121323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [414, 435, 13, 12, 441, 412], ⟨areaIndex (0, 2, 6), true, ((mkRat (101349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [51, 37, 25, 23, 453, 450, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (30583) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [52, 37, 438, 436, 85, 41], ⟨areaIndex (0, 2, 9), false, ((mkRat (3997) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [54, 447, 33, 428, 5, 440, 441], ⟨areaIndex (0, 2, 8), true, ((mkRat (47451) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [54, 447, 33, 428, 8, 79], ⟨areaIndex (0, 3, 8), true, ((mkRat (237469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [54, 447, 33, 428, 43, 78], ⟨areaIndex (0, 7, 8), false, ((mkRat (562271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [54, 37, 446, 430, 8, 78], ⟨areaIndex (0, 4, 9), true, ((mkRat (23747) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [444, 452, 35, 33, 20, 434, 418], ⟨areaIndex (1, 6, 8), true, ((mkRat (26511) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [443, 452, 38, 37, 451, 434, 461], ⟨areaIndex (1, 6, 9), true, ((mkRat (160761) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [461, 453, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (173439) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [389, 454, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (422967) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 449, 435], ⟨areaIndex (3, 6, 7), true, ((mkRat (360799) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 35, 452], ⟨areaIndex (3, 7, 9), true, ((mkRat (335127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [79, 2, 78, 448, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (96673) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 8⟩), [467, 13, 463, 12, 459], ⟨areaIndex (0, 1, 6), true, ((mkRat (30333) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [464, 13, 457, 12, 459], ⟨areaIndex (0, 2, 6), true, ((mkRat (12669) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [430, 458, 35, 8, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (70851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [30, 20, 465, 62, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (43363) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [470, 460, 38, 8, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (141703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 437, 466, 442, 43], ⟨areaIndex (7, 8, 9), true, ((mkRat (149141) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [30, 13, 33, 450, 470, 12, 443], ⟨areaIndex (0, 3, 6), true, ((mkRat (43521) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [30, 468, 78, 20, 79, 451, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (268857) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 470, 442, 471, 13, 30, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (152729) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [448, 37, 8, 25, 2, 466, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (120503) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [461, 468, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (346887) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [29, 469, 450], ⟨areaIndex (0, 2, 4), true, ((mkRat (4307) 10000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [389, 469, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (42297) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 476], ⟨areaIndex (0, 7, 8), true, ((mkRat (338729) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [54, 470, 33], ⟨areaIndex (4, 7, 8), false, ((mkRat (71589) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [54, 472, 37], ⟨areaIndex (3, 7, 9), false, ((mkRat (572711) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [33, 449, 476], ⟨areaIndex (3, 6, 7), true, ((mkRat (360819) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 35, 473], ⟨areaIndex (3, 7, 9), true, ((mkRat (335141) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [37, 38, 473], ⟨areaIndex (4, 7, 8), true, ((mkRat (335141) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [479], ⟨areaIndex (0, 1, 3), true, ((mkRat (4307) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [456, 419, 455, 469, 458, 28, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (115091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [43, 484, 12, 474, 8, 78], ⟨areaIndex (0, 4, 6), true, ((mkRat (236351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [43, 484, 12, 474, 2, 62, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (31177) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [43, 33, 481, 458, 43], ⟨areaIndex (0, 3, 8), false, ((mkRat (479637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [43, 33, 481, 458, 477, 485], ⟨areaIndex (7, 8, 9), true, ((mkRat (29831) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 1, true⟩, [459, 476, 13, 12, 467, 478], ⟨areaIndex (0, 1, 6), true, ((mkRat (60667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [459, 476, 13, 12, 480, 457], ⟨areaIndex (0, 2, 6), true, ((mkRat (101353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [54, 486, 33, 470, 5, 479, 480], ⟨areaIndex (0, 2, 8), true, ((mkRat (189807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [54, 486, 33, 470, 8, 79], ⟨areaIndex (0, 3, 8), true, ((mkRat (23747) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [54, 486, 33, 470, 43, 78], ⟨areaIndex (0, 7, 8), false, ((mkRat (56227) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [483, 492, 35, 33, 20, 475, 462], ⟨areaIndex (1, 6, 8), true, ((mkRat (1657) 12500))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [498, 493, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (173447) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [389, 494, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (422971) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [29, 17, 490], ⟨areaIndex (1, 2, 4), true, ((mkRat (68377) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [33, 488, 476], ⟨areaIndex (3, 6, 7), true, ((mkRat (18041) 50000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 35, 492], ⟨areaIndex (3, 7, 9), true, ((mkRat (67031) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [79, 2, 78, 487, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (386703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 8⟩), [504, 13, 499, 12, 497], ⟨areaIndex (0, 1, 6), true, ((mkRat (121337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [500, 13, 495, 12, 497], ⟨areaIndex (0, 2, 6), true, ((mkRat (50677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [472, 496, 35, 8, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (141703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [30, 20, 502, 62, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (216823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 477, 503, 481, 43], ⟨areaIndex (7, 8, 9), true, ((mkRat (149161) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [30, 13, 33, 489, 507, 12, 482], ⟨areaIndex (0, 3, 6), true, ((mkRat (34817) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 507, 481, 508, 13, 30, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (4773) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [498, 505, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (346897) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [29, 506, 489], ⟨areaIndex (0, 2, 4), true, ((mkRat (86141) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [389, 506, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (105743) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [507, 8, 491], ⟨areaIndex (0, 4, 8), true, ((mkRat (610239) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 511], ⟨areaIndex (0, 7, 8), true, ((mkRat (21171) 62500))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [33, 488, 511], ⟨areaIndex (3, 6, 7), true, ((mkRat (360827) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 35, 509], ⟨areaIndex (3, 7, 9), true, ((mkRat (335161) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [37, 38, 509], ⟨areaIndex (4, 7, 8), true, ((mkRat (335161) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [513], ⟨areaIndex (0, 1, 3), true, ((mkRat (86141) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [75, 20, 510, 505, 78, 22, 30], ⟨areaIndex (4, 6, 7), true, ((mkRat (389317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 1, true⟩, [497, 511, 13, 12, 504, 512], ⟨areaIndex (0, 1, 6), true, ((mkRat (60669) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 514 (0, 2, 7) true, [((mkRat (-105743) 250000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 513 (0, 2, 4) true, [((mkRat (-86141) 200000), []), (1, [1])]⟩,
    ⟨.endpoint 85 (0, 2, 4) true, [((mkRat (104667) 125000), []), (-1, [1])]⟩,
    ⟨.endpoint 520 (0, 1, 3) false, [((mkRat (-86141) 200000), []), (1, [0])]⟩,
    ⟨.endpoint 75 (0, 1, 3) false, [((mkRat (104667) 125000), []), (-1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 501 (1, 2, 4) true, [((mkRat (-68377) 200000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 30 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 62 (1, 3, 4) true, [((mkRat (638913) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 22 (1, 4, 7) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 506 (0, 2, 6) true, [((mkRat (-50677) 500000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 517 (3, 6, 7) false, [((mkRat (-360827) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 521 (4, 6, 7) true, [((mkRat (-389317) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 522 (0, 1, 6) false, [((mkRat (-60669) 500000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 519 (4, 7, 8) false, [((mkRat (-335161) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 507 (3, 4, 8) false, [((mkRat (-1141703) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 518 (3, 7, 9) true, [((mkRat (-335161) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 37 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 472 (3, 4, 9) false, [((mkRat (-1141703) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 12 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 13 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 20 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 25 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 510 (0, 3, 6) true, [((mkRat (-34817) 200000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 489 (0, 4, 6) false, [((mkRat (-236351) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 515 (0, 4, 8) false, [((mkRat (-610239) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 516 (0, 7, 8) false, [((mkRat (-21171) 62500), []), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 33 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 29 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩],
    [⟨0, 1, true, ((mkRat (105743) 250000))⟩,
    ⟨1, 1, true, ((mkRat (86141) 200000))⟩,
    ⟨2, 1, false, ((mkRat (104667) 125000))⟩,
    ⟨3, 0, true, ((mkRat (86141) 200000))⟩,
    ⟨4, 0, false, ((mkRat (104667) 125000))⟩,
    ⟨5, 3, true, ((mkRat (55533) 500000))⟩,
    ⟨6, 0, false, ((mkRat (5079) 6250))⟩,
    ⟨7, 2, false, ((mkRat (21929) 100000))⟩,
    ⟨7, 8, true, ((mkRat (883411) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (220537) 250000))⟩,
    ⟨8, 0, false, ((mkRat (797339) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (350433) 500000))⟩,
    ⟨10, 7, true, ((mkRat (121043) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (14961) 25000))⟩,
    ⟨12, 7, false, ((mkRat (140761) 250000))⟩,
    ⟨13, 6, true, ((mkRat (277) 1600))⟩,
    ⟨14, 11, false, ((mkRat (155741) 250000))⟩,
    ⟨15, 10, true, ((mkRat (641761) 1000000))⟩,
    ⟨15, 11, true, ((mkRat (18273) 50000))⟩,
    ⟨16, 12, false, ((mkRat (627003) 1000000))⟩,
    ⟨17, 13, false, ((mkRat (895381) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (372263) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (318941) 500000))⟩,
    ⟨19, 6, true, ((mkRat (19993) 100000))⟩,
    ⟨20, 7, true, ((mkRat (185237) 1000000))⟩,
    ⟨21, 7, false, ((mkRat (102317) 200000))⟩,
    ⟨22, 13, true, ((mkRat (8647) 12500))⟩,
    ⟨23, 7, true, ((mkRat (38873) 200000))⟩,
    ⟨24, 6, true, ((mkRat (128969) 500000))⟩,
    ⟨25, 10, true, ((mkRat (650829) 1000000))⟩,
    ⟨26, 10, true, ((mkRat (661587) 1000000))⟩,
    ⟨27, 1, false, ((mkRat (350433) 500000))⟩,
    ⟨28, 2, true, ((mkRat (33173) 250000))⟩,
    ⟨5, 3, true, ((mkRat (33173) 250000))⟩,
    ⟨7, 2, false, ((mkRat (199823) 1000000))⟩,
    ⟨7, 3, false, ((mkRat (199823) 1000000))⟩,
    ⟨7, 8, true, ((mkRat (932869) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (932869) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (344293) 500000))⟩,
    ⟨11, 6, false, ((mkRat (58397) 100000))⟩,
    ⟨29, 10, false, ((mkRat (223193) 250000))⟩,
    ⟨14, 11, false, ((mkRat (306781) 500000))⟩,
    ⟨15, 10, true, ((mkRat (42657) 62500))⟩,
    ⟨15, 11, true, ((mkRat (201651) 500000))⟩,
    ⟨16, 12, false, ((mkRat (306781) 500000))⟩,
    ⟨17, 13, false, ((mkRat (223193) 250000))⟩,
    ⟨18, 12, true, ((mkRat (201651) 500000))⟩,
    ⟨19, 6, true, ((mkRat (274317) 1000000))⟩,
    ⟨20, 7, true, ((mkRat (22809) 100000))⟩,
    ⟨21, 7, false, ((mkRat (461511) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (181557) 250000))⟩,
    ⟨30, 6, false, ((mkRat (30849) 62500))⟩,
    ⟨26, 10, true, ((mkRat (714963) 1000000))⟩,
    ⟨26, 11, false, ((mkRat (296953) 500000))⟩,
    ⟨27, 1, false, ((mkRat (344293) 500000))⟩,
    ⟨28, 1, true, ((mkRat (465411) 1000000))⟩,
    ⟨28, 2, true, ((mkRat (135059) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (465411) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (135059) 1000000))⟩,
    ⟨6, 1, true, ((mkRat (465563) 1000000))⟩,
    ⟨7, 2, false, ((mkRat (98817) 500000))⟩,
    ⟨7, 3, false, ((mkRat (98817) 500000))⟩,
    ⟨7, 8, true, ((mkRat (37497) 40000))⟩,
    ⟨7, 9, true, ((mkRat (37497) 40000))⟩,
    ⟨9, 0, false, ((mkRat (343603) 500000))⟩,
    ⟨29, 10, false, ((mkRat (892479) 1000000))⟩,
    ⟨15, 11, true, ((mkRat (406409) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (122501) 200000))⟩,
    ⟨17, 13, false, ((mkRat (892479) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (406409) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (306817) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (106831) 250000))⟩,
    ⟨20, 7, true, ((mkRat (243919) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (750241) 1000000))⟩,
    ⟨30, 6, false, ((mkRat (237917) 500000))⟩,
    ⟨26, 10, true, ((mkRat (719713) 1000000))⟩,
    ⟨26, 11, false, ((mkRat (590707) 1000000))⟩,
    ⟨27, 0, true, ((mkRat (465563) 1000000))⟩,
    ⟨27, 1, false, ((mkRat (343603) 500000))⟩],
    [((mkRat (465563) 1000000), (mkRat (343603) 500000)), ((mkRat (465563) 1000000), (mkRat (343603) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (306817) 1000000), (mkRat (237917) 500000)), ((mkRat (243919) 1000000), (mkRat (106831) 250000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (719713) 1000000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (590707) 1000000)), ((mkRat (406409) 1000000), (mkRat (122501) 200000)), ((mkRat (750241) 1000000), (mkRat (892479) 1000000))]⟩⟩

def mmpm_node_rpmmppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-37469505811) 250000000000)),
    .box (0, 3, 8) true ((mkRat (-115012402657) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-62918918683) 100000000000)),
    .box (0, 4, 6) false ((mkRat (-27795406073) 125000000000)),
    .box (0, 4, 8) false ((mkRat (-301484606381) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-115012402657) 500000000000)),
    .box (0, 6, 9) true ((mkRat (31551393723) 1000000000000)),
    .box (0, 7, 8) false ((mkRat (-3358798361) 40000000000)),
    .box (0, 7, 9) true ((mkRat (-3631586777) 40000000000)),
    .box (0, 8, 9) true ((mkRat (-89073604899) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-58884151939) 200000000000)),
    .box (1, 2, 9) true ((mkRat (-308633466959) 1000000000000)),
    .box (1, 3, 8) true ((mkRat (-17888583209) 250000000000)),
    .box (1, 3, 9) true ((mkRat (-65500366737) 250000000000)),
    .box (1, 6, 7) true ((mkRat (-180621477829) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (626379029) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-102884723677) 1000000000000)),
    .box (1, 7, 8) false ((mkRat (-107230607803) 500000000000)),
    .box (1, 8, 9) true ((mkRat (-42292585523) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-57868366737) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-21624996713) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-52412553589) 500000000000)),
    .box (2, 6, 8) false ((mkRat (-55924862253) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (6888915141) 200000000000)),
    .box (2, 7, 9) true ((mkRat (-103534109371) 500000000000)),
    .box (2, 8, 9) true ((mkRat (-3421702681) 62500000000)),
    .box (3, 6, 8) false ((mkRat (-2252681781) 50000000000)),
    .box (3, 6, 9) false ((mkRat (-148971614597) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-132536341079) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (-500774781) 10000000000)),
    .box (6, 7, 8) false ((mkRat (6321464517) 500000000000)),
    .box (6, 7, 9) true ((mkRat (-1785866403) 62500000000)),
    .box (6, 8, 9) true ((mkRat (-1128459141) 20000000000)),
    .capacity ⟨(0, 2, 7), [6], 8, ((2, 7, 8), false)⟩ true ((mkRat (343603) 500000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (465563) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (17457215811) 40000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (465563) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (240235200511) 250000000000))),
    (.floor (0, 3, 7) true, ((mkRat (739791) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (115012402657) 500000000000))),
    (.floor (0, 3, 9) true, ((mkRat (62918918683) 100000000000))),
    (.floor (0, 4, 7) false, ((mkRat (739791) 1000000))),
    (.floor (0, 4, 8) false, ((mkRat (301484606381) 500000000000))),
    (.floor (0, 4, 9) false, ((mkRat (115012402657) 500000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (7091560321) 10000000000))),
    (.floor (1, 4, 6) false, ((mkRat (16383739967) 125000000000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (94728776187) 250000000000))),
    (.floor (2, 3, 6) true, ((mkRat (52422045317) 500000000000))),
    (.cost (2, 3, 7) true [8], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (7091560321) 10000000000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (33953817651) 250000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (33953817651) 250000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (343603) 500000))),
    (.cap (0, 2, 7) true .box, ((mkRat (343603) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (981759066519) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (34935692677) 40000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (837589806869) 1000000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (442890543779) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (34935692677) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (837589806869) 1000000000000))),
    (.cap (0, 7, 8) false .box, ((mkRat (20460041727) 40000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (114819847741) 250000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (225539978391) 250000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (37484739221) 62500000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (864941) 1000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (235353895071) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (37484739221) 62500000000))),
    (.cap (2, 3, 6) true .box, ((mkRat (8117230111) 31250000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (235353895071) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (864941) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (748122933481) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (301109315507) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (513421193131) 1000000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (513421193131) 1000000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (216026799219) 1000000000000)))], #[⟨.relation (.fan (1, 2, 3) 6), [21, 14, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (72711) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [23, 14, 17], ⟨areaIndex (1, 2, 4), true, ((mkRat (317069) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [44, 23, 14], ⟨areaIndex (1, 4, 6), false, ((mkRat (854) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 8⟩), [9, 13, 10, 12, 43], ⟨areaIndex (0, 4, 6), true, ((mkRat (244137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 8⟩), [9, 13, 10, 12, 40], ⟨areaIndex (0, 7, 8), true, ((mkRat (140979) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [20, 14, 23, 58, 44], ⟨areaIndex (2, 3, 6), true, ((mkRat (6781) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [22, 5, 26, 3, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (5951) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [27, 7, 30, 5, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (33059) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 8, 30, 6, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (123987) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [64, 28, 22, 65, 53], ⟨areaIndex (2, 3, 8), true, ((mkRat (4833) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [26, 30, 27, 28, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (28511) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [26, 1, 18, 5, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (5951) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [68, 11, 32, 5, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (29169) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [70, 18, 31, 69, 53], ⟨areaIndex (1, 4, 9), true, ((mkRat (12717) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [26, 32, 68, 31, 56], ⟨areaIndex (3, 4, 9), true, ((mkRat (151531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [26, 62, 28, 9, 38], ⟨areaIndex (4, 7, 8), true, ((mkRat (151409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 7, 9⟩), [28, 32, 30, 73, 54], ⟨areaIndex (7, 8, 9), true, ((mkRat (122251) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [23, 0, 14, 5, 60, 34, 44], ⟨areaIndex (0, 3, 6), true, ((mkRat (208041) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [24, 66, 73, 3, 25, 5, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (33591) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [59, 12, 23, 2, 14, 9, 36], ⟨areaIndex (1, 4, 6), true, ((mkRat (202087) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 14, 4, 15, 34, 60, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (159313) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [26, 78, 9, 15, 6, 77, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (5234) 15625))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [68, 78, 10, 15, 66, 77, 37], ⟨areaIndex (1, 6, 8), true, ((mkRat (65647) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [12, 76, 62, 23, 13, 24, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (89793) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [0, 23, 5, 14, 33, 50, 46], ⟨areaIndex (0, 2, 6), true, ((mkRat (162377) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [26, 82, 9, 63, 6, 23, 37], ⟨areaIndex (2, 6, 7), true, ((mkRat (17941) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 31, 5, 19, 1, 29, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (13223) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [80, 78, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (383607) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [23, 82, 61], ⟨areaIndex (0, 2, 4), true, ((mkRat (249757) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [26, 5, 38], ⟨areaIndex (0, 4, 7), true, ((mkRat (195387) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [26, 5, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (195387) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [68, 5, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (53181) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 81], ⟨areaIndex (0, 7, 8), true, ((mkRat (182793) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [63, 14, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (16081) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [23, 14, 77], ⟨areaIndex (1, 2, 4), true, ((mkRat (388087) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [83, 14, 79], ⟨areaIndex (1, 2, 7), true, ((mkRat (89379) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 71, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (35967) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [67, 25, 28], ⟨areaIndex (2, 3, 7), true, ((mkRat (14133) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [53, 72, 31], ⟨areaIndex (3, 7, 9), false, ((mkRat (62949) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [28, 30, 74], ⟨areaIndex (3, 7, 9), true, ((mkRat (308251) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [86], ⟨areaIndex (0, 1, 3), true, ((mkRat (249757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [35, 23, 61, 82, 88, 95, 26], ⟨areaIndex (3, 6, 7), true, ((mkRat (55921) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [38, 99, 12, 75, 5, 87], ⟨areaIndex (0, 4, 6), true, ((mkRat (144243) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [38, 99, 12, 75, 34, 51], ⟨areaIndex (2, 3, 6), false, ((mkRat (31131) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [38, 28, 90, 89, 38], ⟨areaIndex (0, 3, 8), false, ((mkRat (414807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 4, true⟩, [38, 28, 90, 89, 5, 87], ⟨areaIndex (0, 4, 8), true, ((mkRat (25607) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 7, true⟩, [38, 28, 90, 89, 2, 16], ⟨areaIndex (1, 7, 8), true, ((mkRat (343311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [38, 28, 90, 89, 87, 26], ⟨areaIndex (4, 7, 8), true, ((mkRat (74743) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [38, 28, 90, 89, 84, 97], ⟨areaIndex (7, 8, 9), true, ((mkRat (39297) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 3, false⟩, [44, 23, 77, 14, 98, 34, 5], ⟨areaIndex (0, 3, 6), true, ((mkRat (53729) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [44, 23, 77, 14, 45, 94], ⟨areaIndex (1, 6, 7), false, ((mkRat (239269) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [44, 23, 77, 14, 91, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (71123) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [44, 23, 77, 14, 93, 24], ⟨areaIndex (2, 6, 7), true, ((mkRat (57677) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [44, 23, 77, 14, 16, 95, 26], ⟨areaIndex (3, 6, 7), true, ((mkRat (226157) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 7, 8, true⟩, [44, 23, 77, 14, 104, 25, 105], ⟨areaIndex (6, 7, 8), true, ((mkRat (12533) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 8, false⟩, [48, 31, 19, 71, 85, 103, 90], ⟨areaIndex (0, 8, 9), true, ((mkRat (211699) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 2, 3, false⟩, [48, 31, 19, 71, 91, 64, 95], ⟨areaIndex (2, 3, 9), true, ((mkRat (968) 3125))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 1, 4, true⟩, [51, 28, 25, 67, 92, 69, 94], ⟨areaIndex (1, 4, 8), true, ((mkRat (162981) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [53, 31, 97, 72, 91, 92, 93], ⟨areaIndex (1, 2, 9), true, ((mkRat (428691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [96, 106, 30, 28, 91, 93, 116], ⟨areaIndex (1, 2, 8), true, ((mkRat (82809) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 3, false⟩, [96, 106, 30, 28, 95, 114], ⟨areaIndex (2, 3, 8), true, ((mkRat (27351) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [96, 106, 30, 28, 26, 72], ⟨areaIndex (3, 4, 8), true, ((mkRat (156147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [96, 106, 30, 28, 53, 57], ⟨areaIndex (4, 7, 8), false, ((mkRat (511701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [120, 106, 32, 31, 92, 93, 117], ⟨areaIndex (1, 2, 9), true, ((mkRat (18089) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 4, true⟩, [120, 106, 32, 31, 94, 115], ⟨areaIndex (1, 4, 9), true, ((mkRat (111537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 7, true⟩, [120, 106, 32, 31, 52, 25], ⟨areaIndex (2, 7, 9), false, ((mkRat (533639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [120, 106, 32, 31, 26, 119], ⟨areaIndex (3, 4, 9), true, ((mkRat (154511) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [23, 82, 100], ⟨areaIndex (0, 2, 4), true, ((mkRat (543863) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 112], ⟨areaIndex (0, 7, 8), true, ((mkRat (12079) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [109, 14, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (164123) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [110, 14, 79], ⟨areaIndex (1, 2, 7), true, ((mkRat (716361) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 122, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (297537) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [118, 25, 28], ⟨areaIndex (2, 3, 7), true, ((mkRat (73851) 250000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [28, 30, 106], ⟨areaIndex (3, 7, 9), true, ((mkRat (85797) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [125, 98, 34, 33, 37], ⟨areaIndex (0, 1, 2), true, ((mkRat (128963) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [88, 1, 87, 98, 37], ⟨areaIndex (0, 1, 7), true, ((mkRat (235841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 12, 107, 87, 38], ⟨areaIndex (0, 4, 6), true, ((mkRat (147319) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [127, 129, 92, 16, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (206659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [24, 14, 23, 128, 44], ⟨areaIndex (2, 6, 7), true, ((mkRat (144327) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [119, 88, 28, 5, 53], ⟨areaIndex (0, 3, 8), true, ((mkRat (282579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [124, 137, 30, 5, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (158823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [130, 135, 26, 127, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (202267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [139, 28, 130, 138, 53], ⟨areaIndex (2, 3, 8), true, ((mkRat (113) 1000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [124, 87, 31, 5, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (280869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [138, 141, 32, 5, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (79977) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [139, 129, 26, 92, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (225273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [142, 129, 31, 143, 53], ⟨areaIndex (1, 4, 9), true, ((mkRat (119623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [136, 15, 111, 14, 108], ⟨areaIndex (2, 3, 6), true, ((mkRat (144001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [26, 126, 28, 87, 38], ⟨areaIndex (4, 7, 8), true, ((mkRat (97589) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [28, 113, 30, 126, 102], ⟨areaIndex (7, 8, 9), true, ((mkRat (36317) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [92, 12, 23, 133, 14, 87, 36], ⟨areaIndex (1, 4, 6), true, ((mkRat (5553) 25000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [92, 12, 23, 133, 14, 87, 60], ⟨areaIndex (0, 2, 7), true, ((mkRat (558557) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [139, 12, 23, 88, 145, 87, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (324283) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [26, 132, 87, 127, 88, 92, 37], ⟨areaIndex (1, 2, 7), true, ((mkRat (11759) 15625))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 14, 125, 15, 34, 60, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (34291) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [26, 152, 87, 15, 88, 148, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (372057) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 7), [26, 14, 24, 15, 130, 148, 108], ⟨areaIndex (2, 3, 4), true, ((mkRat (409807) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [98, 23, 5, 14, 33, 101, 46], ⟨areaIndex (0, 2, 6), true, ((mkRat (34013) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [26, 155, 87, 145, 88, 23, 37], ⟨areaIndex (2, 6, 7), true, ((mkRat (308887) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 138, 126, 150, 13, 26, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (208459) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 1 2 7 9), [151, 30, 19, 140, 121, 28, 123], ⟨areaIndex (1, 3, 8), true, ((mkRat (229659) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [98, 146, 143, 126, 1, 28, 37], ⟨areaIndex (1, 7, 8), true, ((mkRat (76961) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [98, 31, 5, 19, 1, 131, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (139839) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [143, 37, 33], ⟨areaIndex (0, 1, 3), false, ((mkRat (667029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [34, 149, 38], ⟨areaIndex (2, 3, 7), false, ((mkRat (450651) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [23, 155, 134], ⟨areaIndex (0, 2, 4), true, ((mkRat (557703) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 157], ⟨areaIndex (0, 7, 8), true, ((mkRat (394459) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [145, 14, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (330001) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [23, 14, 148], ⟨areaIndex (1, 2, 4), true, ((mkRat (10203) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 144, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (305623) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [140, 25, 28], ⟨areaIndex (2, 3, 7), true, ((mkRat (299) 1000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [53, 138, 28], ⟨areaIndex (4, 7, 8), false, ((mkRat (4963) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [53, 142, 31], ⟨areaIndex (3, 7, 9), false, ((mkRat (495169) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [28, 30, 147], ⟨areaIndex (3, 7, 9), true, ((mkRat (73517) 200000))⟩⟩,
    ⟨.relation (.contact 0), [163], ⟨areaIndex (0, 1, 3), true, ((mkRat (557703) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [161], ⟨areaIndex (0, 2, 4), false, ((mkRat (667029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [173, 23, 134, 155, 88, 168, 26], ⟨areaIndex (3, 6, 7), true, ((mkRat (466987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [38, 174, 12, 107, 34, 162], ⟨areaIndex (2, 3, 6), false, ((mkRat (234329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [38, 28, 164, 137, 160, 171], ⟨areaIndex (7, 8, 9), true, ((mkRat (48949) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 3, false⟩, [44, 23, 148, 14, 172, 34, 5], ⟨areaIndex (0, 3, 6), true, ((mkRat (226699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [44, 23, 148, 14, 45, 167], ⟨areaIndex (1, 6, 7), false, ((mkRat (118729) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [44, 23, 148, 14, 165, 154], ⟨areaIndex (2, 3, 6), true, ((mkRat (37451) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 3, false⟩, [47, 28, 159, 158, 165, 168], ⟨areaIndex (2, 3, 8), true, ((mkRat (14359) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 2, 3, false⟩, [48, 31, 19, 144, 165, 154, 168], ⟨areaIndex (2, 3, 9), true, ((mkRat (327017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 1, 4, true⟩, [162, 28, 25, 180, 166, 143, 167], ⟨areaIndex (1, 4, 8), true, ((mkRat (178341) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [53, 31, 171, 142, 15, 148, 153], ⟨areaIndex (1, 6, 9), true, ((mkRat (108053) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [53, 31, 171, 142, 179, 23, 156], ⟨areaIndex (2, 6, 9), true, ((mkRat (146219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [170, 176, 30, 28, 15, 153, 183], ⟨areaIndex (1, 6, 8), true, ((mkRat (42133) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, false⟩, [170, 176, 30, 28, 47, 19], ⟨areaIndex (1, 7, 8), false, ((mkRat (261289) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 3, false⟩, [170, 176, 30, 28, 168, 181], ⟨areaIndex (2, 3, 8), true, ((mkRat (4703) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [170, 176, 30, 28, 179, 156, 184], ⟨areaIndex (2, 6, 8), true, ((mkRat (178187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 4, true⟩, [169, 176, 32, 31, 167, 182], ⟨areaIndex (1, 4, 9), true, ((mkRat (124107) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [174, 177, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (393343) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [179, 14, 15], ⟨areaIndex (1, 2, 3), true, ((mkRat (83951) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [188, 14, 185], ⟨areaIndex (1, 2, 8), true, ((mkRat (439719) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 189, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (310107) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [187, 25, 28], ⟨areaIndex (2, 3, 7), true, ((mkRat (12143) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [163, 172, 34, 33, 37], ⟨areaIndex (0, 1, 2), true, ((mkRat (298023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [190, 1, 87, 172, 37], ⟨areaIndex (0, 1, 7), true, ((mkRat (518491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [177, 196, 172, 12, 38], ⟨areaIndex (0, 1, 6), true, ((mkRat (38793) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 12, 177, 87, 38], ⟨areaIndex (0, 4, 6), true, ((mkRat (152591) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [47, 37, 26, 172, 190], ⟨areaIndex (1, 3, 4), false, ((mkRat (18357) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [194, 143, 26, 191, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (427569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [200, 193, 26, 166, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (240379) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [156, 15, 174, 14, 178], ⟨areaIndex (2, 3, 6), true, ((mkRat (75967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 7⟩), [25, 158, 28, 192, 186], ⟨areaIndex (2, 3, 8), true, ((mkRat (953) 8000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [166, 12, 23, 196, 14, 87, 36], ⟨areaIndex (1, 4, 6), true, ((mkRat (115583) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [166, 12, 23, 196, 14, 87, 60], ⟨areaIndex (0, 2, 7), true, ((mkRat (72663) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [26, 197, 87, 15, 190, 204, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (396381) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [172, 23, 5, 14, 33, 175, 199], ⟨areaIndex (0, 2, 6), true, ((mkRat (186251) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [26, 207, 87, 202, 190, 23, 37], ⟨areaIndex (2, 6, 7), true, ((mkRat (32713) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 4)), [166, 195, 33], ⟨areaIndex (0, 2, 4), true, ((mkRat (570327) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [201, 37, 33], ⟨areaIndex (0, 1, 3), false, ((mkRat (636817) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [37, 172, 33], ⟨areaIndex (1, 3, 4), false, ((mkRat (8748) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [34, 209, 37], ⟨areaIndex (2, 3, 4), false, ((mkRat (34203) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [34, 205, 38], ⟨areaIndex (2, 3, 7), false, ((mkRat (6686) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [23, 207, 198], ⟨areaIndex (0, 2, 4), true, ((mkRat (584433) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [23, 14, 204], ⟨areaIndex (1, 2, 4), true, ((mkRat (208583) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [203, 25, 28], ⟨areaIndex (2, 3, 7), true, ((mkRat (2441) 8000))⟩⟩,
    ⟨.relation (.contact 0), [214], ⟨areaIndex (0, 1, 3), true, ((mkRat (584433) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [210], ⟨areaIndex (0, 2, 4), false, ((mkRat (636817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 0, 4, false⟩, [218, 23, 198, 207, 218], ⟨areaIndex (0, 4, 6), false, ((mkRat (178783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [218, 23, 198, 207, 190, 216, 26], ⟨areaIndex (3, 6, 7), true, ((mkRat (244593) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [38, 220, 12, 177, 34, 213], ⟨areaIndex (2, 3, 6), false, ((mkRat (109371) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 3, false⟩, [44, 23, 204, 14, 217, 34, 5], ⟨areaIndex (0, 3, 6), true, ((mkRat (232111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 3, 4, true⟩, [45, 208, 206, 14, 211, 212, 26], ⟨areaIndex (3, 4, 6), false, ((mkRat (425069) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [220, 222, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (814297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [224, 1, 87, 217, 37], ⟨areaIndex (0, 1, 7), true, ((mkRat (108477) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [222, 225, 217, 12, 38], ⟨areaIndex (0, 1, 6), true, ((mkRat (103187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [47, 37, 26, 217, 224], ⟨areaIndex (1, 3, 4), false, ((mkRat (21789) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [212, 33, 227, 218, 5], ⟨areaIndex (1, 2, 4), false, ((mkRat (6849) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [215, 5, 212, 33, 218], ⟨areaIndex (1, 3, 4), true, ((mkRat (25639) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [215, 87, 52, 33, 218], ⟨areaIndex (1, 4, 7), true, ((mkRat (81877) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [223, 33, 227, 219, 5], ⟨areaIndex (1, 4, 6), false, ((mkRat (26277) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [23, 217, 14, 5, 231, 34, 228], ⟨areaIndex (0, 3, 6), true, ((mkRat (123229) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 7), [229, 12, 26, 226, 230, 232, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (314043) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [217, 23, 5, 14, 33, 221, 227], ⟨areaIndex (0, 2, 6), true, ((mkRat (2093) 10000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [229, 37, 33], ⟨areaIndex (0, 1, 3), false, ((mkRat (120959) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [23, 234, 233], ⟨areaIndex (0, 2, 4), true, ((mkRat (616343) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [236], ⟨areaIndex (0, 1, 3), true, ((mkRat (616343) 1000000))⟩⟩]⟩, .interval 237 235⟩

def mmpm_node_rpmmppStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rpmmppStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rpmmppStage0SignData1 : List SignStep := (mmpm_node_rpmmppStage0.signs.drop 0).take 8
def mmpm_node_rpmmppStage0Facts1 : List SFact := mmpm_node_rpmmppStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmppStage0Facts0
theorem mmpm_node_rpmmppStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts0 mmpm_node_rpmmppStage0SignData1 = some mmpm_node_rpmmppStage0Facts1 := by
  decide +kernel

def mmpm_node_rpmmppStage0SignData2 : List SignStep := (mmpm_node_rpmmppStage0.signs.drop 8).take 8
def mmpm_node_rpmmppStage0Facts2 : List SFact := mmpm_node_rpmmppStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmppStage0Facts1
theorem mmpm_node_rpmmppStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts1 mmpm_node_rpmmppStage0SignData2 = some mmpm_node_rpmmppStage0Facts2 := by
  decide +kernel

def mmpm_node_rpmmppStage0SignData3 : List SignStep := (mmpm_node_rpmmppStage0.signs.drop 16).take 8
def mmpm_node_rpmmppStage0Facts3 : List SFact := mmpm_node_rpmmppStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmppStage0Facts2
theorem mmpm_node_rpmmppStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts2 mmpm_node_rpmmppStage0SignData3 = some mmpm_node_rpmmppStage0Facts3 := by
  decide +kernel

def mmpm_node_rpmmppStage0SignData4 : List SignStep := (mmpm_node_rpmmppStage0.signs.drop 24).take 8
def mmpm_node_rpmmppStage0Facts4 : List SFact := mmpm_node_rpmmppStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmppStage0Facts3
theorem mmpm_node_rpmmppStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts3 mmpm_node_rpmmppStage0SignData4 = some mmpm_node_rpmmppStage0Facts4 := by
  decide +kernel

def mmpm_node_rpmmppStage0SignData5 : List SignStep := (mmpm_node_rpmmppStage0.signs.drop 32).take 1
def mmpm_node_rpmmppStage0Facts5 : List SFact := mmpm_node_rpmmppStage0SignData5.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmppStage0Facts4
theorem mmpm_node_rpmmppStage0Signs5_checked :
    replaySigns .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts4 mmpm_node_rpmmppStage0SignData5 = some mmpm_node_rpmmppStage0Facts5 := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts0 mmpm_node_rpmmppStage0.signs = some mmpm_node_rpmmppStage0Facts5 := by
  let chunks := mmpm_node_rpmmppStage0SignData1 ++ (mmpm_node_rpmmppStage0SignData2 ++ (mmpm_node_rpmmppStage0SignData3 ++ (mmpm_node_rpmmppStage0SignData4 ++ (mmpm_node_rpmmppStage0SignData5))))
  have hSteps : chunks = mmpm_node_rpmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts0 steps = some mmpm_node_rpmmppStage0Facts5)
    hSteps (replaySigns_compose mmpm_node_rpmmppStage0Signs1_checked (replaySigns_compose mmpm_node_rpmmppStage0Signs2_checked (replaySigns_compose mmpm_node_rpmmppStage0Signs3_checked (replaySigns_compose mmpm_node_rpmmppStage0Signs4_checked (mmpm_node_rpmmppStage0Signs5_checked)))))

theorem mmpm_node_rpmmppStage0Seeds0_checked :
    (listSlice mmpm_node_rpmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Seeds1_checked :
    (listSlice mmpm_node_rpmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Seeds2_checked :
    (listSlice mmpm_node_rpmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Seeds3_checked :
    (listSlice mmpm_node_rpmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Seeds4_checked :
    (listSlice mmpm_node_rpmmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Seeds5_checked :
    (listSlice mmpm_node_rpmmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Seeds6_checked :
    (listSlice mmpm_node_rpmmppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Seeds7_checked :
    (listSlice mmpm_node_rpmmppStage0.area.seeds (56,1)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Seeds_checked : mmpm_node_rpmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmppStage0Seeds0_checked, mmpm_node_rpmmppStage0Seeds1_checked, mmpm_node_rpmmppStage0Seeds2_checked, mmpm_node_rpmmppStage0Seeds3_checked, mmpm_node_rpmmppStage0Seeds4_checked, mmpm_node_rpmmppStage0Seeds5_checked, mmpm_node_rpmmppStage0Seeds6_checked, mmpm_node_rpmmppStage0Seeds7_checked]

def mmpm_node_rpmmppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40742689) 244140625))⟩,
    ⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨18, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (40383) 62500))⟩,
    ⟨48, true, ((mkRat (2616218543) 6250000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (4273590841) 7812500000))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (34946707593) 62500000000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨18, false, ((mkRat (410954316123) 500000000000))⟩,
    ⟨27, false, ((mkRat (916791) 1000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨39, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨78, false, ((mkRat (57994315693) 100000000000))⟩,
    ⟨127, false, ((mkRat (993076262319) 1000000000000))⟩,
    ⟨134, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨147, false, ((mkRat (272145920151) 500000000000))⟩,
    ⟨247, false, ((mkRat (449281) 500000))⟩,
    ⟨279, false, ((mkRat (314549183877) 500000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨478, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨16, true, ((mkRat (101981) 1000000))⟩,
    ⟨46, true, ((mkRat (170739) 1000000))⟩,
    ⟨134, true, ((mkRat (235473) 1000000))⟩,
    ⟨234, true, ((mkRat (47971) 200000))⟩,
    ⟨348, true, ((mkRat (7983) 62500))⟩,
    ⟨134, true, ((mkRat (361087) 1000000))⟩,
    ⟨349, true, ((mkRat (33341) 250000))⟩,
    ⟨79, true, ((mkRat (182659) 1000000))⟩,
    ⟨789, true, ((mkRat (2081) 20000))⟩,
    ⟨36, true, ((mkRat (80537) 500000))⟩,
    ⟨146, true, ((mkRat (26011) 200000))⟩,
    ⟨346, true, ((mkRat (80137) 500000))⟩,
    ⟨167, true, ((mkRat (223421) 1000000))⟩,
    ⟨267, true, ((mkRat (107719) 500000))⟩,
    ⟨678, true, ((mkRat (30599) 250000))⟩,
    ⟨138, true, ((mkRat (135859) 1000000))⟩,
    ⟨178, true, ((mkRat (225689) 1000000))⟩,
    ⟨79, true, ((mkRat (57499) 250000))⟩,
    ⟨13, false, ((mkRat (104667) 125000))⟩,
    ⟨17, false, ((mkRat (420539) 500000))⟩,
    ⟨27, true, ((mkRat (200719) 500000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨38, true, ((mkRat (43229) 200000))⟩,
    ⟨49, true, ((mkRat (221781) 1000000))⟩,
    ⟨78, true, ((mkRat (77099) 250000))⟩,
    ⟨367, true, ((mkRat (77099) 250000))⟩,
    ⟨379, true, ((mkRat (5801) 20000))⟩,
    ⟨24, false, ((mkRat (104667) 125000))⟩,
    ⟨236, true, ((mkRat (57023) 500000))⟩,
    ⟨368, true, ((mkRat (55267) 500000))⟩,
    ⟨16, true, ((mkRat (104773) 1000000))⟩,
    ⟨46, true, ((mkRat (112959) 500000))⟩,
    ⟨146, true, ((mkRat (15323) 100000))⟩,
    ⟨478, true, ((mkRat (309417) 1000000))⟩,
    ⟨789, true, ((mkRat (121619) 1000000))⟩,
    ⟨29, false, ((mkRat (401593) 500000))⟩,
    ⟨18, false, ((mkRat (11767) 15625))⟩,
    ⟨69, true, ((mkRat (58861) 500000))⟩,
    ⟨28, true, ((mkRat (89067) 500000))⟩,
    ⟨78, false, ((mkRat (578043) 1000000))⟩,
    ⟨169, true, ((mkRat (68089) 500000))⟩,
    ⟨269, true, ((mkRat (115647) 1000000))⟩,
    ⟨168, true, ((mkRat (60587) 500000))⟩,
    ⟨268, true, ((mkRat (130761) 1000000))⟩,
    ⟨348, true, ((mkRat (134279) 1000000))⟩,
    ⟨269, true, ((mkRat (118999) 1000000))⟩,
    ⟨349, true, ((mkRat (134427) 1000000))⟩,
    ⟨137, true, ((mkRat (574241) 1000000))⟩,
    ⟨18, true, ((mkRat (318947) 1000000))⟩,
    ⟨123, true, ((mkRat (150023) 500000))⟩,
    ⟨124, true, ((mkRat (33923) 100000))⟩,
    ⟨367, true, ((mkRat (32593) 100000))⟩,
    ⟨379, true, ((mkRat (307619) 1000000))⟩,
    ⟨17, true, ((mkRat (370319) 1000000))⟩,
    ⟨16, true, ((mkRat (55447) 500000))⟩,
    ⟨26, true, ((mkRat (18649) 200000))⟩,
    ⟨38, true, ((mkRat (230751) 1000000))⟩,
    ⟨348, true, ((mkRat (138643) 1000000))⟩,
    ⟨234, true, ((mkRat (269111) 1000000))⟩,
    ⟨346, true, ((mkRat (202803) 1000000))⟩,
    ⟨49, true, ((mkRat (46177) 200000))⟩,
    ⟨349, true, ((mkRat (34949) 250000))⟩,
    ⟨789, true, ((mkRat (31891) 250000))⟩,
    ⟨36, true, ((mkRat (171801) 1000000))⟩,
    ⟨127, true, ((mkRat (117813) 200000))⟩,
    ⟨167, true, ((mkRat (129789) 500000))⟩,
    ⟨267, true, ((mkRat (113219) 500000))⟩,
    ⟨678, true, ((mkRat (70717) 500000))⟩,
    ⟨138, true, ((mkRat (1239) 8000))⟩,
    ⟨249, true, ((mkRat (33081) 250000))⟩,
    ⟨178, true, ((mkRat (248969) 1000000))⟩,
    ⟨79, true, ((mkRat (11701) 50000))⟩,
    ⟨279, true, ((mkRat (14863) 62500))⟩,
    ⟨18, true, ((mkRat (81267) 250000))⟩,
    ⟨24, true, ((mkRat (412163) 1000000))⟩,
    ⟨27, true, ((mkRat (412683) 1000000))⟩,
    ⟨78, true, ((mkRat (163717) 500000))⟩,
    ⟨367, true, ((mkRat (43121) 125000))⟩,
    ⟨379, true, ((mkRat (78391) 250000))⟩,
    ⟨13, true, ((mkRat (412163) 1000000))⟩,
    ⟨236, true, ((mkRat (14821) 125000))⟩,
    ⟨368, true, ((mkRat (113409) 1000000))⟩,
    ⟨46, true, ((mkRat (5863) 25000))⟩,
    ⟨146, true, ((mkRat (155419) 1000000))⟩,
    ⟨478, true, ((mkRat (161957) 500000))⟩,
    ⟨789, true, ((mkRat (136537) 1000000))⟩,
    ⟨16, true, ((mkRat (111879) 1000000))⟩,
    ⟨26, true, ((mkRat (19011) 200000))⟩,
    ⟨18, false, ((mkRat (752991) 1000000))⟩,
    ⟨69, true, ((mkRat (60203) 500000))⟩,
    ⟨29, false, ((mkRat (800877) 1000000))⟩,
    ⟨28, true, ((mkRat (36931) 200000))⟩,
    ⟨38, true, ((mkRat (234701) 1000000))⟩,
    ⟨78, false, ((mkRat (565723) 1000000))⟩,
    ⟨168, true, ((mkRat (128793) 1000000))⟩,
    ⟨49, true, ((mkRat (47149) 200000))⟩,
    ⟨129, true, ((mkRat (45663) 125000))⟩,
    ⟨269, true, ((mkRat (14881) 125000))⟩,
    ⟨279, false, ((mkRat (314387) 500000))⟩,
    ⟨128, true, ((mkRat (44693) 125000))⟩,
    ⟨268, true, ((mkRat (17019) 125000))⟩,
    ⟨129, true, ((mkRat (382749) 1000000))⟩,
    ⟨169, true, ((mkRat (156363) 1000000))⟩,
    ⟨269, true, ((mkRat (6083) 50000))⟩,
    ⟨18, true, ((mkRat (41709) 125000))⟩,
    ⟨27, true, ((mkRat (414493) 1000000))⟩,
    ⟨123, true, ((mkRat (38071) 125000))⟩,
    ⟨124, true, ((mkRat (341419) 1000000))⟩,
    ⟨367, true, ((mkRat (347843) 1000000))⟩,
    ⟨379, true, ((mkRat (322537) 1000000))⟩,
    ⟨17, true, ((mkRat (74603) 200000))⟩,
    ⟨16, true, ((mkRat (116173) 1000000))⟩,
    ⟨26, true, ((mkRat (49247) 500000))⟩,
    ⟨348, true, ((mkRat (70363) 500000))⟩,
    ⟨234, true, ((mkRat (272603) 1000000))⟩,
    ⟨346, true, ((mkRat (26451) 125000))⟩,
    ⟨349, true, ((mkRat (141151) 1000000))⟩,
    ⟨789, true, ((mkRat (139761) 1000000))⟩,
    ⟨36, true, ((mkRat (34707) 200000))⟩,
    ⟨127, true, ((mkRat (29701) 50000))⟩,
    ⟨167, true, ((mkRat (4139) 15625))⟩,
    ⟨267, true, ((mkRat (45669) 200000))⟩,
    ⟨678, true, ((mkRat (37111) 250000))⟩,
    ⟨138, true, ((mkRat (79113) 500000))⟩,
    ⟨249, true, ((mkRat (134459) 1000000))⟩,
    ⟨178, true, ((mkRat (263093) 1000000))⟩,
    ⟨79, true, ((mkRat (29579) 125000))⟩,
    ⟨279, true, ((mkRat (123827) 500000))⟩,
    ⟨24, true, ((mkRat (213007) 500000))⟩,
    ⟨27, true, ((mkRat (419839) 1000000))⟩,
    ⟨78, true, ((mkRat (83611) 250000))⟩,
    ⟨367, true, ((mkRat (354853) 1000000))⟩,
    ⟨379, true, ((mkRat (325761) 1000000))⟩,
    ⟨13, true, ((mkRat (213007) 500000))⟩,
    ⟨236, true, ((mkRat (11913) 100000))⟩,
    ⟨368, true, ((mkRat (4581) 40000))⟩,
    ⟨16, true, ((mkRat (58627) 500000))⟩,
    ⟨46, true, ((mkRat (23591) 100000))⟩,
    ⟨146, true, ((mkRat (155773) 1000000))⟩,
    ⟨478, true, ((mkRat (82313) 250000))⟩,
    ⟨789, true, ((mkRat (143691) 1000000))⟩,
    ⟨26, true, ((mkRat (99373) 1000000))⟩,
    ⟨18, false, ((mkRat (188233) 250000))⟩,
    ⟨69, true, ((mkRat (60781) 500000))⟩,
    ⟨29, false, ((mkRat (400003) 500000))⟩,
    ⟨28, true, ((mkRat (94161) 500000))⟩,
    ⟨38, true, ((mkRat (236587) 1000000))⟩,
    ⟨78, false, ((mkRat (140843) 250000))⟩,
    ⟨49, true, ((mkRat (236971) 1000000))⟩,
    ⟨279, false, ((mkRat (313633) 500000))⟩,
    ⟨128, true, ((mkRat (364233) 1000000))⟩,
    ⟨168, true, ((mkRat (131181) 1000000))⟩,
    ⟨268, true, ((mkRat (27453) 200000))⟩,
    ⟨129, true, ((mkRat (193059) 500000))⟩,
    ⟨169, true, ((mkRat (159049) 1000000))⟩,
    ⟨269, true, ((mkRat (2443) 20000))⟩,
    ⟨18, true, ((mkRat (68287) 200000))⟩,
    ⟨27, true, ((mkRat (210359) 500000))⟩,
    ⟨123, true, ((mkRat (30513) 100000))⟩,
    ⟨124, true, ((mkRat (341773) 1000000))⟩,
    ⟨367, true, ((mkRat (355969) 1000000))⟩,
    ⟨379, true, ((mkRat (329691) 1000000))⟩,
    ⟨478, true, ((mkRat (329691) 1000000))⟩,
    ⟨17, true, ((mkRat (383243) 1000000))⟩,
    ⟨16, true, ((mkRat (119627) 1000000))⟩,
    ⟨26, true, ((mkRat (50269) 500000))⟩,
    ⟨348, true, ((mkRat (28281) 200000))⟩,
    ⟨234, true, ((mkRat (273037) 1000000))⟩,
    ⟨346, true, ((mkRat (107437) 500000))⟩,
    ⟨349, true, ((mkRat (70769) 500000))⟩,
    ⟨789, true, ((mkRat (145133) 1000000))⟩,
    ⟨36, true, ((mkRat (173871) 1000000))⟩,
    ⟨127, true, ((mkRat (594697) 1000000))⟩,
    ⟨167, true, ((mkRat (267579) 1000000))⟩,
    ⟨267, true, ((mkRat (228583) 1000000))⟩,
    ⟨678, true, ((mkRat (15111) 100000))⟩,
    ⟨138, true, ((mkRat (79603) 500000))⟩,
    ⟨249, true, ((mkRat (843) 6250))⟩,
    ⟨178, true, ((mkRat (272671) 1000000))⟩,
    ⟨79, true, ((mkRat (47917) 200000))⟩,
    ⟨279, true, ((mkRat (251663) 1000000))⟩,
    ⟨18, true, ((mkRat (5372) 15625))⟩,
    ⟨24, true, ((mkRat (53681) 125000))⟩,
    ⟨27, true, ((mkRat (422121) 1000000))⟩,
    ⟨78, true, ((mkRat (33711) 100000))⟩,
    ⟨478, false, ((mkRat (573009) 1000000))⟩,
    ⟨379, false, ((mkRat (143219) 250000))⟩,
    ⟨367, true, ((mkRat (71727) 200000))⟩,
    ⟨379, true, ((mkRat (331133) 1000000))⟩,
    ⟨13, true, ((mkRat (53681) 125000))⟩,
    ⟨236, true, ((mkRat (119201) 1000000))⟩,
    ⟨368, true, ((mkRat (114923) 1000000))⟩,
    ⟨46, true, ((mkRat (11809) 50000))⟩,
    ⟨146, true, ((mkRat (77921) 500000))⟩,
    ⟨478, true, ((mkRat (165641) 500000))⟩,
    ⟨789, true, ((mkRat (146933) 1000000))⟩,
    ⟨16, true, ((mkRat (120019) 1000000))⟩,
    ⟨26, true, ((mkRat (10077) 100000))⟩,
    ⟨18, false, ((mkRat (188223) 250000))⟩,
    ⟨69, true, ((mkRat (763) 6250))⟩,
    ⟨29, false, ((mkRat (199913) 250000))⟩,
    ⟨28, true, ((mkRat (11837) 62500))⟩,
    ⟨38, true, ((mkRat (237201) 1000000))⟩,
    ⟨78, false, ((mkRat (281303) 500000))⟩,
    ⟨49, true, ((mkRat (118661) 500000))⟩,
    ⟨279, false, ((mkRat (156709) 250000))⟩,
    ⟨128, true, ((mkRat (73057) 200000))⟩,
    ⟨168, true, ((mkRat (132063) 1000000))⟩,
    ⟨268, true, ((mkRat (34359) 250000))⟩,
    ⟨129, true, ((mkRat (193319) 500000))⟩,
    ⟨169, true, ((mkRat (80077) 500000))⟩,
    ⟨269, true, ((mkRat (122217) 1000000))⟩,
    ⟨18, true, ((mkRat (172541) 500000))⟩,
    ⟨27, true, ((mkRat (422353) 1000000))⟩,
    ⟨123, true, ((mkRat (305201) 1000000))⟩,
    ⟨124, true, ((mkRat (170921) 500000))⟩,
    ⟨367, true, ((mkRat (359033) 1000000))⟩,
    ⟨379, true, ((mkRat (332933) 1000000))⟩,
    ⟨478, true, ((mkRat (332933) 1000000))⟩,
    ⟨17, true, ((mkRat (192889) 500000))⟩,
    ⟨16, true, ((mkRat (30203) 250000))⟩,
    ⟨26, true, ((mkRat (50561) 500000))⟩,
    ⟨348, true, ((mkRat (141613) 1000000))⟩,
    ⟨234, true, ((mkRat (68273) 250000))⟩,
    ⟨346, true, ((mkRat (43221) 200000))⟩,
    ⟨349, true, ((mkRat (70827) 500000))⟩,
    ⟨789, true, ((mkRat (73799) 500000))⟩,
    ⟨36, true, ((mkRat (173953) 1000000))⟩,
    ⟨127, true, ((mkRat (1487) 2500))⟩,
    ⟨167, true, ((mkRat (268461) 1000000))⟩,
    ⟨267, true, ((mkRat (228613) 1000000))⟩,
    ⟨678, true, ((mkRat (2377) 15625))⟩,
    ⟨138, true, ((mkRat (9963) 62500))⟩,
    ⟨249, true, ((mkRat (6749) 50000))⟩,
    ⟨178, true, ((mkRat (138097) 500000))⟩,
    ⟨79, true, ((mkRat (60131) 250000))⟩,
    ⟨279, true, ((mkRat (253391) 1000000))⟩,
    ⟨18, true, ((mkRat (2767) 8000))⟩,
    ⟨24, true, ((mkRat (215151) 500000))⟩,
    ⟨27, true, ((mkRat (84547) 200000))⟩,
    ⟨78, true, ((mkRat (21133) 62500))⟩,
    ⟨478, false, ((mkRat (572801) 1000000))⟩,
    ⟨379, false, ((mkRat (14319) 25000))⟩,
    ⟨367, true, ((mkRat (360051) 1000000))⟩,
    ⟨379, true, ((mkRat (166799) 500000))⟩,
    ⟨478, true, ((mkRat (166799) 500000))⟩,
    ⟨13, true, ((mkRat (215151) 500000))⟩,
    ⟨236, true, ((mkRat (119211) 1000000))⟩,
    ⟨368, true, ((mkRat (115039) 1000000))⟩,
    ⟨46, true, ((mkRat (47249) 200000))⟩,
    ⟨146, true, ((mkRat (77929) 500000))⟩,
    ⟨789, true, ((mkRat (148313) 1000000))⟩,
    ⟨16, true, ((mkRat (120943) 1000000))⟩,
    ⟨26, true, ((mkRat (20237) 200000))⟩,
    ⟨18, false, ((mkRat (376439) 500000))⟩,
    ⟨69, true, ((mkRat (122249) 1000000))⟩,
    ⟨29, false, ((mkRat (799499) 1000000))⟩,
    ⟨28, true, ((mkRat (189683) 1000000))⟩,
    ⟨38, true, ((mkRat (23739) 100000))⟩,
    ⟨78, false, ((mkRat (562371) 1000000))⟩,
    ⟨49, true, ((mkRat (237427) 1000000))⟩,
    ⟨168, true, ((mkRat (132393) 1000000))⟩,
    ⟨268, true, ((mkRat (68731) 500000))⟩,
    ⟨169, true, ((mkRat (2007) 12500))⟩,
    ⟨269, true, ((mkRat (30559) 250000))⟩,
    ⟨18, true, ((mkRat (10823) 31250))⟩,
    ⟨27, true, ((mkRat (211399) 500000))⟩,
    ⟨123, true, ((mkRat (305211) 1000000))⟩,
    ⟨124, true, ((mkRat (170929) 500000))⟩,
    ⟨367, true, ((mkRat (360167) 1000000))⟩,
    ⟨379, true, ((mkRat (334313) 1000000))⟩,
    ⟨17, true, ((mkRat (386409) 1000000))⟩,
    ⟨16, true, ((mkRat (60587) 500000))⟩,
    ⟨26, true, ((mkRat (50643) 500000))⟩,
    ⟨348, true, ((mkRat (35419) 250000))⟩,
    ⟨234, true, ((mkRat (2731) 10000))⟩,
    ⟨346, true, ((mkRat (216561) 1000000))⟩,
    ⟨349, true, ((mkRat (17711) 125000))⟩,
    ⟨789, true, ((mkRat (74289) 500000))⟩,
    ⟨36, true, ((mkRat (174037) 1000000))⟩,
    ⟨127, true, ((mkRat (594819) 1000000))⟩,
    ⟨167, true, ((mkRat (268727) 1000000))⟩,
    ⟨267, true, ((mkRat (228617) 1000000))⟩,
    ⟨678, true, ((mkRat (2383) 15625))⟩,
    ⟨249, true, ((mkRat (135007) 1000000))⟩,
    ⟨79, true, ((mkRat (120419) 500000))⟩,
    ⟨279, true, ((mkRat (50823) 200000))⟩,
    ⟨18, true, ((mkRat (346567) 1000000))⟩,
    ⟨24, true, ((mkRat (430531) 1000000))⟩,
    ⟨27, true, ((mkRat (422903) 1000000))⟩,
    ⟨78, true, ((mkRat (21157) 62500))⟩,
    ⟨478, false, ((mkRat (286369) 500000))⟩,
    ⟨379, false, ((mkRat (286363) 500000))⟩,
    ⟨367, true, ((mkRat (360551) 1000000))⟩,
    ⟨379, true, ((mkRat (167289) 500000))⟩,
    ⟨478, true, ((mkRat (167289) 500000))⟩,
    ⟨13, true, ((mkRat (430531) 1000000))⟩,
    ⟨236, true, ((mkRat (119213) 1000000))⟩,
    ⟨368, true, ((mkRat (4603) 40000))⟩,
    ⟨46, true, ((mkRat (236313) 1000000))⟩,
    ⟨146, true, ((mkRat (1247) 8000))⟩,
    ⟨789, true, ((mkRat (148849) 1000000))⟩,
    ⟨16, true, ((mkRat (121213) 1000000))⟩,
    ⟨26, true, ((mkRat (12663) 125000))⟩,
    ⟨69, true, ((mkRat (122307) 1000000))⟩,
    ⟨29, false, ((mkRat (159887) 200000))⟩,
    ⟨28, true, ((mkRat (37953) 200000))⟩,
    ⟨38, true, ((mkRat (237447) 1000000))⟩,
    ⟨78, false, ((mkRat (5623) 10000))⟩,
    ⟨49, true, ((mkRat (237457) 1000000))⟩,
    ⟨168, true, ((mkRat (26501) 200000))⟩,
    ⟨268, true, ((mkRat (137469) 1000000))⟩,
    ⟨169, true, ((mkRat (80349) 500000))⟩,
    ⟨269, true, ((mkRat (122241) 1000000))⟩,
    ⟨18, true, ((mkRat (173359) 500000))⟩,
    ⟨27, true, ((mkRat (422921) 1000000))⟩,
    ⟨123, true, ((mkRat (305213) 1000000))⟩,
    ⟨124, true, ((mkRat (547) 1600))⟩,
    ⟨367, true, ((mkRat (360587) 1000000))⟩,
    ⟨379, true, ((mkRat (334849) 1000000))⟩,
    ⟨17, true, ((mkRat (193289) 500000))⟩,
    ⟨16, true, ((mkRat (121281) 1000000))⟩,
    ⟨26, true, ((mkRat (101333) 1000000))⟩,
    ⟨348, true, ((mkRat (28339) 200000))⟩,
    ⟨234, true, ((mkRat (273101) 1000000))⟩,
    ⟨346, true, ((mkRat (216729) 1000000))⟩,
    ⟨349, true, ((mkRat (141699) 1000000))⟩,
    ⟨789, true, ((mkRat (2979) 20000))⟩,
    ⟨36, true, ((mkRat (17407) 100000))⟩,
    ⟨127, true, ((mkRat (594833) 1000000))⟩,
    ⟨167, true, ((mkRat (134407) 500000))⟩,
    ⟨267, true, ((mkRat (114309) 500000))⟩,
    ⟨678, true, ((mkRat (30531) 200000))⟩,
    ⟨249, true, ((mkRat (16877) 125000))⟩,
    ⟨79, true, ((mkRat (48189) 200000))⟩,
    ⟨279, true, ((mkRat (254401) 1000000))⟩,
    ⟨18, true, ((mkRat (173393) 500000))⟩,
    ⟨24, true, ((mkRat (215323) 500000))⟩,
    ⟨27, true, ((mkRat (422951) 1000000))⟩,
    ⟨78, true, ((mkRat (67731) 200000))⟩,
    ⟨478, false, ((mkRat (572719) 1000000))⟩,
    ⟨379, false, ((mkRat (114543) 200000))⟩,
    ⟨367, true, ((mkRat (36073) 100000))⟩,
    ⟨379, true, ((mkRat (6699) 20000))⟩,
    ⟨478, true, ((mkRat (6699) 20000))⟩,
    ⟨13, true, ((mkRat (215323) 500000))⟩,
    ⟨368, true, ((mkRat (115087) 1000000))⟩,
    ⟨46, true, ((mkRat (236339) 1000000))⟩,
    ⟨146, true, ((mkRat (77941) 500000))⟩,
    ⟨789, true, ((mkRat (149051) 1000000))⟩,
    ⟨16, true, ((mkRat (30323) 250000))⟩,
    ⟨26, true, ((mkRat (50669) 500000))⟩,
    ⟨69, true, ((mkRat (4893) 40000))⟩,
    ⟨29, false, ((mkRat (79941) 100000))⟩,
    ⟨28, true, ((mkRat (94897) 500000))⟩,
    ⟨38, true, ((mkRat (29683) 125000))⟩,
    ⟨78, false, ((mkRat (281139) 500000))⟩,
    ⟨49, true, ((mkRat (237467) 1000000))⟩,
    ⟨168, true, ((mkRat (66271) 500000))⟩,
    ⟨268, true, ((mkRat (13747) 100000))⟩,
    ⟨169, true, ((mkRat (20093) 125000))⟩,
    ⟨269, true, ((mkRat (122243) 1000000))⟩,
    ⟨18, true, ((mkRat (173417) 500000))⟩,
    ⟨27, true, ((mkRat (105739) 250000))⟩,
    ⟨124, true, ((mkRat (170941) 500000))⟩,
    ⟨367, true, ((mkRat (180371) 500000))⟩,
    ⟨379, true, ((mkRat (335051) 1000000))⟩,
    ⟨17, true, ((mkRat (386663) 1000000))⟩,
    ⟨16, true, ((mkRat (121319) 1000000))⟩,
    ⟨26, true, ((mkRat (101347) 1000000))⟩,
    ⟨348, true, ((mkRat (141701) 1000000))⟩,
    ⟨346, true, ((mkRat (27099) 125000))⟩,
    ⟨349, true, ((mkRat (70851) 500000))⟩,
    ⟨789, true, ((mkRat (149089) 1000000))⟩,
    ⟨36, true, ((mkRat (174081) 1000000))⟩,
    ⟨127, true, ((mkRat (594839) 1000000))⟩,
    ⟨167, true, ((mkRat (134423) 500000))⟩,
    ⟨678, true, ((mkRat (152709) 1000000))⟩,
    ⟨249, true, ((mkRat (135019) 1000000))⟩,
    ⟨79, true, ((mkRat (24099) 100000))⟩,
    ⟨279, true, ((mkRat (254509) 1000000))⟩,
    ⟨18, true, ((mkRat (346861) 1000000))⟩,
    ⟨24, true, ((mkRat (215343) 500000))⟩,
    ⟨27, true, ((mkRat (84593) 200000))⟩,
    ⟨78, true, ((mkRat (338709) 1000000))⟩,
    ⟨478, false, ((mkRat (572713) 1000000))⟩,
    ⟨379, false, ((mkRat (71589) 125000))⟩,
    ⟨367, true, ((mkRat (90199) 250000))⟩,
    ⟨379, true, ((mkRat (335089) 1000000))⟩,
    ⟨478, true, ((mkRat (335089) 1000000))⟩,
    ⟨13, true, ((mkRat (215343) 500000))⟩,
    ⟨368, true, ((mkRat (11509) 100000))⟩,
    ⟨46, true, ((mkRat (59087) 250000))⟩,
    ⟨146, true, ((mkRat (38971) 250000))⟩,
    ⟨789, true, ((mkRat (149127) 1000000))⟩,
    ⟨16, true, ((mkRat (121323) 1000000))⟩,
    ⟨26, true, ((mkRat (101349) 1000000))⟩,
    ⟨69, true, ((mkRat (30583) 250000))⟩,
    ⟨29, false, ((mkRat (3997) 5000))⟩,
    ⟨28, true, ((mkRat (47451) 250000))⟩,
    ⟨38, true, ((mkRat (237469) 1000000))⟩,
    ⟨78, false, ((mkRat (562271) 1000000))⟩,
    ⟨49, true, ((mkRat (23747) 100000))⟩,
    ⟨168, true, ((mkRat (26511) 200000))⟩,
    ⟨169, true, ((mkRat (160761) 1000000))⟩,
    ⟨18, true, ((mkRat (173439) 500000))⟩,
    ⟨27, true, ((mkRat (422967) 1000000))⟩,
    ⟨367, true, ((mkRat (360799) 1000000))⟩,
    ⟨379, true, ((mkRat (335127) 1000000))⟩,
    ⟨17, true, ((mkRat (96673) 250000))⟩,
    ⟨16, true, ((mkRat (30333) 250000))⟩,
    ⟨26, true, ((mkRat (12669) 125000))⟩,
    ⟨348, true, ((mkRat (70851) 500000))⟩,
    ⟨346, true, ((mkRat (43363) 200000))⟩,
    ⟨349, true, ((mkRat (141703) 1000000))⟩,
    ⟨789, true, ((mkRat (149141) 1000000))⟩,
    ⟨36, true, ((mkRat (43521) 250000))⟩,
    ⟨167, true, ((mkRat (268857) 1000000))⟩,
    ⟨678, true, ((mkRat (152729) 1000000))⟩,
    ⟨79, true, ((mkRat (120503) 500000))⟩,
    ⟨18, true, ((mkRat (346887) 1000000))⟩,
    ⟨24, true, ((mkRat (4307) 10000))⟩,
    ⟨27, true, ((mkRat (42297) 100000))⟩,
    ⟨78, true, ((mkRat (338729) 1000000))⟩,
    ⟨478, false, ((mkRat (71589) 125000))⟩,
    ⟨379, false, ((mkRat (572711) 1000000))⟩,
    ⟨367, true, ((mkRat (360819) 1000000))⟩,
    ⟨379, true, ((mkRat (335141) 1000000))⟩,
    ⟨478, true, ((mkRat (335141) 1000000))⟩,
    ⟨13, true, ((mkRat (4307) 10000))⟩,
    ⟨368, true, ((mkRat (115091) 1000000))⟩,
    ⟨46, true, ((mkRat (236351) 1000000))⟩,
    ⟨146, true, ((mkRat (31177) 200000))⟩,
    ⟨38, false, ((mkRat (479637) 1000000))⟩,
    ⟨789, true, ((mkRat (29831) 200000))⟩,
    ⟨16, true, ((mkRat (60667) 500000))⟩,
    ⟨26, true, ((mkRat (101353) 1000000))⟩,
    ⟨28, true, ((mkRat (189807) 1000000))⟩,
    ⟨38, true, ((mkRat (23747) 100000))⟩,
    ⟨78, false, ((mkRat (56227) 100000))⟩,
    ⟨168, true, ((mkRat (1657) 12500))⟩,
    ⟨18, true, ((mkRat (173447) 500000))⟩,
    ⟨27, true, ((mkRat (422971) 1000000))⟩,
    ⟨124, true, ((mkRat (68377) 200000))⟩,
    ⟨367, true, ((mkRat (18041) 50000))⟩,
    ⟨379, true, ((mkRat (67031) 200000))⟩,
    ⟨17, true, ((mkRat (386703) 1000000))⟩,
    ⟨16, true, ((mkRat (121337) 1000000))⟩,
    ⟨26, true, ((mkRat (50677) 500000))⟩,
    ⟨348, true, ((mkRat (141703) 1000000))⟩,
    ⟨346, true, ((mkRat (216823) 1000000))⟩,
    ⟨789, true, ((mkRat (149161) 1000000))⟩,
    ⟨36, true, ((mkRat (34817) 200000))⟩,
    ⟨678, true, ((mkRat (4773) 31250))⟩,
    ⟨18, true, ((mkRat (346897) 1000000))⟩,
    ⟨24, true, ((mkRat (86141) 200000))⟩,
    ⟨27, true, ((mkRat (105743) 250000))⟩,
    ⟨48, true, ((mkRat (610239) 1000000))⟩,
    ⟨78, true, ((mkRat (21171) 62500))⟩,
    ⟨367, true, ((mkRat (360827) 1000000))⟩,
    ⟨379, true, ((mkRat (335161) 1000000))⟩,
    ⟨478, true, ((mkRat (335161) 1000000))⟩,
    ⟨13, true, ((mkRat (86141) 200000))⟩,
    ⟨467, true, ((mkRat (389317) 1000000))⟩,
    ⟨16, true, ((mkRat (60669) 500000))⟩]
theorem mmpm_node_rpmmppStage0Records_eq : mmpm_node_rpmmppStage0Records = mmpm_node_rpmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmmppStage0Area0_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area1_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area2_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area3_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area4_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area5_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area6_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area7_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area8_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area9_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area10_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area11_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area12_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area13_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area14_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area15_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area16_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area17_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area18_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area19_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area20_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area21_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area22_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area23_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area24_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area25_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area26_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area27_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (324,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area28_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (336,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area29_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (348,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area30_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (360,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area31_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (372,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area32_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (384,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area33_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (396,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area34_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (408,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area35_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (420,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area36_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (432,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area37_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (444,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area38_checked :
    mmpm_node_rpmmppStage0.area.checkSlice .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records (456,10) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Area_checked :
    mmpm_node_rpmmppStage0.area.check .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 10)] mmpm_node_rpmmppStage0Records_eq (by decide +kernel) mmpm_node_rpmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmppStage0Area0_checked, mmpm_node_rpmmppStage0Area1_checked, mmpm_node_rpmmppStage0Area2_checked, mmpm_node_rpmmppStage0Area3_checked, mmpm_node_rpmmppStage0Area4_checked, mmpm_node_rpmmppStage0Area5_checked, mmpm_node_rpmmppStage0Area6_checked, mmpm_node_rpmmppStage0Area7_checked, mmpm_node_rpmmppStage0Area8_checked, mmpm_node_rpmmppStage0Area9_checked, mmpm_node_rpmmppStage0Area10_checked, mmpm_node_rpmmppStage0Area11_checked, mmpm_node_rpmmppStage0Area12_checked, mmpm_node_rpmmppStage0Area13_checked, mmpm_node_rpmmppStage0Area14_checked, mmpm_node_rpmmppStage0Area15_checked, mmpm_node_rpmmppStage0Area16_checked, mmpm_node_rpmmppStage0Area17_checked, mmpm_node_rpmmppStage0Area18_checked, mmpm_node_rpmmppStage0Area19_checked, mmpm_node_rpmmppStage0Area20_checked, mmpm_node_rpmmppStage0Area21_checked, mmpm_node_rpmmppStage0Area22_checked, mmpm_node_rpmmppStage0Area23_checked, mmpm_node_rpmmppStage0Area24_checked, mmpm_node_rpmmppStage0Area25_checked, mmpm_node_rpmmppStage0Area26_checked, mmpm_node_rpmmppStage0Area27_checked, mmpm_node_rpmmppStage0Area28_checked, mmpm_node_rpmmppStage0Area29_checked, mmpm_node_rpmmppStage0Area30_checked, mmpm_node_rpmmppStage0Area31_checked, mmpm_node_rpmmppStage0Area32_checked, mmpm_node_rpmmppStage0Area33_checked, mmpm_node_rpmmppStage0Area34_checked, mmpm_node_rpmmppStage0Area35_checked, mmpm_node_rpmmppStage0Area36_checked, mmpm_node_rpmmppStage0Area37_checked, mmpm_node_rpmmppStage0Area38_checked]

theorem mmpm_node_rpmmppStage0Factors0_checked :
    (listSlice mmpm_node_rpmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Factors1_checked :
    (listSlice mmpm_node_rpmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Factors2_checked :
    (listSlice mmpm_node_rpmmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Factors3_checked :
    (listSlice mmpm_node_rpmmppStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Factors_checked : mmpm_node_rpmmppStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmppStage0Factors0_checked, mmpm_node_rpmmppStage0Factors1_checked, mmpm_node_rpmmppStage0Factors2_checked, mmpm_node_rpmmppStage0Factors3_checked]

def mmpm_node_rpmmppStage0CutData1 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rpmmppStage0CutBox1 : Box := [((mkRat (86141) 200000), (mkRat (104667) 125000)), ((mkRat (86141) 200000), (mkRat (104667) 125000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmmppStage0Cut1_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0CutData1 = some mmpm_node_rpmmppStage0CutBox1 := by
  decide +kernel

def mmpm_node_rpmmppStage0CutData2 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rpmmppStage0CutBox2 : Box := [((mkRat (86141) 200000), (mkRat (5079) 6250)), ((mkRat (86141) 200000), (mkRat (104667) 125000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmmppStage0Cut2_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0CutBox1 mmpm_node_rpmmppStage0CutData2 = some mmpm_node_rpmmppStage0CutBox2 := by
  decide +kernel

def mmpm_node_rpmmppStage0CutData3 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rpmmppStage0CutBox3 : Box := [((mkRat (86141) 200000), (mkRat (350433) 500000)), ((mkRat (86141) 200000), (mkRat (104667) 125000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (14961) 25000)), ((mkRat (121043) 1000000), (mkRat (140761) 250000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmmppStage0Cut3_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0CutBox2 mmpm_node_rpmmppStage0CutData3 = some mmpm_node_rpmmppStage0CutBox3 := by
  decide +kernel

def mmpm_node_rpmmppStage0CutData4 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rpmmppStage0CutBox4 : Box := [((mkRat (86141) 200000), (mkRat (350433) 500000)), ((mkRat (86141) 200000), (mkRat (104667) 125000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (277) 1600), (mkRat (14961) 25000)), ((mkRat (121043) 1000000), (mkRat (140761) 250000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (641761) 1000000), (mkRat (448253) 500000)), ((mkRat (18273) 50000), (mkRat (155741) 250000)), ((mkRat (36229) 100000), (mkRat (627003) 1000000)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmmppStage0Cut4_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0CutBox3 mmpm_node_rpmmppStage0CutData4 = some mmpm_node_rpmmppStage0CutBox4 := by
  decide +kernel

def mmpm_node_rpmmppStage0CutData5 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rpmmppStage0CutBox5 : Box := [((mkRat (86141) 200000), (mkRat (350433) 500000)), ((mkRat (86141) 200000), (mkRat (104667) 125000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (19993) 100000), (mkRat (14961) 25000)), ((mkRat (185237) 1000000), (mkRat (140761) 250000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (641761) 1000000), (mkRat (448253) 500000)), ((mkRat (18273) 50000), (mkRat (155741) 250000)), ((mkRat (372263) 1000000), (mkRat (627003) 1000000)), ((mkRat (318941) 500000), (mkRat (895381) 1000000))]
theorem mmpm_node_rpmmppStage0Cut5_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0CutBox4 mmpm_node_rpmmppStage0CutData5 = some mmpm_node_rpmmppStage0CutBox5 := by
  decide +kernel

def mmpm_node_rpmmppStage0CutData6 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rpmmppStage0CutBox6 : Box := [((mkRat (86141) 200000), (mkRat (350433) 500000)), ((mkRat (86141) 200000), (mkRat (104667) 125000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (128969) 500000), (mkRat (14961) 25000)), ((mkRat (38873) 200000), (mkRat (102317) 200000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (650829) 1000000), (mkRat (448253) 500000)), ((mkRat (18273) 50000), (mkRat (155741) 250000)), ((mkRat (372263) 1000000), (mkRat (627003) 1000000)), ((mkRat (8647) 12500), (mkRat (895381) 1000000))]
theorem mmpm_node_rpmmppStage0Cut6_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0CutBox5 mmpm_node_rpmmppStage0CutData6 = some mmpm_node_rpmmppStage0CutBox6 := by
  decide +kernel

def mmpm_node_rpmmppStage0CutData7 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rpmmppStage0CutBox7 : Box := [((mkRat (86141) 200000), (mkRat (350433) 500000)), ((mkRat (86141) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (128969) 500000), (mkRat (14961) 25000)), ((mkRat (38873) 200000), (mkRat (102317) 200000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (661587) 1000000), (mkRat (448253) 500000)), ((mkRat (18273) 50000), (mkRat (155741) 250000)), ((mkRat (372263) 1000000), (mkRat (627003) 1000000)), ((mkRat (8647) 12500), (mkRat (895381) 1000000))]
theorem mmpm_node_rpmmppStage0Cut7_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0CutBox6 mmpm_node_rpmmppStage0CutData7 = some mmpm_node_rpmmppStage0CutBox7 := by
  decide +kernel

def mmpm_node_rpmmppStage0CutData8 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rpmmppStage0CutBox8 : Box := [((mkRat (86141) 200000), (mkRat (344293) 500000)), ((mkRat (86141) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (128969) 500000), (mkRat (58397) 100000)), ((mkRat (38873) 200000), (mkRat (102317) 200000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (661587) 1000000), (mkRat (448253) 500000)), ((mkRat (18273) 50000), (mkRat (155741) 250000)), ((mkRat (372263) 1000000), (mkRat (627003) 1000000)), ((mkRat (8647) 12500), (mkRat (895381) 1000000))]
theorem mmpm_node_rpmmppStage0Cut8_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0CutBox7 mmpm_node_rpmmppStage0CutData8 = some mmpm_node_rpmmppStage0CutBox8 := by
  decide +kernel

def mmpm_node_rpmmppStage0CutData9 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rpmmppStage0CutBox9 : Box := [((mkRat (86141) 200000), (mkRat (344293) 500000)), ((mkRat (86141) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (128969) 500000), (mkRat (58397) 100000)), ((mkRat (38873) 200000), (mkRat (102317) 200000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (42657) 62500), (mkRat (223193) 250000)), ((mkRat (201651) 500000), (mkRat (306781) 500000)), ((mkRat (372263) 1000000), (mkRat (306781) 500000)), ((mkRat (8647) 12500), (mkRat (895381) 1000000))]
theorem mmpm_node_rpmmppStage0Cut9_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0CutBox8 mmpm_node_rpmmppStage0CutData9 = some mmpm_node_rpmmppStage0CutBox9 := by
  decide +kernel

def mmpm_node_rpmmppStage0CutData10 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rpmmppStage0CutBox10 : Box := [((mkRat (86141) 200000), (mkRat (344293) 500000)), ((mkRat (86141) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (274317) 1000000), (mkRat (58397) 100000)), ((mkRat (22809) 100000), (mkRat (461511) 1000000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (42657) 62500), (mkRat (223193) 250000)), ((mkRat (201651) 500000), (mkRat (306781) 500000)), ((mkRat (201651) 500000), (mkRat (306781) 500000)), ((mkRat (8647) 12500), (mkRat (223193) 250000))]
theorem mmpm_node_rpmmppStage0Cut10_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0CutBox9 mmpm_node_rpmmppStage0CutData10 = some mmpm_node_rpmmppStage0CutBox10 := by
  decide +kernel

def mmpm_node_rpmmppStage0CutData11 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rpmmppStage0CutBox11 : Box := [((mkRat (86141) 200000), (mkRat (344293) 500000)), ((mkRat (86141) 200000), (mkRat (344293) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (274317) 1000000), (mkRat (30849) 62500)), ((mkRat (22809) 100000), (mkRat (461511) 1000000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (714963) 1000000), (mkRat (223193) 250000)), ((mkRat (201651) 500000), (mkRat (296953) 500000)), ((mkRat (201651) 500000), (mkRat (306781) 500000)), ((mkRat (181557) 250000), (mkRat (223193) 250000))]
theorem mmpm_node_rpmmppStage0Cut11_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0CutBox10 mmpm_node_rpmmppStage0CutData11 = some mmpm_node_rpmmppStage0CutBox11 := by
  decide +kernel

def mmpm_node_rpmmppStage0CutData12 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rpmmppStage0CutBox12 : Box := [((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (465563) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (199823) 1000000)), ((mkRat (135059) 1000000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (274317) 1000000), (mkRat (30849) 62500)), ((mkRat (22809) 100000), (mkRat (461511) 1000000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (714963) 1000000), (mkRat (223193) 250000)), ((mkRat (201651) 500000), (mkRat (296953) 500000)), ((mkRat (201651) 500000), (mkRat (306781) 500000)), ((mkRat (181557) 250000), (mkRat (223193) 250000))]
theorem mmpm_node_rpmmppStage0Cut12_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0CutBox11 mmpm_node_rpmmppStage0CutData12 = some mmpm_node_rpmmppStage0CutBox12 := by
  decide +kernel

def mmpm_node_rpmmppStage0CutData13 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rpmmppStage0CutBox13 : Box := [((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (465563) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (274317) 1000000), (mkRat (30849) 62500)), ((mkRat (22809) 100000), (mkRat (461511) 1000000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (714963) 1000000), (mkRat (223193) 250000)), ((mkRat (201651) 500000), (mkRat (296953) 500000)), ((mkRat (201651) 500000), (mkRat (306781) 500000)), ((mkRat (181557) 250000), (mkRat (223193) 250000))]
theorem mmpm_node_rpmmppStage0Cut13_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0CutBox12 mmpm_node_rpmmppStage0CutData13 = some mmpm_node_rpmmppStage0CutBox13 := by
  decide +kernel

def mmpm_node_rpmmppStage0CutData14 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 65).take 5
def mmpm_node_rpmmppStage0CutBox14 : Box := [((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (465563) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (274317) 1000000), (mkRat (30849) 62500)), ((mkRat (22809) 100000), (mkRat (461511) 1000000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (714963) 1000000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (296953) 500000)), ((mkRat (406409) 1000000), (mkRat (122501) 200000)), ((mkRat (181557) 250000), (mkRat (892479) 1000000))]
theorem mmpm_node_rpmmppStage0Cut14_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0CutBox13 mmpm_node_rpmmppStage0CutData14 = some mmpm_node_rpmmppStage0CutBox14 := by
  decide +kernel

def mmpm_node_rpmmppStage0CutData15 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 70).take 5
def mmpm_node_rpmmppStage0CutBox15 : Box := [((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (465563) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (306817) 1000000), (mkRat (237917) 500000)), ((mkRat (243919) 1000000), (mkRat (106831) 250000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (714963) 1000000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (296953) 500000)), ((mkRat (406409) 1000000), (mkRat (122501) 200000)), ((mkRat (750241) 1000000), (mkRat (892479) 1000000))]
theorem mmpm_node_rpmmppStage0Cut15_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0CutBox14 mmpm_node_rpmmppStage0CutData15 = some mmpm_node_rpmmppStage0CutBox15 := by
  decide +kernel

def mmpm_node_rpmmppStage0CutData16 : List Cut := (mmpm_node_rpmmppStage0.coordinate.updates.drop 75).take 4
def mmpm_node_rpmmppStage0CutBox16 : Box := [((mkRat (465563) 1000000), (mkRat (343603) 500000)), ((mkRat (465563) 1000000), (mkRat (343603) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (306817) 1000000), (mkRat (237917) 500000)), ((mkRat (243919) 1000000), (mkRat (106831) 250000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (719713) 1000000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (590707) 1000000)), ((mkRat (406409) 1000000), (mkRat (122501) 200000)), ((mkRat (750241) 1000000), (mkRat (892479) 1000000))]
theorem mmpm_node_rpmmppStage0Cut16_checked : fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0CutBox15 mmpm_node_rpmmppStage0CutData16 = some mmpm_node_rpmmppStage0CutBox16 := by
  decide +kernel

theorem mmpm_node_rpmmppStage0Cuts_checked :
    fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0.coordinate.updates = some mmpm_node_rpmmppStage0.coordinate.final := by
  let chunks := mmpm_node_rpmmppStage0CutData1 ++ (mmpm_node_rpmmppStage0CutData2 ++ (mmpm_node_rpmmppStage0CutData3 ++ (mmpm_node_rpmmppStage0CutData4 ++ (mmpm_node_rpmmppStage0CutData5 ++ (mmpm_node_rpmmppStage0CutData6 ++ (mmpm_node_rpmmppStage0CutData7 ++ (mmpm_node_rpmmppStage0CutData8 ++ (mmpm_node_rpmmppStage0CutData9 ++ (mmpm_node_rpmmppStage0CutData10 ++ (mmpm_node_rpmmppStage0CutData11 ++ (mmpm_node_rpmmppStage0CutData12 ++ (mmpm_node_rpmmppStage0CutData13 ++ (mmpm_node_rpmmppStage0CutData14 ++ (mmpm_node_rpmmppStage0CutData15 ++ (mmpm_node_rpmmppStage0CutData16)))))))))))))))
  have hUpdates : chunks = mmpm_node_rpmmppStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rpmmppStage0CutBox16 = mmpm_node_rpmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0Input updates = some mmpm_node_rpmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rpmmppStage0Cut1_checked (fastRefineBox_compose mmpm_node_rpmmppStage0Cut2_checked (fastRefineBox_compose mmpm_node_rpmmppStage0Cut3_checked (fastRefineBox_compose mmpm_node_rpmmppStage0Cut4_checked (fastRefineBox_compose mmpm_node_rpmmppStage0Cut5_checked (fastRefineBox_compose mmpm_node_rpmmppStage0Cut6_checked (fastRefineBox_compose mmpm_node_rpmmppStage0Cut7_checked (fastRefineBox_compose mmpm_node_rpmmppStage0Cut8_checked (fastRefineBox_compose mmpm_node_rpmmppStage0Cut9_checked (fastRefineBox_compose mmpm_node_rpmmppStage0Cut10_checked (fastRefineBox_compose mmpm_node_rpmmppStage0Cut11_checked (fastRefineBox_compose mmpm_node_rpmmppStage0Cut12_checked (fastRefineBox_compose mmpm_node_rpmmppStage0Cut13_checked (fastRefineBox_compose mmpm_node_rpmmppStage0Cut14_checked (fastRefineBox_compose mmpm_node_rpmmppStage0Cut15_checked (mmpm_node_rpmmppStage0Cut16_checked)))))))))))))))))

theorem mmpm_node_rpmmppStage0Coordinate_checked :
    mmpm_node_rpmmppStage0.coordinate.check .mmpm mmpm_node_rpmmppStage0Input mmpm_node_rpmmppStage0Facts5 mmpm_node_rpmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rpmmppStage0Factors_checked mmpm_node_rpmmppStage0Cuts_checked

theorem mmpm_node_rpmmppStage0_checked : mmpm_node_rpmmppStage0.check .mmpm mmpm_node_rpmmppStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rpmmppStage0Signs_checked mmpm_node_rpmmppStage0Area_checked (mmpm_node_rpmmppStage0Records_eq ▸ mmpm_node_rpmmppStage0Coordinate_checked)

def mmpm_node_rpmmppEndInput : Box := [((mkRat (465563) 1000000), (mkRat (343603) 500000)), ((mkRat (465563) 1000000), (mkRat (343603) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (306817) 1000000), (mkRat (237917) 500000)), ((mkRat (243919) 1000000), (mkRat (106831) 250000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (719713) 1000000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (590707) 1000000)), ((mkRat (406409) 1000000), (mkRat (122501) 200000)), ((mkRat (750241) 1000000), (mkRat (892479) 1000000))]

def mmpm_node_rpmmppEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rpmmppEndSignData1 : List SignStep := (mmpm_node_rpmmppEnd.signs.drop 0).take 8
def mmpm_node_rpmmppEndFacts1 : List SFact := mmpm_node_rpmmppEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmppEndFacts0
theorem mmpm_node_rpmmppEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts0 mmpm_node_rpmmppEndSignData1 = some mmpm_node_rpmmppEndFacts1 := by
  decide +kernel

def mmpm_node_rpmmppEndSignData2 : List SignStep := (mmpm_node_rpmmppEnd.signs.drop 8).take 8
def mmpm_node_rpmmppEndFacts2 : List SFact := mmpm_node_rpmmppEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmppEndFacts1
theorem mmpm_node_rpmmppEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts1 mmpm_node_rpmmppEndSignData2 = some mmpm_node_rpmmppEndFacts2 := by
  decide +kernel

def mmpm_node_rpmmppEndSignData3 : List SignStep := (mmpm_node_rpmmppEnd.signs.drop 16).take 8
def mmpm_node_rpmmppEndFacts3 : List SFact := mmpm_node_rpmmppEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmppEndFacts2
theorem mmpm_node_rpmmppEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts2 mmpm_node_rpmmppEndSignData3 = some mmpm_node_rpmmppEndFacts3 := by
  decide +kernel

def mmpm_node_rpmmppEndSignData4 : List SignStep := (mmpm_node_rpmmppEnd.signs.drop 24).take 8
def mmpm_node_rpmmppEndFacts4 : List SFact := mmpm_node_rpmmppEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmppEndFacts3
theorem mmpm_node_rpmmppEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts3 mmpm_node_rpmmppEndSignData4 = some mmpm_node_rpmmppEndFacts4 := by
  decide +kernel

def mmpm_node_rpmmppEndSignData5 : List SignStep := (mmpm_node_rpmmppEnd.signs.drop 32).take 2
def mmpm_node_rpmmppEndFacts5 : List SFact := mmpm_node_rpmmppEndSignData5.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmppEndFacts4
theorem mmpm_node_rpmmppEndSigns5_checked :
    replaySigns .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts4 mmpm_node_rpmmppEndSignData5 = some mmpm_node_rpmmppEndFacts5 := by
  decide +kernel

theorem mmpm_node_rpmmppEndSigns_checked :
    replaySigns .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts0 mmpm_node_rpmmppEnd.signs = some mmpm_node_rpmmppEndFacts5 := by
  let chunks := mmpm_node_rpmmppEndSignData1 ++ (mmpm_node_rpmmppEndSignData2 ++ (mmpm_node_rpmmppEndSignData3 ++ (mmpm_node_rpmmppEndSignData4 ++ (mmpm_node_rpmmppEndSignData5))))
  have hSteps : chunks = mmpm_node_rpmmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts0 steps = some mmpm_node_rpmmppEndFacts5)
    hSteps (replaySigns_compose mmpm_node_rpmmppEndSigns1_checked (replaySigns_compose mmpm_node_rpmmppEndSigns2_checked (replaySigns_compose mmpm_node_rpmmppEndSigns3_checked (replaySigns_compose mmpm_node_rpmmppEndSigns4_checked (mmpm_node_rpmmppEndSigns5_checked)))))

theorem mmpm_node_rpmmppEndSeeds0_checked :
    (listSlice mmpm_node_rpmmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndSeeds1_checked :
    (listSlice mmpm_node_rpmmppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndSeeds2_checked :
    (listSlice mmpm_node_rpmmppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndSeeds3_checked :
    (listSlice mmpm_node_rpmmppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndSeeds4_checked :
    (listSlice mmpm_node_rpmmppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndSeeds5_checked :
    (listSlice mmpm_node_rpmmppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndSeeds6_checked :
    (listSlice mmpm_node_rpmmppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndSeeds7_checked :
    (listSlice mmpm_node_rpmmppEnd.area.seeds (56,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndSeeds_checked : mmpm_node_rpmmppEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmppEndSeeds0_checked, mmpm_node_rpmmppEndSeeds1_checked, mmpm_node_rpmmppEndSeeds2_checked, mmpm_node_rpmmppEndSeeds3_checked, mmpm_node_rpmmppEndSeeds4_checked, mmpm_node_rpmmppEndSeeds5_checked, mmpm_node_rpmmppEndSeeds6_checked, mmpm_node_rpmmppEndSeeds7_checked]

def mmpm_node_rpmmppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (465563) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (17457215811) 40000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (465563) 1000000))⟩,
    ⟨34, true, ((mkRat (240235200511) 250000000000))⟩,
    ⟨37, true, ((mkRat (739791) 1000000))⟩,
    ⟨38, true, ((mkRat (115012402657) 500000000000))⟩,
    ⟨39, true, ((mkRat (62918918683) 100000000000))⟩,
    ⟨47, true, ((mkRat (739791) 1000000))⟩,
    ⟨48, true, ((mkRat (301484606381) 500000000000))⟩,
    ⟨49, true, ((mkRat (115012402657) 500000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (7091560321) 10000000000))⟩,
    ⟨146, true, ((mkRat (16383739967) 125000000000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (94728776187) 250000000000))⟩,
    ⟨236, true, ((mkRat (52422045317) 500000000000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (7091560321) 10000000000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (33953817651) 250000000000))⟩,
    ⟨23, false, ((mkRat (33953817651) 250000000000))⟩,
    ⟨24, false, ((mkRat (343603) 500000))⟩,
    ⟨27, false, ((mkRat (343603) 500000))⟩,
    ⟨34, false, ((mkRat (981759066519) 1000000000000))⟩,
    ⟨37, false, ((mkRat (34935692677) 40000000000))⟩,
    ⟨39, false, ((mkRat (837589806869) 1000000000000))⟩,
    ⟨46, false, ((mkRat (442890543779) 1000000000000))⟩,
    ⟨47, false, ((mkRat (34935692677) 40000000000))⟩,
    ⟨48, false, ((mkRat (837589806869) 1000000000000))⟩,
    ⟨78, false, ((mkRat (20460041727) 40000000000))⟩,
    ⟨124, false, ((mkRat (114819847741) 250000000000))⟩,
    ⟨127, false, ((mkRat (225539978391) 250000000000))⟩,
    ⟨134, false, ((mkRat (37484739221) 62500000000))⟩,
    ⟨137, false, ((mkRat (864941) 1000000))⟩,
    ⟨147, false, ((mkRat (235353895071) 500000000000))⟩,
    ⟨234, false, ((mkRat (37484739221) 62500000000))⟩,
    ⟨236, false, ((mkRat (8117230111) 31250000000))⟩,
    ⟨237, false, ((mkRat (235353895071) 500000000000))⟩,
    ⟨247, false, ((mkRat (864941) 1000000))⟩,
    ⟨347, false, ((mkRat (748122933481) 1000000000000))⟩,
    ⟨348, false, ((mkRat (301109315507) 1000000000000))⟩,
    ⟨379, false, ((mkRat (513421193131) 1000000000000))⟩,
    ⟨478, false, ((mkRat (513421193131) 1000000000000))⟩,
    ⟨479, false, ((mkRat (216026799219) 1000000000000))⟩,
    ⟨123, true, ((mkRat (72711) 250000))⟩,
    ⟨124, true, ((mkRat (317069) 1000000))⟩,
    ⟨146, false, ((mkRat (854) 3125))⟩,
    ⟨46, true, ((mkRat (244137) 1000000))⟩,
    ⟨78, true, ((mkRat (140979) 500000))⟩,
    ⟨236, true, ((mkRat (6781) 50000))⟩,
    ⟨234, true, ((mkRat (5951) 15625))⟩,
    ⟨348, true, ((mkRat (33059) 250000))⟩,
    ⟨38, true, ((mkRat (123987) 500000))⟩,
    ⟨238, true, ((mkRat (4833) 50000))⟩,
    ⟨348, true, ((mkRat (28511) 200000))⟩,
    ⟨134, true, ((mkRat (5951) 15625))⟩,
    ⟨349, true, ((mkRat (29169) 200000))⟩,
    ⟨149, true, ((mkRat (12717) 125000))⟩,
    ⟨349, true, ((mkRat (151531) 1000000))⟩,
    ⟨478, true, ((mkRat (151409) 500000))⟩,
    ⟨789, true, ((mkRat (122251) 1000000))⟩,
    ⟨36, true, ((mkRat (208041) 1000000))⟩,
    ⟨248, true, ((mkRat (33591) 100000))⟩,
    ⟨146, true, ((mkRat (202087) 1000000))⟩,
    ⟨16, true, ((mkRat (159313) 1000000))⟩,
    ⟨167, true, ((mkRat (5234) 15625))⟩,
    ⟨168, true, ((mkRat (65647) 500000))⟩,
    ⟨678, true, ((mkRat (89793) 500000))⟩,
    ⟨26, true, ((mkRat (162377) 1000000))⟩,
    ⟨267, true, ((mkRat (17941) 62500))⟩,
    ⟨79, true, ((mkRat (13223) 50000))⟩,
    ⟨18, true, ((mkRat (383607) 1000000))⟩,
    ⟨24, true, ((mkRat (249757) 500000))⟩,
    ⟨47, true, ((mkRat (195387) 250000))⟩,
    ⟨37, true, ((mkRat (195387) 250000))⟩,
    ⟨38, true, ((mkRat (53181) 200000))⟩,
    ⟨78, true, ((mkRat (182793) 500000))⟩,
    ⟨123, true, ((mkRat (16081) 50000))⟩,
    ⟨124, true, ((mkRat (388087) 1000000))⟩,
    ⟨127, true, ((mkRat (89379) 125000))⟩,
    ⟨147, true, ((mkRat (35967) 125000))⟩,
    ⟨237, true, ((mkRat (14133) 50000))⟩,
    ⟨379, false, ((mkRat (62949) 125000))⟩,
    ⟨379, true, ((mkRat (308251) 1000000))⟩,
    ⟨13, true, ((mkRat (249757) 500000))⟩,
    ⟨367, true, ((mkRat (55921) 125000))⟩,
    ⟨46, true, ((mkRat (144243) 500000))⟩,
    ⟨236, false, ((mkRat (31131) 125000))⟩,
    ⟨38, false, ((mkRat (414807) 1000000))⟩,
    ⟨48, true, ((mkRat (25607) 40000))⟩,
    ⟨178, true, ((mkRat (343311) 1000000))⟩,
    ⟨478, true, ((mkRat (74743) 200000))⟩,
    ⟨789, true, ((mkRat (39297) 250000))⟩,
    ⟨36, true, ((mkRat (53729) 250000))⟩,
    ⟨167, false, ((mkRat (239269) 500000))⟩,
    ⟨236, true, ((mkRat (71123) 500000))⟩,
    ⟨267, true, ((mkRat (57677) 200000))⟩,
    ⟨367, true, ((mkRat (226157) 500000))⟩,
    ⟨678, true, ((mkRat (12533) 62500))⟩,
    ⟨89, true, ((mkRat (211699) 500000))⟩,
    ⟨239, true, ((mkRat (968) 3125))⟩,
    ⟨148, true, ((mkRat (162981) 500000))⟩,
    ⟨129, true, ((mkRat (428691) 1000000))⟩,
    ⟨128, true, ((mkRat (82809) 200000))⟩,
    ⟨238, true, ((mkRat (27351) 250000))⟩,
    ⟨348, true, ((mkRat (156147) 1000000))⟩,
    ⟨478, false, ((mkRat (511701) 1000000))⟩,
    ⟨129, true, ((mkRat (18089) 40000))⟩,
    ⟨149, true, ((mkRat (111537) 1000000))⟩,
    ⟨279, false, ((mkRat (533639) 1000000))⟩,
    ⟨349, true, ((mkRat (154511) 1000000))⟩,
    ⟨24, true, ((mkRat (543863) 1000000))⟩,
    ⟨78, true, ((mkRat (12079) 31250))⟩,
    ⟨123, true, ((mkRat (164123) 500000))⟩,
    ⟨127, true, ((mkRat (716361) 1000000))⟩,
    ⟨147, true, ((mkRat (297537) 1000000))⟩,
    ⟨237, true, ((mkRat (73851) 250000))⟩,
    ⟨379, true, ((mkRat (85797) 250000))⟩,
    ⟨12, true, ((mkRat (128963) 500000))⟩,
    ⟨17, true, ((mkRat (235841) 500000))⟩,
    ⟨46, true, ((mkRat (147319) 500000))⟩,
    ⟨134, true, ((mkRat (206659) 500000))⟩,
    ⟨267, true, ((mkRat (144327) 500000))⟩,
    ⟨38, true, ((mkRat (282579) 1000000))⟩,
    ⟨348, true, ((mkRat (158823) 1000000))⟩,
    ⟨234, true, ((mkRat (202267) 500000))⟩,
    ⟨238, true, ((mkRat (113) 1000))⟩,
    ⟨49, true, ((mkRat (280869) 1000000))⟩,
    ⟨349, true, ((mkRat (79977) 500000))⟩,
    ⟨134, true, ((mkRat (225273) 500000))⟩,
    ⟨149, true, ((mkRat (119623) 1000000))⟩,
    ⟨236, true, ((mkRat (144001) 1000000))⟩,
    ⟨478, true, ((mkRat (97589) 250000))⟩,
    ⟨789, true, ((mkRat (36317) 200000))⟩,
    ⟨146, true, ((mkRat (5553) 25000))⟩,
    ⟨27, true, ((mkRat (558557) 1000000))⟩,
    ⟨346, true, ((mkRat (324283) 1000000))⟩,
    ⟨127, true, ((mkRat (11759) 15625))⟩,
    ⟨16, true, ((mkRat (34291) 200000))⟩,
    ⟨167, true, ((mkRat (372057) 1000000))⟩,
    ⟨234, true, ((mkRat (409807) 1000000))⟩,
    ⟨26, true, ((mkRat (34013) 200000))⟩,
    ⟨267, true, ((mkRat (308887) 1000000))⟩,
    ⟨678, true, ((mkRat (208459) 1000000))⟩,
    ⟨138, true, ((mkRat (229659) 1000000))⟩,
    ⟨178, true, ((mkRat (76961) 200000))⟩,
    ⟨79, true, ((mkRat (139839) 500000))⟩,
    ⟨13, false, ((mkRat (667029) 1000000))⟩,
    ⟨237, false, ((mkRat (450651) 1000000))⟩,
    ⟨24, true, ((mkRat (557703) 1000000))⟩,
    ⟨78, true, ((mkRat (394459) 1000000))⟩,
    ⟨123, true, ((mkRat (330001) 1000000))⟩,
    ⟨124, true, ((mkRat (10203) 25000))⟩,
    ⟨147, true, ((mkRat (305623) 1000000))⟩,
    ⟨237, true, ((mkRat (299) 1000))⟩,
    ⟨478, false, ((mkRat (4963) 10000))⟩,
    ⟨379, false, ((mkRat (495169) 1000000))⟩,
    ⟨379, true, ((mkRat (73517) 200000))⟩,
    ⟨13, true, ((mkRat (557703) 1000000))⟩,
    ⟨24, false, ((mkRat (667029) 1000000))⟩,
    ⟨367, true, ((mkRat (466987) 1000000))⟩,
    ⟨236, false, ((mkRat (234329) 1000000))⟩,
    ⟨789, true, ((mkRat (48949) 250000))⟩,
    ⟨36, true, ((mkRat (226699) 1000000))⟩,
    ⟨167, false, ((mkRat (118729) 250000))⟩,
    ⟨236, true, ((mkRat (37451) 250000))⟩,
    ⟨238, true, ((mkRat (14359) 125000))⟩,
    ⟨239, true, ((mkRat (327017) 1000000))⟩,
    ⟨148, true, ((mkRat (178341) 500000))⟩,
    ⟨169, true, ((mkRat (108053) 500000))⟩,
    ⟨269, true, ((mkRat (146219) 1000000))⟩,
    ⟨168, true, ((mkRat (42133) 250000))⟩,
    ⟨178, false, ((mkRat (261289) 500000))⟩,
    ⟨238, true, ((mkRat (4703) 40000))⟩,
    ⟨268, true, ((mkRat (178187) 1000000))⟩,
    ⟨149, true, ((mkRat (124107) 1000000))⟩,
    ⟨37, true, ((mkRat (393343) 500000))⟩,
    ⟨123, true, ((mkRat (83951) 250000))⟩,
    ⟨128, true, ((mkRat (439719) 1000000))⟩,
    ⟨147, true, ((mkRat (310107) 1000000))⟩,
    ⟨237, true, ((mkRat (12143) 40000))⟩,
    ⟨12, true, ((mkRat (298023) 1000000))⟩,
    ⟨17, true, ((mkRat (518491) 1000000))⟩,
    ⟨16, true, ((mkRat (38793) 200000))⟩,
    ⟨46, true, ((mkRat (152591) 500000))⟩,
    ⟨134, false, ((mkRat (18357) 31250))⟩,
    ⟨234, true, ((mkRat (427569) 1000000))⟩,
    ⟨134, true, ((mkRat (240379) 500000))⟩,
    ⟨236, true, ((mkRat (75967) 500000))⟩,
    ⟨238, true, ((mkRat (953) 8000))⟩,
    ⟨146, true, ((mkRat (115583) 500000))⟩,
    ⟨27, true, ((mkRat (72663) 125000))⟩,
    ⟨167, true, ((mkRat (396381) 1000000))⟩,
    ⟨26, true, ((mkRat (186251) 1000000))⟩,
    ⟨267, true, ((mkRat (32713) 100000))⟩,
    ⟨24, true, ((mkRat (570327) 1000000))⟩,
    ⟨13, false, ((mkRat (636817) 1000000))⟩,
    ⟨134, false, ((mkRat (8748) 15625))⟩,
    ⟨234, false, ((mkRat (34203) 62500))⟩,
    ⟨237, false, ((mkRat (6686) 15625))⟩,
    ⟨24, true, ((mkRat (584433) 1000000))⟩,
    ⟨124, true, ((mkRat (208583) 500000))⟩,
    ⟨237, true, ((mkRat (2441) 8000))⟩,
    ⟨13, true, ((mkRat (584433) 1000000))⟩,
    ⟨24, false, ((mkRat (636817) 1000000))⟩,
    ⟨46, false, ((mkRat (178783) 500000))⟩,
    ⟨367, true, ((mkRat (244593) 500000))⟩,
    ⟨236, false, ((mkRat (109371) 500000))⟩,
    ⟨36, true, ((mkRat (232111) 1000000))⟩,
    ⟨346, false, ((mkRat (425069) 1000000))⟩,
    ⟨37, true, ((mkRat (814297) 1000000))⟩,
    ⟨17, true, ((mkRat (108477) 200000))⟩,
    ⟨16, true, ((mkRat (103187) 500000))⟩,
    ⟨134, false, ((mkRat (21789) 40000))⟩,
    ⟨124, false, ((mkRat (6849) 15625))⟩,
    ⟨134, true, ((mkRat (25639) 50000))⟩,
    ⟨147, true, ((mkRat (81877) 250000))⟩,
    ⟨146, false, ((mkRat (26277) 100000))⟩,
    ⟨36, true, ((mkRat (123229) 500000))⟩,
    ⟨46, true, ((mkRat (314043) 1000000))⟩,
    ⟨26, true, ((mkRat (2093) 10000))⟩,
    ⟨13, false, ((mkRat (120959) 200000))⟩,
    ⟨24, true, ((mkRat (616343) 1000000))⟩,
    ⟨13, true, ((mkRat (616343) 1000000))⟩]
theorem mmpm_node_rpmmppEndRecords_eq : mmpm_node_rpmmppEndRecords = mmpm_node_rpmmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmmppEndArea0_checked :
    mmpm_node_rpmmppEnd.area.checkSlice .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 mmpm_node_rpmmppEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndArea1_checked :
    mmpm_node_rpmmppEnd.area.checkSlice .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 mmpm_node_rpmmppEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndArea2_checked :
    mmpm_node_rpmmppEnd.area.checkSlice .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 mmpm_node_rpmmppEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndArea3_checked :
    mmpm_node_rpmmppEnd.area.checkSlice .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 mmpm_node_rpmmppEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndArea4_checked :
    mmpm_node_rpmmppEnd.area.checkSlice .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 mmpm_node_rpmmppEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndArea5_checked :
    mmpm_node_rpmmppEnd.area.checkSlice .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 mmpm_node_rpmmppEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndArea6_checked :
    mmpm_node_rpmmppEnd.area.checkSlice .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 mmpm_node_rpmmppEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndArea7_checked :
    mmpm_node_rpmmppEnd.area.checkSlice .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 mmpm_node_rpmmppEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndArea8_checked :
    mmpm_node_rpmmppEnd.area.checkSlice .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 mmpm_node_rpmmppEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndArea9_checked :
    mmpm_node_rpmmppEnd.area.checkSlice .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 mmpm_node_rpmmppEndRecords (108,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndArea10_checked :
    mmpm_node_rpmmppEnd.area.checkSlice .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 mmpm_node_rpmmppEndRecords (120,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndArea11_checked :
    mmpm_node_rpmmppEnd.area.checkSlice .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 mmpm_node_rpmmppEndRecords (132,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndArea12_checked :
    mmpm_node_rpmmppEnd.area.checkSlice .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 mmpm_node_rpmmppEndRecords (144,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndArea13_checked :
    mmpm_node_rpmmppEnd.area.checkSlice .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 mmpm_node_rpmmppEndRecords (156,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndArea14_checked :
    mmpm_node_rpmmppEnd.area.checkSlice .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 mmpm_node_rpmmppEndRecords (168,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmppEndArea_checked :
    mmpm_node_rpmmppEnd.area.check .mmpm mmpm_node_rpmmppEndInput mmpm_node_rpmmppEndFacts5 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmmppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12)] mmpm_node_rpmmppEndRecords_eq (by decide +kernel) mmpm_node_rpmmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmppEndArea0_checked, mmpm_node_rpmmppEndArea1_checked, mmpm_node_rpmmppEndArea2_checked, mmpm_node_rpmmppEndArea3_checked, mmpm_node_rpmmppEndArea4_checked, mmpm_node_rpmmppEndArea5_checked, mmpm_node_rpmmppEndArea6_checked, mmpm_node_rpmmppEndArea7_checked, mmpm_node_rpmmppEndArea8_checked, mmpm_node_rpmmppEndArea9_checked, mmpm_node_rpmmppEndArea10_checked, mmpm_node_rpmmppEndArea11_checked, mmpm_node_rpmmppEndArea12_checked, mmpm_node_rpmmppEndArea13_checked, mmpm_node_rpmmppEndArea14_checked]

theorem mmpm_node_rpmmppEnd_checked : mmpm_node_rpmmppEnd.check .mmpm mmpm_node_rpmmppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rpmmppEndSigns_checked mmpm_node_rpmmppEndArea_checked
  rw [← mmpm_node_rpmmppEndRecords_eq]
  decide +kernel

def mmpm_node_rpmmpp : Branch :=
  .refine mmpm_node_rpmmppStage0 (.area mmpm_node_rpmmppEnd)

theorem mmpm_node_rpmmpp_checked : mmpm_node_rpmmpp.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  change mmpm_node_rpmmppStage0.check .mmpm mmpm_node_rpmmppStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) && (mmpm_node_rpmmppEnd.check .mmpm mmpm_node_rpmmppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))) = true
  rw [mmpm_node_rpmmppStage0_checked, mmpm_node_rpmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
