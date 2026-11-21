module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmpmmmp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmmmpmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-7941737221) 40000000000)),
    .box (0, 3, 8) true ((mkRat (-411510793069) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-85782053689) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-14404067851) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-5088563019) 7812500000)),
    .box (0, 4, 9) false ((mkRat (-3908316669) 12500000000)),
    .box (0, 8, 9) true ((mkRat (6316378191) 200000000000)),
    .box (1, 2, 8) true ((mkRat (-253832186299) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-81110965243) 500000000000)),
    .box (1, 3, 8) true ((mkRat (-10541835143) 40000000000)),
    .box (1, 3, 9) true ((mkRat (7460384333) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-19261591801) 200000000000)),
    .box (1, 6, 8) true ((mkRat (163180763) 40000000000)),
    .box (1, 6, 9) true ((mkRat (52494119243) 1000000000000)),
    .box (1, 7, 8) false ((mkRat (-3434699279) 40000000000)),
    .box (2, 4, 8) false ((mkRat (-2987212677) 7812500000)),
    .box (2, 4, 9) false ((mkRat (-1387874103) 125000000000)),
    .box (2, 6, 7) false ((mkRat (-9352677673) 100000000000)),
    .box (2, 6, 8) false ((mkRat (-4181073581) 50000000000)),
    .box (2, 6, 9) false ((mkRat (31518732399) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-8807495309) 200000000000)),
    .box (2, 8, 9) true ((mkRat (-27036515413) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-199975687) 1600000000)),
    .box (3, 6, 9) false ((mkRat (1156320127) 20000000000)),
    .box (4, 6, 8) true ((mkRat (-3352894987) 40000000000)),
    .box (4, 6, 9) true ((mkRat (38504211737) 1000000000000)),
    .box (6, 7, 8) false ((mkRat (978320123) 20000000000))],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (158763745591) 500000000000))),
    (.floor (0, 1, 3) false, ((mkRat (387871) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (409321) 1000000))),
    (.floor (0, 2, 8) true, ((mkRat (31452634961) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (475732563551) 500000000000))),
    (.floor (0, 3, 7) true, ((mkRat (331559) 500000))),
    (.floor (0, 3, 8) true, ((mkRat (411510793069) 1000000000000))),
    (.floor (0, 3, 9) true, ((mkRat (85782053689) 200000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (736014184961) 1000000000000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (1078402033) 3906250000))),
    (.floor (2, 3, 6) true, ((mkRat (25493546657) 250000000000))),
    (.floor (2, 3, 7) true, ((mkRat (34512307869) 250000000000))),
    (.floor (2, 3, 9) true, ((mkRat (68676515913) 500000000000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (455773) 500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (455773) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (407746831671) 500000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (58378596251) 100000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (89931917077) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (30875630271) 31250000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (13995088829) 15625000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (21406009959) 31250000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (454586386019) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (51994451249) 62500000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (290917444743) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (631409572847) 1000000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (21457575701) 62500000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (245396367343) 250000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (190785581521) 250000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (91229543447) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (55161) 62500))),
    (.cap (1, 3, 8) true .box, ((mkRat (298427528693) 500000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (106286761181) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (448989) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (24766682229) 31250000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (31578425889) 62500000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (399862089) 2500000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (14594552541) 31250000000)))], #[⟨.relation (.fan (1, 2, 3) 6), [30, 17, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (143987) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [52, 33, 17], ⟨areaIndex (1, 4, 6), false, ((mkRat (78661) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [17, 1, 21, 0, 51], ⟨areaIndex (0, 1, 6), true, ((mkRat (161027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [64, 24, 16, 22, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (112271) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 7, 8, 9⟩), [18, 28, 20, 27, 54], ⟨areaIndex (1, 7, 9), true, ((mkRat (61847) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [29, 17, 33, 64, 52], ⟨areaIndex (2, 3, 6), true, ((mkRat (15279) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [34, 1, 67, 8, 45], ⟨areaIndex (1, 3, 7), true, ((mkRat (139119) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [35, 1, 67, 9, 45], ⟨areaIndex (1, 3, 8), true, ((mkRat (156289) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 1, 67, 10, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (85247) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [29, 24, 34, 16, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (30527) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [37, 68, 70, 39, 63], ⟨areaIndex (1, 7, 8), true, ((mkRat (163147) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [33, 1, 17, 7, 65, 44, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (385451) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [71, 15, 28, 8, 72, 14, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (116939) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [14, 72, 39, 1, 15, 71, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (26529) 200000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [7, 28, 36, 3, 10, 25, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (161611) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [34, 17, 24, 69, 70, 33, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (393079) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 36, 28, 7, 77, 73, 61], ⟨areaIndex (0, 1, 9), true, ((mkRat (366987) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 36, 28, 7, 77, 73, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (15881) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 36, 39, 7, 15, 81, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (79917) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [74, 36, 39, 73, 28, 34, 61], ⟨areaIndex (1, 7, 9), true, ((mkRat (101361) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [16, 38, 24, 32, 18, 36, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (35427) 200000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 39, 36, 14, 78, 37, 47], ⟨areaIndex (4, 7, 8), true, ((mkRat (23211) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 2 8), [0, 39, 19, 15, 6, 83, 42], ⟨areaIndex (2, 7, 9), true, ((mkRat (35581) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [73, 39, 34, 28, 24, 76, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (22237) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 42, 82], ⟨areaIndex (0, 1, 9), false, ((mkRat (28133) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [34, 7, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (749779) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [34, 7, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (184073) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [81, 7, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (437173) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (22467) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (46263) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [69, 17, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (33879) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [34, 73, 58], ⟨areaIndex (1, 3, 7), true, ((mkRat (362821) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [76, 84, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (193537) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 76, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (302939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 21, 75, 66, 92, 26, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (60093) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [42, 28, 82, 80, 2, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (6947) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [42, 28, 82, 80, 1, 57], ⟨areaIndex (1, 3, 9), false, ((mkRat (323341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [42, 28, 82, 80, 91, 96], ⟨areaIndex (3, 8, 9), true, ((mkRat (3143) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [99, 98, 13, 11, 90, 34, 97], ⟨areaIndex (3, 6, 7), true, ((mkRat (462093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 3, false⟩, [52, 33, 23, 17, 1, 44, 7], ⟨areaIndex (0, 3, 6), true, ((mkRat (96363) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [52, 33, 23, 17, 53, 24], ⟨areaIndex (1, 6, 7), false, ((mkRat (424603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [52, 33, 23, 17, 94, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (33311) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 7, false⟩, [52, 33, 23, 17, 58, 59], ⟨areaIndex (4, 6, 7), false, ((mkRat (469067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [57, 101, 28, 84, 24, 34, 85], ⟨areaIndex (4, 7, 9), true, ((mkRat (214153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 3, false⟩, [60, 107, 97, 36, 73, 95], ⟨areaIndex (1, 3, 9), true, ((mkRat (178499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [61, 87, 101, 36, 94, 16, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (11517) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [63, 39, 101, 37, 46, 47], ⟨areaIndex (0, 3, 8), false, ((mkRat (67537) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [63, 39, 101, 37, 56, 100], ⟨areaIndex (1, 3, 8), false, ((mkRat (119093) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [63, 39, 101, 37, 73, 24, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (15389) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [105, 17, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (70511) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [86, 109, 83], ⟨areaIndex (1, 2, 7), true, ((mkRat (749171) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [101, 108, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (397219) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [37, 101, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (7793) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [16, 28, 109, 112, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (46727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [34, 1, 73, 90, 45], ⟨areaIndex (1, 3, 7), true, ((mkRat (726887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 1, 73, 93, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (18737) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [31, 73, 34, 113, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (12617) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 9⟩), [31, 119, 116, 113, 56], ⟨areaIndex (2, 3, 9), true, ((mkRat (153827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [120, 24, 34, 16, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (248291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [79, 21, 102, 17, 104], ⟨areaIndex (2, 3, 6), true, ((mkRat (93653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [37, 83, 118, 39, 63], ⟨areaIndex (1, 7, 8), true, ((mkRat (37023) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [115, 15, 28, 90, 119, 14, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (67381) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [34, 66, 89, 21, 90, 23, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (63247) 250000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [34, 17, 24, 123, 118, 33, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (8197) 20000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 36, 28, 7, 82, 122, 61], ⟨areaIndex (0, 1, 9), true, ((mkRat (190709) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 36, 28, 7, 82, 122, 88], ⟨areaIndex (3, 4, 8), true, ((mkRat (42813) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 36, 39, 7, 15, 129, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (81377) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [124, 36, 39, 122, 28, 34, 61], ⟨areaIndex (1, 7, 9), true, ((mkRat (51879) 250000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [16, 116, 24, 121, 114, 36, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (19037) 100000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 39, 36, 14, 92, 37, 47], ⟨areaIndex (4, 7, 8), true, ((mkRat (190609) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 2 8), [0, 39, 19, 15, 6, 131, 42], ⟨areaIndex (2, 7, 9), true, ((mkRat (35877) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [122, 39, 34, 28, 24, 125, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (28373) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 42, 130], ⟨areaIndex (0, 1, 9), false, ((mkRat (27987) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [129, 7, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (462057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 99], ⟨areaIndex (0, 3, 9), true, ((mkRat (97741) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [123, 17, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (186653) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [125, 132, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (104533) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 125, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (160381) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 21, 103, 66, 92, 117, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (60189) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [42, 28, 130, 128, 2, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (8632) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [42, 28, 130, 128, 1, 111], ⟨areaIndex (1, 3, 9), false, ((mkRat (1281) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [42, 28, 130, 128, 6, 19], ⟨areaIndex (2, 8, 9), true, ((mkRat (167201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [42, 28, 130, 128, 137, 140], ⟨areaIndex (3, 8, 9), true, ((mkRat (136143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [143, 142, 13, 11, 90, 34, 141], ⟨areaIndex (3, 6, 7), true, ((mkRat (474137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 4, true⟩, [53, 134, 131, 109, 16, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (939) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [54, 145, 28, 109, 40, 4, 110], ⟨areaIndex (0, 3, 9), false, ((mkRat (10548) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [111, 146, 28, 132, 24, 34, 133], ⟨areaIndex (4, 7, 9), true, ((mkRat (21807) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [60, 150, 141, 36, 21, 23, 126], ⟨areaIndex (1, 6, 9), true, ((mkRat (111773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [61, 135, 146, 36, 139, 16, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (37657) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [63, 39, 146, 37, 46, 149], ⟨areaIndex (0, 3, 8), false, ((mkRat (134679) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [63, 39, 146, 37, 56, 144], ⟨areaIndex (1, 3, 8), false, ((mkRat (11897) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [63, 39, 146, 37, 122, 24, 148], ⟨areaIndex (1, 4, 8), true, ((mkRat (62051) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [134, 152, 131], ⟨areaIndex (1, 2, 7), true, ((mkRat (763471) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [37, 146, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (322143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 12, 5, 137, 45], ⟨areaIndex (0, 2, 8), true, ((mkRat (256747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [16, 28, 152, 155, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (95237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [34, 1, 122, 90, 45], ⟨areaIndex (1, 3, 7), true, ((mkRat (729923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 1, 122, 138, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (195831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [31, 122, 34, 139, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (16619) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 9⟩), [31, 161, 157, 139, 56], ⟨areaIndex (2, 3, 9), true, ((mkRat (166889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [162, 24, 34, 16, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (250047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [127, 21, 147, 17, 104], ⟨areaIndex (2, 3, 6), true, ((mkRat (96809) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [37, 131, 160, 39, 63], ⟨areaIndex (1, 7, 8), true, ((mkRat (93337) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [161, 130, 28, 138, 136], ⟨areaIndex (3, 8, 9), true, ((mkRat (69069) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [34, 17, 24, 165, 160, 33, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (51529) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 36, 28, 7, 130, 164, 61], ⟨areaIndex (0, 1, 9), true, ((mkRat (383419) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 36, 28, 7, 130, 164, 136], ⟨areaIndex (3, 4, 8), true, ((mkRat (346097) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 36, 39, 7, 15, 170, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (6527) 40000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [166, 36, 39, 164, 28, 34, 61], ⟨areaIndex (1, 7, 9), true, ((mkRat (104063) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [16, 157, 24, 163, 156, 36, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (98221) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 39, 36, 14, 92, 37, 149], ⟨areaIndex (4, 7, 8), true, ((mkRat (19341) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 150, 162, 15, 5, 157, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (185271) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [164, 39, 34, 28, 24, 167, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (114033) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 42, 171], ⟨areaIndex (0, 1, 9), false, ((mkRat (559319) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [170, 7, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (9313) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 149], ⟨areaIndex (0, 4, 9), true, ((mkRat (369393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 143], ⟨areaIndex (0, 3, 9), true, ((mkRat (492017) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [165, 17, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (189809) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [34, 164, 58], ⟨areaIndex (1, 3, 7), true, ((mkRat (731473) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [167, 173, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (21379) 50000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 167, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (162069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 21, 103, 66, 179, 159, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (3817) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [42, 28, 171, 169, 2, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (551971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [42, 28, 171, 169, 1, 154], ⟨areaIndex (1, 3, 9), false, ((mkRat (319521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [42, 28, 171, 169, 158, 19], ⟨areaIndex (2, 8, 9), true, ((mkRat (10509) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [42, 28, 171, 169, 178, 183], ⟨areaIndex (3, 8, 9), true, ((mkRat (138659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [186, 185, 13, 11, 90, 34, 184], ⟨areaIndex (3, 6, 7), true, ((mkRat (477659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [54, 188, 28, 152, 40, 4, 153], ⟨areaIndex (0, 3, 9), false, ((mkRat (671613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [154, 189, 28, 173, 24, 34, 174], ⟨areaIndex (4, 7, 9), true, ((mkRat (5503) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [61, 176, 189, 36, 181, 16, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (23631) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [63, 39, 189, 37, 46, 191], ⟨areaIndex (0, 3, 8), false, ((mkRat (336353) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [63, 39, 189, 37, 56, 187], ⟨areaIndex (1, 3, 8), false, ((mkRat (37169) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [63, 39, 189, 37, 164, 24, 159], ⟨areaIndex (1, 4, 8), true, ((mkRat (62359) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [63, 39, 189, 37, 182, 172], ⟨areaIndex (1, 7, 8), true, ((mkRat (5847) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [175, 193, 172], ⟨areaIndex (1, 2, 7), true, ((mkRat (771493) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [37, 189, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (324659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 12, 5, 178, 45], ⟨areaIndex (0, 2, 8), true, ((mkRat (51647) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [16, 28, 193, 196, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (95791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 1, 164, 180, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (197537) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [31, 164, 34, 181, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (168809) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 9⟩), [31, 202, 199, 181, 56], ⟨areaIndex (2, 3, 9), true, ((mkRat (170541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [203, 24, 34, 16, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (25059) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [168, 21, 190, 17, 104], ⟨areaIndex (2, 3, 6), true, ((mkRat (194911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [202, 171, 28, 180, 177], ⟨areaIndex (3, 8, 9), true, ((mkRat (69719) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [34, 17, 24, 206, 182, 33, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (412957) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 36, 28, 7, 171, 205, 61], ⟨areaIndex (0, 1, 9), true, ((mkRat (191901) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 36, 28, 7, 171, 205, 177], ⟨areaIndex (3, 4, 8), true, ((mkRat (21669) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 36, 39, 7, 15, 210, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (81623) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [197, 36, 39, 205, 28, 34, 61], ⟨areaIndex (1, 7, 9), true, ((mkRat (41661) 200000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [16, 199, 24, 204, 198, 36, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (198433) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 9), [1, 39, 213, 14, 209, 37, 191], ⟨areaIndex (1, 7, 8), true, ((mkRat (94021) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 39, 36, 14, 179, 37, 191], ⟨areaIndex (4, 7, 8), true, ((mkRat (9789) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 192, 203, 15, 5, 199, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (186999) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [205, 39, 34, 28, 24, 207, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (114227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 42, 211], ⟨areaIndex (0, 1, 9), false, ((mkRat (34953) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [210, 7, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (466257) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 191], ⟨areaIndex (0, 4, 9), true, ((mkRat (93213) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 186], ⟨areaIndex (0, 3, 9), true, ((mkRat (246247) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [206, 17, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (380911) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [60, 37, 215], ⟨areaIndex (3, 4, 8), false, ((mkRat (251877) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 207, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (162719) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 21, 103, 66, 220, 201, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (122731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [42, 28, 211, 209, 2, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (55189) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [42, 28, 211, 209, 1, 195], ⟨areaIndex (1, 3, 9), false, ((mkRat (319369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [42, 28, 211, 209, 200, 19], ⟨areaIndex (2, 8, 9), true, ((mkRat (84187) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [226, 225, 13, 11, 90, 34, 224], ⟨areaIndex (3, 6, 7), true, ((mkRat (7483) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [54, 228, 28, 193, 40, 4, 194], ⟨areaIndex (0, 3, 9), false, ((mkRat (167699) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 3, false⟩, [56, 224, 212, 213, 222, 31], ⟨areaIndex (2, 3, 9), true, ((mkRat (171493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [195, 207, 28, 213, 24, 34, 215], ⟨areaIndex (4, 7, 9), true, ((mkRat (110639) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [223, 217, 207, 36, 222, 16, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (378723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [63, 39, 207, 37, 46, 230], ⟨areaIndex (0, 3, 8), false, ((mkRat (672543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [63, 39, 207, 37, 56, 227], ⟨areaIndex (1, 3, 8), false, ((mkRat (297337) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [63, 39, 207, 37, 205, 24, 201], ⟨areaIndex (1, 4, 8), true, ((mkRat (124937) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [216, 233, 212], ⟨areaIndex (1, 2, 7), true, ((mkRat (774027) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [224, 213, 212], ⟨areaIndex (1, 3, 7), true, ((mkRat (45761) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 12, 5, 219, 45], ⟨areaIndex (0, 2, 8), true, ((mkRat (258487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [16, 28, 233, 236, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (48001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [31, 205, 34, 222, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (338719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [241, 24, 34, 16, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (15669) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [208, 21, 229, 17, 104], ⟨areaIndex (2, 3, 6), true, ((mkRat (12209) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [213, 211, 28, 221, 218], ⟨areaIndex (3, 8, 9), true, ((mkRat (69911) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [34, 17, 24, 243, 238, 33, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (413247) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 36, 28, 7, 211, 242, 223], ⟨areaIndex (0, 1, 9), true, ((mkRat (192509) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 36, 28, 7, 211, 242, 218], ⟨areaIndex (3, 4, 8), true, ((mkRat (346813) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 36, 39, 7, 15, 247, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (163259) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [214, 36, 39, 242, 28, 34, 223], ⟨areaIndex (1, 7, 9), true, ((mkRat (1307) 6250))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [16, 224, 24, 231, 237, 36, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (49759) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 9), [1, 39, 250, 14, 246, 37, 230], ⟨areaIndex (1, 7, 8), true, ((mkRat (188523) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 39, 36, 14, 220, 37, 230], ⟨areaIndex (4, 7, 8), true, ((mkRat (98249) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 232, 241, 15, 5, 224, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (93767) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [242, 39, 34, 28, 24, 244, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (2857) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 42, 248], ⟨areaIndex (0, 1, 9), false, ((mkRat (111847) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [247, 7, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (233183) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 230], ⟨areaIndex (0, 4, 9), true, ((mkRat (373669) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 226], ⟨areaIndex (0, 3, 9), true, ((mkRat (19703) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [243, 17, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (11917) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [60, 37, 252], ⟨areaIndex (3, 4, 8), false, ((mkRat (125759) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 244, 254], ⟨areaIndex (3, 4, 8), true, ((mkRat (173551) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 244, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (162911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 21, 103, 66, 257, 240, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (15363) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [42, 28, 248, 246, 2, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (883) 1600))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [42, 28, 248, 246, 1, 235], ⟨areaIndex (1, 3, 9), false, ((mkRat (319339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [42, 28, 248, 246, 239, 19], ⟨areaIndex (2, 8, 9), true, ((mkRat (84207) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [264, 263, 13, 11, 90, 34, 262], ⟨areaIndex (3, 6, 7), true, ((mkRat (239639) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [54, 266, 28, 233, 40, 4, 234], ⟨areaIndex (0, 3, 9), false, ((mkRat (335259) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 3, false⟩, [56, 262, 249, 250, 259, 31], ⟨areaIndex (2, 3, 9), true, ((mkRat (171913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [235, 244, 28, 250, 24, 34, 252], ⟨areaIndex (4, 7, 9), true, ((mkRat (221629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [260, 254, 244, 36, 259, 16, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (189487) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [63, 39, 244, 37, 46, 268], ⟨areaIndex (0, 3, 8), false, ((mkRat (84061) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [63, 39, 244, 37, 56, 265], ⟨areaIndex (1, 3, 8), false, ((mkRat (148667) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [63, 39, 244, 37, 242, 24, 240], ⟨areaIndex (1, 4, 8), true, ((mkRat (125001) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [253, 271, 249], ⟨areaIndex (1, 2, 7), true, ((mkRat (193907) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [262, 250, 249], ⟨areaIndex (1, 3, 7), true, ((mkRat (366989) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 12, 5, 256, 45], ⟨areaIndex (0, 2, 8), true, ((mkRat (64633) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [16, 28, 271, 274, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (3843) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [31, 242, 34, 259, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (169539) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [279, 24, 34, 16, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (250741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [245, 21, 267, 17, 104], ⟨areaIndex (2, 3, 6), true, ((mkRat (6109) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [250, 248, 28, 258, 255], ⟨areaIndex (3, 8, 9), true, ((mkRat (140019) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [34, 17, 24, 281, 276, 33, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (206871) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 36, 28, 7, 248, 280, 260], ⟨areaIndex (0, 1, 9), true, ((mkRat (192793) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 36, 39, 7, 15, 261, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (163293) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [251, 36, 39, 280, 28, 34, 260], ⟨areaIndex (1, 7, 9), true, ((mkRat (104757) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [16, 262, 24, 269, 275, 36, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (39873) 200000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 9), [1, 39, 287, 14, 284, 37, 268], ⟨areaIndex (1, 7, 8), true, ((mkRat (94363) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 39, 36, 14, 257, 37, 268], ⟨areaIndex (4, 7, 8), true, ((mkRat (196693) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 270, 279, 15, 5, 262, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (2347) 12500))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [280, 39, 34, 28, 24, 282, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (1786) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 42, 285], ⟨areaIndex (0, 1, 9), false, ((mkRat (559201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [261, 7, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (93331) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 268], ⟨areaIndex (0, 4, 9), true, ((mkRat (373947) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 264], ⟨areaIndex (0, 3, 9), true, ((mkRat (49259) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [281, 17, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (23843) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [60, 37, 289], ⟨areaIndex (3, 4, 8), false, ((mkRat (502841) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 282, 291], ⟨areaIndex (3, 4, 8), true, ((mkRat (347323) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 282, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (326019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 21, 103, 66, 294, 278, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (122963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [42, 28, 285, 284, 2, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (551837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [42, 28, 285, 284, 1, 273], ⟨areaIndex (1, 3, 9), false, ((mkRat (31931) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [42, 28, 285, 284, 277, 19], ⟨areaIndex (2, 8, 9), true, ((mkRat (2632) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [301, 300, 13, 11, 90, 34, 299], ⟨areaIndex (3, 6, 7), true, ((mkRat (479453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [54, 303, 28, 271, 40, 4, 272], ⟨areaIndex (0, 3, 9), false, ((mkRat (670413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 3, false⟩, [56, 299, 286, 287, 296, 31], ⟨areaIndex (2, 3, 9), true, ((mkRat (172103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [273, 282, 28, 287, 24, 34, 289], ⟨areaIndex (4, 7, 9), true, ((mkRat (221753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [297, 291, 282, 36, 296, 16, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (379051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [63, 39, 282, 37, 46, 305], ⟨areaIndex (0, 3, 8), false, ((mkRat (672467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [63, 39, 282, 37, 56, 302], ⟨areaIndex (1, 3, 8), false, ((mkRat (297331) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [63, 39, 282, 37, 280, 24, 278], ⟨areaIndex (1, 4, 8), true, ((mkRat (125023) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [290, 308, 286], ⟨areaIndex (1, 2, 7), true, ((mkRat (31053) 40000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [299, 287, 286], ⟨areaIndex (1, 3, 7), true, ((mkRat (367449) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 12, 5, 293, 45], ⟨areaIndex (0, 2, 8), true, ((mkRat (64663) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [16, 28, 308, 311, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (48049) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [31, 280, 34, 296, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (339197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [316, 24, 34, 16, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (250753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [283, 21, 304, 17, 104], ⟨areaIndex (2, 3, 6), true, ((mkRat (97817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [287, 285, 28, 295, 292], ⟨areaIndex (3, 8, 9), true, ((mkRat (70069) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [34, 17, 24, 318, 313, 33, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (207007) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 36, 28, 7, 285, 317, 297], ⟨areaIndex (0, 1, 9), true, ((mkRat (385757) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 36, 39, 7, 15, 298, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (163319) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [288, 36, 39, 317, 28, 34, 297], ⟨areaIndex (1, 7, 9), true, ((mkRat (41927) 200000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [16, 299, 24, 306, 312, 36, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (99759) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 9), [1, 39, 324, 14, 321, 37, 305], ⟨areaIndex (1, 7, 8), true, ((mkRat (118) 625))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 39, 36, 14, 294, 37, 305], ⟨areaIndex (4, 7, 8), true, ((mkRat (98381) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 307, 316, 15, 5, 299, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (37573) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [317, 39, 34, 28, 24, 319, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (57159) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 42, 322], ⟨areaIndex (0, 1, 9), false, ((mkRat (22367) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [298, 7, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (116719) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 305], ⟨areaIndex (0, 4, 9), true, ((mkRat (93513) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 301], ⟨areaIndex (0, 3, 9), true, ((mkRat (123157) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [318, 17, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (190817) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [60, 37, 326], ⟨areaIndex (3, 4, 8), false, ((mkRat (125693) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 319, 328], ⟨areaIndex (3, 4, 8), true, ((mkRat (5429) 15625))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 319, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (163069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 21, 103, 66, 331, 315, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (15373) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [42, 28, 322, 321, 2, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (551807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [42, 28, 322, 321, 1, 310], ⟨areaIndex (1, 3, 9), false, ((mkRat (319287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [42, 28, 322, 321, 314, 19], ⟨areaIndex (2, 8, 9), true, ((mkRat (42121) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [338, 337, 13, 11, 90, 34, 336], ⟨areaIndex (3, 6, 7), true, ((mkRat (479549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [54, 340, 28, 308, 40, 4, 309], ⟨areaIndex (0, 3, 9), false, ((mkRat (335189) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 3, false⟩, [56, 336, 323, 324, 333, 31], ⟨areaIndex (2, 3, 9), true, ((mkRat (21529) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [310, 319, 28, 324, 24, 34, 326], ⟨areaIndex (4, 7, 9), true, ((mkRat (55451) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [334, 328, 319, 36, 333, 16, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (3791) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [63, 39, 319, 37, 46, 342], ⟨areaIndex (0, 3, 8), false, ((mkRat (33623) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [63, 39, 319, 37, 56, 339], ⟨areaIndex (1, 3, 8), false, ((mkRat (297329) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [63, 39, 319, 37, 317, 24, 315], ⟨areaIndex (1, 4, 8), true, ((mkRat (12503) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [327, 345, 323], ⟨areaIndex (1, 2, 7), true, ((mkRat (3883) 5000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [336, 324, 323], ⟨areaIndex (1, 3, 7), true, ((mkRat (735291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 12, 5, 330, 45], ⟨areaIndex (0, 2, 8), true, ((mkRat (258743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [16, 28, 345, 348, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (9611) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [31, 317, 34, 333, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (339313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [353, 24, 34, 16, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (50153) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [320, 21, 341, 17, 104], ⟨areaIndex (2, 3, 6), true, ((mkRat (39143) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [324, 322, 28, 332, 329], ⟨areaIndex (3, 8, 9), true, ((mkRat (28041) 200000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [34, 17, 24, 355, 350, 33, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (82827) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 36, 28, 7, 322, 354, 334], ⟨areaIndex (0, 1, 9), true, ((mkRat (192913) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 36, 39, 7, 15, 335, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (32667) 200000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [325, 36, 39, 354, 28, 34, 334], ⟨areaIndex (1, 7, 9), true, ((mkRat (2621) 12500))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [16, 336, 24, 343, 349, 36, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (199597) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 9), [1, 39, 361, 14, 358, 37, 342], ⟨areaIndex (1, 7, 8), true, ((mkRat (188831) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 39, 36, 14, 331, 37, 342], ⟨areaIndex (4, 7, 8), true, ((mkRat (196787) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 344, 353, 15, 5, 336, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (18793) 100000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [354, 39, 34, 28, 24, 356, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (57163) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 42, 359], ⟨areaIndex (0, 1, 9), false, ((mkRat (559159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [335, 7, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (467009) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 342], ⟨areaIndex (0, 4, 9), true, ((mkRat (374087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 338], ⟨areaIndex (0, 3, 9), true, ((mkRat (246329) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [355, 17, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (76343) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [60, 37, 363], ⟨areaIndex (3, 4, 8), false, ((mkRat (502747) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 356, 365], ⟨areaIndex (3, 4, 8), true, ((mkRat (347531) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 356, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (65241) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 21, 103, 66, 368, 352, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (7687) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [42, 28, 359, 358, 2, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (551789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [42, 28, 359, 358, 1, 347], ⟨areaIndex (1, 3, 9), false, ((mkRat (39909) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [42, 28, 359, 358, 351, 19], ⟨areaIndex (2, 8, 9), true, ((mkRat (42127) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [375, 374, 13, 11, 90, 34, 373], ⟨areaIndex (3, 6, 7), true, ((mkRat (479601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [54, 377, 28, 345, 40, 4, 346], ⟨areaIndex (0, 3, 9), false, ((mkRat (670359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 3, false⟩, [56, 373, 360, 361, 370, 31], ⟨areaIndex (2, 3, 9), true, ((mkRat (10769) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [347, 356, 28, 361, 24, 34, 363], ⟨areaIndex (4, 7, 9), true, ((mkRat (221827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [371, 365, 356, 36, 370, 16, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (3033) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [63, 39, 356, 37, 46, 379], ⟨areaIndex (0, 3, 8), false, ((mkRat (84057) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [63, 39, 356, 37, 56, 376], ⟨areaIndex (1, 3, 8), false, ((mkRat (118931) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [63, 39, 356, 37, 354, 24, 352], ⟨areaIndex (1, 4, 8), true, ((mkRat (25007) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [364, 382, 360], ⟨areaIndex (1, 2, 7), true, ((mkRat (155347) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [373, 361, 360], ⟨areaIndex (1, 3, 7), true, ((mkRat (367741) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 12, 5, 367, 45], ⟨areaIndex (0, 2, 8), true, ((mkRat (129399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [16, 28, 382, 385, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (24029) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [31, 354, 34, 370, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (339379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [390, 24, 34, 16, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (62693) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [357, 21, 378, 17, 104], ⟨areaIndex (2, 3, 6), true, ((mkRat (195753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [361, 359, 28, 369, 366], ⟨areaIndex (3, 8, 9), true, ((mkRat (140243) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [34, 17, 24, 392, 387, 33, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (414193) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 36, 28, 7, 359, 391, 371], ⟨areaIndex (0, 1, 9), true, ((mkRat (6029) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 36, 39, 7, 15, 372, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (163343) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [362, 36, 39, 391, 28, 34, 371], ⟨areaIndex (1, 7, 9), true, ((mkRat (104849) 500000))⟩⟩,
    ⟨.relation (.six 3 7 1 2 4 8), [385, 31, 19, 34, 52, 62, 56], ⟨areaIndex (2, 4, 8), true, ((mkRat (100611) 200000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [16, 373, 24, 380, 386, 36, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (199639) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 39, 36, 14, 368, 37, 379], ⟨areaIndex (4, 7, 8), true, ((mkRat (98399) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 381, 390, 15, 5, 373, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (93983) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [391, 39, 34, 28, 24, 393, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (114331) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 42, 396], ⟨areaIndex (0, 1, 9), false, ((mkRat (559151) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 379], ⟨areaIndex (0, 4, 9), true, ((mkRat (187053) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 375], ⟨areaIndex (0, 3, 9), true, ((mkRat (123169) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [392, 17, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (381753) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [60, 37, 400], ⟨areaIndex (3, 4, 8), false, ((mkRat (31421) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 393, 402], ⟨areaIndex (3, 4, 8), true, ((mkRat (173787) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 393, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (326243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 21, 103, 66, 404, 389, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (122997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [42, 28, 396, 395, 2, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (27589) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [42, 28, 396, 395, 1, 384], ⟨areaIndex (1, 3, 9), false, ((mkRat (9977) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [42, 28, 396, 395, 388, 19], ⟨areaIndex (2, 8, 9), true, ((mkRat (168521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [411, 410, 13, 11, 90, 34, 409], ⟨areaIndex (3, 6, 7), true, ((mkRat (47963) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [52, 33, 23, 17, 19, 398], ⟨areaIndex (2, 6, 8), true, ((mkRat (162131) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [54, 413, 28, 382, 40, 4, 383], ⟨areaIndex (0, 3, 9), false, ((mkRat (670349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 3, false⟩, [56, 409, 397, 399, 406, 31], ⟨areaIndex (2, 3, 9), true, ((mkRat (172341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [384, 393, 28, 399, 24, 34, 400], ⟨areaIndex (4, 7, 9), true, ((mkRat (221839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [60, 418, 409, 36, 392, 33, 394], ⟨areaIndex (2, 6, 9), true, ((mkRat (39863) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [407, 402, 393, 36, 406, 16, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (379137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [63, 39, 393, 37, 56, 412], ⟨areaIndex (1, 3, 8), false, ((mkRat (594653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [63, 39, 393, 37, 391, 24, 389], ⟨areaIndex (1, 4, 8), true, ((mkRat (62519) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [401, 420, 397], ⟨areaIndex (1, 2, 7), true, ((mkRat (776801) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [409, 399, 397], ⟨areaIndex (1, 3, 7), true, ((mkRat (36779) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [90, 13, 103, 15, 416], ⟨areaIndex (0, 6, 7), true, ((mkRat (155623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 8, 9⟩), [16, 28, 420, 422, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (2403) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [31, 391, 34, 406, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (33941) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [427, 24, 34, 16, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (10031) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [394, 21, 414, 17, 104], ⟨areaIndex (2, 3, 6), true, ((mkRat (48943) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [399, 396, 28, 405, 403], ⟨areaIndex (3, 8, 9), true, ((mkRat (140263) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [34, 17, 24, 429, 424, 33, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (414223) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [3, 36, 28, 7, 396, 428, 407], ⟨areaIndex (0, 1, 9), true, ((mkRat (385869) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 36, 39, 7, 15, 408, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (163349) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [16, 409, 24, 417, 423, 36, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (199661) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 39, 36, 14, 404, 37, 416], ⟨areaIndex (4, 7, 8), true, ((mkRat (196803) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [428, 39, 34, 28, 24, 430, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (57167) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 42, 433], ⟨areaIndex (0, 1, 9), false, ((mkRat (111829) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 7, 416], ⟨areaIndex (0, 4, 9), true, ((mkRat (93529) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [429, 17, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (95443) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [60, 37, 435], ⟨areaIndex (3, 4, 8), false, ((mkRat (502731) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 430, 436], ⟨areaIndex (3, 4, 8), true, ((mkRat (347597) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 430, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (326263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 21, 103, 66, 438, 426, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (123) 1000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [42, 28, 433, 432, 2, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (551773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 2, true⟩, [42, 28, 433, 432, 0, 54], ⟨areaIndex (1, 2, 9), false, ((mkRat (487039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 1, false⟩, [437, 151, 13, 66, 437], ⟨areaIndex (0, 1, 6), false, ((mkRat (88593) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [444, 443, 13, 11, 90, 34, 442], ⟨areaIndex (3, 6, 7), true, ((mkRat (239823) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 8, false⟩, [52, 33, 23, 17, 54, 422], ⟨areaIndex (1, 6, 8), false, ((mkRat (315827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 8, true⟩, [445, 419, 151, 17, 19, 28], ⟨areaIndex (1, 6, 8), true, ((mkRat (177027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [421, 430, 28, 434, 24, 34, 435], ⟨areaIndex (4, 7, 9), true, ((mkRat (44369) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [60, 450, 442, 36, 429, 33, 431], ⟨areaIndex (2, 6, 9), true, ((mkRat (159461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [440, 436, 430, 36, 439, 16, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (379143) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 439 (1, 2, 3) true, [((mkRat (-95443) 250000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 16 (1, 2, 4) true, [((mkRat (-279) 1000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 34 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 447 (3, 6, 7) false, [((mkRat (-239823) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 106 (4, 6, 7) true, [((mkRat (469067) 1000000), []), (-1, [3, 7]), (1, [3, 9]), (1, [6]), (-1, [6, 9]), (1, [7, 8]), (-1, [8])]⟩,
    ⟨.endpoint 66 (0, 1, 6) false, [((mkRat (-161027) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 435 (4, 7, 8) false, [((mkRat (-196803) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 441 (3, 4, 8) false, [((mkRat (-1347597) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 442 (3, 7, 9) true, [((mkRat (-326263) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 36 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 39 (7, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 11]), (1, [8, 13]), (1, [9, 10]), (-1, [9, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 425 (0, 6, 7) false, [((mkRat (-155623) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 21 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 28 (1, 8, 9) false, [((mkRat (-93) 1000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 103 (0, 3, 6) true, [((mkRat (-96363) 250000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 19 (1, 2, 8) true, [((mkRat (-347) 500), []), (-1, [0, 1]), (1, [0, 10]), (1, [1, 11])]⟩,
    ⟨.endpoint 452 (1, 2, 9) true, [((mkRat (-379143) 1000000), []), (-1, [0, 1]), (1, [0, 12]), (1, [1, 13])]⟩,
    ⟨.endpoint 449 (1, 6, 8) true, [((mkRat (-177027) 1000000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 151 (1, 6, 9) true, [((mkRat (-111773) 1000000), []), (-1, [0, 6]), (1, [0, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 415 (2, 6, 8) false, [((mkRat (-162131) 500000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 17 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 446 (0, 1, 6) false, [((mkRat (88593) 250000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 37 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 33 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 448 (1, 6, 8) true, [((mkRat (315827) 1000000), []), (1, [0, 6]), (-1, [0, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 451 (2, 6, 9) false, [((mkRat (-159461) 1000000), []), (-1, [1, 7]), (1, [1, 13]), (-1, [6, 13]), (1, [7, 12])]⟩],
    [⟨0, 1, true, ((mkRat (81883) 200000))⟩,
    ⟨0, 2, true, ((mkRat (117451) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (774079) 1000000))⟩,
    ⟨2, 0, false, ((mkRat (883419) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (101) 200))⟩,
    ⟨2, 3, true, ((mkRat (67939) 500000))⟩,
    ⟨3, 2, false, ((mkRat (196873) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (106821) 500000))⟩,
    ⟨3, 8, true, ((mkRat (230559) 250000))⟩,
    ⟨3, 9, true, ((mkRat (460289) 500000))⟩,
    ⟨4, 6, false, ((mkRat (228261) 500000))⟩,
    ⟨5, 7, true, ((mkRat (38851) 125000))⟩,
    ⟨6, 6, true, ((mkRat (182277) 1000000))⟩,
    ⟨7, 11, false, ((mkRat (772251) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (25093) 40000))⟩,
    ⟨9, 12, false, ((mkRat (315159) 500000))⟩,
    ⟨10, 12, true, ((mkRat (495551) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (602639) 1000000))⟩,
    ⟨11, 11, false, ((mkRat (191309) 250000))⟩,
    ⟨12, 7, true, ((mkRat (323423) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (332639) 500000))⟩,
    ⟨14, 13, false, ((mkRat (357001) 500000))⟩,
    ⟨15, 7, true, ((mkRat (20343) 50000))⟩,
    ⟨16, 0, true, ((mkRat (789359) 1000000))⟩,
    ⟨16, 10, true, ((mkRat (426571) 500000))⟩,
    ⟨16, 11, true, ((mkRat (138533) 200000))⟩,
    ⟨17, 12, true, ((mkRat (263011) 500000))⟩,
    ⟨18, 7, false, ((mkRat (330731) 500000))⟩,
    ⟨19, 7, false, ((mkRat (657099) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (453851) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (60071) 500000))⟩,
    ⟨1, 1, false, ((mkRat (730683) 1000000))⟩,
    ⟨2, 0, false, ((mkRat (873593) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (523923) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (39617) 250000))⟩,
    ⟨3, 2, false, ((mkRat (87657) 500000))⟩,
    ⟨3, 3, false, ((mkRat (211237) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (947231) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (236207) 250000))⟩,
    ⟨21, 6, true, ((mkRat (102801) 500000))⟩,
    ⟨22, 6, false, ((mkRat (448937) 1000000))⟩,
    ⟨23, 10, false, ((mkRat (447151) 500000))⟩,
    ⟨9, 12, false, ((mkRat (629187) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (537707) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (123671) 200000))⟩,
    ⟨11, 9, true, ((mkRat (47357) 50000))⟩,
    ⟨11, 11, false, ((mkRat (91993) 125000))⟩,
    ⟨11, 12, false, ((mkRat (599039) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (318513) 500000))⟩,
    ⟨14, 13, false, ((mkRat (686839) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (213171) 500000))⟩,
    ⟨15, 7, true, ((mkRat (410153) 1000000))⟩,
    ⟨16, 0, true, ((mkRat (10409) 12500))⟩,
    ⟨16, 1, false, ((mkRat (316951) 500000))⟩,
    ⟨16, 10, true, ((mkRat (876973) 1000000))⟩,
    ⟨16, 11, true, ((mkRat (707049) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (273003) 500000))⟩,
    ⟨25, 7, true, ((mkRat (411491) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (622909) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (4137) 10000))⟩,
    ⟨26, 6, false, ((mkRat (380849) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (132619) 250000))⟩,
    ⟨0, 2, true, ((mkRat (14671) 100000))⟩,
    ⟨2, 0, false, ((mkRat (839677) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (154081) 250000))⟩,
    ⟨2, 3, true, ((mkRat (41541) 200000))⟩],
    [((mkRat (10409) 12500), (mkRat (839677) 1000000)), ((mkRat (154081) 250000), (mkRat (316951) 500000)), ((mkRat (14671) 100000), (mkRat (87657) 500000)), ((mkRat (41541) 200000), (mkRat (211237) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (102801) 500000), (mkRat (380849) 1000000)), ((mkRat (411491) 1000000), (mkRat (622909) 1000000)), ((mkRat (947231) 1000000), 1), ((mkRat (47357) 50000), 1), ((mkRat (876973) 1000000), (mkRat (447151) 500000)), ((mkRat (707049) 1000000), (mkRat (91993) 125000)), ((mkRat (273003) 500000), (mkRat (599039) 1000000)), ((mkRat (123671) 200000), (mkRat (686839) 1000000))]⟩⟩

def mmmm_node_rmmmmpmmmpEnd : CoordinateLeaf := ⟨mmmm_node_rmmmmpmmmpStage0, 3⟩

def mmmm_node_rmmmmpmmmpStage0Input : Box := [((mkRat (387871) 500000), (mkRat (455773) 500000)), ((mkRat (409321) 1000000), (mkRat (395909) 500000)), ((mkRat (7339) 62500), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18443) 40000)), ((mkRat (151639) 500000), (mkRat (690053) 1000000)), ((mkRat (222089) 250000), 1), ((mkRat (890271) 1000000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (24489) 31250)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))]

def mmmm_node_rmmmmpmmmpStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))))

def mmmm_node_rmmmmpmmmpStage0SignData1 : List SignStep := (mmmm_node_rmmmmpmmmpStage0.signs.drop 0).take 8
def mmmm_node_rmmmmpmmmpStage0Facts1 : List SFact := mmmm_node_rmmmmpmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmmmpStage0Facts0
theorem mmmm_node_rmmmmpmmmpStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts0 mmmm_node_rmmmmpmmmpStage0SignData1 = some mmmm_node_rmmmmpmmmpStage0Facts1 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0SignData2 : List SignStep := (mmmm_node_rmmmmpmmmpStage0.signs.drop 8).take 8
def mmmm_node_rmmmmpmmmpStage0Facts2 : List SFact := mmmm_node_rmmmmpmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmmmpStage0Facts1
theorem mmmm_node_rmmmmpmmmpStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts1 mmmm_node_rmmmmpmmmpStage0SignData2 = some mmmm_node_rmmmmpmmmpStage0Facts2 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0SignData3 : List SignStep := (mmmm_node_rmmmmpmmmpStage0.signs.drop 16).take 8
def mmmm_node_rmmmmpmmmpStage0Facts3 : List SFact := mmmm_node_rmmmmpmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmmmpStage0Facts2
theorem mmmm_node_rmmmmpmmmpStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts2 mmmm_node_rmmmmpmmmpStage0SignData3 = some mmmm_node_rmmmmpmmmpStage0Facts3 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0SignData4 : List SignStep := (mmmm_node_rmmmmpmmmpStage0.signs.drop 24).take 3
def mmmm_node_rmmmmpmmmpStage0Facts4 : List SFact := mmmm_node_rmmmmpmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmmmpStage0Facts3
theorem mmmm_node_rmmmmpmmmpStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts3 mmmm_node_rmmmmpmmmpStage0SignData4 = some mmmm_node_rmmmmpmmmpStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts0 mmmm_node_rmmmmpmmmpStage0.signs = some mmmm_node_rmmmmpmmmpStage0Facts4 := by
  change replaySigns .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts0 (mmmm_node_rmmmmpmmmpStage0SignData1 ++ (mmmm_node_rmmmmpmmmpStage0SignData2 ++ (mmmm_node_rmmmmpmmmpStage0SignData3 ++ (mmmm_node_rmmmmpmmmpStage0SignData4)))) = some mmmm_node_rmmmmpmmmpStage0Facts4
  simp only [replaySigns_append, mmmm_node_rmmmmpmmmpStage0Signs1_checked, mmmm_node_rmmmmpmmmpStage0Signs2_checked, mmmm_node_rmmmmpmmmpStage0Signs3_checked, mmmm_node_rmmmmpmmmpStage0Signs4_checked, Option.bind_some]

theorem mmmm_node_rmmmmpmmmpStage0Seeds0_checked :
    (listSlice mmmm_node_rmmmmpmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Seeds1_checked :
    (listSlice mmmm_node_rmmmmpmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Seeds2_checked :
    (listSlice mmmm_node_rmmmmpmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Seeds3_checked :
    (listSlice mmmm_node_rmmmmpmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Seeds4_checked :
    (listSlice mmmm_node_rmmmmpmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Seeds5_checked :
    (listSlice mmmm_node_rmmmmpmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Seeds6_checked :
    (listSlice mmmm_node_rmmmmpmmmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Seeds7_checked :
    (listSlice mmmm_node_rmmmmpmmmpStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Seeds_checked : mmmm_node_rmmmmpmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpmmmpStage0Seeds0_checked, mmmm_node_rmmmmpmmmpStage0Seeds1_checked, mmmm_node_rmmmmpmmmpStage0Seeds2_checked, mmmm_node_rmmmmpmmmpStage0Seeds3_checked, mmmm_node_rmmmmpmmmpStage0Seeds4_checked, mmmm_node_rmmmmpmmmpStage0Seeds5_checked, mmmm_node_rmmmmpmmmpStage0Seeds6_checked, mmmm_node_rmmmmpmmmpStage0Seeds7_checked]

def mmmm_node_rmmmmpmmmpStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (158763745591) 500000000000))⟩,
    ⟨13, true, ((mkRat (387871) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (409321) 1000000))⟩,
    ⟨28, true, ((mkRat (31452634961) 125000000000))⟩,
    ⟨34, true, ((mkRat (475732563551) 500000000000))⟩,
    ⟨37, true, ((mkRat (331559) 500000))⟩,
    ⟨38, true, ((mkRat (411510793069) 1000000000000))⟩,
    ⟨39, true, ((mkRat (85782053689) 200000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (736014184961) 1000000000000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (1078402033) 3906250000))⟩,
    ⟨236, true, ((mkRat (25493546657) 250000000000))⟩,
    ⟨237, true, ((mkRat (34512307869) 250000000000))⟩,
    ⟨239, true, ((mkRat (68676515913) 500000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (455773) 500000))⟩,
    ⟨17, false, ((mkRat (455773) 500000))⟩,
    ⟨18, false, ((mkRat (407746831671) 500000000000))⟩,
    ⟨19, false, ((mkRat (58378596251) 100000000000))⟩,
    ⟨23, false, ((mkRat (89931917077) 500000000000))⟩,
    ⟨34, false, ((mkRat (30875630271) 31250000000))⟩,
    ⟨37, false, ((mkRat (13995088829) 15625000000))⟩,
    ⟨39, false, ((mkRat (21406009959) 31250000000))⟩,
    ⟨47, false, ((mkRat (454586386019) 500000000000))⟩,
    ⟨48, false, ((mkRat (51994451249) 62500000000))⟩,
    ⟨49, false, ((mkRat (290917444743) 500000000000))⟩,
    ⟨123, false, ((mkRat (631409572847) 1000000000000))⟩,
    ⟨124, false, ((mkRat (21457575701) 62500000000))⟩,
    ⟨127, false, ((mkRat (245396367343) 250000000000))⟩,
    ⟨128, false, ((mkRat (190785581521) 250000000000))⟩,
    ⟨134, false, ((mkRat (91229543447) 250000000000))⟩,
    ⟨137, false, ((mkRat (55161) 62500))⟩,
    ⟨138, false, ((mkRat (298427528693) 500000000000))⟩,
    ⟨147, false, ((mkRat (106286761181) 500000000000))⟩,
    ⟨247, false, ((mkRat (448989) 500000))⟩,
    ⟨347, false, ((mkRat (24766682229) 31250000000))⟩,
    ⟨348, false, ((mkRat (31578425889) 62500000000))⟩,
    ⟨378, false, ((mkRat (399862089) 2500000000))⟩,
    ⟨379, false, ((mkRat (14594552541) 31250000000))⟩,
    ⟨123, true, ((mkRat (143987) 500000))⟩,
    ⟨146, false, ((mkRat (78661) 500000))⟩,
    ⟨16, true, ((mkRat (161027) 1000000))⟩,
    ⟨134, true, ((mkRat (112271) 500000))⟩,
    ⟨179, true, ((mkRat (61847) 500000))⟩,
    ⟨236, true, ((mkRat (15279) 100000))⟩,
    ⟨137, true, ((mkRat (139119) 200000))⟩,
    ⟨138, true, ((mkRat (156289) 500000))⟩,
    ⟨139, true, ((mkRat (85247) 500000))⟩,
    ⟨134, true, ((mkRat (30527) 125000))⟩,
    ⟨178, true, ((mkRat (163147) 1000000))⟩,
    ⟨36, true, ((mkRat (385451) 1000000))⟩,
    ⟨389, true, ((mkRat (116939) 1000000))⟩,
    ⟨89, true, ((mkRat (26529) 200000))⟩,
    ⟨49, true, ((mkRat (161611) 500000))⟩,
    ⟨267, true, ((mkRat (393079) 1000000))⟩,
    ⟨19, true, ((mkRat (366987) 1000000))⟩,
    ⟨348, true, ((mkRat (15881) 50000))⟩,
    ⟨89, true, ((mkRat (79917) 500000))⟩,
    ⟨179, true, ((mkRat (101361) 500000))⟩,
    ⟨139, true, ((mkRat (35427) 200000))⟩,
    ⟨478, true, ((mkRat (23211) 125000))⟩,
    ⟨279, true, ((mkRat (35581) 200000))⟩,
    ⟨489, true, ((mkRat (22237) 200000))⟩,
    ⟨19, false, ((mkRat (28133) 50000))⟩,
    ⟨47, true, ((mkRat (749779) 1000000))⟩,
    ⟨37, true, ((mkRat (184073) 250000))⟩,
    ⟨38, true, ((mkRat (437173) 1000000))⟩,
    ⟨49, true, ((mkRat (22467) 62500))⟩,
    ⟨39, true, ((mkRat (46263) 100000))⟩,
    ⟨123, true, ((mkRat (33879) 100000))⟩,
    ⟨137, true, ((mkRat (362821) 500000))⟩,
    ⟨138, true, ((mkRat (193537) 500000))⟩,
    ⟨379, true, ((mkRat (302939) 1000000))⟩,
    ⟨469, true, ((mkRat (60093) 500000))⟩,
    ⟨49, false, ((mkRat (6947) 12500))⟩,
    ⟨139, false, ((mkRat (323341) 1000000))⟩,
    ⟨389, true, ((mkRat (3143) 25000))⟩,
    ⟨367, true, ((mkRat (462093) 1000000))⟩,
    ⟨36, true, ((mkRat (96363) 250000))⟩,
    ⟨167, false, ((mkRat (424603) 1000000))⟩,
    ⟨236, true, ((mkRat (33311) 200000))⟩,
    ⟨467, false, ((mkRat (469067) 1000000))⟩,
    ⟨479, true, ((mkRat (214153) 1000000))⟩,
    ⟨139, true, ((mkRat (178499) 1000000))⟩,
    ⟨129, true, ((mkRat (11517) 31250))⟩,
    ⟨38, false, ((mkRat (67537) 100000))⟩,
    ⟨138, false, ((mkRat (119093) 200000))⟩,
    ⟨148, true, ((mkRat (15389) 125000))⟩,
    ⟨123, true, ((mkRat (70511) 200000))⟩,
    ⟨127, true, ((mkRat (749171) 1000000))⟩,
    ⟨138, true, ((mkRat (397219) 1000000))⟩,
    ⟨379, true, ((mkRat (7793) 25000))⟩,
    ⟨149, true, ((mkRat (46727) 500000))⟩,
    ⟨137, true, ((mkRat (726887) 1000000))⟩,
    ⟨139, true, ((mkRat (18737) 100000))⟩,
    ⟨234, true, ((mkRat (12617) 40000))⟩,
    ⟨239, true, ((mkRat (153827) 1000000))⟩,
    ⟨134, true, ((mkRat (248291) 1000000))⟩,
    ⟨236, true, ((mkRat (93653) 500000))⟩,
    ⟨178, true, ((mkRat (37023) 200000))⟩,
    ⟨389, true, ((mkRat (67381) 500000))⟩,
    ⟨167, true, ((mkRat (63247) 250000))⟩,
    ⟨267, true, ((mkRat (8197) 20000))⟩,
    ⟨19, true, ((mkRat (190709) 500000))⟩,
    ⟨348, true, ((mkRat (42813) 125000))⟩,
    ⟨89, true, ((mkRat (81377) 500000))⟩,
    ⟨179, true, ((mkRat (51879) 250000))⟩,
    ⟨139, true, ((mkRat (19037) 100000))⟩,
    ⟨478, true, ((mkRat (190609) 1000000))⟩,
    ⟨279, true, ((mkRat (35877) 200000))⟩,
    ⟨489, true, ((mkRat (28373) 250000))⟩,
    ⟨19, false, ((mkRat (27987) 50000))⟩,
    ⟨38, true, ((mkRat (462057) 1000000))⟩,
    ⟨39, true, ((mkRat (97741) 200000))⟩,
    ⟨123, true, ((mkRat (186653) 500000))⟩,
    ⟨138, true, ((mkRat (104533) 250000))⟩,
    ⟨379, true, ((mkRat (160381) 500000))⟩,
    ⟨469, true, ((mkRat (60189) 500000))⟩,
    ⟨49, false, ((mkRat (8632) 15625))⟩,
    ⟨139, false, ((mkRat (1281) 4000))⟩,
    ⟨289, true, ((mkRat (167201) 1000000))⟩,
    ⟨389, true, ((mkRat (136143) 1000000))⟩,
    ⟨367, true, ((mkRat (474137) 1000000))⟩,
    ⟨149, true, ((mkRat (939) 10000))⟩,
    ⟨39, false, ((mkRat (10548) 15625))⟩,
    ⟨479, true, ((mkRat (21807) 100000))⟩,
    ⟨169, true, ((mkRat (111773) 1000000))⟩,
    ⟨129, true, ((mkRat (37657) 100000))⟩,
    ⟨38, false, ((mkRat (134679) 200000))⟩,
    ⟨138, false, ((mkRat (11897) 20000))⟩,
    ⟨148, true, ((mkRat (62051) 500000))⟩,
    ⟨127, true, ((mkRat (763471) 1000000))⟩,
    ⟨379, true, ((mkRat (322143) 1000000))⟩,
    ⟨28, true, ((mkRat (256747) 1000000))⟩,
    ⟨149, true, ((mkRat (95237) 1000000))⟩,
    ⟨137, true, ((mkRat (729923) 1000000))⟩,
    ⟨139, true, ((mkRat (195831) 1000000))⟩,
    ⟨234, true, ((mkRat (16619) 50000))⟩,
    ⟨239, true, ((mkRat (166889) 1000000))⟩,
    ⟨134, true, ((mkRat (250047) 1000000))⟩,
    ⟨236, true, ((mkRat (96809) 500000))⟩,
    ⟨178, true, ((mkRat (93337) 500000))⟩,
    ⟨389, true, ((mkRat (69069) 500000))⟩,
    ⟨267, true, ((mkRat (51529) 125000))⟩,
    ⟨19, true, ((mkRat (383419) 1000000))⟩,
    ⟨348, true, ((mkRat (346097) 1000000))⟩,
    ⟨89, true, ((mkRat (6527) 40000))⟩,
    ⟨179, true, ((mkRat (104063) 500000))⟩,
    ⟨139, true, ((mkRat (98221) 500000))⟩,
    ⟨478, true, ((mkRat (19341) 100000))⟩,
    ⟨279, true, ((mkRat (185271) 1000000))⟩,
    ⟨489, true, ((mkRat (114033) 1000000))⟩,
    ⟨19, false, ((mkRat (559319) 1000000))⟩,
    ⟨38, true, ((mkRat (9313) 20000))⟩,
    ⟨49, true, ((mkRat (369393) 1000000))⟩,
    ⟨39, true, ((mkRat (492017) 1000000))⟩,
    ⟨123, true, ((mkRat (189809) 500000))⟩,
    ⟨137, true, ((mkRat (731473) 1000000))⟩,
    ⟨138, true, ((mkRat (21379) 50000))⟩,
    ⟨379, true, ((mkRat (162069) 500000))⟩,
    ⟨469, true, ((mkRat (3817) 31250))⟩,
    ⟨49, false, ((mkRat (551971) 1000000))⟩,
    ⟨139, false, ((mkRat (319521) 1000000))⟩,
    ⟨289, true, ((mkRat (10509) 62500))⟩,
    ⟨389, true, ((mkRat (138659) 1000000))⟩,
    ⟨367, true, ((mkRat (477659) 1000000))⟩,
    ⟨39, false, ((mkRat (671613) 1000000))⟩,
    ⟨479, true, ((mkRat (5503) 25000))⟩,
    ⟨129, true, ((mkRat (23631) 62500))⟩,
    ⟨38, false, ((mkRat (336353) 500000))⟩,
    ⟨138, false, ((mkRat (37169) 62500))⟩,
    ⟨148, true, ((mkRat (62359) 500000))⟩,
    ⟨178, true, ((mkRat (5847) 31250))⟩,
    ⟨127, true, ((mkRat (771493) 1000000))⟩,
    ⟨379, true, ((mkRat (324659) 1000000))⟩,
    ⟨28, true, ((mkRat (51647) 200000))⟩,
    ⟨149, true, ((mkRat (95791) 1000000))⟩,
    ⟨139, true, ((mkRat (197537) 1000000))⟩,
    ⟨234, true, ((mkRat (168809) 500000))⟩,
    ⟨239, true, ((mkRat (170541) 1000000))⟩,
    ⟨134, true, ((mkRat (25059) 100000))⟩,
    ⟨236, true, ((mkRat (194911) 1000000))⟩,
    ⟨389, true, ((mkRat (69719) 500000))⟩,
    ⟨267, true, ((mkRat (412957) 1000000))⟩,
    ⟨19, true, ((mkRat (191901) 500000))⟩,
    ⟨348, true, ((mkRat (21669) 62500))⟩,
    ⟨89, true, ((mkRat (81623) 500000))⟩,
    ⟨179, true, ((mkRat (41661) 200000))⟩,
    ⟨139, true, ((mkRat (198433) 1000000))⟩,
    ⟨178, true, ((mkRat (94021) 500000))⟩,
    ⟨478, true, ((mkRat (9789) 50000))⟩,
    ⟨279, true, ((mkRat (186999) 1000000))⟩,
    ⟨489, true, ((mkRat (114227) 1000000))⟩,
    ⟨19, false, ((mkRat (34953) 62500))⟩,
    ⟨38, true, ((mkRat (466257) 1000000))⟩,
    ⟨49, true, ((mkRat (93213) 250000))⟩,
    ⟨39, true, ((mkRat (246247) 500000))⟩,
    ⟨123, true, ((mkRat (380911) 1000000))⟩,
    ⟨348, false, ((mkRat (251877) 500000))⟩,
    ⟨379, true, ((mkRat (162719) 500000))⟩,
    ⟨469, true, ((mkRat (122731) 1000000))⟩,
    ⟨49, false, ((mkRat (55189) 100000))⟩,
    ⟨139, false, ((mkRat (319369) 1000000))⟩,
    ⟨289, true, ((mkRat (84187) 500000))⟩,
    ⟨367, true, ((mkRat (7483) 15625))⟩,
    ⟨39, false, ((mkRat (167699) 250000))⟩,
    ⟨239, true, ((mkRat (171493) 1000000))⟩,
    ⟨479, true, ((mkRat (110639) 500000))⟩,
    ⟨129, true, ((mkRat (378723) 1000000))⟩,
    ⟨38, false, ((mkRat (672543) 1000000))⟩,
    ⟨138, false, ((mkRat (297337) 500000))⟩,
    ⟨148, true, ((mkRat (124937) 1000000))⟩,
    ⟨127, true, ((mkRat (774027) 1000000))⟩,
    ⟨137, true, ((mkRat (45761) 62500))⟩,
    ⟨28, true, ((mkRat (258487) 1000000))⟩,
    ⟨149, true, ((mkRat (48001) 500000))⟩,
    ⟨234, true, ((mkRat (338719) 1000000))⟩,
    ⟨134, true, ((mkRat (15669) 62500))⟩,
    ⟨236, true, ((mkRat (12209) 62500))⟩,
    ⟨389, true, ((mkRat (69911) 500000))⟩,
    ⟨267, true, ((mkRat (413247) 1000000))⟩,
    ⟨19, true, ((mkRat (192509) 500000))⟩,
    ⟨348, true, ((mkRat (346813) 1000000))⟩,
    ⟨89, true, ((mkRat (163259) 1000000))⟩,
    ⟨179, true, ((mkRat (1307) 6250))⟩,
    ⟨139, true, ((mkRat (49759) 250000))⟩,
    ⟨178, true, ((mkRat (188523) 1000000))⟩,
    ⟨478, true, ((mkRat (98249) 500000))⟩,
    ⟨279, true, ((mkRat (93767) 500000))⟩,
    ⟨489, true, ((mkRat (2857) 25000))⟩,
    ⟨19, false, ((mkRat (111847) 200000))⟩,
    ⟨38, true, ((mkRat (233183) 500000))⟩,
    ⟨49, true, ((mkRat (373669) 1000000))⟩,
    ⟨39, true, ((mkRat (19703) 40000))⟩,
    ⟨123, true, ((mkRat (11917) 31250))⟩,
    ⟨348, false, ((mkRat (125759) 250000))⟩,
    ⟨348, true, ((mkRat (173551) 500000))⟩,
    ⟨379, true, ((mkRat (162911) 500000))⟩,
    ⟨469, true, ((mkRat (15363) 125000))⟩,
    ⟨49, false, ((mkRat (883) 1600))⟩,
    ⟨139, false, ((mkRat (319339) 1000000))⟩,
    ⟨289, true, ((mkRat (84207) 500000))⟩,
    ⟨367, true, ((mkRat (239639) 500000))⟩,
    ⟨39, false, ((mkRat (335259) 500000))⟩,
    ⟨239, true, ((mkRat (171913) 1000000))⟩,
    ⟨479, true, ((mkRat (221629) 1000000))⟩,
    ⟨129, true, ((mkRat (189487) 500000))⟩,
    ⟨38, false, ((mkRat (84061) 125000))⟩,
    ⟨138, false, ((mkRat (148667) 250000))⟩,
    ⟨148, true, ((mkRat (125001) 1000000))⟩,
    ⟨127, true, ((mkRat (193907) 250000))⟩,
    ⟨137, true, ((mkRat (366989) 500000))⟩,
    ⟨28, true, ((mkRat (64633) 250000))⟩,
    ⟨149, true, ((mkRat (3843) 40000))⟩,
    ⟨234, true, ((mkRat (169539) 500000))⟩,
    ⟨134, true, ((mkRat (250741) 1000000))⟩,
    ⟨236, true, ((mkRat (6109) 31250))⟩,
    ⟨389, true, ((mkRat (140019) 1000000))⟩,
    ⟨267, true, ((mkRat (206871) 500000))⟩,
    ⟨19, true, ((mkRat (192793) 500000))⟩,
    ⟨89, true, ((mkRat (163293) 1000000))⟩,
    ⟨179, true, ((mkRat (104757) 500000))⟩,
    ⟨139, true, ((mkRat (39873) 200000))⟩,
    ⟨178, true, ((mkRat (94363) 500000))⟩,
    ⟨478, true, ((mkRat (196693) 1000000))⟩,
    ⟨279, true, ((mkRat (2347) 12500))⟩,
    ⟨489, true, ((mkRat (1786) 15625))⟩,
    ⟨19, false, ((mkRat (559201) 1000000))⟩,
    ⟨38, true, ((mkRat (93331) 200000))⟩,
    ⟨49, true, ((mkRat (373947) 1000000))⟩,
    ⟨39, true, ((mkRat (49259) 100000))⟩,
    ⟨123, true, ((mkRat (23843) 62500))⟩,
    ⟨348, false, ((mkRat (502841) 1000000))⟩,
    ⟨348, true, ((mkRat (347323) 1000000))⟩,
    ⟨379, true, ((mkRat (326019) 1000000))⟩,
    ⟨469, true, ((mkRat (122963) 1000000))⟩,
    ⟨49, false, ((mkRat (551837) 1000000))⟩,
    ⟨139, false, ((mkRat (31931) 100000))⟩,
    ⟨289, true, ((mkRat (2632) 15625))⟩,
    ⟨367, true, ((mkRat (479453) 1000000))⟩,
    ⟨39, false, ((mkRat (670413) 1000000))⟩,
    ⟨239, true, ((mkRat (172103) 1000000))⟩,
    ⟨479, true, ((mkRat (221753) 1000000))⟩,
    ⟨129, true, ((mkRat (379051) 1000000))⟩,
    ⟨38, false, ((mkRat (672467) 1000000))⟩,
    ⟨138, false, ((mkRat (297331) 500000))⟩,
    ⟨148, true, ((mkRat (125023) 1000000))⟩,
    ⟨127, true, ((mkRat (31053) 40000))⟩,
    ⟨137, true, ((mkRat (367449) 500000))⟩,
    ⟨28, true, ((mkRat (64663) 250000))⟩,
    ⟨149, true, ((mkRat (48049) 500000))⟩,
    ⟨234, true, ((mkRat (339197) 1000000))⟩,
    ⟨134, true, ((mkRat (250753) 1000000))⟩,
    ⟨236, true, ((mkRat (97817) 500000))⟩,
    ⟨389, true, ((mkRat (70069) 500000))⟩,
    ⟨267, true, ((mkRat (207007) 500000))⟩,
    ⟨19, true, ((mkRat (385757) 1000000))⟩,
    ⟨89, true, ((mkRat (163319) 1000000))⟩,
    ⟨179, true, ((mkRat (41927) 200000))⟩,
    ⟨139, true, ((mkRat (99759) 500000))⟩,
    ⟨178, true, ((mkRat (118) 625))⟩,
    ⟨478, true, ((mkRat (98381) 500000))⟩,
    ⟨279, true, ((mkRat (37573) 200000))⟩,
    ⟨489, true, ((mkRat (57159) 500000))⟩,
    ⟨19, false, ((mkRat (22367) 40000))⟩,
    ⟨38, true, ((mkRat (116719) 250000))⟩,
    ⟨49, true, ((mkRat (93513) 250000))⟩,
    ⟨39, true, ((mkRat (123157) 250000))⟩,
    ⟨123, true, ((mkRat (190817) 500000))⟩,
    ⟨348, false, ((mkRat (125693) 250000))⟩,
    ⟨348, true, ((mkRat (5429) 15625))⟩,
    ⟨379, true, ((mkRat (163069) 500000))⟩,
    ⟨469, true, ((mkRat (15373) 125000))⟩,
    ⟨49, false, ((mkRat (551807) 1000000))⟩,
    ⟨139, false, ((mkRat (319287) 1000000))⟩,
    ⟨289, true, ((mkRat (42121) 250000))⟩,
    ⟨367, true, ((mkRat (479549) 1000000))⟩,
    ⟨39, false, ((mkRat (335189) 500000))⟩,
    ⟨239, true, ((mkRat (21529) 125000))⟩,
    ⟨479, true, ((mkRat (55451) 250000))⟩,
    ⟨129, true, ((mkRat (3791) 10000))⟩,
    ⟨38, false, ((mkRat (33623) 50000))⟩,
    ⟨138, false, ((mkRat (297329) 500000))⟩,
    ⟨148, true, ((mkRat (12503) 100000))⟩,
    ⟨127, true, ((mkRat (3883) 5000))⟩,
    ⟨137, true, ((mkRat (735291) 1000000))⟩,
    ⟨28, true, ((mkRat (258743) 1000000))⟩,
    ⟨149, true, ((mkRat (9611) 100000))⟩,
    ⟨234, true, ((mkRat (339313) 1000000))⟩,
    ⟨134, true, ((mkRat (50153) 200000))⟩,
    ⟨236, true, ((mkRat (39143) 200000))⟩,
    ⟨389, true, ((mkRat (28041) 200000))⟩,
    ⟨267, true, ((mkRat (82827) 200000))⟩,
    ⟨19, true, ((mkRat (192913) 500000))⟩,
    ⟨89, true, ((mkRat (32667) 200000))⟩,
    ⟨179, true, ((mkRat (2621) 12500))⟩,
    ⟨139, true, ((mkRat (199597) 1000000))⟩,
    ⟨178, true, ((mkRat (188831) 1000000))⟩,
    ⟨478, true, ((mkRat (196787) 1000000))⟩,
    ⟨279, true, ((mkRat (18793) 100000))⟩,
    ⟨489, true, ((mkRat (57163) 500000))⟩,
    ⟨19, false, ((mkRat (559159) 1000000))⟩,
    ⟨38, true, ((mkRat (467009) 1000000))⟩,
    ⟨49, true, ((mkRat (374087) 1000000))⟩,
    ⟨39, true, ((mkRat (246329) 500000))⟩,
    ⟨123, true, ((mkRat (76343) 200000))⟩,
    ⟨348, false, ((mkRat (502747) 1000000))⟩,
    ⟨348, true, ((mkRat (347531) 1000000))⟩,
    ⟨379, true, ((mkRat (65241) 200000))⟩,
    ⟨469, true, ((mkRat (7687) 62500))⟩,
    ⟨49, false, ((mkRat (551789) 1000000))⟩,
    ⟨139, false, ((mkRat (39909) 125000))⟩,
    ⟨289, true, ((mkRat (42127) 250000))⟩,
    ⟨367, true, ((mkRat (479601) 1000000))⟩,
    ⟨39, false, ((mkRat (670359) 1000000))⟩,
    ⟨239, true, ((mkRat (10769) 62500))⟩,
    ⟨479, true, ((mkRat (221827) 1000000))⟩,
    ⟨129, true, ((mkRat (3033) 8000))⟩,
    ⟨38, false, ((mkRat (84057) 125000))⟩,
    ⟨138, false, ((mkRat (118931) 200000))⟩,
    ⟨148, true, ((mkRat (25007) 200000))⟩,
    ⟨127, true, ((mkRat (155347) 200000))⟩,
    ⟨137, true, ((mkRat (367741) 500000))⟩,
    ⟨28, true, ((mkRat (129399) 500000))⟩,
    ⟨149, true, ((mkRat (24029) 250000))⟩,
    ⟨234, true, ((mkRat (339379) 1000000))⟩,
    ⟨134, true, ((mkRat (62693) 250000))⟩,
    ⟨236, true, ((mkRat (195753) 1000000))⟩,
    ⟨389, true, ((mkRat (140243) 1000000))⟩,
    ⟨267, true, ((mkRat (414193) 1000000))⟩,
    ⟨19, true, ((mkRat (6029) 15625))⟩,
    ⟨89, true, ((mkRat (163343) 1000000))⟩,
    ⟨179, true, ((mkRat (104849) 500000))⟩,
    ⟨248, true, ((mkRat (100611) 200000))⟩,
    ⟨139, true, ((mkRat (199639) 1000000))⟩,
    ⟨478, true, ((mkRat (98399) 500000))⟩,
    ⟨279, true, ((mkRat (93983) 500000))⟩,
    ⟨489, true, ((mkRat (114331) 1000000))⟩,
    ⟨19, false, ((mkRat (559151) 1000000))⟩,
    ⟨49, true, ((mkRat (187053) 500000))⟩,
    ⟨39, true, ((mkRat (123169) 250000))⟩,
    ⟨123, true, ((mkRat (381753) 1000000))⟩,
    ⟨348, false, ((mkRat (31421) 62500))⟩,
    ⟨348, true, ((mkRat (173787) 500000))⟩,
    ⟨379, true, ((mkRat (326243) 1000000))⟩,
    ⟨469, true, ((mkRat (122997) 1000000))⟩,
    ⟨49, false, ((mkRat (27589) 50000))⟩,
    ⟨139, false, ((mkRat (9977) 31250))⟩,
    ⟨289, true, ((mkRat (168521) 1000000))⟩,
    ⟨367, true, ((mkRat (47963) 100000))⟩,
    ⟨268, true, ((mkRat (162131) 500000))⟩,
    ⟨39, false, ((mkRat (670349) 1000000))⟩,
    ⟨239, true, ((mkRat (172341) 1000000))⟩,
    ⟨479, true, ((mkRat (221839) 1000000))⟩,
    ⟨269, true, ((mkRat (39863) 250000))⟩,
    ⟨129, true, ((mkRat (379137) 1000000))⟩,
    ⟨138, false, ((mkRat (594653) 1000000))⟩,
    ⟨148, true, ((mkRat (62519) 500000))⟩,
    ⟨127, true, ((mkRat (776801) 1000000))⟩,
    ⟨137, true, ((mkRat (36779) 50000))⟩,
    ⟨67, true, ((mkRat (155623) 1000000))⟩,
    ⟨149, true, ((mkRat (2403) 25000))⟩,
    ⟨234, true, ((mkRat (33941) 100000))⟩,
    ⟨134, true, ((mkRat (10031) 40000))⟩,
    ⟨236, true, ((mkRat (48943) 250000))⟩,
    ⟨389, true, ((mkRat (140263) 1000000))⟩,
    ⟨267, true, ((mkRat (414223) 1000000))⟩,
    ⟨19, true, ((mkRat (385869) 1000000))⟩,
    ⟨89, true, ((mkRat (163349) 1000000))⟩,
    ⟨139, true, ((mkRat (199661) 1000000))⟩,
    ⟨478, true, ((mkRat (196803) 1000000))⟩,
    ⟨489, true, ((mkRat (57167) 500000))⟩,
    ⟨19, false, ((mkRat (111829) 200000))⟩,
    ⟨49, true, ((mkRat (93529) 250000))⟩,
    ⟨123, true, ((mkRat (95443) 250000))⟩,
    ⟨348, false, ((mkRat (502731) 1000000))⟩,
    ⟨348, true, ((mkRat (347597) 1000000))⟩,
    ⟨379, true, ((mkRat (326263) 1000000))⟩,
    ⟨469, true, ((mkRat (123) 1000))⟩,
    ⟨49, false, ((mkRat (551773) 1000000))⟩,
    ⟨129, false, ((mkRat (487039) 1000000))⟩,
    ⟨16, false, ((mkRat (88593) 250000))⟩,
    ⟨367, true, ((mkRat (239823) 500000))⟩,
    ⟨168, false, ((mkRat (315827) 1000000))⟩,
    ⟨168, true, ((mkRat (177027) 1000000))⟩,
    ⟨479, true, ((mkRat (44369) 200000))⟩,
    ⟨269, true, ((mkRat (159461) 1000000))⟩,
    ⟨129, true, ((mkRat (379143) 1000000))⟩]
theorem mmmm_node_rmmmmpmmmpStage0Records_eq : mmmm_node_rmmmmpmmmpStage0Records = mmmm_node_rmmmmpmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmmmpmmmpStage0Area0_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area1_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area2_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area3_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area4_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area5_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area6_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area7_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area8_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area9_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area10_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area11_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area12_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area13_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area14_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area15_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area16_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area17_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area18_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area19_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (228,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area20_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (240,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area21_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (252,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area22_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (264,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area23_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (276,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area24_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (288,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area25_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (300,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area26_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (312,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area27_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (324,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area28_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (336,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area29_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (348,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area30_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (360,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area31_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (372,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area32_checked :
    mmmm_node_rmmmmpmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records (384,5) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Area_checked :
    mmmm_node_rmmmmpmmmpStage0.area.check .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmmmpmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 5)] mmmm_node_rmmmmpmmmpStage0Records_eq (by decide +kernel) mmmm_node_rmmmmpmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpmmmpStage0Area0_checked, mmmm_node_rmmmmpmmmpStage0Area1_checked, mmmm_node_rmmmmpmmmpStage0Area2_checked, mmmm_node_rmmmmpmmmpStage0Area3_checked, mmmm_node_rmmmmpmmmpStage0Area4_checked, mmmm_node_rmmmmpmmmpStage0Area5_checked, mmmm_node_rmmmmpmmmpStage0Area6_checked, mmmm_node_rmmmmpmmmpStage0Area7_checked, mmmm_node_rmmmmpmmmpStage0Area8_checked, mmmm_node_rmmmmpmmmpStage0Area9_checked, mmmm_node_rmmmmpmmmpStage0Area10_checked, mmmm_node_rmmmmpmmmpStage0Area11_checked, mmmm_node_rmmmmpmmmpStage0Area12_checked, mmmm_node_rmmmmpmmmpStage0Area13_checked, mmmm_node_rmmmmpmmmpStage0Area14_checked, mmmm_node_rmmmmpmmmpStage0Area15_checked, mmmm_node_rmmmmpmmmpStage0Area16_checked, mmmm_node_rmmmmpmmmpStage0Area17_checked, mmmm_node_rmmmmpmmmpStage0Area18_checked, mmmm_node_rmmmmpmmmpStage0Area19_checked, mmmm_node_rmmmmpmmmpStage0Area20_checked, mmmm_node_rmmmmpmmmpStage0Area21_checked, mmmm_node_rmmmmpmmmpStage0Area22_checked, mmmm_node_rmmmmpmmmpStage0Area23_checked, mmmm_node_rmmmmpmmmpStage0Area24_checked, mmmm_node_rmmmmpmmmpStage0Area25_checked, mmmm_node_rmmmmpmmmpStage0Area26_checked, mmmm_node_rmmmmpmmmpStage0Area27_checked, mmmm_node_rmmmmpmmmpStage0Area28_checked, mmmm_node_rmmmmpmmmpStage0Area29_checked, mmmm_node_rmmmmpmmmpStage0Area30_checked, mmmm_node_rmmmmpmmmpStage0Area31_checked, mmmm_node_rmmmmpmmmpStage0Area32_checked]

theorem mmmm_node_rmmmmpmmmpStage0Factors0_checked :
    (listSlice mmmm_node_rmmmmpmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Factors1_checked :
    (listSlice mmmm_node_rmmmmpmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Factors2_checked :
    (listSlice mmmm_node_rmmmmpmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Factors3_checked :
    (listSlice mmmm_node_rmmmmpmmmpStage0.coordinate.factors (24,3)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Factors_checked : mmmm_node_rmmmmpmmmpStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpmmmpStage0Factors0_checked, mmmm_node_rmmmmpmmmpStage0Factors1_checked, mmmm_node_rmmmmpmmmpStage0Factors2_checked, mmmm_node_rmmmmpmmmpStage0Factors3_checked]

def mmmm_node_rmmmmpmmmpStage0CutData1 : List Cut := (mmmm_node_rmmmmpmmmpStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rmmmmpmmmpStage0CutBox1 : Box := [((mkRat (387871) 500000), (mkRat (883419) 1000000)), ((mkRat (101) 200), (mkRat (774079) 1000000)), ((mkRat (117451) 1000000), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18443) 40000)), ((mkRat (151639) 500000), (mkRat (690053) 1000000)), ((mkRat (222089) 250000), 1), ((mkRat (890271) 1000000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (24489) 31250)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))]
theorem mmmm_node_rmmmmpmmmpStage0Cut1_checked : fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0CutData1 = some mmmm_node_rmmmmpmmmpStage0CutBox1 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0CutData2 : List Cut := (mmmm_node_rmmmmpmmmpStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rmmmmpmmmpStage0CutBox2 : Box := [((mkRat (387871) 500000), (mkRat (883419) 1000000)), ((mkRat (101) 200), (mkRat (774079) 1000000)), ((mkRat (117451) 1000000), (mkRat (196873) 1000000)), ((mkRat (67939) 500000), (mkRat (106821) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18443) 40000)), ((mkRat (151639) 500000), (mkRat (690053) 1000000)), ((mkRat (230559) 250000), 1), ((mkRat (460289) 500000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (24489) 31250)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))]
theorem mmmm_node_rmmmmpmmmpStage0Cut2_checked : fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0CutBox1 mmmm_node_rmmmmpmmmpStage0CutData2 = some mmmm_node_rmmmmpmmmpStage0CutBox2 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0CutData3 : List Cut := (mmmm_node_rmmmmpmmmpStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rmmmmpmmmpStage0CutBox3 : Box := [((mkRat (387871) 500000), (mkRat (883419) 1000000)), ((mkRat (101) 200), (mkRat (774079) 1000000)), ((mkRat (117451) 1000000), (mkRat (196873) 1000000)), ((mkRat (67939) 500000), (mkRat (106821) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182277) 1000000), (mkRat (228261) 500000)), ((mkRat (38851) 125000), (mkRat (690053) 1000000)), ((mkRat (230559) 250000), 1), ((mkRat (460289) 500000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (25093) 40000), (mkRat (772251) 1000000)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))]
theorem mmmm_node_rmmmmpmmmpStage0Cut3_checked : fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0CutBox2 mmmm_node_rmmmmpmmmpStage0CutData3 = some mmmm_node_rmmmmpmmmpStage0CutBox3 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0CutData4 : List Cut := (mmmm_node_rmmmmpmmmpStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rmmmmpmmmpStage0CutBox4 : Box := [((mkRat (387871) 500000), (mkRat (883419) 1000000)), ((mkRat (101) 200), (mkRat (774079) 1000000)), ((mkRat (117451) 1000000), (mkRat (196873) 1000000)), ((mkRat (67939) 500000), (mkRat (106821) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182277) 1000000), (mkRat (228261) 500000)), ((mkRat (323423) 1000000), (mkRat (690053) 1000000)), ((mkRat (230559) 250000), 1), ((mkRat (460289) 500000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (25093) 40000), (mkRat (191309) 250000)), ((mkRat (495551) 1000000), (mkRat (315159) 500000)), ((mkRat (602639) 1000000), (mkRat (18507) 25000))]
theorem mmmm_node_rmmmmpmmmpStage0Cut4_checked : fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0CutBox3 mmmm_node_rmmmmpmmmpStage0CutData4 = some mmmm_node_rmmmmpmmmpStage0CutBox4 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0CutData5 : List Cut := (mmmm_node_rmmmmpmmmpStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rmmmmpmmmpStage0CutBox5 : Box := [((mkRat (789359) 1000000), (mkRat (883419) 1000000)), ((mkRat (101) 200), (mkRat (774079) 1000000)), ((mkRat (117451) 1000000), (mkRat (196873) 1000000)), ((mkRat (67939) 500000), (mkRat (106821) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182277) 1000000), (mkRat (228261) 500000)), ((mkRat (20343) 50000), (mkRat (332639) 500000)), ((mkRat (230559) 250000), 1), ((mkRat (460289) 500000), 1), ((mkRat (426571) 500000), (mkRat (894627) 1000000)), ((mkRat (25093) 40000), (mkRat (191309) 250000)), ((mkRat (495551) 1000000), (mkRat (315159) 500000)), ((mkRat (602639) 1000000), (mkRat (357001) 500000))]
theorem mmmm_node_rmmmmpmmmpStage0Cut5_checked : fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0CutBox4 mmmm_node_rmmmmpmmmpStage0CutData5 = some mmmm_node_rmmmmpmmmpStage0CutBox5 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0CutData6 : List Cut := (mmmm_node_rmmmmpmmmpStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rmmmmpmmmpStage0CutBox6 : Box := [((mkRat (789359) 1000000), (mkRat (883419) 1000000)), ((mkRat (101) 200), (mkRat (774079) 1000000)), ((mkRat (117451) 1000000), (mkRat (196873) 1000000)), ((mkRat (67939) 500000), (mkRat (106821) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182277) 1000000), (mkRat (453851) 1000000)), ((mkRat (20343) 50000), (mkRat (657099) 1000000)), ((mkRat (230559) 250000), 1), ((mkRat (460289) 500000), 1), ((mkRat (426571) 500000), (mkRat (894627) 1000000)), ((mkRat (138533) 200000), (mkRat (191309) 250000)), ((mkRat (263011) 500000), (mkRat (315159) 500000)), ((mkRat (602639) 1000000), (mkRat (357001) 500000))]
theorem mmmm_node_rmmmmpmmmpStage0Cut6_checked : fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0CutBox5 mmmm_node_rmmmmpmmmpStage0CutData6 = some mmmm_node_rmmmmpmmmpStage0CutBox6 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0CutData7 : List Cut := (mmmm_node_rmmmmpmmmpStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rmmmmpmmmpStage0CutBox7 : Box := [((mkRat (789359) 1000000), (mkRat (873593) 1000000)), ((mkRat (523923) 1000000), (mkRat (730683) 1000000)), ((mkRat (60071) 500000), (mkRat (196873) 1000000)), ((mkRat (39617) 250000), (mkRat (106821) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182277) 1000000), (mkRat (453851) 1000000)), ((mkRat (20343) 50000), (mkRat (657099) 1000000)), ((mkRat (230559) 250000), 1), ((mkRat (460289) 500000), 1), ((mkRat (426571) 500000), (mkRat (894627) 1000000)), ((mkRat (138533) 200000), (mkRat (191309) 250000)), ((mkRat (263011) 500000), (mkRat (315159) 500000)), ((mkRat (602639) 1000000), (mkRat (357001) 500000))]
theorem mmmm_node_rmmmmpmmmpStage0Cut7_checked : fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0CutBox6 mmmm_node_rmmmmpmmmpStage0CutData7 = some mmmm_node_rmmmmpmmmpStage0CutBox7 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0CutData8 : List Cut := (mmmm_node_rmmmmpmmmpStage0.coordinate.updates.drop 35).take 5
def mmmm_node_rmmmmpmmmpStage0CutBox8 : Box := [((mkRat (789359) 1000000), (mkRat (873593) 1000000)), ((mkRat (523923) 1000000), (mkRat (730683) 1000000)), ((mkRat (60071) 500000), (mkRat (87657) 500000)), ((mkRat (39617) 250000), (mkRat (211237) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (102801) 500000), (mkRat (453851) 1000000)), ((mkRat (20343) 50000), (mkRat (657099) 1000000)), ((mkRat (947231) 1000000), 1), ((mkRat (236207) 250000), 1), ((mkRat (426571) 500000), (mkRat (894627) 1000000)), ((mkRat (138533) 200000), (mkRat (191309) 250000)), ((mkRat (263011) 500000), (mkRat (315159) 500000)), ((mkRat (602639) 1000000), (mkRat (357001) 500000))]
theorem mmmm_node_rmmmmpmmmpStage0Cut8_checked : fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0CutBox7 mmmm_node_rmmmmpmmmpStage0CutData8 = some mmmm_node_rmmmmpmmmpStage0CutBox8 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0CutData9 : List Cut := (mmmm_node_rmmmmpmmmpStage0.coordinate.updates.drop 40).take 5
def mmmm_node_rmmmmpmmmpStage0CutBox9 : Box := [((mkRat (789359) 1000000), (mkRat (873593) 1000000)), ((mkRat (523923) 1000000), (mkRat (730683) 1000000)), ((mkRat (60071) 500000), (mkRat (87657) 500000)), ((mkRat (39617) 250000), (mkRat (211237) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (102801) 500000), (mkRat (448937) 1000000)), ((mkRat (20343) 50000), (mkRat (657099) 1000000)), ((mkRat (947231) 1000000), 1), ((mkRat (236207) 250000), 1), ((mkRat (426571) 500000), (mkRat (447151) 500000)), ((mkRat (138533) 200000), (mkRat (191309) 250000)), ((mkRat (537707) 1000000), (mkRat (629187) 1000000)), ((mkRat (123671) 200000), (mkRat (357001) 500000))]
theorem mmmm_node_rmmmmpmmmpStage0Cut9_checked : fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0CutBox8 mmmm_node_rmmmmpmmmpStage0CutData9 = some mmmm_node_rmmmmpmmmpStage0CutBox9 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0CutData10 : List Cut := (mmmm_node_rmmmmpmmmpStage0.coordinate.updates.drop 45).take 5
def mmmm_node_rmmmmpmmmpStage0CutBox10 : Box := [((mkRat (789359) 1000000), (mkRat (873593) 1000000)), ((mkRat (523923) 1000000), (mkRat (730683) 1000000)), ((mkRat (60071) 500000), (mkRat (87657) 500000)), ((mkRat (39617) 250000), (mkRat (211237) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (102801) 500000), (mkRat (448937) 1000000)), ((mkRat (20343) 50000), (mkRat (318513) 500000)), ((mkRat (947231) 1000000), 1), ((mkRat (47357) 50000), 1), ((mkRat (426571) 500000), (mkRat (447151) 500000)), ((mkRat (138533) 200000), (mkRat (91993) 125000)), ((mkRat (537707) 1000000), (mkRat (599039) 1000000)), ((mkRat (123671) 200000), (mkRat (686839) 1000000))]
theorem mmmm_node_rmmmmpmmmpStage0Cut10_checked : fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0CutBox9 mmmm_node_rmmmmpmmmpStage0CutData10 = some mmmm_node_rmmmmpmmmpStage0CutBox10 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0CutData11 : List Cut := (mmmm_node_rmmmmpmmmpStage0.coordinate.updates.drop 50).take 5
def mmmm_node_rmmmmpmmmpStage0CutBox11 : Box := [((mkRat (10409) 12500), (mkRat (873593) 1000000)), ((mkRat (523923) 1000000), (mkRat (316951) 500000)), ((mkRat (60071) 500000), (mkRat (87657) 500000)), ((mkRat (39617) 250000), (mkRat (211237) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (102801) 500000), (mkRat (213171) 500000)), ((mkRat (410153) 1000000), (mkRat (318513) 500000)), ((mkRat (947231) 1000000), 1), ((mkRat (47357) 50000), 1), ((mkRat (876973) 1000000), (mkRat (447151) 500000)), ((mkRat (138533) 200000), (mkRat (91993) 125000)), ((mkRat (537707) 1000000), (mkRat (599039) 1000000)), ((mkRat (123671) 200000), (mkRat (686839) 1000000))]
theorem mmmm_node_rmmmmpmmmpStage0Cut11_checked : fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0CutBox10 mmmm_node_rmmmmpmmmpStage0CutData11 = some mmmm_node_rmmmmpmmmpStage0CutBox11 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0CutData12 : List Cut := (mmmm_node_rmmmmpmmmpStage0.coordinate.updates.drop 55).take 5
def mmmm_node_rmmmmpmmmpStage0CutBox12 : Box := [((mkRat (10409) 12500), (mkRat (873593) 1000000)), ((mkRat (523923) 1000000), (mkRat (316951) 500000)), ((mkRat (60071) 500000), (mkRat (87657) 500000)), ((mkRat (39617) 250000), (mkRat (211237) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (102801) 500000), (mkRat (4137) 10000)), ((mkRat (411491) 1000000), (mkRat (622909) 1000000)), ((mkRat (947231) 1000000), 1), ((mkRat (47357) 50000), 1), ((mkRat (876973) 1000000), (mkRat (447151) 500000)), ((mkRat (707049) 1000000), (mkRat (91993) 125000)), ((mkRat (273003) 500000), (mkRat (599039) 1000000)), ((mkRat (123671) 200000), (mkRat (686839) 1000000))]
theorem mmmm_node_rmmmmpmmmpStage0Cut12_checked : fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0CutBox11 mmmm_node_rmmmmpmmmpStage0CutData12 = some mmmm_node_rmmmmpmmmpStage0CutBox12 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0CutData13 : List Cut := (mmmm_node_rmmmmpmmmpStage0.coordinate.updates.drop 60).take 5
def mmmm_node_rmmmmpmmmpStage0CutBox13 : Box := [((mkRat (10409) 12500), (mkRat (839677) 1000000)), ((mkRat (154081) 250000), (mkRat (316951) 500000)), ((mkRat (14671) 100000), (mkRat (87657) 500000)), ((mkRat (39617) 250000), (mkRat (211237) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (102801) 500000), (mkRat (380849) 1000000)), ((mkRat (411491) 1000000), (mkRat (622909) 1000000)), ((mkRat (947231) 1000000), 1), ((mkRat (47357) 50000), 1), ((mkRat (876973) 1000000), (mkRat (447151) 500000)), ((mkRat (707049) 1000000), (mkRat (91993) 125000)), ((mkRat (273003) 500000), (mkRat (599039) 1000000)), ((mkRat (123671) 200000), (mkRat (686839) 1000000))]
theorem mmmm_node_rmmmmpmmmpStage0Cut13_checked : fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0CutBox12 mmmm_node_rmmmmpmmmpStage0CutData13 = some mmmm_node_rmmmmpmmmpStage0CutBox13 := by
  decide +kernel

def mmmm_node_rmmmmpmmmpStage0CutData14 : List Cut := (mmmm_node_rmmmmpmmmpStage0.coordinate.updates.drop 65).take 1
def mmmm_node_rmmmmpmmmpStage0CutBox14 : Box := [((mkRat (10409) 12500), (mkRat (839677) 1000000)), ((mkRat (154081) 250000), (mkRat (316951) 500000)), ((mkRat (14671) 100000), (mkRat (87657) 500000)), ((mkRat (41541) 200000), (mkRat (211237) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (102801) 500000), (mkRat (380849) 1000000)), ((mkRat (411491) 1000000), (mkRat (622909) 1000000)), ((mkRat (947231) 1000000), 1), ((mkRat (47357) 50000), 1), ((mkRat (876973) 1000000), (mkRat (447151) 500000)), ((mkRat (707049) 1000000), (mkRat (91993) 125000)), ((mkRat (273003) 500000), (mkRat (599039) 1000000)), ((mkRat (123671) 200000), (mkRat (686839) 1000000))]
theorem mmmm_node_rmmmmpmmmpStage0Cut14_checked : fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0CutBox13 mmmm_node_rmmmmpmmmpStage0CutData14 = some mmmm_node_rmmmmpmmmpStage0CutBox14 := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmpStage0Cuts_checked :
    fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0.coordinate.updates = some mmmm_node_rmmmmpmmmpStage0.coordinate.final := by
  let chunks := (mmmm_node_rmmmmpmmmpStage0CutData1 ++ (mmmm_node_rmmmmpmmmpStage0CutData2 ++ (mmmm_node_rmmmmpmmmpStage0CutData3 ++ (mmmm_node_rmmmmpmmmpStage0CutData4 ++ (mmmm_node_rmmmmpmmmpStage0CutData5 ++ (mmmm_node_rmmmmpmmmpStage0CutData6 ++ (mmmm_node_rmmmmpmmmpStage0CutData7 ++ (mmmm_node_rmmmmpmmmpStage0CutData8 ++ (mmmm_node_rmmmmpmmmpStage0CutData9 ++ (mmmm_node_rmmmmpmmmpStage0CutData10 ++ (mmmm_node_rmmmmpmmmpStage0CutData11 ++ (mmmm_node_rmmmmpmmmpStage0CutData12 ++ (mmmm_node_rmmmmpmmmpStage0CutData13 ++ (mmmm_node_rmmmmpmmmpStage0CutData14))))))))))))))
  have hUpdates : chunks = mmmm_node_rmmmmpmmmpStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rmmmmpmmmpStage0CutBox14 = mmmm_node_rmmmmpmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0Input updates = some mmmm_node_rmmmmpmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rmmmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rmmmmpmmmpStage0Cut1_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmpStage0Cut2_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmpStage0Cut3_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmpStage0Cut4_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmpStage0Cut5_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmpStage0Cut6_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmpStage0Cut7_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmpStage0Cut8_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmpStage0Cut9_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmpStage0Cut10_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmpStage0Cut11_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmpStage0Cut12_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmpStage0Cut13_checked (mmmm_node_rmmmmpmmmpStage0Cut14_checked)))))))))))))))

theorem mmmm_node_rmmmmpmmmpStage0Coordinate_checked :
    mmmm_node_rmmmmpmmmpStage0.coordinate.check .mmmm mmmm_node_rmmmmpmmmpStage0Input mmmm_node_rmmmmpmmmpStage0Facts4 mmmm_node_rmmmmpmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rmmmmpmmmpStage0Factors_checked mmmm_node_rmmmmpmmmpStage0Cuts_checked

theorem mmmm_node_rmmmmpmmmpStage0_checked : mmmm_node_rmmmmpmmmpStage0.check .mmmm mmmm_node_rmmmmpmmmpStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rmmmmpmmmpStage0Signs_checked mmmm_node_rmmmmpmmmpStage0Area_checked (mmmm_node_rmmmmpmmmpStage0Records_eq ▸ mmmm_node_rmmmmpmmmpStage0Coordinate_checked)

theorem mmmm_node_rmmmmpmmmpEnd_checked : mmmm_node_rmmmmpmmmpEnd.check .mmmm [((mkRat (387871) 500000), (mkRat (455773) 500000)), ((mkRat (409321) 1000000), (mkRat (395909) 500000)), ((mkRat (7339) 62500), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18443) 40000)), ((mkRat (151639) 500000), (mkRat (690053) 1000000)), ((mkRat (222089) 250000), 1), ((mkRat (890271) 1000000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (24489) 31250)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))) = true := by
  apply CoordinateLeaf.check_of_parts mmmm_node_rmmmmpmmmpStage0_checked
  decide +kernel

def mmmm_node_rmmmmpmmmp : Branch :=
  .coordinateEnd mmmm_node_rmmmmpmmmpEnd

theorem mmmm_node_rmmmmpmmmp_checked : mmmm_node_rmmmmpmmmp.check .mmmm [((mkRat (387871) 500000), (mkRat (455773) 500000)), ((mkRat (409321) 1000000), (mkRat (395909) 500000)), ((mkRat (7339) 62500), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18443) 40000)), ((mkRat (151639) 500000), (mkRat (690053) 1000000)), ((mkRat (222089) 250000), 1), ((mkRat (890271) 1000000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (24489) 31250)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))) = true := by
  change mmmm_node_rmmmmpmmmpEnd.check .mmmm [((mkRat (387871) 500000), (mkRat (455773) 500000)), ((mkRat (409321) 1000000), (mkRat (395909) 500000)), ((mkRat (7339) 62500), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18443) 40000)), ((mkRat (151639) 500000), (mkRat (690053) 1000000)), ((mkRat (222089) 250000), 1), ((mkRat (890271) 1000000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (24489) 31250)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))) = true
  rw [mmmm_node_rmmmmpmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
