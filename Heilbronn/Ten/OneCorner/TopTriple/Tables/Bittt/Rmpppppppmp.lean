module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppppppmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppppppmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-102312427451) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-4203307363) 50000000000)),
    .box (0, 4, 9) false ((mkRat (-207648957701) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (-100444388731) 500000000000)),
    .box (0, 5, 8) false ((mkRat (-68620085119) 1000000000000)),
    .box (0, 5, 9) false ((mkRat (-39388450953) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-7445488919) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (23377128159) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-18711357403) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-18457934599) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-265186571703) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-226446566463) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-1588330051) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-27766295911) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-47346418853) 250000000000)),
    .box (4, 5, 6) true ((mkRat (-8629412009) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-15595403609) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-32961906363) 500000000000)),
    .box (4, 6, 7) true ((mkRat (20883165001) 250000000000)),
    .box (5, 6, 7) true ((mkRat (85600981391) 1000000000000)),
    .box (5, 6, 8) true ((mkRat (37485918451) 1000000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 5, .triangle (0, 1, 2), 5, true⟩],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (705959) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (283062026599) 500000000000))),
    (.floor (0, 1, 8) false, ((mkRat (416742422839) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (35260744519) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (901885514973) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (52337601589) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (895777) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (395207) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (222386493797) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (895777) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (48551711) 50000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (37751287) 50000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (431535911) 500000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (355140539489) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (143678962381) 200000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (54239510337) 100000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (532010547773) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (739967) 1000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (379080456639) 1000000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (590985696533) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (533516207) 1000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (476383829) 1000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [16, 7, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (362303) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [46, 31, 22], ⟨areaIndex (1, 4, 9), false, ((mkRat (193081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [15, 2, 16, 0, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (51129) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [28, 0, 52, 10, 39], ⟨areaIndex (1, 3, 6), true, ((mkRat (99551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 5⟩), [23, 8, 47, 36, 39], ⟨areaIndex (2, 3, 4), true, ((mkRat (79599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [25, 1, 19, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (381737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [25, 1, 19, 8, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (309643) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [26, 1, 20, 8, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (75993) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [27, 56, 31, 8, 48], ⟨areaIndex (0, 4, 9), true, ((mkRat (265163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [27, 19, 31, 55, 51], ⟨areaIndex (3, 4, 7), true, ((mkRat (79563) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [59, 4, 19, 11, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (59789) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [59, 22, 31, 60, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (151417) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 7), [55, 13, 59, 3, 19, 10, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (203037) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [19, 14, 31, 5, 22, 57, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (8181) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [9, 17, 28, 50, 10, 16, 42], ⟨areaIndex (0, 5, 6), true, ((mkRat (14143) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 18, 54, 2, 8, 16, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (119817) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 31, 8, 22, 1, 61, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (360471) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 32, 55, 14, 1, 30, 38], ⟨areaIndex (1, 8, 9), true, ((mkRat (65447) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [55, 38, 35], ⟨areaIndex (0, 1, 3), false, ((mkRat (196901) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [53, 10, 68], ⟨areaIndex (0, 1, 6), false, ((mkRat (395977) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (37393) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [59, 8, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (71413) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 58, 66], ⟨areaIndex (0, 4, 7), true, ((mkRat (359317) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [66, 14, 33], ⟨areaIndex (0, 7, 8), true, ((mkRat (546471) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [24, 17, 53], ⟨areaIndex (1, 2, 3), true, ((mkRat (285551) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 63, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (9903) 31250))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [22, 67, 33], ⟨areaIndex (1, 7, 8), true, ((mkRat (158447) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 61, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (337417) 1000000))⟩⟩,
    ⟨.support (.relation (.supportQuad (7, 1, 4, 8) [9] false 0)) ⟨areaIndex (1, 7, 8), areaIndex (1, 4, 7), areaIndex (4, 7, 8), (mkRat (2697) 5000)⟩, [76, 46], ⟨areaIndex (4, 7, 8), true, ((mkRat (47093) 500000))⟩⟩,
    ⟨.relation (.anchorQuad false), [55], ⟨areaIndex (1, 2, 3), false, ((mkRat (618263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [68, 53, 10, 70, 72, 75, 77], ⟨areaIndex (4, 6, 7), true, ((mkRat (181877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, true⟩, [35, 18, 12, 2, 68, 38], ⟨areaIndex (0, 3, 5), false, ((mkRat (374831) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [35, 18, 12, 2, 70, 62], ⟨areaIndex (0, 5, 6), true, ((mkRat (118173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [69, 21, 82, 2, 72, 75, 80], ⟨areaIndex (4, 5, 7), true, ((mkRat (14783) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [81, 28, 82, 10, 0, 65], ⟨areaIndex (1, 3, 6), true, ((mkRat (51221) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [81, 28, 82, 10, 72, 77, 83], ⟨areaIndex (4, 6, 7), true, ((mkRat (194349) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [40, 31, 66, 58, 71, 77], ⟨areaIndex (3, 7, 9), true, ((mkRat (179401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 7, 8, false⟩, [40, 31, 66, 58, 73, 78], ⟨areaIndex (7, 8, 9), true, ((mkRat (49111) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 1, 4, true⟩, [41, 87, 14, 66, 1, 75, 20], ⟨areaIndex (1, 4, 9), true, ((mkRat (37009) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [46, 31, 22, 88, 0, 8, 71], ⟨areaIndex (0, 3, 9), true, ((mkRat (1801) 3125))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 4, false⟩, [46, 31, 22, 88, 1, 40], ⟨areaIndex (0, 4, 9), false, ((mkRat (371149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [48, 31, 86, 27, 8, 72], ⟨areaIndex (0, 4, 9), true, ((mkRat (282481) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (66) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (129825998581) 200000000000))⟩, ⟨.seed (.floor (1, 2, 4) true), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (532010547773) 1000000000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1156) 625)⟩, [74, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (201813) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [31, 91, 66], ⟨areaIndex (0, 4, 7), true, ((mkRat (45997) 62500))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 88, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (83509) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 86, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (365401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [71, 1, 93, 0, 38], ⟨areaIndex (0, 1, 7), true, ((mkRat (318821) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [95, 1, 94, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (467179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [95, 1, 94, 8, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (94737) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 88, 8, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (18733) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 5, 7⟩), [49, 35, 94, 12, 98], ⟨areaIndex (1, 4, 5), false, ((mkRat (207423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [27, 98, 31, 8, 90], ⟨areaIndex (3, 4, 7), true, ((mkRat (51987) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [101, 96, 94, 71, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (445461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [27, 66, 31, 89, 90], ⟨areaIndex (3, 7, 9), true, ((mkRat (117367) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [31, 14, 32, 66, 90], ⟨areaIndex (7, 8, 9), true, ((mkRat (113627) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 4 7), [101, 2, 94, 9, 102, 12, 44], ⟨areaIndex (0, 5, 7), true, ((mkRat (51683) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [9, 17, 28, 50, 10, 16, 79], ⟨areaIndex (0, 5, 6), true, ((mkRat (32867) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 18, 92, 2, 8, 16, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (124241) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [101, 2, 98, 107, 71, 18, 38], ⟨areaIndex (1, 5, 7), true, ((mkRat (171) 1000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 85, 97, 13, 1, 29, 38], ⟨areaIndex (1, 6, 7), true, ((mkRat (177027) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 31, 8, 22, 1, 103, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (80833) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 4 7), [1, 104, 94, 14, 96, 32, 40], ⟨areaIndex (1, 8, 9), true, ((mkRat (70717) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [97, 38, 35], ⟨areaIndex (0, 1, 3), false, ((mkRat (899063) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [107, 112, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (340911) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [94, 40, 35], ⟨areaIndex (0, 1, 7), false, ((mkRat (924243) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 106], ⟨areaIndex (0, 1, 6), true, ((mkRat (79367) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [101, 8, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (454709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 99, 110], ⟨areaIndex (0, 4, 7), true, ((mkRat (796893) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 110], ⟨areaIndex (0, 4, 9), false, ((mkRat (365907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [110, 14, 104], ⟨areaIndex (0, 7, 8), true, ((mkRat (76349) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [101, 97, 46], ⟨areaIndex (1, 3, 7), true, ((mkRat (251997) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 7)), [49, 94, 100], ⟨areaIndex (1, 5, 7), false, ((mkRat (349771) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [22, 111, 104], ⟨areaIndex (1, 7, 8), true, ((mkRat (348061) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 103, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (210367) 500000))⟩⟩,
    ⟨.support (.relation (.supportQuad (7, 1, 4, 8) [9] false 0)) ⟨areaIndex (1, 7, 8), areaIndex (1, 4, 7), areaIndex (4, 7, 8), (mkRat (2697) 5000)⟩, [122, 46], ⟨areaIndex (4, 7, 8), true, ((mkRat (2069) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [112, 107, 9, 2, 117, 94, 123], ⟨areaIndex (4, 5, 7), true, ((mkRat (203483) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [112, 84, 10, 115, 117, 94, 123], ⟨areaIndex (4, 6, 7), true, ((mkRat (417389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [35, 18, 12, 2, 13, 109, 126], ⟨areaIndex (5, 6, 7), true, ((mkRat (115383) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 6, false⟩, [114, 108, 105, 2, 115, 13], ⟨areaIndex (0, 5, 6), true, ((mkRat (75689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [113, 28, 128, 10, 0, 107], ⟨areaIndex (1, 3, 6), true, ((mkRat (56619) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [113, 28, 128, 10, 117, 123, 125], ⟨areaIndex (4, 6, 7), true, ((mkRat (57901) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [40, 31, 110, 99, 116, 123], ⟨areaIndex (3, 7, 9), true, ((mkRat (246021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 7, 8, false⟩, [40, 31, 110, 99, 119, 124], ⟨areaIndex (7, 8, 9), true, ((mkRat (114259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 1, 4, true⟩, [41, 132, 14, 110, 1, 94, 20], ⟨areaIndex (1, 4, 9), true, ((mkRat (1931) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [46, 31, 22, 133, 0, 8, 116], ⟨areaIndex (0, 3, 9), true, ((mkRat (313027) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 17, 129], ⟨areaIndex (1, 2, 3), true, ((mkRat (149619) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 133, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (1064) 3125))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 131, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (432021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 7⟩), [120, 1, 136, 0, 44], ⟨areaIndex (0, 1, 7), true, ((mkRat (44757) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 5⟩), [135, 18, 16, 97, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (131411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [137, 1, 136, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (61931) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [137, 1, 136, 8, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (401879) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [44, 40, 136, 8, 137], ⟨areaIndex (0, 1, 4), false, ((mkRat (176021) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [44, 40, 137, 1, 8], ⟨areaIndex (1, 4, 7), false, ((mkRat (375469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 133, 8, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (77663) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [27, 141, 31, 8, 118], ⟨areaIndex (3, 4, 7), true, ((mkRat (433511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 6, 7⟩), [21, 105, 2, 127, 121], ⟨areaIndex (0, 5, 6), true, ((mkRat (171293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [145, 138, 136, 116, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (134769) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [27, 110, 31, 134, 118], ⟨areaIndex (3, 7, 9), true, ((mkRat (261843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [31, 14, 32, 110, 118], ⟨areaIndex (7, 8, 9), true, ((mkRat (3159) 25000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 4 7), [145, 2, 136, 9, 147, 12, 44], ⟨areaIndex (0, 5, 7), true, ((mkRat (437979) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [145, 2, 141, 139, 116, 18, 38], ⟨areaIndex (1, 5, 7), true, ((mkRat (193841) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 5 6), [2, 130, 21, 141, 146, 136, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (92441) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 31, 8, 22, 1, 148, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (209191) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [140, 38, 142], ⟨areaIndex (0, 1, 3), false, ((mkRat (827629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [139, 154, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (301609) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [136, 40, 142], ⟨areaIndex (0, 1, 7), false, ((mkRat (437317) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [145, 8, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (118081) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 153], ⟨areaIndex (0, 4, 9), false, ((mkRat (35169) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 148, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (447843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, true⟩, [154, 139, 9, 2, 1, 140], ⟨areaIndex (1, 4, 5), true, ((mkRat (24993) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [142, 160, 12, 2, 0, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (424749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 6, false⟩, [156, 151, 150, 2, 152, 13], ⟨areaIndex (0, 5, 6), true, ((mkRat (3901) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [155, 28, 162, 10, 0, 139], ⟨areaIndex (1, 3, 6), true, ((mkRat (129099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [40, 31, 153, 144, 157, 159], ⟨areaIndex (3, 7, 9), true, ((mkRat (267991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 1, 4, true⟩, [41, 149, 14, 153, 1, 136, 20], ⟨areaIndex (1, 4, 9), true, ((mkRat (158493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [143, 31, 22, 165, 0, 8, 157], ⟨areaIndex (0, 3, 9), true, ((mkRat (636591) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [160, 12, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (71493) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 17, 163], ⟨areaIndex (1, 2, 3), true, ((mkRat (315099) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 165, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (344493) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 164, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (453991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 5⟩), [140, 2, 139, 167, 154], ⟨areaIndex (1, 4, 5), true, ((mkRat (101079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 5⟩), [168, 171, 16, 140, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (143671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [170, 167, 169, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (510411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [170, 167, 169, 8, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (12938) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [44, 40, 169, 8, 170], ⟨areaIndex (0, 1, 4), false, ((mkRat (163517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [44, 40, 170, 167, 169], ⟨areaIndex (0, 3, 4), false, ((mkRat (477999) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 167, 165, 8, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (159337) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [27, 174, 31, 8, 158], ⟨areaIndex (3, 4, 7), true, ((mkRat (228727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [27, 153, 31, 166, 158], ⟨areaIndex (3, 7, 9), true, ((mkRat (139487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [31, 14, 32, 153, 158], ⟨areaIndex (7, 8, 9), true, ((mkRat (33807) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 31, 8, 22, 167, 179, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (215511) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [173, 176, 175], ⟨areaIndex (0, 1, 3), false, ((mkRat (772621) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [171, 12, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (287079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [178, 8, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (496267) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 181], ⟨areaIndex (0, 4, 9), false, ((mkRat (6781) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 179, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (232487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, true⟩, [182, 172, 161, 2, 183, 173], ⟨areaIndex (1, 4, 5), true, ((mkRat (114821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [40, 31, 181, 177, 184, 186], ⟨areaIndex (3, 7, 9), true, ((mkRat (57137) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 1, 4, true⟩, [41, 180, 14, 181, 183, 169, 20], ⟨areaIndex (1, 4, 9), true, ((mkRat (162879) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [187, 12, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (300821) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 189, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (348879) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 188, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (94337) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [192, 190, 191, 8, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (26817) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [44, 40, 191, 8, 190], ⟨areaIndex (3, 4, 7), false, ((mkRat (1201) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [44, 185, 27, 190, 8], ⟨areaIndex (1, 4, 9), false, ((mkRat (84491) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [195, 40, 31, 190, 191], ⟨areaIndex (0, 4, 9), false, ((mkRat (168923) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [27, 193, 31, 8, 196], ⟨areaIndex (3, 4, 7), true, ((mkRat (484489) 1000000))⟩⟩]⟩, .interval 197 194⟩

def bittt_node_rmpppppppmpEndInput : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (28491) 50000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (755287) 1000000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))]

def bittt_node_rmpppppppmpEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmpppppppmpEndSignData1 : List SignStep := (bittt_node_rmpppppppmpEnd.signs.drop 0).take 8
def bittt_node_rmpppppppmpEndFacts1 : List SFact := bittt_node_rmpppppppmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmpEndFacts0
theorem bittt_node_rmpppppppmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts0 bittt_node_rmpppppppmpEndSignData1 = some bittt_node_rmpppppppmpEndFacts1 := by
  decide +kernel

def bittt_node_rmpppppppmpEndSignData2 : List SignStep := (bittt_node_rmpppppppmpEnd.signs.drop 8).take 8
def bittt_node_rmpppppppmpEndFacts2 : List SFact := bittt_node_rmpppppppmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmpEndFacts1
theorem bittt_node_rmpppppppmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts1 bittt_node_rmpppppppmpEndSignData2 = some bittt_node_rmpppppppmpEndFacts2 := by
  decide +kernel

def bittt_node_rmpppppppmpEndSignData3 : List SignStep := (bittt_node_rmpppppppmpEnd.signs.drop 16).take 8
def bittt_node_rmpppppppmpEndFacts3 : List SFact := bittt_node_rmpppppppmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmpEndFacts2
theorem bittt_node_rmpppppppmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts2 bittt_node_rmpppppppmpEndSignData3 = some bittt_node_rmpppppppmpEndFacts3 := by
  decide +kernel

def bittt_node_rmpppppppmpEndSignData4 : List SignStep := (bittt_node_rmpppppppmpEnd.signs.drop 24).take 8
def bittt_node_rmpppppppmpEndFacts4 : List SFact := bittt_node_rmpppppppmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmpEndFacts3
theorem bittt_node_rmpppppppmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts3 bittt_node_rmpppppppmpEndSignData4 = some bittt_node_rmpppppppmpEndFacts4 := by
  decide +kernel

def bittt_node_rmpppppppmpEndSignData5 : List SignStep := (bittt_node_rmpppppppmpEnd.signs.drop 32).take 8
def bittt_node_rmpppppppmpEndFacts5 : List SFact := bittt_node_rmpppppppmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmpEndFacts4
theorem bittt_node_rmpppppppmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts4 bittt_node_rmpppppppmpEndSignData5 = some bittt_node_rmpppppppmpEndFacts5 := by
  decide +kernel

def bittt_node_rmpppppppmpEndSignData6 : List SignStep := (bittt_node_rmpppppppmpEnd.signs.drop 40).take 2
def bittt_node_rmpppppppmpEndFacts6 : List SFact := bittt_node_rmpppppppmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmpEndFacts5
theorem bittt_node_rmpppppppmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts5 bittt_node_rmpppppppmpEndSignData6 = some bittt_node_rmpppppppmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts0 bittt_node_rmpppppppmpEnd.signs = some bittt_node_rmpppppppmpEndFacts6 := by
  let chunks := bittt_node_rmpppppppmpEndSignData1 ++ (bittt_node_rmpppppppmpEndSignData2 ++ (bittt_node_rmpppppppmpEndSignData3 ++ (bittt_node_rmpppppppmpEndSignData4 ++ (bittt_node_rmpppppppmpEndSignData5 ++ (bittt_node_rmpppppppmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppppppmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts0 steps = some bittt_node_rmpppppppmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppppppmpEndSigns1_checked (replaySigns_compose bittt_node_rmpppppppmpEndSigns2_checked (replaySigns_compose bittt_node_rmpppppppmpEndSigns3_checked (replaySigns_compose bittt_node_rmpppppppmpEndSigns4_checked (replaySigns_compose bittt_node_rmpppppppmpEndSigns5_checked (bittt_node_rmpppppppmpEndSigns6_checked))))))

theorem bittt_node_rmpppppppmpEndSeeds0_checked :
    (listSlice bittt_node_rmpppppppmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndSeeds1_checked :
    (listSlice bittt_node_rmpppppppmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndSeeds2_checked :
    (listSlice bittt_node_rmpppppppmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndSeeds3_checked :
    (listSlice bittt_node_rmpppppppmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndSeeds4_checked :
    (listSlice bittt_node_rmpppppppmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndSeeds5_checked :
    (listSlice bittt_node_rmpppppppmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndSeeds6_checked :
    (listSlice bittt_node_rmpppppppmpEnd.area.seeds (48,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndSeeds_checked : bittt_node_rmpppppppmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmpEndSeeds0_checked, bittt_node_rmpppppppmpEndSeeds1_checked, bittt_node_rmpppppppmpEndSeeds2_checked, bittt_node_rmpppppppmpEndSeeds3_checked, bittt_node_rmpppppppmpEndSeeds4_checked, bittt_node_rmpppppppmpEndSeeds5_checked, bittt_node_rmpppppppmpEndSeeds6_checked]

def bittt_node_rmpppppppmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (705959) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (283062026599) 500000000000))⟩,
    ⟨18, true, ((mkRat (416742422839) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (35260744519) 200000000000))⟩,
    ⟨34, true, ((mkRat (901885514973) 1000000000000))⟩,
    ⟨35, true, ((mkRat (52337601589) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (895777) 1000000))⟩,
    ⟨14, false, ((mkRat (395207) 1000000))⟩,
    ⟨23, false, ((mkRat (222386493797) 1000000000000))⟩,
    ⟨24, false, ((mkRat (895777) 1000000))⟩,
    ⟨34, false, ((mkRat (48551711) 50000000))⟩,
    ⟨35, false, ((mkRat (37751287) 50000000))⟩,
    ⟨47, false, ((mkRat (431535911) 500000000))⟩,
    ⟨78, false, ((mkRat (355140539489) 500000000000))⟩,
    ⟨123, false, ((mkRat (143678962381) 200000000000))⟩,
    ⟨124, false, ((mkRat (54239510337) 100000000000))⟩,
    ⟨134, false, ((mkRat (532010547773) 1000000000000))⟩,
    ⟨137, false, ((mkRat (739967) 1000000))⟩,
    ⟨147, false, ((mkRat (379080456639) 1000000000000))⟩,
    ⟨345, false, ((mkRat (590985696533) 1000000000000))⟩,
    ⟨347, false, ((mkRat (533516207) 1000000000))⟩,
    ⟨457, false, ((mkRat (476383829) 1000000000))⟩,
    ⟨12, true, ((mkRat (362303) 1000000))⟩,
    ⟨149, false, ((mkRat (193081) 1000000))⟩,
    ⟨135, true, ((mkRat (51129) 500000))⟩,
    ⟨136, true, ((mkRat (99551) 1000000))⟩,
    ⟨234, true, ((mkRat (79599) 500000))⟩,
    ⟨134, true, ((mkRat (381737) 1000000))⟩,
    ⟨47, true, ((mkRat (309643) 500000))⟩,
    ⟨48, true, ((mkRat (75993) 250000))⟩,
    ⟨49, true, ((mkRat (265163) 1000000))⟩,
    ⟨347, true, ((mkRat (79563) 250000))⟩,
    ⟨137, true, ((mkRat (59789) 200000))⟩,
    ⟨379, true, ((mkRat (151417) 1000000))⟩,
    ⟨46, true, ((mkRat (203037) 1000000))⟩,
    ⟨149, true, ((mkRat (8181) 62500))⟩,
    ⟨56, true, ((mkRat (14143) 125000))⟩,
    ⟨135, true, ((mkRat (119817) 1000000))⟩,
    ⟨79, true, ((mkRat (360471) 1000000))⟩,
    ⟨189, true, ((mkRat (65447) 500000))⟩,
    ⟨13, false, ((mkRat (196901) 200000))⟩,
    ⟨16, false, ((mkRat (395977) 500000))⟩,
    ⟨16, true, ((mkRat (37393) 125000))⟩,
    ⟨37, true, ((mkRat (71413) 200000))⟩,
    ⟨47, true, ((mkRat (359317) 500000))⟩,
    ⟨78, true, ((mkRat (546471) 1000000))⟩,
    ⟨123, true, ((mkRat (285551) 1000000))⟩,
    ⟨147, true, ((mkRat (9903) 31250))⟩,
    ⟨178, true, ((mkRat (158447) 500000))⟩,
    ⟨347, true, ((mkRat (337417) 1000000))⟩,
    ⟨478, true, ((mkRat (47093) 500000))⟩,
    ⟨123, false, ((mkRat (618263) 1000000))⟩,
    ⟨467, true, ((mkRat (181877) 500000))⟩,
    ⟨35, false, ((mkRat (374831) 500000))⟩,
    ⟨56, true, ((mkRat (118173) 1000000))⟩,
    ⟨457, true, ((mkRat (14783) 40000))⟩,
    ⟨136, true, ((mkRat (51221) 500000))⟩,
    ⟨467, true, ((mkRat (194349) 500000))⟩,
    ⟨379, true, ((mkRat (179401) 1000000))⟩,
    ⟨789, true, ((mkRat (49111) 500000))⟩,
    ⟨149, true, ((mkRat (37009) 250000))⟩,
    ⟨39, true, ((mkRat (1801) 3125))⟩,
    ⟨49, false, ((mkRat (371149) 1000000))⟩,
    ⟨49, true, ((mkRat (282481) 1000000))⟩,
    ⟨234, true, ((mkRat (201813) 1000000))⟩,
    ⟨47, true, ((mkRat (45997) 62500))⟩,
    ⟨147, true, ((mkRat (83509) 250000))⟩,
    ⟨347, true, ((mkRat (365401) 1000000))⟩,
    ⟨17, true, ((mkRat (318821) 500000))⟩,
    ⟨134, true, ((mkRat (467179) 1000000))⟩,
    ⟨47, true, ((mkRat (94737) 125000))⟩,
    ⟨49, true, ((mkRat (18733) 62500))⟩,
    ⟨145, false, ((mkRat (207423) 1000000))⟩,
    ⟨347, true, ((mkRat (51987) 125000))⟩,
    ⟨137, true, ((mkRat (445461) 1000000))⟩,
    ⟨379, true, ((mkRat (117367) 500000))⟩,
    ⟨789, true, ((mkRat (113627) 1000000))⟩,
    ⟨57, true, ((mkRat (51683) 125000))⟩,
    ⟨56, true, ((mkRat (32867) 250000))⟩,
    ⟨135, true, ((mkRat (124241) 1000000))⟩,
    ⟨157, true, ((mkRat (171) 1000))⟩,
    ⟨167, true, ((mkRat (177027) 500000))⟩,
    ⟨79, true, ((mkRat (80833) 200000))⟩,
    ⟨189, true, ((mkRat (70717) 500000))⟩,
    ⟨13, false, ((mkRat (899063) 1000000))⟩,
    ⟨35, false, ((mkRat (340911) 500000))⟩,
    ⟨17, false, ((mkRat (924243) 1000000))⟩,
    ⟨16, true, ((mkRat (79367) 250000))⟩,
    ⟨37, true, ((mkRat (454709) 1000000))⟩,
    ⟨47, true, ((mkRat (796893) 1000000))⟩,
    ⟨49, false, ((mkRat (365907) 1000000))⟩,
    ⟨78, true, ((mkRat (76349) 125000))⟩,
    ⟨137, true, ((mkRat (251997) 500000))⟩,
    ⟨157, false, ((mkRat (349771) 1000000))⟩,
    ⟨178, true, ((mkRat (348061) 1000000))⟩,
    ⟨347, true, ((mkRat (210367) 500000))⟩,
    ⟨478, true, ((mkRat (2069) 20000))⟩,
    ⟨457, true, ((mkRat (203483) 500000))⟩,
    ⟨467, true, ((mkRat (417389) 1000000))⟩,
    ⟨567, true, ((mkRat (115383) 500000))⟩,
    ⟨56, true, ((mkRat (75689) 500000))⟩,
    ⟨136, true, ((mkRat (56619) 500000))⟩,
    ⟨467, true, ((mkRat (57901) 125000))⟩,
    ⟨379, true, ((mkRat (246021) 1000000))⟩,
    ⟨789, true, ((mkRat (114259) 1000000))⟩,
    ⟨149, true, ((mkRat (1931) 12500))⟩,
    ⟨39, true, ((mkRat (313027) 500000))⟩,
    ⟨123, true, ((mkRat (149619) 500000))⟩,
    ⟨147, true, ((mkRat (1064) 3125))⟩,
    ⟨347, true, ((mkRat (432021) 1000000))⟩,
    ⟨17, true, ((mkRat (44757) 62500))⟩,
    ⟨135, true, ((mkRat (131411) 1000000))⟩,
    ⟨134, true, ((mkRat (61931) 125000))⟩,
    ⟨47, true, ((mkRat (401879) 500000))⟩,
    ⟨14, false, ((mkRat (176021) 500000))⟩,
    ⟨147, false, ((mkRat (375469) 1000000))⟩,
    ⟨49, true, ((mkRat (77663) 250000))⟩,
    ⟨347, true, ((mkRat (433511) 1000000))⟩,
    ⟨56, true, ((mkRat (171293) 1000000))⟩,
    ⟨137, true, ((mkRat (134769) 250000))⟩,
    ⟨379, true, ((mkRat (261843) 1000000))⟩,
    ⟨789, true, ((mkRat (3159) 25000))⟩,
    ⟨57, true, ((mkRat (437979) 1000000))⟩,
    ⟨157, true, ((mkRat (193841) 1000000))⟩,
    ⟨16, true, ((mkRat (92441) 250000))⟩,
    ⟨79, true, ((mkRat (209191) 500000))⟩,
    ⟨13, false, ((mkRat (827629) 1000000))⟩,
    ⟨35, false, ((mkRat (301609) 500000))⟩,
    ⟨17, false, ((mkRat (437317) 500000))⟩,
    ⟨37, true, ((mkRat (118081) 250000))⟩,
    ⟨49, false, ((mkRat (35169) 100000))⟩,
    ⟨347, true, ((mkRat (447843) 1000000))⟩,
    ⟨145, true, ((mkRat (24993) 250000))⟩,
    ⟨35, true, ((mkRat (424749) 1000000))⟩,
    ⟨56, true, ((mkRat (3901) 20000))⟩,
    ⟨136, true, ((mkRat (129099) 1000000))⟩,
    ⟨379, true, ((mkRat (267991) 1000000))⟩,
    ⟨149, true, ((mkRat (158493) 1000000))⟩,
    ⟨39, true, ((mkRat (636591) 1000000))⟩,
    ⟨14, true, ((mkRat (71493) 250000))⟩,
    ⟨123, true, ((mkRat (315099) 1000000))⟩,
    ⟨147, true, ((mkRat (344493) 1000000))⟩,
    ⟨347, true, ((mkRat (453991) 1000000))⟩,
    ⟨145, true, ((mkRat (101079) 1000000))⟩,
    ⟨135, true, ((mkRat (143671) 1000000))⟩,
    ⟨134, true, ((mkRat (510411) 1000000))⟩,
    ⟨47, true, ((mkRat (12938) 15625))⟩,
    ⟨14, false, ((mkRat (163517) 500000))⟩,
    ⟨34, false, ((mkRat (477999) 500000))⟩,
    ⟨49, true, ((mkRat (159337) 500000))⟩,
    ⟨347, true, ((mkRat (228727) 500000))⟩,
    ⟨379, true, ((mkRat (139487) 500000))⟩,
    ⟨789, true, ((mkRat (33807) 250000))⟩,
    ⟨79, true, ((mkRat (215511) 500000))⟩,
    ⟨13, false, ((mkRat (772621) 1000000))⟩,
    ⟨14, true, ((mkRat (287079) 1000000))⟩,
    ⟨37, true, ((mkRat (496267) 1000000))⟩,
    ⟨49, false, ((mkRat (6781) 20000))⟩,
    ⟨347, true, ((mkRat (232487) 500000))⟩,
    ⟨145, true, ((mkRat (114821) 1000000))⟩,
    ⟨379, true, ((mkRat (57137) 200000))⟩,
    ⟨149, true, ((mkRat (162879) 1000000))⟩,
    ⟨14, true, ((mkRat (300821) 1000000))⟩,
    ⟨147, true, ((mkRat (348879) 1000000))⟩,
    ⟨347, true, ((mkRat (94337) 200000))⟩,
    ⟨47, true, ((mkRat (26817) 31250))⟩,
    ⟨347, false, ((mkRat (1201) 2500))⟩,
    ⟨149, false, ((mkRat (84491) 500000))⟩,
    ⟨49, false, ((mkRat (168923) 500000))⟩,
    ⟨347, true, ((mkRat (484489) 1000000))⟩]
theorem bittt_node_rmpppppppmpEndRecords_eq : bittt_node_rmpppppppmpEndRecords = bittt_node_rmpppppppmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppppppmpEndArea0_checked :
    bittt_node_rmpppppppmpEnd.area.checkSlice .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 bittt_node_rmpppppppmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndArea1_checked :
    bittt_node_rmpppppppmpEnd.area.checkSlice .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 bittt_node_rmpppppppmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndArea2_checked :
    bittt_node_rmpppppppmpEnd.area.checkSlice .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 bittt_node_rmpppppppmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndArea3_checked :
    bittt_node_rmpppppppmpEnd.area.checkSlice .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 bittt_node_rmpppppppmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndArea4_checked :
    bittt_node_rmpppppppmpEnd.area.checkSlice .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 bittt_node_rmpppppppmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndArea5_checked :
    bittt_node_rmpppppppmpEnd.area.checkSlice .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 bittt_node_rmpppppppmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndArea6_checked :
    bittt_node_rmpppppppmpEnd.area.checkSlice .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 bittt_node_rmpppppppmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndArea7_checked :
    bittt_node_rmpppppppmpEnd.area.checkSlice .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 bittt_node_rmpppppppmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndArea8_checked :
    bittt_node_rmpppppppmpEnd.area.checkSlice .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 bittt_node_rmpppppppmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndArea9_checked :
    bittt_node_rmpppppppmpEnd.area.checkSlice .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 bittt_node_rmpppppppmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndArea10_checked :
    bittt_node_rmpppppppmpEnd.area.checkSlice .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 bittt_node_rmpppppppmpEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndArea11_checked :
    bittt_node_rmpppppppmpEnd.area.checkSlice .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 bittt_node_rmpppppppmpEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndArea12_checked :
    bittt_node_rmpppppppmpEnd.area.checkSlice .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 bittt_node_rmpppppppmpEndRecords (144,4) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmpEndArea_checked :
    bittt_node_rmpppppppmpEnd.area.check .bittt bittt_node_rmpppppppmpEndInput bittt_node_rmpppppppmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppppppmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 4)] bittt_node_rmpppppppmpEndRecords_eq (by decide +kernel) bittt_node_rmpppppppmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmpEndArea0_checked, bittt_node_rmpppppppmpEndArea1_checked, bittt_node_rmpppppppmpEndArea2_checked, bittt_node_rmpppppppmpEndArea3_checked, bittt_node_rmpppppppmpEndArea4_checked, bittt_node_rmpppppppmpEndArea5_checked, bittt_node_rmpppppppmpEndArea6_checked, bittt_node_rmpppppppmpEndArea7_checked, bittt_node_rmpppppppmpEndArea8_checked, bittt_node_rmpppppppmpEndArea9_checked, bittt_node_rmpppppppmpEndArea10_checked, bittt_node_rmpppppppmpEndArea11_checked, bittt_node_rmpppppppmpEndArea12_checked]

theorem bittt_node_rmpppppppmpEnd_checked : bittt_node_rmpppppppmpEnd.check .bittt bittt_node_rmpppppppmpEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppppppmpEndSigns_checked bittt_node_rmpppppppmpEndArea_checked
  rw [← bittt_node_rmpppppppmpEndRecords_eq]
  decide +kernel

def bittt_node_rmpppppppmp : Branch :=
  .area bittt_node_rmpppppppmpEnd

theorem bittt_node_rmpppppppmp_checked : bittt_node_rmpppppppmp.check .bittt [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (28491) 50000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (755287) 1000000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))] (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  change bittt_node_rmpppppppmpEnd.check .bittt bittt_node_rmpppppppmpEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true
  rw [bittt_node_rmpppppppmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
