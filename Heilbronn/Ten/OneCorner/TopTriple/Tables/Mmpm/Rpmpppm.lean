module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpppm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rpmpppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-58033624559) 250000000000)),
    .box (0, 3, 8) true ((mkRat (-72768184981) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-168219016319) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-8145768501) 25000000000)),
    .box (0, 4, 8) false ((mkRat (-677105632803) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-55919569729) 200000000000)),
    .box (0, 6, 9) true ((mkRat (-1782437071) 250000000000)),
    .box (0, 7, 8) false ((mkRat (-68378528091) 500000000000)),
    .box (0, 7, 9) true ((mkRat (-16751753131) 125000000000)),
    .box (0, 8, 9) true ((mkRat (-243214634517) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-185311198851) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-179897383751) 500000000000)),
    .box (1, 3, 8) true ((mkRat (-43938598937) 250000000000)),
    .box (1, 3, 9) true ((mkRat (-34645870589) 100000000000)),
    .box (1, 6, 7) true ((mkRat (-3892350501) 25000000000)),
    .box (1, 6, 9) true ((mkRat (-102211669071) 1000000000000)),
    .box (1, 7, 8) false ((mkRat (-5937891947) 25000000000)),
    .box (1, 8, 9) true ((mkRat (-124710009569) 1000000000000)),
    .box (2, 4, 6) false ((mkRat (27063621501) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-361077892503) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-82185092173) 500000000000)),
    .box (2, 6, 7) false ((mkRat (209130261) 125000000000)),
    .box (2, 6, 8) false ((mkRat (-5410071973) 1000000000000)),
    .box (2, 7, 8) false ((mkRat (38481565209) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-29446957653) 125000000000)),
    .box (2, 8, 9) true ((mkRat (-130509966417) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-23164359517) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (-464725291) 50000000000)),
    .box (4, 6, 8) true ((mkRat (-578016943) 20000000000)),
    .box (4, 6, 9) true ((mkRat (-5976703447) 250000000000)),
    .box (6, 7, 8) false ((mkRat (241199057) 31250000000)),
    .box (6, 7, 9) true ((mkRat (-11429839311) 250000000000)),
    .box (6, 8, 9) true ((mkRat (-5367836053) 250000000000))],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (29787846907) 125000000000))),
    (.floor (0, 1, 3) false, ((mkRat (490343) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (104556328233) 500000000000))),
    (.floor (0, 1, 7) false, ((mkRat (116908068403) 250000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (60749) 125000))),
    (.floor (0, 2, 7) true, ((mkRat (57940148487) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (240998807173) 250000000000))),
    (.floor (0, 3, 7) true, ((mkRat (763319) 1000000))),
    (.floor (0, 3, 9) true, ((mkRat (168219016319) 250000000000))),
    (.floor (0, 4, 7) false, ((mkRat (764627) 1000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (335024809) 1250000000))),
    (.floor (1, 2, 7) true, ((mkRat (173212671563) 250000000000))),
    (.floor (1, 2, 9) true, ((mkRat (179897383751) 500000000000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (92748914461) 125000000000))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.floor (1, 4, 9) false, ((mkRat (110950733157) 1000000000000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (423060813301) 1000000000000))),
    (.floor (2, 3, 8) true, ((mkRat (14676199103) 125000000000))),
    (.floor (2, 3, 9) true, ((mkRat (286110884703) 1000000000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (743670403409) 1000000000000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.floor (2, 7, 9) true, ((mkRat (29446957653) 125000000000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (305805453) 2500000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (6423) 10000))),
    (.cap (0, 2, 9) true .box, ((mkRat (1145240169) 2000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (979415748613) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (215618022853) 250000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (165377870797) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (863858915617) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (253729864349) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (71887054219) 125000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (855793) 1000000))),
    (.cap (1, 3, 9) true .box, ((mkRat (76988092057) 125000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (22175398289) 50000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (111640884939) 250000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (857259) 1000000))),
    (.cap (2, 4, 9) false .box, ((mkRat (88078483053) 200000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (733636251387) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (94454729203) 200000000000))),
    (.cap (4, 6, 7) true .box, ((mkRat (275700495213) 500000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (462216050361) 1000000000000)))], #[⟨.relation (.fan (1, 4, 7) 9), [37, 21, 23], ⟨areaIndex (1, 4, 7), true, ((mkRat (5939) 20000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [50, 37, 23], ⟨areaIndex (1, 4, 9), false, ((mkRat (64377) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [25, 31, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (303409) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [53, 27, 30], ⟨areaIndex (4, 6, 9), false, ((mkRat (254393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 6, 9⟩), [24, 30, 26, 27, 53], ⟨areaIndex (2, 3, 6), true, ((mkRat (149759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [28, 30, 27, 32, 53], ⟨areaIndex (2, 6, 7), true, ((mkRat (25849) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [35, 1, 20, 9, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (151069) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [60, 20, 35, 15, 48], ⟨areaIndex (2, 3, 8), true, ((mkRat (128041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [33, 36, 34, 35, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (6199) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [29, 11, 37, 6, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (12063) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [33, 38, 66, 37, 57], ⟨areaIndex (3, 4, 9), true, ((mkRat (170817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [37, 4, 23, 11, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (129197) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [56, 40, 28, 12, 11], ⟨areaIndex (2, 6, 7), false, ((mkRat (5824) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [33, 14, 35, 11, 43], ⟨areaIndex (4, 7, 8), true, ((mkRat (6139) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 3, 8⟩), [31, 19, 35, 16, 51], ⟨areaIndex (1, 7, 8), true, ((mkRat (59763) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [28, 23, 37, 16, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (150613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [33, 23, 37, 19, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (60223) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 4, 8, 9⟩), [71, 23, 37, 72, 50], ⟨areaIndex (7, 8, 9), true, ((mkRat (127023) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [27, 10, 30, 8, 61, 39, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (275007) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 9), [19, 67, 74, 2, 23, 8, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (98807) 250000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [74, 3, 23, 76, 77, 12, 48], ⟨areaIndex (0, 6, 9), true, ((mkRat (36603) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [15, 12, 62, 4, 18, 7, 43], ⟨areaIndex (1, 2, 6), true, ((mkRat (160081) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [79, 69, 30, 4, 17, 12, 40], ⟨areaIndex (1, 6, 9), true, ((mkRat (46051) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 6 9), [62, 69, 30, 9, 26, 12, 40], ⟨areaIndex (3, 6, 9), true, ((mkRat (53049) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [27, 69, 30, 11, 29, 12, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (94261) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [27, 69, 30, 11, 29, 12, 61], ⟨areaIndex (0, 2, 7), true, ((mkRat (475987) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 7), [63, 1, 12, 15, 83, 18, 48], ⟨areaIndex (0, 2, 6), true, ((mkRat (199337) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [11, 30, 37, 84, 69, 27, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (14001) 62500))⟩⟩,
    ⟨.relation (.six 2 6 1 4 7 9), [58, 30, 37, 79, 23, 27, 70], ⟨areaIndex (1, 4, 9), true, ((mkRat (34309) 250000))⟩⟩,
    ⟨.relation (.six 7 8 2 4 6 9), [27, 75, 82, 31, 30, 71, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (26291) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 37, 8, 23, 2, 74, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (283877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [85, 84, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (516353) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [30, 84, 78], ⟨areaIndex (0, 2, 9), true, ((mkRat (438749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [33, 8, 43], ⟨areaIndex (0, 4, 7), true, ((mkRat (795523) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [33, 8, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (99267) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [68, 8, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (153961) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 87], ⟨areaIndex (0, 7, 8), true, ((mkRat (63491) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [30, 79, 80], ⟨areaIndex (1, 2, 9), true, ((mkRat (87457) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [65, 31, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (314041) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [27, 30, 82], ⟨areaIndex (2, 4, 9), true, ((mkRat (187261) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [97, 73, 37], ⟨areaIndex (2, 4, 7), true, ((mkRat (192187) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [52, 97, 37], ⟨areaIndex (2, 7, 9), false, ((mkRat (389737) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [35, 36, 75], ⟨areaIndex (3, 7, 9), true, ((mkRat (313023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 9, true⟩, [40, 85, 12, 84, 90, 88], ⟨areaIndex (0, 6, 9), true, ((mkRat (37907) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [41, 30, 101, 84, 92, 96, 100], ⟨areaIndex (3, 6, 7), true, ((mkRat (39143) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [43, 102, 12, 76, 8, 91], ⟨areaIndex (0, 4, 6), true, ((mkRat (178803) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 7, true⟩, [43, 102, 12, 76, 4, 19], ⟨areaIndex (1, 6, 7), true, ((mkRat (292241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [43, 35, 94, 64, 43], ⟨areaIndex (0, 3, 8), false, ((mkRat (226009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [43, 35, 94, 64, 91, 33], ⟨areaIndex (4, 7, 8), true, ((mkRat (13649) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 4, false⟩, [45, 37, 88, 93, 6, 52], ⟨areaIndex (2, 4, 9), false, ((mkRat (215471) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [45, 37, 88, 93, 89, 98], ⟨areaIndex (2, 7, 9), true, ((mkRat (30821) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 4, false⟩, [45, 37, 88, 93, 8, 54], ⟨areaIndex (3, 4, 9), false, ((mkRat (9681) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [45, 37, 88, 93, 92, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (19597) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 7, 8, true⟩, [45, 37, 88, 93, 94, 106], ⟨areaIndex (7, 8, 9), true, ((mkRat (146307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 1, true⟩, [48, 102, 104, 18, 1, 4], ⟨areaIndex (0, 1, 6), true, ((mkRat (218263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 2, false⟩, [48, 102, 104, 18, 0, 5, 89], ⟨areaIndex (0, 2, 6), true, ((mkRat (102733) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [48, 102, 104, 18, 1, 92], ⟨areaIndex (0, 3, 6), true, ((mkRat (19411) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 9, false⟩, [48, 102, 104, 18, 59, 109, 37], ⟨areaIndex (4, 6, 9), false, ((mkRat (242107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 4, false⟩, [50, 37, 23, 86, 2, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (48207) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [50, 37, 23, 86, 112, 103, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (5461) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 2, 3, false⟩, [50, 37, 23, 86, 15, 24, 96], ⟨areaIndex (2, 3, 9), true, ((mkRat (314771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [52, 37, 108, 97, 5, 42, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (50749) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [52, 37, 108, 97, 51, 54], ⟨areaIndex (3, 7, 9), false, ((mkRat (19099) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [107, 82, 30, 27, 96, 33, 110], ⟨areaIndex (3, 6, 7), true, ((mkRat (98967) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [107, 82, 30, 27, 31, 106, 111], ⟨areaIndex (6, 7, 8), true, ((mkRat (19759) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [120, 111, 36, 35, 15, 16, 95], ⟨areaIndex (1, 2, 8), true, ((mkRat (412663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, false⟩, [120, 111, 36, 35, 48, 23], ⟨areaIndex (1, 7, 8), false, ((mkRat (208217) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 3, false⟩, [120, 111, 36, 35, 96, 118], ⟨areaIndex (2, 3, 8), true, ((mkRat (30619) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 6, true⟩, [120, 111, 36, 35, 121, 81], ⟨areaIndex (3, 6, 8), true, ((mkRat (37011) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [30, 113, 117], ⟨areaIndex (0, 2, 9), true, ((mkRat (236609) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [81, 114, 117], ⟨areaIndex (0, 3, 9), true, ((mkRat (174381) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 122], ⟨areaIndex (0, 7, 8), true, ((mkRat (43009) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [121, 18, 104], ⟨areaIndex (1, 3, 7), true, ((mkRat (781109) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [126, 18, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (83511) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [125, 31, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (67819) 200000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [35, 36, 111], ⟨areaIndex (3, 7, 9), true, ((mkRat (332307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [127, 8, 39, 116, 119], ⟨areaIndex (0, 2, 4), true, ((mkRat (489187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [128, 12, 114, 88, 43], ⟨areaIndex (0, 6, 9), true, ((mkRat (177437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [132, 1, 130, 5, 43], ⟨areaIndex (1, 2, 3), true, ((mkRat (277013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [97, 91, 37, 134, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (20031) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [33, 129, 35, 91, 43], ⟨areaIndex (4, 7, 8), true, ((mkRat (362643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [35, 88, 133, 129, 43], ⟨areaIndex (7, 8, 9), true, ((mkRat (163179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 7⟩), [31, 131, 35, 123, 124], ⟨areaIndex (2, 3, 8), true, ((mkRat (83379) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [27, 88, 30, 91, 97, 12, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (52629) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [27, 88, 30, 91, 97, 12, 115], ⟨areaIndex (0, 2, 7), true, ((mkRat (558491) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 9), [30, 1, 135, 136, 127, 18, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (2253) 10000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [91, 30, 37, 143, 88, 27, 116], ⟨areaIndex (2, 6, 7), true, ((mkRat (2517) 10000))⟩⟩,
    ⟨.relation (.six 3 8 0 2 7 9), [142, 36, 88, 140, 127, 35, 105], ⟨areaIndex (2, 7, 9), true, ((mkRat (63399) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 2 7 9), [142, 36, 88, 140, 127, 35, 99], ⟨areaIndex (0, 3, 8), true, ((mkRat (91913) 250000))⟩⟩,
    ⟨.relation (.six 7 8 2 4 6 9), [27, 139, 141, 31, 30, 138, 107], ⟨areaIndex (6, 7, 8), true, ((mkRat (79453) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 37, 8, 23, 2, 133, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (288921) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [39, 142, 43], ⟨areaIndex (2, 3, 7), false, ((mkRat (6661) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [144, 143, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (57) 100))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 147], ⟨areaIndex (0, 7, 8), true, ((mkRat (172453) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [27, 30, 141], ⟨areaIndex (2, 4, 9), true, ((mkRat (99129) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [152, 145, 37], ⟨areaIndex (2, 4, 7), true, ((mkRat (806511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 3, true⟩, [43, 35, 151, 146, 39, 149], ⟨areaIndex (2, 3, 8), false, ((mkRat (111523) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [43, 35, 151, 146, 8, 54], ⟨areaIndex (3, 4, 8), false, ((mkRat (128599) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [45, 37, 148, 137, 150, 153], ⟨areaIndex (2, 7, 9), true, ((mkRat (10347) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 8, true⟩, [52, 37, 156, 152, 154, 155, 35], ⟨areaIndex (3, 8, 9), false, ((mkRat (91513) 1000000))⟩⟩]⟩, .interval 36 157⟩

def mmpm_node_rpmpppmEndInput : Box := [((mkRat (490343) 1000000), (mkRat (325463) 500000)), ((mkRat (60749) 125000), (mkRat (6423) 10000)), ((mkRat (144207) 1000000), (mkRat (47611) 250000)), ((mkRat (142741) 1000000), (mkRat (189057) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (213231) 500000), (mkRat (654531) 1000000)), ((mkRat (178393) 500000), (mkRat (13307) 25000)), ((mkRat (238421) 250000), 1), ((mkRat (953763) 1000000), 1), ((mkRat (397257) 500000), (mkRat (891329) 1000000)), ((mkRat (460821) 1000000), (mkRat (621021) 1000000)), ((mkRat (89629) 200000), (mkRat (620371) 1000000)), ((mkRat (395511) 500000), (mkRat (178303) 200000))]

def mmpm_node_rpmpppmEndFacts0 : List SFact := (Bracket.fact (2, 6, 9) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))

def mmpm_node_rpmpppmEndSignData1 : List SignStep := (mmpm_node_rpmpppmEnd.signs.drop 0).take 8
def mmpm_node_rpmpppmEndFacts1 : List SFact := mmpm_node_rpmpppmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpppmEndFacts0
theorem mmpm_node_rpmpppmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts0 mmpm_node_rpmpppmEndSignData1 = some mmpm_node_rpmpppmEndFacts1 := by
  decide +kernel

def mmpm_node_rpmpppmEndSignData2 : List SignStep := (mmpm_node_rpmpppmEnd.signs.drop 8).take 8
def mmpm_node_rpmpppmEndFacts2 : List SFact := mmpm_node_rpmpppmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpppmEndFacts1
theorem mmpm_node_rpmpppmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts1 mmpm_node_rpmpppmEndSignData2 = some mmpm_node_rpmpppmEndFacts2 := by
  decide +kernel

def mmpm_node_rpmpppmEndSignData3 : List SignStep := (mmpm_node_rpmpppmEnd.signs.drop 16).take 8
def mmpm_node_rpmpppmEndFacts3 : List SFact := mmpm_node_rpmpppmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpppmEndFacts2
theorem mmpm_node_rpmpppmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts2 mmpm_node_rpmpppmEndSignData3 = some mmpm_node_rpmpppmEndFacts3 := by
  decide +kernel

def mmpm_node_rpmpppmEndSignData4 : List SignStep := (mmpm_node_rpmpppmEnd.signs.drop 24).take 8
def mmpm_node_rpmpppmEndFacts4 : List SFact := mmpm_node_rpmpppmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpppmEndFacts3
theorem mmpm_node_rpmpppmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts3 mmpm_node_rpmpppmEndSignData4 = some mmpm_node_rpmpppmEndFacts4 := by
  decide +kernel

def mmpm_node_rpmpppmEndSignData5 : List SignStep := (mmpm_node_rpmpppmEnd.signs.drop 32).take 1
def mmpm_node_rpmpppmEndFacts5 : List SFact := mmpm_node_rpmpppmEndSignData5.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpppmEndFacts4
theorem mmpm_node_rpmpppmEndSigns5_checked :
    replaySigns .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts4 mmpm_node_rpmpppmEndSignData5 = some mmpm_node_rpmpppmEndFacts5 := by
  decide +kernel

theorem mmpm_node_rpmpppmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts0 mmpm_node_rpmpppmEnd.signs = some mmpm_node_rpmpppmEndFacts5 := by
  let chunks := mmpm_node_rpmpppmEndSignData1 ++ (mmpm_node_rpmpppmEndSignData2 ++ (mmpm_node_rpmpppmEndSignData3 ++ (mmpm_node_rpmpppmEndSignData4 ++ (mmpm_node_rpmpppmEndSignData5))))
  have hSteps : chunks = mmpm_node_rpmpppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts0 steps = some mmpm_node_rpmpppmEndFacts5)
    hSteps (replaySigns_compose mmpm_node_rpmpppmEndSigns1_checked (replaySigns_compose mmpm_node_rpmpppmEndSigns2_checked (replaySigns_compose mmpm_node_rpmpppmEndSigns3_checked (replaySigns_compose mmpm_node_rpmpppmEndSigns4_checked (mmpm_node_rpmpppmEndSigns5_checked)))))

theorem mmpm_node_rpmpppmEndSeeds0_checked :
    (listSlice mmpm_node_rpmpppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndSeeds1_checked :
    (listSlice mmpm_node_rpmpppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndSeeds2_checked :
    (listSlice mmpm_node_rpmpppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndSeeds3_checked :
    (listSlice mmpm_node_rpmpppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndSeeds4_checked :
    (listSlice mmpm_node_rpmpppmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndSeeds5_checked :
    (listSlice mmpm_node_rpmpppmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndSeeds6_checked :
    (listSlice mmpm_node_rpmpppmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndSeeds7_checked :
    (listSlice mmpm_node_rpmpppmEnd.area.seeds (56,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndSeeds_checked : mmpm_node_rpmpppmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmpppmEndSeeds0_checked, mmpm_node_rpmpppmEndSeeds1_checked, mmpm_node_rpmpppmEndSeeds2_checked, mmpm_node_rpmpppmEndSeeds3_checked, mmpm_node_rpmpppmEndSeeds4_checked, mmpm_node_rpmpppmEndSeeds5_checked, mmpm_node_rpmpppmEndSeeds6_checked, mmpm_node_rpmpppmEndSeeds7_checked]

def mmpm_node_rpmpppmEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (29787846907) 125000000000))⟩,
    ⟨13, true, ((mkRat (490343) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (104556328233) 500000000000))⟩,
    ⟨17, true, ((mkRat (116908068403) 250000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (60749) 125000))⟩,
    ⟨27, true, ((mkRat (57940148487) 125000000000))⟩,
    ⟨34, true, ((mkRat (240998807173) 250000000000))⟩,
    ⟨37, true, ((mkRat (763319) 1000000))⟩,
    ⟨39, true, ((mkRat (168219016319) 250000000000))⟩,
    ⟨47, true, ((mkRat (764627) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (335024809) 1250000000))⟩,
    ⟨127, true, ((mkRat (173212671563) 250000000000))⟩,
    ⟨129, true, ((mkRat (179897383751) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (92748914461) 125000000000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (110950733157) 1000000000000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (423060813301) 1000000000000))⟩,
    ⟨238, true, ((mkRat (14676199103) 125000000000))⟩,
    ⟨239, true, ((mkRat (286110884703) 1000000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (743670403409) 1000000000000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (29446957653) 125000000000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨23, false, ((mkRat (305805453) 2500000000))⟩,
    ⟨27, false, ((mkRat (6423) 10000))⟩,
    ⟨29, false, ((mkRat (1145240169) 2000000000))⟩,
    ⟨34, false, ((mkRat (979415748613) 1000000000000))⟩,
    ⟨37, false, ((mkRat (215618022853) 250000000000))⟩,
    ⟨39, false, ((mkRat (165377870797) 200000000000))⟩,
    ⟨47, false, ((mkRat (863858915617) 1000000000000))⟩,
    ⟨49, false, ((mkRat (253729864349) 500000000000))⟩,
    ⟨134, false, ((mkRat (71887054219) 125000000000))⟩,
    ⟨137, false, ((mkRat (855793) 1000000))⟩,
    ⟨139, false, ((mkRat (76988092057) 125000000000))⟩,
    ⟨147, false, ((mkRat (22175398289) 50000000000))⟩,
    ⟨237, false, ((mkRat (111640884939) 250000000000))⟩,
    ⟨247, false, ((mkRat (857259) 1000000))⟩,
    ⟨249, false, ((mkRat (88078483053) 200000000000))⟩,
    ⟨347, false, ((mkRat (733636251387) 1000000000000))⟩,
    ⟨379, false, ((mkRat (94454729203) 200000000000))⟩,
    ⟨467, false, ((mkRat (275700495213) 500000000000))⟩,
    ⟨478, false, ((mkRat (462216050361) 1000000000000))⟩,
    ⟨147, true, ((mkRat (5939) 20000))⟩,
    ⟨149, false, ((mkRat (64377) 250000))⟩,
    ⟨237, true, ((mkRat (303409) 1000000))⟩,
    ⟨469, false, ((mkRat (254393) 1000000))⟩,
    ⟨236, true, ((mkRat (149759) 1000000))⟩,
    ⟨267, true, ((mkRat (25849) 125000))⟩,
    ⟨38, true, ((mkRat (151069) 500000))⟩,
    ⟨238, true, ((mkRat (128041) 1000000))⟩,
    ⟨348, true, ((mkRat (6199) 40000))⟩,
    ⟨49, true, ((mkRat (12063) 40000))⟩,
    ⟨349, true, ((mkRat (170817) 1000000))⟩,
    ⟨79, true, ((mkRat (129197) 500000))⟩,
    ⟨267, false, ((mkRat (5824) 15625))⟩,
    ⟨478, true, ((mkRat (6139) 20000))⟩,
    ⟨178, true, ((mkRat (59763) 200000))⟩,
    ⟨279, true, ((mkRat (150613) 500000))⟩,
    ⟨379, true, ((mkRat (60223) 200000))⟩,
    ⟨789, true, ((mkRat (127023) 1000000))⟩,
    ⟨36, true, ((mkRat (275007) 1000000))⟩,
    ⟨139, true, ((mkRat (98807) 250000))⟩,
    ⟨69, true, ((mkRat (36603) 250000))⟩,
    ⟨126, true, ((mkRat (160081) 1000000))⟩,
    ⟨169, true, ((mkRat (46051) 250000))⟩,
    ⟨369, true, ((mkRat (53049) 250000))⟩,
    ⟨469, true, ((mkRat (94261) 500000))⟩,
    ⟨27, true, ((mkRat (475987) 1000000))⟩,
    ⟨26, true, ((mkRat (199337) 1000000))⟩,
    ⟨267, true, ((mkRat (14001) 62500))⟩,
    ⟨149, true, ((mkRat (34309) 250000))⟩,
    ⟨678, true, ((mkRat (26291) 200000))⟩,
    ⟨79, true, ((mkRat (283877) 1000000))⟩,
    ⟨27, true, ((mkRat (516353) 1000000))⟩,
    ⟨29, true, ((mkRat (438749) 1000000))⟩,
    ⟨47, true, ((mkRat (795523) 1000000))⟩,
    ⟨37, true, ((mkRat (99267) 125000))⟩,
    ⟨49, true, ((mkRat (153961) 500000))⟩,
    ⟨78, true, ((mkRat (63491) 200000))⟩,
    ⟨129, true, ((mkRat (87457) 200000))⟩,
    ⟨237, true, ((mkRat (314041) 1000000))⟩,
    ⟨249, true, ((mkRat (187261) 500000))⟩,
    ⟨247, true, ((mkRat (192187) 250000))⟩,
    ⟨279, false, ((mkRat (389737) 1000000))⟩,
    ⟨379, true, ((mkRat (313023) 1000000))⟩,
    ⟨69, true, ((mkRat (37907) 250000))⟩,
    ⟨367, true, ((mkRat (39143) 100000))⟩,
    ⟨46, true, ((mkRat (178803) 500000))⟩,
    ⟨167, true, ((mkRat (292241) 1000000))⟩,
    ⟨38, false, ((mkRat (226009) 500000))⟩,
    ⟨478, true, ((mkRat (13649) 40000))⟩,
    ⟨249, false, ((mkRat (215471) 500000))⟩,
    ⟨279, true, ((mkRat (30821) 100000))⟩,
    ⟨349, false, ((mkRat (9681) 31250))⟩,
    ⟨379, true, ((mkRat (19597) 62500))⟩,
    ⟨789, true, ((mkRat (146307) 1000000))⟩,
    ⟨16, true, ((mkRat (218263) 1000000))⟩,
    ⟨26, true, ((mkRat (102733) 500000))⟩,
    ⟨36, true, ((mkRat (19411) 62500))⟩,
    ⟨469, false, ((mkRat (242107) 1000000))⟩,
    ⟨49, false, ((mkRat (48207) 100000))⟩,
    ⟨69, true, ((mkRat (5461) 31250))⟩,
    ⟨239, true, ((mkRat (314771) 1000000))⟩,
    ⟨39, false, ((mkRat (50749) 62500))⟩,
    ⟨379, false, ((mkRat (19099) 50000))⟩,
    ⟨367, true, ((mkRat (98967) 250000))⟩,
    ⟨678, true, ((mkRat (19759) 125000))⟩,
    ⟨128, true, ((mkRat (412663) 1000000))⟩,
    ⟨178, false, ((mkRat (208217) 500000))⟩,
    ⟨238, true, ((mkRat (30619) 200000))⟩,
    ⟨368, true, ((mkRat (37011) 250000))⟩,
    ⟨29, true, ((mkRat (236609) 500000))⟩,
    ⟨39, true, ((mkRat (174381) 250000))⟩,
    ⟨78, true, ((mkRat (43009) 125000))⟩,
    ⟨137, true, ((mkRat (781109) 1000000))⟩,
    ⟨138, true, ((mkRat (83511) 250000))⟩,
    ⟨237, true, ((mkRat (67819) 200000))⟩,
    ⟨379, true, ((mkRat (332307) 1000000))⟩,
    ⟨24, true, ((mkRat (489187) 1000000))⟩,
    ⟨69, true, ((mkRat (177437) 1000000))⟩,
    ⟨123, true, ((mkRat (277013) 1000000))⟩,
    ⟨49, true, ((mkRat (20031) 50000))⟩,
    ⟨478, true, ((mkRat (362643) 1000000))⟩,
    ⟨789, true, ((mkRat (163179) 1000000))⟩,
    ⟨238, true, ((mkRat (83379) 500000))⟩,
    ⟨469, true, ((mkRat (52629) 250000))⟩,
    ⟨27, true, ((mkRat (558491) 1000000))⟩,
    ⟨26, true, ((mkRat (2253) 10000))⟩,
    ⟨267, true, ((mkRat (2517) 10000))⟩,
    ⟨279, true, ((mkRat (63399) 200000))⟩,
    ⟨38, true, ((mkRat (91913) 250000))⟩,
    ⟨678, true, ((mkRat (79453) 500000))⟩,
    ⟨79, true, ((mkRat (288921) 1000000))⟩,
    ⟨237, false, ((mkRat (6661) 15625))⟩,
    ⟨27, true, ((mkRat (57) 100))⟩,
    ⟨78, true, ((mkRat (172453) 500000))⟩,
    ⟨249, true, ((mkRat (99129) 250000))⟩,
    ⟨247, true, ((mkRat (806511) 1000000))⟩,
    ⟨238, false, ((mkRat (111523) 500000))⟩,
    ⟨348, false, ((mkRat (128599) 500000))⟩,
    ⟨279, true, ((mkRat (10347) 31250))⟩,
    ⟨389, false, ((mkRat (91513) 1000000))⟩]
theorem mmpm_node_rpmpppmEndRecords_eq : mmpm_node_rpmpppmEndRecords = mmpm_node_rpmpppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmpppmEndArea0_checked :
    mmpm_node_rpmpppmEnd.area.checkSlice .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 mmpm_node_rpmpppmEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndArea1_checked :
    mmpm_node_rpmpppmEnd.area.checkSlice .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 mmpm_node_rpmpppmEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndArea2_checked :
    mmpm_node_rpmpppmEnd.area.checkSlice .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 mmpm_node_rpmpppmEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndArea3_checked :
    mmpm_node_rpmpppmEnd.area.checkSlice .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 mmpm_node_rpmpppmEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndArea4_checked :
    mmpm_node_rpmpppmEnd.area.checkSlice .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 mmpm_node_rpmpppmEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndArea5_checked :
    mmpm_node_rpmpppmEnd.area.checkSlice .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 mmpm_node_rpmpppmEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndArea6_checked :
    mmpm_node_rpmpppmEnd.area.checkSlice .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 mmpm_node_rpmpppmEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndArea7_checked :
    mmpm_node_rpmpppmEnd.area.checkSlice .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 mmpm_node_rpmpppmEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndArea8_checked :
    mmpm_node_rpmpppmEnd.area.checkSlice .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 mmpm_node_rpmpppmEndRecords (96,4) = true := by
  decide +kernel

theorem mmpm_node_rpmpppmEndArea_checked :
    mmpm_node_rpmpppmEnd.area.check .mmpm mmpm_node_rpmpppmEndInput mmpm_node_rpmpppmEndFacts5 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmpppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 4)] mmpm_node_rpmpppmEndRecords_eq (by decide +kernel) mmpm_node_rpmpppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmpppmEndArea0_checked, mmpm_node_rpmpppmEndArea1_checked, mmpm_node_rpmpppmEndArea2_checked, mmpm_node_rpmpppmEndArea3_checked, mmpm_node_rpmpppmEndArea4_checked, mmpm_node_rpmpppmEndArea5_checked, mmpm_node_rpmpppmEndArea6_checked, mmpm_node_rpmpppmEndArea7_checked, mmpm_node_rpmpppmEndArea8_checked]

theorem mmpm_node_rpmpppmEnd_checked : mmpm_node_rpmpppmEnd.check .mmpm mmpm_node_rpmpppmEndInput (Bracket.fact (2, 6, 9) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rpmpppmEndSigns_checked mmpm_node_rpmpppmEndArea_checked
  rw [← mmpm_node_rpmpppmEndRecords_eq]
  decide +kernel

def mmpm_node_rpmpppm : Branch :=
  .area mmpm_node_rpmpppmEnd

theorem mmpm_node_rpmpppm_checked : mmpm_node_rpmpppm.check .mmpm [((mkRat (490343) 1000000), (mkRat (325463) 500000)), ((mkRat (60749) 125000), (mkRat (6423) 10000)), ((mkRat (144207) 1000000), (mkRat (47611) 250000)), ((mkRat (142741) 1000000), (mkRat (189057) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (213231) 500000), (mkRat (654531) 1000000)), ((mkRat (178393) 500000), (mkRat (13307) 25000)), ((mkRat (238421) 250000), 1), ((mkRat (953763) 1000000), 1), ((mkRat (397257) 500000), (mkRat (891329) 1000000)), ((mkRat (460821) 1000000), (mkRat (621021) 1000000)), ((mkRat (89629) 200000), (mkRat (620371) 1000000)), ((mkRat (395511) 500000), (mkRat (178303) 200000))] (Bracket.fact (2, 6, 9) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))) = true := by
  change mmpm_node_rpmpppmEnd.check .mmpm mmpm_node_rpmpppmEndInput (Bracket.fact (2, 6, 9) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))) = true
  rw [mmpm_node_rpmpppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
