module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmpppmmmmmmHL of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmmmmHLEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-183559002571) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-1667889069) 20000000000)),
    .box (0, 3, 9) true ((mkRat (-312919708933) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-1120027369) 5000000000)),
    .box (0, 4, 9) false ((mkRat (-10328306257) 25000000000)),
    .box (1, 2, 9) true ((mkRat (-631718951351) 2000000000000)),
    .box (1, 3, 5) false ((mkRat (-41217301429) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-71593016021) 2000000000000)),
    .box (1, 5, 6) true ((mkRat (147537913) 10000000000)),
    .box (1, 5, 7) true ((mkRat (-128636021607) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-64456245423) 500000000000)),
    .box (1, 5, 9) true ((mkRat (-21970841199) 250000000000)),
    .box (1, 6, 7) true ((mkRat (36395279) 1600000000)),
    .box (1, 6, 8) true ((mkRat (-161632313913) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (163999634147) 2000000000000)),
    .box (1, 8, 9) false ((mkRat (-108902747457) 2000000000000)),
    .box (2, 4, 5) true ((mkRat (-34867822177) 500000000000)),
    .box (2, 4, 9) false ((mkRat (-69920999643) 400000000000)),
    .box (2, 5, 6) false ((mkRat (5102888269) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-207215933947) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-230812979583) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-161270628083) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-182952195159) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-210497903581) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-244124818959) 2000000000000)),
    .box (3, 6, 8) false ((mkRat (1445113097) 62500000000)),
    .box (3, 6, 9) false ((mkRat (131857860339) 2000000000000)),
    .box (4, 5, 7) true ((mkRat (-57856617071) 200000000000)),
    .box (4, 5, 9) true ((mkRat (-49164858929) 250000000000)),
    .box (4, 6, 7) true ((mkRat (-661413777) 200000000000)),
    .box (4, 6, 9) true ((mkRat (36267457359) 400000000000)),
    .box (5, 8, 9) false ((mkRat (162897757911) 2000000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .capacity ⟨(0, 2, 8), [6], 9, ((2, 8, 9), false)⟩ true ((mkRat (1277681) 2000000)),
    .capacity ⟨(2, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (1274907257337) 2000000000000)),
    .plucker ⟨2, 0, 6, 8, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), false)],
    ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (444859899) 1000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (54739) 125000))),
    (.floor (0, 2, 6) true, ((mkRat (6746745967) 62500000000))),
    (.floor (0, 2, 8) true, ((mkRat (49936802269) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (117354431629) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (145114918409) 200000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (17548597429) 125000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 2, 8) true, ((mkRat (56529281769) 125000000000))),
    (.floor (1, 2, 9) true, ((mkRat (631718951351) 2000000000000))),
    (.floor (1, 3, 4) true, ((mkRat (35813716941) 200000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (184820708589) 500000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (80002278543) 200000000000))),
    (.floor (2, 3, 7) true, ((mkRat (6427916781) 62500000000))),
    (.floor (2, 3, 9) true, ((mkRat (134236021083) 1000000000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (182952195159) 500000000000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (111473) 125000))),
    (.cap (0, 1, 7) false .box, ((mkRat (111473) 125000))),
    (.cap (0, 1, 8) false .box, ((mkRat (19599294333) 25000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (271342391651) 2000000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (44973093519) 80000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (1277681) 2000000))),
    (.cap (0, 2, 9) true .box, ((mkRat (202184074483) 400000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (98845127053) 100000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (119944875683) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (393568717167) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (235772255437) 250000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (900714953) 5000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (189631171877) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (156793763753) 200000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (110826587149) 125000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (331783216457) 500000000000))),
    (.cap (1, 6, 7) true .box, ((mkRat (640793496823) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (632940699617) 1000000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (138418068113) 250000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (34226856773) 40000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (38741) 50000))),
    (.cap (2, 7, 8) true .box, ((mkRat (262154209417) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (17225372089) 25000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (339749446809) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (385743414779) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (27641856807) 40000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (143897743753) 250000000000)))], #[⟨.relation (.fan (0, 2, 7) 6), [42, 7, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (293947) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [67, 43, 7], ⟨areaIndex (0, 6, 8), false, ((mkRat (437893) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [36, 46, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (80059) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [80, 46, 54], ⟨areaIndex (2, 3, 9), false, ((mkRat (367673) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [86, 49, 51], ⟨areaIndex (5, 6, 8), false, ((mkRat (399487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [6, 15, 8, 12, 75], ⟨areaIndex (0, 2, 5), true, ((mkRat (99339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 15, 11, 12, 75], ⟨areaIndex (0, 3, 5), true, ((mkRat (49361) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 15, 11, 12, 70], ⟨areaIndex (0, 4, 8), true, ((mkRat (322627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [13, 15, 12, 19, 75], ⟨areaIndex (0, 5, 7), true, ((mkRat (3607) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [25, 10, 27, 9, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (116581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 5, 8⟩), [91, 95, 50, 5, 72], ⟨areaIndex (2, 3, 5), true, ((mkRat (135481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [49, 11, 51, 95, 86], ⟨areaIndex (0, 3, 6), true, ((mkRat (39717) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 8⟩), [38, 96, 55, 6, 74], ⟨areaIndex (2, 4, 8), true, ((mkRat (139549) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [38, 31, 55, 20, 82], ⟨areaIndex (1, 4, 7), true, ((mkRat (100149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [47, 15, 50, 12, 70], ⟨areaIndex (4, 5, 8), true, ((mkRat (4109) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [55, 3, 102, 19, 74], ⟨areaIndex (1, 7, 8), true, ((mkRat (4877) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 5, 9⟩), [33, 97, 3, 57, 77], ⟨areaIndex (0, 7, 9), true, ((mkRat (56721) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 6, 8⟩), [104, 17, 3, 58, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (158161) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [41, 33, 22, 57, 77], ⟨areaIndex (2, 7, 9), true, ((mkRat (136367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 5⟩), [91, 15, 50, 8, 72], ⟨areaIndex (2, 5, 8), true, ((mkRat (162779) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 5, 9⟩), [46, 50, 108, 54, 80], ⟨areaIndex (5, 8, 9), true, ((mkRat (85627) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 4, 8⟩), [39, 54, 46, 48, 92], ⟨areaIndex (4, 8, 9), true, ((mkRat (47047) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [20, 95, 29, 5, 21, 9, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (138687) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [20, 100, 37, 0, 30, 5, 69], ⟨areaIndex (1, 2, 6), true, ((mkRat (9661) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [26, 96, 50, 1, 28, 12, 69], ⟨areaIndex (1, 5, 8), true, ((mkRat (95569) 500000))⟩⟩,
    ⟨.relation (.six 0 5 2 4 7 8), [38, 15, 55, 94, 45, 12, 82], ⟨areaIndex (0, 5, 7), true, ((mkRat (12871) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [112, 105, 44, 3, 24, 17, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (93279) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [26, 17, 49, 3, 27, 114, 71], ⟨areaIndex (1, 5, 6), true, ((mkRat (65083) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [37, 106, 43, 13, 101, 17, 66], ⟨areaIndex (4, 6, 8), true, ((mkRat (213311) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [37, 105, 44, 13, 39, 17, 66], ⟨areaIndex (4, 6, 9), true, ((mkRat (44933) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [47, 17, 49, 13, 98, 114, 71], ⟨areaIndex (4, 5, 6), true, ((mkRat (14429) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [49, 106, 51, 114, 50, 17, 93], ⟨areaIndex (0, 3, 7), true, ((mkRat (81273) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [17, 101, 58, 6, 106, 37, 81], ⟨areaIndex (0, 6, 8), true, ((mkRat (207499) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 5 8), [95, 45, 50, 89, 15, 35, 72], ⟨areaIndex (2, 5, 7), true, ((mkRat (142431) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 6 7), [100, 45, 17, 91, 120, 43, 67], ⟨areaIndex (3, 6, 7), true, ((mkRat (81663) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 5 7 9), [32, 46, 57, 23, 33, 108, 83], ⟨areaIndex (1, 5, 9), true, ((mkRat (3749) 20000))⟩⟩,
    ⟨.relation (.six 3 5 0 2 6 8), [43, 95, 121, 99, 8, 49, 86], ⟨areaIndex (0, 2, 6), true, ((mkRat (108397) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [17, 50, 58, 95, 106, 49, 85], ⟨areaIndex (0, 6, 8), true, ((mkRat (54837) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [17, 50, 58, 95, 106, 49, 90], ⟨areaIndex (3, 5, 7), true, ((mkRat (85093) 250000))⟩⟩,
    ⟨.relation (.six 3 5 2 6 7 8), [58, 99, 45, 49, 43, 127, 86], ⟨areaIndex (2, 6, 7), true, ((mkRat (61829) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 5 6 7), [14, 52, 17, 50, 114, 51, 72], ⟨areaIndex (5, 6, 7), true, ((mkRat (28921) 250000))⟩⟩,
    ⟨.relation (.six 5 7 2 3 8 9), [91, 57, 54, 122, 46, 127, 88], ⟨areaIndex (2, 3, 9), true, ((mkRat (76381) 500000))⟩⟩,
    ⟨.relation (.six 5 7 3 6 8 9), [51, 57, 60, 127, 54, 129, 88], ⟨areaIndex (3, 6, 9), true, ((mkRat (23753) 200000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [5, 103, 34, 15, 6, 50, 69], ⟨areaIndex (2, 5, 8), true, ((mkRat (364427) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 5 8), [95, 58, 50, 17, 15, 123, 72], ⟨areaIndex (5, 6, 7), true, ((mkRat (142953) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 5 8), [95, 60, 50, 18, 15, 131, 72], ⟨areaIndex (5, 6, 9), true, ((mkRat (49809) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [95, 61, 15, 53, 11, 57, 86], ⟨areaIndex (0, 7, 9), true, ((mkRat (122477) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 110, 9, 46, 6, 54, 79], ⟨areaIndex (0, 8, 9), true, ((mkRat (43223) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [116, 2, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (158083) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [128, 125, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (65011) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [43, 125, 126], ⟨areaIndex (0, 2, 8), true, ((mkRat (84149) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [69, 95, 12], ⟨areaIndex (3, 4, 5), false, ((mkRat (87251) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [103, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (7829) 20000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [44, 112, 115], ⟨areaIndex (1, 2, 9), true, ((mkRat (47021) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [49, 27, 116], ⟨areaIndex (1, 3, 5), true, ((mkRat (158083) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [33, 124, 57], ⟨areaIndex (1, 5, 7), true, ((mkRat (7469) 20000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [33, 115, 59], ⟨areaIndex (1, 6, 7), true, ((mkRat (186279) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [130, 46, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (169381) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [37, 43, 117], ⟨areaIndex (2, 4, 8), true, ((mkRat (399311) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [37, 44, 118], ⟨areaIndex (2, 4, 9), true, ((mkRat (91433) 250000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 9)), [40, 44, 134], ⟨areaIndex (2, 5, 9), true, ((mkRat (142809) 500000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [107, 46, 61], ⟨areaIndex (2, 7, 8), true, ((mkRat (322367) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [48, 54, 110], ⟨areaIndex (3, 4, 8), true, ((mkRat (140047) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [49, 123, 133], ⟨areaIndex (3, 5, 7), true, ((mkRat (399279) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [49, 131, 134], ⟨areaIndex (3, 5, 9), true, ((mkRat (311383) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [54, 131, 60], ⟨areaIndex (3, 6, 8), true, ((mkRat (60953) 200000))⟩⟩,
    ⟨.relation (.affine (5, 7, 8, 9)), [61, 57, 109], ⟨areaIndex (5, 7, 8), true, ((mkRat (178627) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [155, 77], ⟨areaIndex (1, 7, 8), true, ((mkRat (62761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [62, 143, 95, 2, 9, 25], ⟨areaIndex (3, 4, 5), true, ((mkRat (372493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [62, 143, 95, 2, 141, 31, 151], ⟨areaIndex (4, 5, 8), true, ((mkRat (218321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [62, 27, 100, 137, 9, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (129807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [63, 33, 135, 4, 141, 31, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (124123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 6, 7, false⟩, [64, 113, 15, 2, 17, 145, 58], ⟨areaIndex (5, 6, 7), true, ((mkRat (148227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 5, 9, true⟩, [66, 128, 17, 125, 16, 149, 57], ⟨areaIndex (5, 6, 9), true, ((mkRat (24973) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 4, 8, true⟩, [68, 44, 18, 125, 141, 147, 160], ⟨areaIndex (4, 6, 8), true, ((mkRat (11197) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [71, 123, 17, 100, 15, 50, 155], ⟨areaIndex (5, 6, 8), true, ((mkRat (108671) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 2, false⟩, [75, 158, 15, 12, 6, 139], ⟨areaIndex (0, 2, 5), true, ((mkRat (5093) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [75, 158, 15, 12, 63, 102, 156], ⟨areaIndex (1, 5, 7), false, ((mkRat (326717) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 3, false⟩, [75, 158, 15, 12, 5, 34, 146], ⟨areaIndex (2, 3, 5), true, ((mkRat (158573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 7, false⟩, [75, 158, 15, 12, 138, 38, 150], ⟨areaIndex (2, 5, 7), true, ((mkRat (367201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [76, 107, 33, 142, 31, 147, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (12513) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 4, false⟩, [166, 57, 33, 124, 1, 73, 74], ⟨areaIndex (0, 4, 9), false, ((mkRat (345333) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 4, false⟩, [166, 57, 33, 124, 20, 111, 81], ⟨areaIndex (2, 4, 9), false, ((mkRat (286193) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 7, false⟩, [166, 57, 33, 124, 22, 168], ⟨areaIndex (2, 7, 9), true, ((mkRat (30207) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 2, true⟩, [80, 54, 46, 130, 65, 67], ⟨areaIndex (0, 2, 9), false, ((mkRat (223509) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 3, true⟩, [80, 54, 46, 130, 5, 72], ⟨areaIndex (0, 3, 9), false, ((mkRat (76331) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [80, 54, 46, 130, 6, 9, 141], ⟨areaIndex (0, 4, 9), true, ((mkRat (245599) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [80, 54, 46, 130, 20, 25, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (14427) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 3, 5, false⟩, [80, 54, 46, 130, 167, 86], ⟨areaIndex (3, 5, 9), false, ((mkRat (6071) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 5, 8, true⟩, [80, 54, 46, 130, 132, 50], ⟨areaIndex (5, 8, 9), true, ((mkRat (177783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [81, 56, 172, 148, 21, 29, 144], ⟨areaIndex (1, 5, 9), true, ((mkRat (21287) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [171, 118, 44, 37, 38, 172], ⟨areaIndex (2, 6, 7), true, ((mkRat (137299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [140, 119, 49, 159, 5, 6, 165], ⟨areaIndex (0, 2, 6), true, ((mkRat (70301) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 3, false⟩, [86, 164, 154, 49, 95, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (82731) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 3, 7, false⟩, [86, 164, 154, 49, 152, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (8447) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 3, 8, true⟩, [86, 164, 154, 49, 86], ⟨areaIndex (3, 6, 8), false, ((mkRat (92229) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 2, 3, false⟩, [86, 178, 54, 153, 167, 146], ⟨areaIndex (2, 3, 9), true, ((mkRat (38961) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [177, 162, 131, 49, 9, 12, 175], ⟨areaIndex (0, 4, 6), true, ((mkRat (386707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 1, 4, true⟩, [177, 162, 131, 49, 25, 29, 176], ⟨areaIndex (1, 4, 6), true, ((mkRat (119419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 2, 5, true⟩, [177, 162, 131, 49, 167, 149], ⟨areaIndex (2, 5, 6), true, ((mkRat (95459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 4, true⟩, [184, 60, 54, 131, 9, 186, 141], ⟨areaIndex (0, 4, 9), true, ((mkRat (499277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 5, true⟩, [184, 60, 54, 131, 95, 14, 15], ⟨areaIndex (0, 5, 9), true, ((mkRat (114063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [184, 60, 54, 131, 25, 187, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (23137) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 4, 5, false⟩, [184, 60, 54, 131, 157, 119, 158], ⟨areaIndex (4, 5, 9), true, ((mkRat (104689) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 5, 8, true⟩, [184, 60, 54, 131, 50, 164], ⟨areaIndex (5, 8, 9), true, ((mkRat (11487) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [87, 57, 56, 192, 186, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (66263) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [67, 43, 181], ⟨areaIndex (0, 6, 8), false, ((mkRat (405239) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [44, 181, 194], ⟨areaIndex (0, 2, 9), true, ((mkRat (22883) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [173, 44, 194], ⟨areaIndex (0, 2, 6), false, ((mkRat (55373) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [183, 182, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (213701) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [131, 182, 194], ⟨areaIndex (0, 3, 9), true, ((mkRat (416753) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [158, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (404321) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 9), [33, 179, 57], ⟨areaIndex (1, 5, 7), true, ((mkRat (39887) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [185, 46, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (85461) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [37, 43, 163], ⟨areaIndex (2, 4, 8), true, ((mkRat (20497) 50000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [188, 180, 161], ⟨areaIndex (2, 5, 7), true, ((mkRat (76197) 200000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 6), [188, 43, 164], ⟨areaIndex (2, 5, 8), true, ((mkRat (405801) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 9), [172, 46, 61], ⟨areaIndex (2, 7, 8), true, ((mkRat (67407) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [49, 183, 161], ⟨areaIndex (3, 5, 7), true, ((mkRat (410167) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [61, 57, 193], ⟨areaIndex (5, 7, 8), true, ((mkRat (5778) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 6, 9⟩), [197, 174, 5, 194, 196], ⟨areaIndex (0, 3, 6), false, ((mkRat (167877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 190, 199, 12, 170], ⟨areaIndex (0, 3, 5), true, ((mkRat (52791) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [25, 182, 27, 9, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (131131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [49, 11, 154, 210, 86], ⟨areaIndex (0, 3, 6), true, ((mkRat (85441) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 6, 8⟩), [202, 49, 167, 154, 86], ⟨areaIndex (2, 3, 6), true, ((mkRat (2077) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [207, 15, 210, 208, 86], ⟨areaIndex (0, 5, 7), true, ((mkRat (7533) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 9⟩), [37, 194, 44, 186, 197], ⟨areaIndex (4, 6, 9), true, ((mkRat (43603) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [204, 33, 22, 57, 166], ⟨areaIndex (2, 7, 9), true, ((mkRat (152997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 5, 9⟩), [46, 50, 205, 54, 80], ⟨areaIndex (5, 8, 9), true, ((mkRat (46183) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [20, 212, 37, 0, 187, 5, 69], ⟨areaIndex (1, 2, 6), true, ((mkRat (50401) 500000))⟩⟩,
    ⟨.relation (.six 0 6 2 3 8 9), [202, 194, 54, 181, 46, 212, 195], ⟨areaIndex (2, 3, 9), true, ((mkRat (183277) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [143, 194, 49, 4, 27, 190, 174], ⟨areaIndex (1, 5, 6), true, ((mkRat (76869) 500000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 5 6), [167, 194, 49, 196, 213, 190, 174], ⟨areaIndex (2, 5, 6), true, ((mkRat (27393) 250000))⟩⟩,
    ⟨.relation (.six 0 9 2 4 6 8), [37, 136, 43, 189, 203, 194, 173], ⟨areaIndex (4, 6, 8), true, ((mkRat (270367) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 5 6 8), [49, 136, 154, 190, 50, 194, 174], ⟨areaIndex (5, 6, 8), true, ((mkRat (30057) 125000))⟩⟩,
    ⟨.relation (.six 2 8 0 1 6 9), [137, 46, 194, 23, 4, 43, 67], ⟨areaIndex (1, 6, 9), true, ((mkRat (102301) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 6 7), [212, 206, 17, 202, 198, 43, 67], ⟨areaIndex (3, 6, 7), true, ((mkRat (25267) 125000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 6 9), [212, 46, 194, 202, 199, 43, 67], ⟨areaIndex (3, 6, 9), true, ((mkRat (7823) 50000))⟩⟩,
    ⟨.relation (.six 2 8 1 5 7 9), [201, 46, 57, 23, 33, 205, 83], ⟨areaIndex (1, 5, 9), true, ((mkRat (44589) 200000))⟩⟩,
    ⟨.relation (.six 3 5 0 2 6 9), [44, 210, 194, 167, 196, 49, 177], ⟨areaIndex (0, 2, 6), true, ((mkRat (153811) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [60, 210, 136, 49, 194, 50, 177], ⟨areaIndex (0, 6, 8), true, ((mkRat (135593) 500000))⟩⟩,
    ⟨.relation (.six 3 5 2 6 7 8), [58, 167, 206, 49, 43, 207, 86], ⟨areaIndex (2, 6, 7), true, ((mkRat (73709) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [12, 154, 15, 211, 200, 49, 209], ⟨areaIndex (4, 5, 8), true, ((mkRat (23273) 100000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 9), [12, 226, 190, 211, 189, 49, 209], ⟨areaIndex (4, 5, 9), true, ((mkRat (226179) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 5 8), [210, 58, 50, 17, 15, 225, 72], ⟨areaIndex (5, 6, 7), true, ((mkRat (150839) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 5 8), [210, 60, 50, 194, 15, 226, 72], ⟨areaIndex (5, 6, 9), true, ((mkRat (5351) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 169, 9, 46, 6, 54, 79], ⟨areaIndex (0, 8, 9), true, ((mkRat (8827) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [9, 174, 170], ⟨areaIndex (3, 4, 9), false, ((mkRat (362479) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [226, 212, 194], ⟨areaIndex (0, 3, 9), true, ((mkRat (114967) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [54, 237, 235], ⟨areaIndex (0, 3, 8), true, ((mkRat (773543) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [231, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (41873) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [44, 218, 224], ⟨areaIndex (1, 2, 9), true, ((mkRat (99601) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [49, 27, 220], ⟨areaIndex (1, 3, 5), true, ((mkRat (169869) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [33, 227, 57], ⟨areaIndex (1, 5, 7), true, ((mkRat (81789) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [219, 46, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (369277) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [37, 43, 222], ⟨areaIndex (2, 4, 8), true, ((mkRat (456367) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [37, 44, 215], ⟨areaIndex (2, 4, 9), true, ((mkRat (80803) 200000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [221, 230, 233], ⟨areaIndex (2, 5, 7), true, ((mkRat (407829) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 8)), [221, 43, 223], ⟨areaIndex (2, 5, 8), true, ((mkRat (110757) 250000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 9)), [221, 44, 234], ⟨areaIndex (2, 5, 9), true, ((mkRat (336347) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [49, 226, 234], ⟨areaIndex (3, 5, 9), true, ((mkRat (76647) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [54, 226, 60], ⟨areaIndex (3, 6, 8), true, ((mkRat (17123) 50000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [56, 232, 57], ⟨areaIndex (4, 5, 7), true, ((mkRat (412179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [62, 241, 210, 2, 189, 191, 48], ⟨areaIndex (4, 5, 9), true, ((mkRat (63287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 4, 8, true⟩, [63, 242, 214, 2, 239, 31, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (242369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 5, 9, true⟩, [66, 230, 17, 228, 190, 248, 57], ⟨areaIndex (5, 6, 9), true, ((mkRat (6939) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 0, 3, true⟩, [173, 44, 194, 228, 5, 174], ⟨areaIndex (0, 3, 6), false, ((mkRat (137499) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 4, false⟩, [173, 44, 194, 228, 9, 34, 236], ⟨areaIndex (3, 4, 6), true, ((mkRat (67153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 2, 3, false⟩, [72, 54, 235, 237, 5, 243], ⟨areaIndex (2, 3, 9), true, ((mkRat (189237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [174, 226, 194, 212, 15, 50, 217], ⟨areaIndex (5, 6, 8), true, ((mkRat (124551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [74, 251, 214, 12, 63, 102], ⟨areaIndex (1, 5, 7), false, ((mkRat (323349) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 3, false⟩, [75, 253, 15, 12, 5, 34, 243], ⟨areaIndex (2, 3, 5), true, ((mkRat (162193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [170, 252, 190, 12, 9, 237], ⟨areaIndex (0, 3, 5), true, ((mkRat (21697) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 6, true⟩, [170, 252, 190, 12, 255, 256, 226], ⟨areaIndex (3, 5, 6), false, ((mkRat (29861) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [76, 216, 33, 240, 31, 244, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (65557) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 4, false⟩, [259, 57, 33, 227, 1, 73, 74], ⟨areaIndex (0, 4, 9), false, ((mkRat (42999) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 7, false⟩, [259, 57, 33, 227, 22, 246], ⟨areaIndex (2, 7, 9), true, ((mkRat (158451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [80, 54, 46, 257, 6, 9, 239], ⟨areaIndex (0, 4, 9), true, ((mkRat (509313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 3, 5, false⟩, [80, 54, 46, 257, 260, 86], ⟨areaIndex (3, 5, 9), false, ((mkRat (30317) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 5, 8, true⟩, [80, 54, 46, 257, 247, 50], ⟨areaIndex (5, 8, 9), true, ((mkRat (38197) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [81, 56, 265, 245, 21, 29, 242], ⟨areaIndex (1, 5, 9), true, ((mkRat (242177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 3, false⟩, [86, 258, 250, 49, 261, 238], ⟨areaIndex (0, 3, 6), true, ((mkRat (4739) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 3, 8, true⟩, [86, 258, 250, 49, 86], ⟨areaIndex (3, 6, 8), false, ((mkRat (85877) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 5, 8, false⟩, [86, 258, 250, 49, 86], ⟨areaIndex (5, 6, 8), false, ((mkRat (336027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 2, 3, false⟩, [86, 268, 54, 249, 260, 243], ⟨areaIndex (2, 3, 9), true, ((mkRat (202989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [267, 254, 226, 49, 9, 12, 266], ⟨areaIndex (0, 4, 6), true, ((mkRat (103703) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, true⟩, [271, 60, 54, 226, 65, 197, 67], ⟨areaIndex (0, 2, 9), false, ((mkRat (439467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 3, true⟩, [271, 60, 54, 226, 255, 72], ⟨areaIndex (0, 3, 9), false, ((mkRat (297063) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 4, true⟩, [271, 60, 54, 226, 9, 274, 239], ⟨areaIndex (0, 4, 9), true, ((mkRat (529737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 5, true⟩, [271, 60, 54, 226, 261, 14, 15], ⟨areaIndex (0, 5, 9), true, ((mkRat (2397) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 4, false⟩, [271, 60, 54, 226, 256, 84], ⟨areaIndex (3, 4, 9), false, ((mkRat (18073) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, false⟩, [271, 60, 54, 226, 262, 86], ⟨areaIndex (3, 5, 9), false, ((mkRat (234817) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 5, 6, true⟩, [271, 60, 54, 226, 49, 272], ⟨areaIndex (5, 6, 9), false, ((mkRat (6813) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [87, 57, 56, 252, 274, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (34077) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [269, 2, 278], ⟨areaIndex (0, 1, 9), true, ((mkRat (455027) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [275, 44, 282], ⟨areaIndex (0, 2, 6), false, ((mkRat (210159) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [250, 270, 229], ⟨areaIndex (0, 3, 8), true, ((mkRat (401603) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [226, 270, 282], ⟨areaIndex (0, 3, 9), true, ((mkRat (60291) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [273, 46, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (388989) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 263], ⟨areaIndex (3, 4, 8), true, ((mkRat (158557) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [49, 226, 254], ⟨areaIndex (3, 5, 9), true, ((mkRat (4853) 12500))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [280, 49, 254], ⟨areaIndex (3, 6, 9), false, ((mkRat (118927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 278, 286, 12, 264], ⟨areaIndex (0, 3, 5), true, ((mkRat (228749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [287, 9, 288, 5, 72], ⟨areaIndex (2, 3, 4), true, ((mkRat (83701) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [49, 285, 250, 291, 86], ⟨areaIndex (0, 3, 6), true, ((mkRat (49591) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [54, 282, 286, 60, 290], ⟨areaIndex (0, 8, 9), true, ((mkRat (60471) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 5, 6, 7⟩), [278, 59, 282, 57, 281], ⟨areaIndex (0, 7, 9), true, ((mkRat (69933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 8⟩), [54, 254, 289, 60, 290], ⟨areaIndex (5, 8, 9), true, ((mkRat (103031) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 6 9), [293, 46, 282, 287, 286, 43, 67], ⟨areaIndex (3, 6, 9), true, ((mkRat (18209) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 9), [44, 9, 282, 292, 284, 279, 275], ⟨areaIndex (3, 4, 6), true, ((mkRat (155627) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 5 9), [2, 297, 278, 27, 283, 49, 255], ⟨areaIndex (1, 5, 9), true, ((mkRat (127997) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 9), [12, 297, 278, 298, 277, 49, 255], ⟨areaIndex (4, 5, 9), true, ((mkRat (154277) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 5 8), [291, 60, 50, 282, 15, 297, 72], ⟨areaIndex (5, 6, 9), true, ((mkRat (140819) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [299, 2, 278], ⟨areaIndex (0, 1, 9), true, ((mkRat (117211) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [297, 293, 282], ⟨areaIndex (0, 3, 9), true, ((mkRat (258381) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [54, 303, 294], ⟨areaIndex (0, 3, 8), true, ((mkRat (425823) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [49, 297, 301], ⟨areaIndex (3, 5, 9), true, ((mkRat (415909) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [54, 305, 296], ⟨areaIndex (3, 5, 8), true, ((mkRat (714971) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [54, 297, 60], ⟨areaIndex (3, 6, 8), true, ((mkRat (36809) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [63, 33, 295, 302, 1, 74], ⟨areaIndex (0, 4, 9), false, ((mkRat (21437) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [276, 297, 282, 293, 15, 306, 296], ⟨areaIndex (5, 6, 8), true, ((mkRat (68361) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [308, 300, 278, 12, 9, 303], ⟨areaIndex (0, 3, 5), true, ((mkRat (58521) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 3, false⟩, [86, 309, 307, 49, 310, 304], ⟨areaIndex (0, 3, 6), true, ((mkRat (53587) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 8, false⟩, [86, 309, 307, 49, 72, 15], ⟨areaIndex (0, 6, 8), false, ((mkRat (335067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 3, 8, true⟩, [86, 309, 307, 49, 86], ⟨areaIndex (3, 6, 8), false, ((mkRat (405043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 6, true⟩, [313, 60, 54, 297, 311, 312], ⟨areaIndex (0, 6, 9), false, ((mkRat (65993) 500000))⟩⟩]⟩, .interval 282 314⟩

def bittt_node_rmmppppmmmmpppmmmmmmHLEndInput : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (1277681) 2000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379753) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (838323) 1000000), 1), ((mkRat (497139) 1000000), (mkRat (35199) 40000)), ((mkRat (256953) 500000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (843577) 1000000)), ((mkRat (492071) 1000000), (mkRat (158243) 200000))]

def bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHLEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts0
theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts0 bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData1 = some bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHLEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts1
theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts1 bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData2 = some bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHLEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts2
theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts2 bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData3 = some bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHLEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts3
theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts3 bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData4 = some bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHLEnd.signs.drop 32).take 7
def bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts4
theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts4 bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData5 = some bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts0 bittt_node_rmmppppmmmmpppmmmmmmHLEnd.signs = some bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmHLEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmHLEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHLEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHLEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHLEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHLEndSigns4_checked (bittt_node_rmmppppmmmmpppmmmmmmHLEndSigns5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds9_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds10_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.seeds (80,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds11_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.seeds (88,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds_checked : bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 8), (88, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds0_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds1_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds2_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds3_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds4_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds5_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds6_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds7_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds8_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds9_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds10_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds11_checked]

def bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (444859899) 1000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (54739) 125000))⟩,
    ⟨26, true, ((mkRat (6746745967) 62500000000))⟩,
    ⟨28, true, ((mkRat (49936802269) 125000000000))⟩,
    ⟨34, true, ((mkRat (117354431629) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (145114918409) 200000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (17548597429) 125000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨128, true, ((mkRat (56529281769) 125000000000))⟩,
    ⟨129, true, ((mkRat (631718951351) 2000000000000))⟩,
    ⟨134, true, ((mkRat (35813716941) 200000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (184820708589) 500000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (80002278543) 200000000000))⟩,
    ⟨237, true, ((mkRat (6427916781) 62500000000))⟩,
    ⟨239, true, ((mkRat (134236021083) 1000000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (182952195159) 500000000000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (111473) 125000))⟩,
    ⟨17, false, ((mkRat (111473) 125000))⟩,
    ⟨18, false, ((mkRat (19599294333) 25000000000))⟩,
    ⟨23, false, ((mkRat (271342391651) 2000000000000))⟩,
    ⟨27, false, ((mkRat (44973093519) 80000000000))⟩,
    ⟨28, false, ((mkRat (1277681) 2000000))⟩,
    ⟨29, false, ((mkRat (202184074483) 400000000000))⟩,
    ⟨34, false, ((mkRat (98845127053) 100000000000))⟩,
    ⟨35, false, ((mkRat (119944875683) 250000000000))⟩,
    ⟨37, false, ((mkRat (393568717167) 500000000000))⟩,
    ⟨38, false, ((mkRat (235772255437) 250000000000))⟩,
    ⟨45, false, ((mkRat (900714953) 5000000000))⟩,
    ⟨47, false, ((mkRat (189631171877) 200000000000))⟩,
    ⟨48, false, ((mkRat (156793763753) 200000000000))⟩,
    ⟨127, false, ((mkRat (110826587149) 125000000000))⟩,
    ⟨157, false, ((mkRat (331783216457) 500000000000))⟩,
    ⟨167, false, ((mkRat (640793496823) 1000000000000))⟩,
    ⟨234, false, ((mkRat (632940699617) 1000000000000))⟩,
    ⟨238, false, ((mkRat (138418068113) 250000000000))⟩,
    ⟨247, false, ((mkRat (34226856773) 40000000000))⟩,
    ⟨248, false, ((mkRat (38741) 50000))⟩,
    ⟨278, false, ((mkRat (262154209417) 500000000000))⟩,
    ⟨348, false, ((mkRat (17225372089) 25000000000))⟩,
    ⟨357, false, ((mkRat (339749446809) 500000000000))⟩,
    ⟨358, false, ((mkRat (385743414779) 500000000000))⟩,
    ⟨457, false, ((mkRat (27641856807) 40000000000))⟩,
    ⟨578, false, ((mkRat (143897743753) 250000000000))⟩,
    ⟨27, true, ((mkRat (293947) 1000000))⟩,
    ⟨68, false, ((mkRat (437893) 1000000))⟩,
    ⟨238, true, ((mkRat (80059) 250000))⟩,
    ⟨239, false, ((mkRat (367673) 1000000))⟩,
    ⟨568, false, ((mkRat (399487) 1000000))⟩,
    ⟨25, true, ((mkRat (99339) 1000000))⟩,
    ⟨35, true, ((mkRat (49361) 250000))⟩,
    ⟨48, true, ((mkRat (322627) 1000000))⟩,
    ⟨57, true, ((mkRat (3607) 31250))⟩,
    ⟨346, true, ((mkRat (116581) 1000000))⟩,
    ⟨235, true, ((mkRat (135481) 1000000))⟩,
    ⟨36, true, ((mkRat (39717) 250000))⟩,
    ⟨248, true, ((mkRat (139549) 500000))⟩,
    ⟨147, true, ((mkRat (100149) 1000000))⟩,
    ⟨458, true, ((mkRat (4109) 20000))⟩,
    ⟨178, true, ((mkRat (4877) 50000))⟩,
    ⟨79, true, ((mkRat (56721) 500000))⟩,
    ⟨78, true, ((mkRat (158161) 500000))⟩,
    ⟨279, true, ((mkRat (136367) 1000000))⟩,
    ⟨258, true, ((mkRat (162779) 500000))⟩,
    ⟨589, true, ((mkRat (85627) 500000))⟩,
    ⟨489, true, ((mkRat (47047) 500000))⟩,
    ⟨245, true, ((mkRat (138687) 1000000))⟩,
    ⟨126, true, ((mkRat (9661) 100000))⟩,
    ⟨158, true, ((mkRat (95569) 500000))⟩,
    ⟨57, true, ((mkRat (12871) 100000))⟩,
    ⟨169, true, ((mkRat (93279) 500000))⟩,
    ⟨156, true, ((mkRat (65083) 500000))⟩,
    ⟨468, true, ((mkRat (213311) 1000000))⟩,
    ⟨469, true, ((mkRat (44933) 250000))⟩,
    ⟨456, true, ((mkRat (14429) 100000))⟩,
    ⟨37, true, ((mkRat (81273) 250000))⟩,
    ⟨68, true, ((mkRat (207499) 1000000))⟩,
    ⟨257, true, ((mkRat (142431) 500000))⟩,
    ⟨367, true, ((mkRat (81663) 500000))⟩,
    ⟨159, true, ((mkRat (3749) 20000))⟩,
    ⟨26, true, ((mkRat (108397) 1000000))⟩,
    ⟨68, true, ((mkRat (54837) 250000))⟩,
    ⟨357, true, ((mkRat (85093) 250000))⟩,
    ⟨267, true, ((mkRat (61829) 500000))⟩,
    ⟨567, true, ((mkRat (28921) 250000))⟩,
    ⟨239, true, ((mkRat (76381) 500000))⟩,
    ⟨369, true, ((mkRat (23753) 200000))⟩,
    ⟨258, true, ((mkRat (364427) 1000000))⟩,
    ⟨567, true, ((mkRat (142953) 1000000))⟩,
    ⟨569, true, ((mkRat (49809) 500000))⟩,
    ⟨79, true, ((mkRat (122477) 1000000))⟩,
    ⟨89, true, ((mkRat (43223) 200000))⟩,
    ⟨16, true, ((mkRat (158083) 500000))⟩,
    ⟨27, true, ((mkRat (65011) 200000))⟩,
    ⟨28, true, ((mkRat (84149) 200000))⟩,
    ⟨345, false, ((mkRat (87251) 125000))⟩,
    ⟨48, true, ((mkRat (7829) 20000))⟩,
    ⟨129, true, ((mkRat (47021) 125000))⟩,
    ⟨135, true, ((mkRat (158083) 500000))⟩,
    ⟨157, true, ((mkRat (7469) 20000))⟩,
    ⟨167, true, ((mkRat (186279) 500000))⟩,
    ⟨238, true, ((mkRat (169381) 500000))⟩,
    ⟨248, true, ((mkRat (399311) 1000000))⟩,
    ⟨249, true, ((mkRat (91433) 250000))⟩,
    ⟨259, true, ((mkRat (142809) 500000))⟩,
    ⟨278, true, ((mkRat (322367) 1000000))⟩,
    ⟨348, true, ((mkRat (140047) 500000))⟩,
    ⟨357, true, ((mkRat (399279) 1000000))⟩,
    ⟨359, true, ((mkRat (311383) 1000000))⟩,
    ⟨368, true, ((mkRat (60953) 200000))⟩,
    ⟨578, true, ((mkRat (178627) 500000))⟩,
    ⟨178, true, ((mkRat (62761) 500000))⟩,
    ⟨345, true, ((mkRat (372493) 1000000))⟩,
    ⟨458, true, ((mkRat (218321) 1000000))⟩,
    ⟨346, true, ((mkRat (129807) 1000000))⟩,
    ⟨489, true, ((mkRat (124123) 1000000))⟩,
    ⟨567, true, ((mkRat (148227) 1000000))⟩,
    ⟨569, true, ((mkRat (24973) 200000))⟩,
    ⟨468, true, ((mkRat (11197) 50000))⟩,
    ⟨568, true, ((mkRat (108671) 500000))⟩,
    ⟨25, true, ((mkRat (5093) 50000))⟩,
    ⟨157, false, ((mkRat (326717) 500000))⟩,
    ⟨235, true, ((mkRat (158573) 1000000))⟩,
    ⟨257, true, ((mkRat (367201) 1000000))⟩,
    ⟨489, true, ((mkRat (12513) 100000))⟩,
    ⟨49, false, ((mkRat (345333) 500000))⟩,
    ⟨249, false, ((mkRat (286193) 500000))⟩,
    ⟨279, true, ((mkRat (30207) 200000))⟩,
    ⟨29, false, ((mkRat (223509) 500000))⟩,
    ⟨39, false, ((mkRat (76331) 125000))⟩,
    ⟨49, true, ((mkRat (245599) 500000))⟩,
    ⟨149, true, ((mkRat (14427) 125000))⟩,
    ⟨359, false, ((mkRat (6071) 12500))⟩,
    ⟨589, true, ((mkRat (177783) 1000000))⟩,
    ⟨159, true, ((mkRat (21287) 100000))⟩,
    ⟨267, true, ((mkRat (137299) 1000000))⟩,
    ⟨26, true, ((mkRat (70301) 500000))⟩,
    ⟨36, true, ((mkRat (82731) 500000))⟩,
    ⟨367, true, ((mkRat (8447) 50000))⟩,
    ⟨368, false, ((mkRat (92229) 200000))⟩,
    ⟨239, true, ((mkRat (38961) 250000))⟩,
    ⟨46, true, ((mkRat (386707) 1000000))⟩,
    ⟨146, true, ((mkRat (119419) 1000000))⟩,
    ⟨256, true, ((mkRat (95459) 1000000))⟩,
    ⟨49, true, ((mkRat (499277) 1000000))⟩,
    ⟨59, true, ((mkRat (114063) 1000000))⟩,
    ⟨149, true, ((mkRat (23137) 200000))⟩,
    ⟨459, true, ((mkRat (104689) 500000))⟩,
    ⟨589, true, ((mkRat (11487) 62500))⟩,
    ⟨69, true, ((mkRat (66263) 500000))⟩,
    ⟨68, false, ((mkRat (405239) 1000000))⟩,
    ⟨29, true, ((mkRat (22883) 62500))⟩,
    ⟨26, false, ((mkRat (55373) 250000))⟩,
    ⟨37, true, ((mkRat (213701) 500000))⟩,
    ⟨39, true, ((mkRat (416753) 1000000))⟩,
    ⟨48, true, ((mkRat (404321) 1000000))⟩,
    ⟨157, true, ((mkRat (39887) 100000))⟩,
    ⟨238, true, ((mkRat (85461) 250000))⟩,
    ⟨248, true, ((mkRat (20497) 50000))⟩,
    ⟨257, true, ((mkRat (76197) 200000))⟩,
    ⟨258, true, ((mkRat (405801) 1000000))⟩,
    ⟨278, true, ((mkRat (67407) 200000))⟩,
    ⟨357, true, ((mkRat (410167) 1000000))⟩,
    ⟨578, true, ((mkRat (5778) 15625))⟩,
    ⟨36, false, ((mkRat (167877) 500000))⟩,
    ⟨35, true, ((mkRat (52791) 250000))⟩,
    ⟨346, true, ((mkRat (131131) 1000000))⟩,
    ⟨36, true, ((mkRat (85441) 500000))⟩,
    ⟨236, true, ((mkRat (2077) 20000))⟩,
    ⟨57, true, ((mkRat (7533) 50000))⟩,
    ⟨469, true, ((mkRat (43603) 200000))⟩,
    ⟨279, true, ((mkRat (152997) 1000000))⟩,
    ⟨589, true, ((mkRat (46183) 250000))⟩,
    ⟨126, true, ((mkRat (50401) 500000))⟩,
    ⟨239, true, ((mkRat (183277) 1000000))⟩,
    ⟨156, true, ((mkRat (76869) 500000))⟩,
    ⟨256, true, ((mkRat (27393) 250000))⟩,
    ⟨468, true, ((mkRat (270367) 1000000))⟩,
    ⟨568, true, ((mkRat (30057) 125000))⟩,
    ⟨169, true, ((mkRat (102301) 500000))⟩,
    ⟨367, true, ((mkRat (25267) 125000))⟩,
    ⟨369, true, ((mkRat (7823) 50000))⟩,
    ⟨159, true, ((mkRat (44589) 200000))⟩,
    ⟨26, true, ((mkRat (153811) 1000000))⟩,
    ⟨68, true, ((mkRat (135593) 500000))⟩,
    ⟨267, true, ((mkRat (73709) 500000))⟩,
    ⟨458, true, ((mkRat (23273) 100000))⟩,
    ⟨459, true, ((mkRat (226179) 1000000))⟩,
    ⟨567, true, ((mkRat (150839) 1000000))⟩,
    ⟨569, true, ((mkRat (5351) 40000))⟩,
    ⟨89, true, ((mkRat (8827) 40000))⟩,
    ⟨349, false, ((mkRat (362479) 1000000))⟩,
    ⟨39, true, ((mkRat (114967) 250000))⟩,
    ⟨38, true, ((mkRat (773543) 1000000))⟩,
    ⟨48, true, ((mkRat (41873) 100000))⟩,
    ⟨129, true, ((mkRat (99601) 250000))⟩,
    ⟨135, true, ((mkRat (169869) 500000))⟩,
    ⟨157, true, ((mkRat (81789) 200000))⟩,
    ⟨238, true, ((mkRat (369277) 1000000))⟩,
    ⟨248, true, ((mkRat (456367) 1000000))⟩,
    ⟨249, true, ((mkRat (80803) 200000))⟩,
    ⟨257, true, ((mkRat (407829) 1000000))⟩,
    ⟨258, true, ((mkRat (110757) 250000))⟩,
    ⟨259, true, ((mkRat (336347) 1000000))⟩,
    ⟨359, true, ((mkRat (76647) 200000))⟩,
    ⟨368, true, ((mkRat (17123) 50000))⟩,
    ⟨457, true, ((mkRat (412179) 1000000))⟩,
    ⟨459, true, ((mkRat (63287) 250000))⟩,
    ⟨458, true, ((mkRat (242369) 1000000))⟩,
    ⟨569, true, ((mkRat (6939) 50000))⟩,
    ⟨36, false, ((mkRat (137499) 500000))⟩,
    ⟨346, true, ((mkRat (67153) 500000))⟩,
    ⟨239, true, ((mkRat (189237) 1000000))⟩,
    ⟨568, true, ((mkRat (124551) 500000))⟩,
    ⟨157, false, ((mkRat (323349) 500000))⟩,
    ⟨235, true, ((mkRat (162193) 1000000))⟩,
    ⟨35, true, ((mkRat (21697) 100000))⟩,
    ⟨356, false, ((mkRat (29861) 200000))⟩,
    ⟨489, true, ((mkRat (65557) 500000))⟩,
    ⟨49, false, ((mkRat (42999) 62500))⟩,
    ⟨279, true, ((mkRat (158451) 1000000))⟩,
    ⟨49, true, ((mkRat (509313) 1000000))⟩,
    ⟨359, false, ((mkRat (30317) 62500))⟩,
    ⟨589, true, ((mkRat (38197) 200000))⟩,
    ⟨159, true, ((mkRat (242177) 1000000))⟩,
    ⟨36, true, ((mkRat (4739) 25000))⟩,
    ⟨368, false, ((mkRat (85877) 200000))⟩,
    ⟨568, false, ((mkRat (336027) 1000000))⟩,
    ⟨239, true, ((mkRat (202989) 1000000))⟩,
    ⟨46, true, ((mkRat (103703) 250000))⟩,
    ⟨29, false, ((mkRat (439467) 1000000))⟩,
    ⟨39, false, ((mkRat (297063) 500000))⟩,
    ⟨49, true, ((mkRat (529737) 1000000))⟩,
    ⟨59, true, ((mkRat (2397) 20000))⟩,
    ⟨349, false, ((mkRat (18073) 50000))⟩,
    ⟨359, false, ((mkRat (234817) 500000))⟩,
    ⟨569, false, ((mkRat (6813) 40000))⟩,
    ⟨69, true, ((mkRat (34077) 250000))⟩,
    ⟨19, true, ((mkRat (455027) 1000000))⟩,
    ⟨26, false, ((mkRat (210159) 1000000))⟩,
    ⟨38, true, ((mkRat (401603) 500000))⟩,
    ⟨39, true, ((mkRat (60291) 125000))⟩,
    ⟨238, true, ((mkRat (388989) 1000000))⟩,
    ⟨348, true, ((mkRat (158557) 500000))⟩,
    ⟨359, true, ((mkRat (4853) 12500))⟩,
    ⟨369, false, ((mkRat (118927) 500000))⟩,
    ⟨35, true, ((mkRat (228749) 1000000))⟩,
    ⟨234, true, ((mkRat (83701) 200000))⟩,
    ⟨36, true, ((mkRat (49591) 250000))⟩,
    ⟨89, true, ((mkRat (60471) 250000))⟩,
    ⟨79, true, ((mkRat (69933) 500000))⟩,
    ⟨589, true, ((mkRat (103031) 500000))⟩,
    ⟨369, true, ((mkRat (18209) 100000))⟩,
    ⟨346, true, ((mkRat (155627) 1000000))⟩,
    ⟨159, true, ((mkRat (127997) 500000))⟩,
    ⟨459, true, ((mkRat (154277) 500000))⟩,
    ⟨569, true, ((mkRat (140819) 1000000))⟩,
    ⟨19, true, ((mkRat (117211) 250000))⟩,
    ⟨39, true, ((mkRat (258381) 500000))⟩,
    ⟨38, true, ((mkRat (425823) 500000))⟩,
    ⟨359, true, ((mkRat (415909) 1000000))⟩,
    ⟨358, true, ((mkRat (714971) 1000000))⟩,
    ⟨368, true, ((mkRat (36809) 100000))⟩,
    ⟨49, false, ((mkRat (21437) 31250))⟩,
    ⟨568, true, ((mkRat (68361) 250000))⟩,
    ⟨35, true, ((mkRat (58521) 250000))⟩,
    ⟨36, true, ((mkRat (53587) 250000))⟩,
    ⟨68, false, ((mkRat (335067) 1000000))⟩,
    ⟨368, false, ((mkRat (405043) 1000000))⟩,
    ⟨69, false, ((mkRat (65993) 500000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords_eq : bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords = bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea0_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea1_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea2_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea3_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea4_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea5_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea6_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea7_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea8_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea9_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea10_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea11_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea12_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea13_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea14_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea15_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea16_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea17_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea18_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords (216,10) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEndArea_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHLEnd.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHLEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 10)] bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmmHLEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea0_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea1_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea2_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea3_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea4_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea5_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea6_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea7_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea8_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea9_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea10_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea11_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea12_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea13_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea14_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea15_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea16_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea17_checked, bittt_node_rmmppppmmmmpppmmmmmmHLEndArea18_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmmHLEnd_checked : bittt_node_rmmppppmmmmpppmmmmmmHLEnd.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmHLEndSigns_checked bittt_node_rmmppppmmmmpppmmmmmmHLEndArea_checked
  rw [← bittt_node_rmmppppmmmmpppmmmmmmHLEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHL : Branch :=
  .area bittt_node_rmmppppmmmmpppmmmmmmHLEnd

theorem bittt_node_rmmppppmmmmpppmmmmmmHL_checked : bittt_node_rmmppppmmmmpppmmmmmmHL.check .bittt [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (1277681) 2000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379753) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (838323) 1000000), 1), ((mkRat (497139) 1000000), (mkRat (35199) 40000)), ((mkRat (256953) 500000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (843577) 1000000)), ((mkRat (492071) 1000000), (mkRat (158243) 200000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  change bittt_node_rmmppppmmmmpppmmmmmmHLEnd.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHLEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true
  rw [bittt_node_rmmppppmmmmpppmmmmmmHLEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
