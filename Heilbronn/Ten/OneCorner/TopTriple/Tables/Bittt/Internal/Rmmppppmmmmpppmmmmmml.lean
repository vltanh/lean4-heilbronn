module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmpppmmmmmmL in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmmmmLStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-183559002571) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-1667889069) 20000000000)),
    .box (0, 3, 9) true ((mkRat (-677818767693) 2000000000000)),
    .box (0, 4, 6) false ((mkRat (-1120027369) 5000000000)),
    .box (0, 4, 9) false ((mkRat (-6485765091) 31250000000)),
    .box (1, 2, 9) true ((mkRat (-7791040429) 200000000000)),
    .box (1, 3, 5) false ((mkRat (-41217301429) 500000000000)),
    .box (1, 5, 6) true ((mkRat (147537913) 10000000000)),
    .box (1, 5, 7) true ((mkRat (-128636021607) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-64456245423) 500000000000)),
    .box (1, 5, 9) true ((mkRat (-8633560079) 200000000000)),
    .box (1, 6, 7) true ((mkRat (36395279) 1600000000)),
    .box (1, 6, 8) true ((mkRat (-161632313913) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-3800703099) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-34867822177) 500000000000)),
    .box (2, 5, 6) false ((mkRat (17469635587) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-207215933947) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-230812979583) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-25808446093) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-22983598527) 2000000000000)),
    .box (3, 4, 5) true ((mkRat (-182952195159) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-210497903581) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-6383345907) 125000000000)),
    .box (3, 6, 8) false ((mkRat (1445113097) 62500000000)),
    .box (4, 5, 7) true ((mkRat (-57856617071) 200000000000)),
    .box (4, 5, 9) true ((mkRat (-5782137831) 62500000000)),
    .box (4, 6, 7) true ((mkRat (-661413777) 200000000000)),
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (339749446809) 500000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (54739) 125000))),
    (.floor (0, 2, 6) true, ((mkRat (6746745967) 62500000000))),
    (.floor (0, 2, 9) true, ((mkRat (26003269299) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (117354431629) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (145114918409) 200000000000))),
    (.floor (0, 3, 9) true, ((mkRat (677818767693) 2000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (35813716941) 200000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (184820708589) 500000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (182952195159) 500000000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (111473) 125000))),
    (.cap (0, 1, 7) false .box, ((mkRat (111473) 125000))),
    (.cap (0, 1, 9) false .box, ((mkRat (142910281041) 250000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (839769) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (98845127053) 100000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (119944875683) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (393568717167) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (235772255437) 250000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (118293769863) 200000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (292843877949) 500000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (81874502409) 100000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (175715412513) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (137802707319) 200000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (339749446809) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (385743414779) 500000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (561553488157) 1000000000000)))], #[⟨.relation (.fan (0, 1, 9) 5), [55, 2, 17], ⟨areaIndex (1, 5, 9), false, ((mkRat (192821) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [3, 17, 2, 19, 55], ⟨areaIndex (0, 5, 7), true, ((mkRat (32009) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [5, 17, 7, 12, 61], ⟨areaIndex (0, 2, 5), true, ((mkRat (25391) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 16, 10, 12, 58], ⟨areaIndex (0, 4, 8), true, ((mkRat (322627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 17, 11, 12, 61], ⟨areaIndex (0, 3, 5), true, ((mkRat (200907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 9, 23, 8, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (116581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 21, 11, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (126693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [74, 73, 38, 8, 64], ⟨areaIndex (0, 3, 6), true, ((mkRat (78773) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [39, 23, 38, 24, 62], ⟨areaIndex (3, 6, 8), true, ((mkRat (168893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [35, 16, 39, 12, 58], ⟨areaIndex (4, 5, 8), true, ((mkRat (4109) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [40, 29, 75, 49, 69], ⟨areaIndex (3, 7, 9), true, ((mkRat (19567) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [22, 72, 39, 1, 24, 12, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (95569) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [48, 76, 43, 15, 39, 18, 66], ⟨areaIndex (0, 6, 8), true, ((mkRat (172401) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [22, 18, 38, 3, 23, 70, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (130087) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [35, 18, 38, 13, 74, 70, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (14419) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 2, 14, 22, 11, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (119387) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [22, 47, 39, 27, 80, 37, 63], ⟨areaIndex (4, 5, 9), true, ((mkRat (16529) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [73, 52, 16, 79, 10, 49, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (123477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [82, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (316087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [84, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (305387) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 8, 61], ⟨areaIndex (0, 3, 9), true, ((mkRat (220183) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [41, 76, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (171773) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [78, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (7829) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [85, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (39779) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [38, 23, 82], ⟨areaIndex (1, 3, 5), true, ((mkRat (316087) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [93, 68], ⟨areaIndex (1, 5, 9), true, ((mkRat (142577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 93, 73, 2, 91, 26, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (10909) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 93, 73, 2, 92, 27, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (5401) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 23, 76, 87, 8, 21], ⟨areaIndex (3, 4, 6), true, ((mkRat (129541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 86, 88, 91, 26, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (124123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [55, 94, 17, 2, 3, 86], ⟨areaIndex (0, 5, 7), true, ((mkRat (66497) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [56, 34, 81, 6, 90, 31, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (60373) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [59, 100, 18, 76, 16, 39, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (40247) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [59, 100, 18, 76, 17, 40, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (4599) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [60, 77, 81, 76, 1, 21, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (108733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [60, 44, 20, 89, 1, 21, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (101487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [61, 96, 17, 12, 8, 89], ⟨areaIndex (0, 3, 5), true, ((mkRat (216859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [61, 96, 17, 12, 53, 21, 75], ⟨areaIndex (1, 3, 5), false, ((mkRat (563267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [61, 96, 17, 12, 55, 104], ⟨areaIndex (1, 5, 9), false, ((mkRat (375919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [61, 96, 17, 12, 57, 37], ⟨areaIndex (3, 4, 5), false, ((mkRat (662989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 8, false⟩, [106, 38, 82, 23, 24, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (35123) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [108, 83, 38, 97, 4, 5, 71], ⟨areaIndex (0, 2, 6), true, ((mkRat (28611) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [108, 83, 38, 97, 8, 105], ⟨areaIndex (0, 3, 6), true, ((mkRat (34813) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 46, 79, 37, 23, 103, 28], ⟨areaIndex (1, 6, 9), true, ((mkRat (120339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [67, 101, 109, 38, 21, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (2309) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [67, 50, 44, 40, 21, 25, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (827) 8000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [95, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (20209) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [96, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (22427) 62500))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 112, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (306339) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 44, 98], ⟨areaIndex (3, 4, 8), true, ((mkRat (310123) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [38, 42, 102], ⟨areaIndex (3, 5, 9), true, ((mkRat (12039) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [4, 116, 5, 89, 57], ⟨areaIndex (0, 2, 9), true, ((mkRat (45771) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [5, 17, 120, 12, 61], ⟨areaIndex (0, 2, 5), true, ((mkRat (104839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [21, 105, 93, 8, 53], ⟨areaIndex (3, 4, 5), true, ((mkRat (94077) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 111, 23, 8, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (66429) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 21, 89, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (145073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [123, 105, 38, 8, 108], ⟨areaIndex (0, 3, 6), true, ((mkRat (3503) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [119, 29, 124, 49, 107], ⟨areaIndex (3, 7, 9), true, ((mkRat (110349) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [48, 125, 43, 15, 39, 18, 66], ⟨areaIndex (0, 6, 8), true, ((mkRat (179629) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [93, 18, 38, 3, 23, 99, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (67527) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [122, 18, 38, 13, 123, 99, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (18613) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 2, 116, 93, 89, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (164929) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [105, 52, 16, 126, 10, 49, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (126909) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [128, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (160527) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [130, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (350929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [100, 125, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (12153) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [38, 23, 128], ⟨areaIndex (1, 3, 5), true, ((mkRat (160527) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [53, 135, 105, 2, 8, 21], ⟨areaIndex (3, 4, 5), true, ((mkRat (190769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 135, 105, 2, 115, 26, 118], ⟨areaIndex (4, 5, 8), true, ((mkRat (227671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 135, 105, 2, 116, 114, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (7649) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 23, 125, 132, 8, 21], ⟨areaIndex (3, 4, 6), true, ((mkRat (33269) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 131, 133, 115, 26, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (125451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [55, 130, 17, 2, 3, 131], ⟨areaIndex (0, 5, 7), true, ((mkRat (133553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [56, 34, 127, 110, 134, 31, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (15721) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [59, 142, 18, 125, 16, 39, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (41079) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [59, 142, 18, 125, 17, 119, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (29393) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [61, 138, 17, 12, 55, 114], ⟨areaIndex (1, 5, 9), false, ((mkRat (375623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [108, 129, 38, 139, 4, 5, 121], ⟨areaIndex (0, 2, 6), true, ((mkRat (71879) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [108, 129, 38, 139, 8, 105], ⟨areaIndex (0, 3, 6), true, ((mkRat (87611) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [108, 129, 38, 139, 118, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (91401) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 46, 126, 37, 23, 113, 117], ⟨areaIndex (1, 6, 9), true, ((mkRat (125391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [67, 143, 148, 38, 21, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (57957) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [137, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (413671) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [138, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (15089) 40000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 149, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (311391) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 44, 140], ⟨areaIndex (3, 4, 8), true, ((mkRat (311451) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [38, 42, 144], ⟨areaIndex (3, 5, 9), true, ((mkRat (75893) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [4, 152, 5, 89, 57], ⟨areaIndex (0, 2, 9), true, ((mkRat (115293) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [5, 17, 156, 12, 61], ⟨areaIndex (0, 2, 5), true, ((mkRat (105111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 147, 23, 8, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (133091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [158, 105, 38, 8, 108], ⟨areaIndex (0, 3, 6), true, ((mkRat (175227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [155, 29, 124, 49, 145], ⟨areaIndex (3, 7, 9), true, ((mkRat (111079) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [48, 159, 43, 15, 39, 18, 66], ⟨areaIndex (0, 6, 8), true, ((mkRat (8983) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [135, 18, 38, 3, 23, 141, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (135707) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [136, 18, 38, 13, 158, 141, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (29931) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 2, 152, 135, 89, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (172707) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [105, 52, 16, 160, 10, 49, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (126997) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [162, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (321707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [164, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (358707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [142, 159, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (78799) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [38, 23, 162], ⟨areaIndex (1, 3, 5), true, ((mkRat (321707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [53, 169, 105, 2, 8, 21], ⟨areaIndex (3, 4, 5), true, ((mkRat (15289) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 169, 105, 2, 151, 26, 154], ⟨areaIndex (4, 5, 8), true, ((mkRat (231461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 169, 105, 2, 152, 114, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (39611) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 23, 159, 166, 8, 21], ⟨areaIndex (3, 4, 6), true, ((mkRat (33273) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 165, 167, 151, 26, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (126441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [55, 164, 17, 2, 3, 165], ⟨areaIndex (0, 5, 7), true, ((mkRat (133567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [56, 34, 161, 146, 168, 31, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (126333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [59, 176, 18, 159, 16, 39, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (205413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [59, 176, 18, 159, 17, 155, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (117879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [108, 163, 38, 173, 4, 5, 157], ⟨areaIndex (0, 2, 6), true, ((mkRat (143813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [108, 163, 38, 173, 154, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (36601) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 46, 160, 37, 23, 150, 153], ⟨areaIndex (1, 6, 9), true, ((mkRat (126171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [67, 177, 180, 38, 21, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (28979) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [176, 159, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (1233) 3125))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [171, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (417461) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [172, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (76811) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 181, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (312171) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [30, 32, 173], ⟨areaIndex (2, 3, 4), true, ((mkRat (79773) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 44, 174], ⟨areaIndex (3, 4, 8), true, ((mkRat (312441) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [38, 42, 178], ⟨areaIndex (3, 5, 9), true, ((mkRat (303879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [4, 185, 5, 89, 57], ⟨areaIndex (0, 2, 9), true, ((mkRat (231229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [5, 17, 190, 12, 61], ⟨areaIndex (0, 2, 5), true, ((mkRat (26303) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [189, 29, 124, 49, 145], ⟨areaIndex (3, 7, 9), true, ((mkRat (22231) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [169, 18, 38, 3, 23, 175, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (67893) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [170, 18, 38, 13, 173, 175, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (149739) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 2, 185, 169, 89, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (175179) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [105, 52, 16, 192, 10, 49, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (63503) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [195, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (361179) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [38, 23, 193], ⟨areaIndex (1, 3, 5), true, ((mkRat (160893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 198, 105, 2, 184, 26, 188], ⟨areaIndex (4, 5, 8), true, ((mkRat (232961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 198, 105, 2, 185, 114, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (40109) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 196, 197, 184, 26, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (31709) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [55, 195, 17, 2, 3, 196], ⟨areaIndex (0, 5, 7), true, ((mkRat (133569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [56, 34, 161, 179, 183, 31, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (31599) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [59, 203, 18, 159, 17, 189, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (23583) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [108, 194, 38, 173, 4, 5, 191], ⟨areaIndex (0, 2, 6), true, ((mkRat (143833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 46, 192, 37, 23, 182, 186], ⟨areaIndex (1, 6, 9), true, ((mkRat (126279) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [203, 159, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (394623) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [199, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (418961) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [200, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (77309) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 206, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (312279) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 44, 201], ⟨areaIndex (3, 4, 8), true, ((mkRat (78209) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [38, 42, 204], ⟨areaIndex (3, 5, 9), true, ((mkRat (60783) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [212, 29, 124, 49, 145], ⟨areaIndex (3, 7, 9), true, ((mkRat (27791) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [198, 18, 38, 3, 23, 202, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (27159) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 2, 209, 198, 89, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (8801) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [105, 52, 16, 213, 10, 49, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (127007) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [215, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (18101) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [38, 23, 214], ⟨areaIndex (1, 3, 5), true, ((mkRat (64359) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 218, 105, 2, 208, 26, 211], ⟨areaIndex (4, 5, 8), true, ((mkRat (116773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 218, 105, 2, 209, 114, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (100723) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 216, 217, 208, 26, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (7937) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [56, 34, 161, 205, 207, 31, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (126403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [59, 222, 18, 159, 17, 212, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (117919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 46, 213, 37, 23, 182, 210], ⟨areaIndex (1, 6, 9), true, ((mkRat (63147) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [219, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (209773) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [220, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (193723) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 224, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (156147) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 44, 221], ⟨areaIndex (3, 4, 8), true, ((mkRat (9781) 31250))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [38, 42, 223], ⟨areaIndex (3, 5, 9), true, ((mkRat (303919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [229, 29, 124, 49, 145], ⟨areaIndex (3, 7, 9), true, ((mkRat (22233) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [218, 18, 38, 3, 23, 202, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (33949) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 2, 226, 218, 89, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (176317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [232, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (362317) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [38, 23, 231], ⟨areaIndex (1, 3, 5), true, ((mkRat (80449) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 234, 105, 2, 225, 26, 228], ⟨areaIndex (4, 5, 8), true, ((mkRat (116887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 234, 105, 2, 226, 114, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (50443) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 216, 233, 225, 26, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (127053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 46, 230, 37, 23, 182, 227], ⟨areaIndex (1, 6, 9), true, ((mkRat (15787) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [235, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (209887) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [236, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (96943) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 238, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (39037) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 44, 237], ⟨areaIndex (3, 4, 8), true, ((mkRat (313053) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [234, 18, 38, 3, 23, 202, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (135797) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 2, 240, 234, 89, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (176423) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [244, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (362423) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [38, 23, 243], ⟨areaIndex (1, 3, 5), true, ((mkRat (321797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 246, 105, 2, 239, 26, 242], ⟨areaIndex (4, 5, 8), true, ((mkRat (233863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 246, 105, 2, 240, 114, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (20189) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 216, 245, 239, 26, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (127077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [55, 244, 17, 2, 18, 241, 51], ⟨areaIndex (5, 6, 7), true, ((mkRat (128677) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [247, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (419863) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [248, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (38789) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 44, 249], ⟨areaIndex (3, 4, 8), true, ((mkRat (313077) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [38, 222, 250], ⟨areaIndex (3, 5, 7), true, ((mkRat (4351) 12500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 2, 252, 246, 89, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (88231) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [255, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (181231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 246, 105, 2, 251, 26, 253], ⟨areaIndex (4, 5, 8), true, ((mkRat (116949) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 246, 105, 2, 252, 114, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (50483) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 216, 256, 251, 26, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (127087) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [257, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (209949) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [258, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (96983) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 44, 259], ⟨areaIndex (3, 4, 8), true, ((mkRat (313087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [262, 38, 173, 39, 108], ⟨areaIndex (3, 6, 8), true, ((mkRat (36647) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 246, 105, 2, 260, 26, 262], ⟨areaIndex (4, 5, 8), true, ((mkRat (233911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 246, 105, 2, 261, 114, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (50487) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [264, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (419911) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [265, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (96987) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [67, 177, 263, 38, 8, 12, 266], ⟨areaIndex (0, 4, 6), true, ((mkRat (22351) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 266 (0, 4, 8) false, [((mkRat (-419911) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 187 (2, 3, 4) true, [((mkRat (170227) 250000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 254 (3, 5, 7) false, [((mkRat (-4351) 12500), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 37 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 17 (0, 5, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 34 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 268 (0, 4, 6) false, [((mkRat (-22351) 62500), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 267 (0, 4, 9) false, [((mkRat (-96987) 250000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 246 (1, 3, 5) false, [((mkRat (-321797) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 39 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 33 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 43 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 45 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 26 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 38 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 12 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 23 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 29 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩],
    [⟨0, 10, true, ((mkRat (515047) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (167277) 200000))⟩,
    ⟨2, 9, true, ((mkRat (504789) 1000000))⟩,
    ⟨3, 13, true, ((mkRat (570973) 1000000))⟩,
    ⟨4, 5, true, ((mkRat (7781) 31250))⟩,
    ⟨5, 6, false, ((mkRat (766487) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (191661) 500000))⟩,
    ⟨7, 12, true, ((mkRat (447491) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (490731) 1000000))⟩,
    ⟨9, 2, false, ((mkRat (208859) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (200779) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (57207) 62500))⟩,
    ⟨10, 1, true, ((mkRat (111319) 250000))⟩,
    ⟨10, 2, true, ((mkRat (13899) 125000))⟩,
    ⟨0, 10, true, ((mkRat (128841) 250000))⟩,
    ⟨1, 1, false, ((mkRat (166627) 200000))⟩,
    ⟨11, 3, false, ((mkRat (71751) 250000))⟩,
    ⟨11, 8, true, ((mkRat (209803) 250000))⟩,
    ⟨12, 10, false, ((mkRat (87903) 100000))⟩,
    ⟨13, 9, false, ((mkRat (879961) 1000000))⟩,
    ⟨14, 0, false, ((mkRat (5571) 6250))⟩,
    ⟨2, 9, true, ((mkRat (505239) 1000000))⟩,
    ⟨3, 13, true, ((mkRat (285621) 500000))⟩,
    ⟨15, 7, true, ((mkRat (252901) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (59483) 500000))⟩,
    ⟨4, 5, true, ((mkRat (251101) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (536743) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (39663) 50000))⟩,
    ⟨5, 6, false, ((mkRat (764769) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (383989) 1000000))⟩,
    ⟨7, 12, true, ((mkRat (447519) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (488369) 1000000))⟩,
    ⟨9, 2, false, ((mkRat (206113) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (200137) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (28691) 31250))⟩,
    ⟨10, 1, true, ((mkRat (56401) 125000))⟩,
    ⟨10, 2, true, ((mkRat (55813) 500000))⟩,
    ⟨0, 10, true, ((mkRat (64457) 125000))⟩,
    ⟨19, 3, true, ((mkRat (52167) 500000))⟩,
    ⟨1, 1, false, ((mkRat (415301) 500000))⟩,
    ⟨11, 3, false, ((mkRat (17887) 62500))⟩,
    ⟨11, 8, true, ((mkRat (209993) 250000))⟩,
    ⟨12, 10, false, ((mkRat (10987) 12500))⟩,
    ⟨13, 9, false, ((mkRat (879943) 1000000))⟩,
    ⟨14, 0, false, ((mkRat (222743) 250000))⟩,
    ⟨2, 9, true, ((mkRat (506707) 1000000))⟩,
    ⟨3, 13, true, ((mkRat (71441) 125000))⟩,
    ⟨15, 7, true, ((mkRat (127211) 500000))⟩,
    ⟨16, 4, true, ((mkRat (59599) 500000))⟩,
    ⟨4, 5, true, ((mkRat (251361) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (267497) 500000))⟩,
    ⟨18, 13, false, ((mkRat (793037) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (381737) 500000))⟩,
    ⟨6, 6, true, ((mkRat (2401) 6250))⟩,
    ⟨7, 12, true, ((mkRat (447577) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (243771) 500000))⟩,
    ⟨9, 2, false, ((mkRat (8233) 40000))⟩,
    ⟨9, 4, false, ((mkRat (199759) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (459373) 500000))⟩],
    [((mkRat (347) 500), (mkRat (222743) 250000)), ((mkRat (56401) 125000), (mkRat (415301) 500000)), ((mkRat (55813) 500000), (mkRat (8233) 40000)), ((mkRat (52167) 500000), (mkRat (17887) 62500)), ((mkRat (59599) 500000), (mkRat (199759) 1000000)), ((mkRat (251361) 1000000), (mkRat (243771) 500000)), ((mkRat (2401) 6250), (mkRat (381737) 500000)), ((mkRat (127211) 500000), (mkRat (267497) 500000)), ((mkRat (209993) 250000), 1), ((mkRat (506707) 1000000), (mkRat (879943) 1000000)), ((mkRat (64457) 125000), (mkRat (10987) 12500)), ((mkRat (459373) 500000), 1), ((mkRat (447577) 1000000), (mkRat (1282017) 2000000)), ((mkRat (71441) 125000), (mkRat (793037) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmmmLStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-8409824153) 40000000000)),
    .box (0, 3, 6) true ((mkRat (-1945599279) 20000000000)),
    .box (0, 3, 9) true ((mkRat (-35167394039) 80000000000)),
    .box (0, 4, 6) false ((mkRat (-7220281161) 31250000000)),
    .box (0, 4, 9) false ((mkRat (-13788509681) 62500000000)),
    .box (1, 2, 9) true ((mkRat (-33361937389) 250000000000)),
    .box (1, 3, 5) false ((mkRat (-45061776067) 500000000000)),
    .box (1, 3, 9) true ((mkRat (12787961181) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (4248378211) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-136005476789) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-33312645039) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-33970484009) 500000000000)),
    .box (1, 6, 7) true ((mkRat (188654961) 20000000000)),
    .box (1, 6, 8) true ((mkRat (-10520676331) 62500000000)),
    .box (1, 6, 9) true ((mkRat (1691192463) 20000000000)),
    .box (1, 8, 9) false ((mkRat (-6770789461) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-20583339073) 250000000000)),
    .box (2, 4, 9) false ((mkRat (898493019) 12500000000)),
    .box (2, 5, 6) false ((mkRat (28579443909) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-225131076247) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-123608738341) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-14193987907) 100000000000)),
    .box (2, 7, 9) true ((mkRat (-110351780041) 2000000000000)),
    .box (3, 4, 5) true ((mkRat (-187109059039) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-434060675313) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (-34255896033) 250000000000)),
    .box (3, 6, 8) false ((mkRat (442215171) 31250000000)),
    .box (4, 5, 7) true ((mkRat (-294165877921) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-100591467309) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-66120843) 3906250000)),
    .box (6, 7, 9) true ((mkRat (143893995237) 2000000000000)),
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (338367575117) 500000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (56401) 125000))),
    (.floor (0, 2, 6) true, ((mkRat (7174827611) 62500000000))),
    (.floor (0, 2, 9) true, ((mkRat (4029343841) 15625000000))),
    (.floor (0, 3, 4) true, ((mkRat (2352736329) 2500000000))),
    (.floor (0, 3, 6) true, ((mkRat (1945599279) 20000000000))),
    (.floor (0, 3, 8) true, ((mkRat (368917029) 500000000))),
    (.floor (0, 3, 9) true, ((mkRat (35167394039) 80000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (90256063549) 500000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (47634270179) 125000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (187109059039) 500000000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (4, 5, 9) true, ((mkRat (100591467309) 1000000000000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (222743) 250000))),
    (.cap (0, 1, 7) false .box, ((mkRat (222743) 250000))),
    (.cap (0, 1, 9) false .box, ((mkRat (285560312631) 500000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (415301) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247088403229) 250000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (118559101013) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (98272535691) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (58902461459) 62500000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (36336168603) 62500000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (278971423947) 500000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (5111771569) 6250000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (170684408767) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (344077707061) 500000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (338367575117) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (191392017887) 250000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (1100048988739) 2000000000000)))], #[⟨.relation (.fan (0, 1, 9) 5), [57, 2, 17], ⟨areaIndex (1, 5, 9), false, ((mkRat (385121) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [45, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (286591) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [64, 39, 23], ⟨areaIndex (1, 5, 6), false, ((mkRat (371943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [4, 17, 2, 19, 57], ⟨areaIndex (0, 5, 7), true, ((mkRat (128153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [6, 17, 8, 13, 63], ⟨areaIndex (0, 2, 5), true, ((mkRat (28357) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 16, 11, 13, 60], ⟨areaIndex (0, 4, 8), true, ((mkRat (65849) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 17, 12, 13, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (220861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 10, 23, 9, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (5897) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 21, 12, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (145589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [78, 77, 39, 9, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (33269) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [40, 23, 39, 24, 64], ⟨areaIndex (3, 6, 8), true, ((mkRat (179197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [36, 16, 40, 13, 60], ⟨areaIndex (4, 5, 8), true, ((mkRat (104741) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [39, 29, 23, 49, 73], ⟨areaIndex (3, 6, 7), true, ((mkRat (46507) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [41, 30, 79, 51, 71], ⟨areaIndex (3, 7, 9), true, ((mkRat (10253) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [22, 76, 40, 1, 24, 13, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (194101) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [50, 80, 43, 15, 40, 18, 68], ⟨areaIndex (0, 6, 8), true, ((mkRat (44183) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [22, 18, 39, 4, 23, 74, 61], ⟨areaIndex (1, 5, 6), true, ((mkRat (130259) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [36, 18, 39, 14, 78, 74, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (36397) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 72, 22, 12, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (26203) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [38, 3, 72, 23, 12, 26, 59], ⟨areaIndex (1, 6, 9), true, ((mkRat (94583) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [22, 48, 40, 28, 85, 38, 65], ⟨areaIndex (4, 5, 9), true, ((mkRat (33177) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [77, 54, 16, 84, 11, 51, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (25783) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [87, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (316259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [89, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (63403) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [38, 9, 63], ⟨areaIndex (0, 3, 9), true, ((mkRat (90543) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [83, 80, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (352359) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [82, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (197741) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [91, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (79677) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 23, 87], ⟨areaIndex (1, 3, 5), true, ((mkRat (316259) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [30, 90, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (280583) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [99, 70], ⟨areaIndex (1, 5, 9), true, ((mkRat (146219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 99, 77, 2, 97, 27, 37], ⟨areaIndex (4, 5, 8), true, ((mkRat (219783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 99, 77, 2, 98, 28, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (173117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [55, 23, 80, 93, 9, 21], ⟨areaIndex (3, 4, 6), true, ((mkRat (131933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 30, 92, 94, 97, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (124573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [57, 101, 17, 2, 4, 92], ⟨areaIndex (0, 5, 7), true, ((mkRat (134001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [58, 35, 86, 7, 96, 32, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (122039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [61, 107, 18, 80, 16, 40, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (203449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [61, 107, 18, 80, 17, 41, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (57501) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [62, 81, 86, 80, 1, 21, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (10941) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [62, 44, 20, 95, 1, 21, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (20327) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [63, 103, 17, 13, 9, 95], ⟨areaIndex (0, 3, 5), true, ((mkRat (2787) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [63, 103, 17, 13, 55, 21, 79], ⟨areaIndex (1, 3, 5), false, ((mkRat (3461) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [63, 103, 17, 13, 57, 111], ⟨areaIndex (1, 5, 9), false, ((mkRat (74429) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [63, 103, 17, 13, 59, 38], ⟨areaIndex (3, 4, 5), false, ((mkRat (328637) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 8, false⟩, [113, 39, 87, 23, 24, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (3611) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [115, 88, 39, 104, 5, 6, 75], ⟨areaIndex (0, 2, 6), true, ((mkRat (18473) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [115, 88, 39, 104, 9, 112], ⟨areaIndex (0, 3, 6), true, ((mkRat (22239) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [67, 47, 84, 38, 23, 110, 100], ⟨areaIndex (1, 6, 9), true, ((mkRat (24159) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [69, 108, 116, 39, 21, 25, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (3633) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [69, 52, 44, 41, 21, 25, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (10363) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [102, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (405783) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [103, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (359117) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [30, 119, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (61359) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 105], ⟨areaIndex (3, 4, 8), true, ((mkRat (310573) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [39, 42, 109], ⟨areaIndex (3, 5, 9), true, ((mkRat (150501) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [21, 112, 99, 9, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (189611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 118, 23, 9, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (134277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 21, 95, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (73993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [128, 112, 39, 9, 115], ⟨areaIndex (0, 3, 6), true, ((mkRat (44677) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 121, 9, 63], ⟨areaIndex (1, 3, 4), true, ((mkRat (1461) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [126, 30, 129, 51, 114], ⟨areaIndex (3, 7, 9), true, ((mkRat (112203) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [50, 130, 43, 15, 40, 18, 68], ⟨areaIndex (0, 6, 8), true, ((mkRat (181829) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [99, 18, 39, 4, 23, 106, 61], ⟨areaIndex (1, 5, 6), true, ((mkRat (67679) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [127, 18, 39, 14, 128, 106, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (74921) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 123, 99, 95, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (166261) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [112, 54, 16, 132, 11, 51, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (26069) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [134, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (160679) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [136, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (352261) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [107, 130, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (393747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [137, 20, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (63269) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 23, 134], ⟨areaIndex (1, 3, 5), true, ((mkRat (160679) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [55, 142, 112, 2, 9, 131], ⟨areaIndex (3, 4, 5), true, ((mkRat (385137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 142, 112, 2, 122, 27, 125], ⟨areaIndex (4, 5, 8), true, ((mkRat (9141) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 142, 112, 2, 123, 121, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (191643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [55, 23, 130, 138, 9, 131], ⟨areaIndex (3, 4, 6), true, ((mkRat (67431) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 30, 137, 139, 122, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (7853) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [57, 136, 17, 2, 4, 137], ⟨areaIndex (0, 5, 7), true, ((mkRat (67117) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [58, 35, 133, 117, 140, 32, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (126673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [61, 149, 18, 130, 16, 40, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (103187) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [61, 149, 18, 130, 17, 126, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (23521) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [63, 145, 17, 13, 57, 121], ⟨areaIndex (1, 5, 9), false, ((mkRat (185913) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [115, 135, 39, 146, 5, 6, 75], ⟨areaIndex (0, 2, 6), true, ((mkRat (1183) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [115, 135, 39, 146, 9, 112], ⟨areaIndex (0, 3, 6), true, ((mkRat (89453) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [115, 135, 39, 146, 125, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (186341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [115, 135, 39, 146, 43, 46, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (32791) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [67, 47, 132, 38, 23, 120, 124], ⟨areaIndex (1, 6, 9), true, ((mkRat (31421) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [69, 150, 155, 39, 131, 25, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (2929) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [69, 52, 44, 126, 131, 25, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (103887) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [144, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (16581) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [145, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (377643) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [30, 157, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (77921) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 147], ⟨areaIndex (3, 4, 8), true, ((mkRat (9739) 31250))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [39, 42, 151], ⟨areaIndex (3, 5, 9), true, ((mkRat (60721) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [131, 154, 23, 9, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (67451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 131, 95, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (148953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [165, 112, 39, 9, 115], ⟨areaIndex (0, 3, 6), true, ((mkRat (4473) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 159, 9, 63], ⟨areaIndex (1, 3, 4), true, ((mkRat (183041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [164, 30, 166, 51, 152], ⟨areaIndex (3, 7, 9), true, ((mkRat (14149) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [142, 18, 39, 4, 23, 148, 61], ⟨areaIndex (1, 5, 6), true, ((mkRat (135989) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [143, 18, 39, 14, 165, 148, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (4709) 31250))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 161, 142, 95, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (87069) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [18, 40, 156, 112, 141, 39, 68], ⟨areaIndex (0, 6, 8), true, ((mkRat (9103) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [112, 54, 16, 169, 11, 51, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (65233) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [170, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (321989) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [172, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (180069) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [149, 167, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (398593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [174, 20, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (158233) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 23, 170], ⟨areaIndex (1, 3, 5), true, ((mkRat (321989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [55, 179, 112, 2, 9, 168], ⟨areaIndex (3, 4, 5), true, ((mkRat (385907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 179, 112, 2, 160, 27, 163], ⟨areaIndex (4, 5, 8), true, ((mkRat (116009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 179, 112, 2, 161, 159, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (198591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [55, 23, 167, 175, 9, 168], ⟨areaIndex (3, 4, 6), true, ((mkRat (134989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 30, 174, 176, 160, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (791) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [57, 172, 17, 2, 4, 174], ⟨areaIndex (0, 5, 7), true, ((mkRat (67127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [58, 35, 173, 153, 177, 32, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (7951) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [61, 186, 18, 167, 16, 40, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (25803) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [61, 186, 18, 167, 17, 164, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (117913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [63, 182, 17, 13, 57, 159], ⟨areaIndex (1, 5, 9), false, ((mkRat (74357) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [115, 171, 39, 183, 5, 6, 75], ⟨areaIndex (0, 2, 6), true, ((mkRat (147879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [115, 171, 39, 183, 9, 112], ⟨areaIndex (0, 3, 6), true, ((mkRat (178949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [115, 171, 39, 183, 163, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (186627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [115, 171, 39, 183, 43, 46, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (82) 625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [67, 47, 169, 38, 23, 158, 162], ⟨areaIndex (1, 6, 9), true, ((mkRat (126527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [69, 187, 192, 39, 168, 25, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (58639) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [69, 52, 44, 164, 168, 25, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (51969) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [181, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (209009) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [182, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (384591) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [30, 194, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (312527) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 184], ⟨areaIndex (3, 4, 8), true, ((mkRat (3907) 12500))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [39, 42, 188], ⟨areaIndex (3, 5, 9), true, ((mkRat (303913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [168, 191, 23, 9, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (26999) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 168, 95, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (18643) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [202, 112, 39, 9, 115], ⟨areaIndex (0, 3, 6), true, ((mkRat (178951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 196, 9, 63], ⟨areaIndex (1, 3, 4), true, ((mkRat (45781) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [201, 30, 203, 51, 189], ⟨areaIndex (3, 7, 9), true, ((mkRat (113329) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [179, 18, 39, 4, 23, 185, 61], ⟨areaIndex (1, 5, 6), true, ((mkRat (68033) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [180, 18, 39, 14, 202, 185, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (75399) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 198, 179, 95, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (88321) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [18, 40, 193, 112, 178, 39, 68], ⟨areaIndex (0, 6, 8), true, ((mkRat (22761) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [112, 54, 16, 206, 11, 51, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (65241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [207, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (161033) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [209, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (181321) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [186, 204, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (399167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [211, 20, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (158241) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 23, 207], ⟨areaIndex (1, 3, 5), true, ((mkRat (161033) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [55, 216, 112, 2, 9, 205], ⟨areaIndex (3, 4, 5), true, ((mkRat (386009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 216, 112, 2, 197, 27, 200], ⟨areaIndex (4, 5, 8), true, ((mkRat (58351) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 216, 112, 2, 198, 196, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (10057) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [55, 23, 204, 212, 9, 205], ⟨areaIndex (3, 4, 6), true, ((mkRat (33753) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 30, 211, 213, 197, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (5077) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [57, 209, 17, 2, 4, 211], ⟨areaIndex (0, 5, 7), true, ((mkRat (8391) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [58, 35, 210, 190, 214, 32, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (1591) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [61, 223, 18, 204, 16, 40, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (206431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [61, 223, 18, 204, 17, 201, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (117949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [63, 219, 17, 13, 57, 196], ⟨areaIndex (1, 5, 9), false, ((mkRat (371777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [115, 208, 39, 220, 5, 6, 75], ⟨areaIndex (0, 2, 6), true, ((mkRat (3697) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [115, 208, 39, 220, 9, 112], ⟨areaIndex (0, 3, 6), true, ((mkRat (178957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [115, 208, 39, 220, 200, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (186781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [115, 208, 39, 220, 43, 46, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (65603) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [67, 47, 206, 38, 23, 195, 199], ⟨areaIndex (1, 6, 9), true, ((mkRat (25333) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [69, 224, 229, 39, 205, 25, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (117301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [69, 52, 44, 201, 205, 25, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (25987) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [223, 228, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (399237) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [218, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (104851) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [219, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (19357) 50000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [30, 231, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (62533) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 221], ⟨areaIndex (3, 4, 8), true, ((mkRat (12517) 40000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [39, 42, 225], ⟨areaIndex (3, 5, 9), true, ((mkRat (303949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [205, 228, 23, 9, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (135013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 205, 95, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (74591) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 233, 9, 63], ⟨areaIndex (1, 3, 4), true, ((mkRat (9157) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [239, 30, 241, 51, 226], ⟨areaIndex (3, 7, 9), true, ((mkRat (2267) 20000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [216, 18, 39, 4, 23, 222, 61], ⟨areaIndex (1, 5, 6), true, ((mkRat (5443) 40000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [217, 18, 39, 14, 240, 222, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (75407) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 236, 216, 95, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (177503) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [18, 40, 230, 112, 215, 39, 68], ⟨areaIndex (0, 6, 8), true, ((mkRat (45523) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [112, 54, 16, 243, 11, 51, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (26097) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [244, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (12883) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [246, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (363503) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [248, 20, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (63297) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 23, 244], ⟨areaIndex (1, 3, 5), true, ((mkRat (12883) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 252, 112, 2, 235, 27, 238], ⟨areaIndex (4, 5, 8), true, ((mkRat (116973) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 252, 112, 2, 236, 233, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (202067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [55, 23, 228, 249, 9, 242], ⟨areaIndex (3, 4, 6), true, ((mkRat (16877) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 30, 248, 250, 235, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (12707) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [57, 246, 17, 2, 4, 248], ⟨areaIndex (0, 5, 7), true, ((mkRat (134257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [58, 35, 247, 227, 234, 32, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (15911) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [61, 258, 18, 228, 16, 40, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (206433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [61, 258, 18, 228, 17, 239, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (117953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [63, 254, 17, 13, 57, 233], ⟨areaIndex (1, 5, 9), false, ((mkRat (14871) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [115, 245, 39, 255, 9, 112], ⟨areaIndex (0, 3, 6), true, ((mkRat (89479) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [115, 245, 39, 255, 238, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (186837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [115, 245, 39, 255, 43, 46, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (131207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [67, 47, 243, 38, 23, 232, 237], ⟨areaIndex (1, 6, 9), true, ((mkRat (126689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [69, 259, 263, 39, 242, 25, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (23461) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [69, 52, 44, 239, 242, 25, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (2079) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [258, 262, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (199623) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [253, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (209973) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [254, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (388067) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [30, 265, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (312689) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 256], ⟨areaIndex (3, 4, 8), true, ((mkRat (31307) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [39, 42, 260], ⟨areaIndex (3, 5, 9), true, ((mkRat (303953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 242, 95, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (149189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 267, 9, 63], ⟨areaIndex (1, 3, 4), true, ((mkRat (183143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [273, 30, 274, 51, 261], ⟨areaIndex (3, 7, 9), true, ((mkRat (56677) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [252, 18, 39, 4, 23, 257, 61], ⟨areaIndex (1, 5, 6), true, ((mkRat (34019) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 270, 252, 95, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (177809) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [18, 40, 264, 112, 251, 39, 68], ⟨areaIndex (0, 6, 8), true, ((mkRat (182093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [277, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (80519) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [278, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (363809) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 23, 277], ⟨areaIndex (1, 3, 5), true, ((mkRat (80519) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 282, 112, 2, 269, 27, 272], ⟨areaIndex (4, 5, 8), true, ((mkRat (117079) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 282, 112, 2, 270, 267, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (202403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [55, 23, 262, 280, 9, 275], ⟨areaIndex (3, 4, 6), true, ((mkRat (135017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 30, 248, 281, 269, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (63563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [58, 35, 279, 227, 268, 32, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (127289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [67, 47, 276, 38, 23, 266, 271], ⟨areaIndex (1, 6, 9), true, ((mkRat (126693) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [283, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (210079) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [284, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (388403) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [30, 288, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (312693) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [31, 33, 285], ⟨areaIndex (2, 3, 4), true, ((mkRat (321017) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 286], ⟨areaIndex (3, 4, 8), true, ((mkRat (156563) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 290, 282, 95, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (88959) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [294, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (181959) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 282, 112, 2, 289, 27, 293], ⟨areaIndex (4, 5, 8), true, ((mkRat (732) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 282, 112, 2, 290, 267, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (50631) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 30, 248, 295, 289, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (31787) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [57, 294, 17, 2, 18, 291, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (64387) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [296, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (5253) 12500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [297, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (97131) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 298], ⟨areaIndex (3, 4, 8), true, ((mkRat (78287) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [39, 287, 299], ⟨areaIndex (3, 5, 7), true, ((mkRat (349063) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 301, 282, 95, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (88979) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [304, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (181979) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 282, 112, 2, 300, 27, 302], ⟨areaIndex (4, 5, 8), true, ((mkRat (7321) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 282, 112, 2, 301, 267, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (25321) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 30, 248, 305, 300, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (127157) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [306, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (26267) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [307, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (48571) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 308], ⟨areaIndex (3, 4, 8), true, ((mkRat (313157) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 310, 282, 95, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (44493) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [312, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (90993) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 282, 112, 2, 309, 27, 311], ⟨areaIndex (4, 5, 8), true, ((mkRat (46857) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [55, 282, 112, 2, 310, 267, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (25323) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 30, 248, 313, 309, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (3179) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [314, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (84057) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [315, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (48573) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 316], ⟨areaIndex (3, 4, 8), true, ((mkRat (7829) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [319, 39, 285, 40, 115], ⟨areaIndex (3, 6, 8), true, ((mkRat (186871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [69, 259, 320, 39, 9, 13, 317], ⟨areaIndex (0, 4, 6), true, ((mkRat (90361) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 317 (0, 4, 8) false, [((mkRat (-84057) 200000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 292 (2, 3, 4) true, [((mkRat (678983) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 34 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 43 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 46 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 27 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 303 (3, 5, 7) false, [((mkRat (-349063) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 38 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 39 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 13 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 17 (0, 5, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 23 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 30 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 35 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 321 (0, 4, 6) false, [((mkRat (-90361) 250000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 318 (0, 4, 9) false, [((mkRat (-48573) 125000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 282 (1, 3, 5) false, [((mkRat (-80519) 250000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 40 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩],
    [⟨0, 1, true, ((mkRat (1412) 3125))⟩,
    ⟨0, 2, true, ((mkRat (55983) 500000))⟩,
    ⟨1, 10, true, ((mkRat (516141) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (5219) 50000))⟩,
    ⟨3, 1, false, ((mkRat (413951) 500000))⟩,
    ⟨4, 3, false, ((mkRat (143051) 500000))⟩,
    ⟨4, 8, true, ((mkRat (168019) 200000))⟩,
    ⟨5, 10, false, ((mkRat (878903) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (879927) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (890877) 1000000))⟩,
    ⟨8, 9, true, ((mkRat (508267) 1000000))⟩,
    ⟨9, 13, true, ((mkRat (114351) 200000))⟩,
    ⟨10, 7, true, ((mkRat (31873) 125000))⟩,
    ⟨11, 4, true, ((mkRat (119237) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (125719) 500000))⟩,
    ⟨13, 7, false, ((mkRat (133677) 250000))⟩,
    ⟨14, 13, false, ((mkRat (792977) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (762173) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (388059) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (448263) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (243559) 500000))⟩,
    ⟨19, 2, false, ((mkRat (25721) 125000))⟩,
    ⟨19, 4, false, ((mkRat (4987) 25000))⟩,
    ⟨19, 11, true, ((mkRat (183819) 200000))⟩,
    ⟨0, 1, true, ((mkRat (90393) 200000))⟩,
    ⟨0, 2, true, ((mkRat (28083) 250000))⟩,
    ⟨1, 10, true, ((mkRat (25811) 50000))⟩,
    ⟨2, 3, true, ((mkRat (104391) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (103481) 125000))⟩,
    ⟨4, 3, false, ((mkRat (143041) 500000))⟩,
    ⟨4, 8, true, ((mkRat (6721) 8000))⟩,
    ⟨5, 10, false, ((mkRat (878843) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (219979) 250000))⟩,
    ⟨7, 0, false, ((mkRat (890821) 1000000))⟩,
    ⟨8, 9, true, ((mkRat (10173) 20000))⟩,
    ⟨9, 13, true, ((mkRat (28599) 50000))⟩,
    ⟨10, 7, true, ((mkRat (63871) 250000))⟩,
    ⟨11, 4, true, ((mkRat (119247) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (251489) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (531981) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (792933) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (761977) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (194057) 500000))⟩,
    ⟨17, 12, true, ((mkRat (448293) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (97411) 200000))⟩,
    ⟨19, 2, false, ((mkRat (102873) 500000))⟩,
    ⟨19, 4, false, ((mkRat (199183) 1000000))⟩,
    ⟨19, 11, true, ((mkRat (229859) 250000))⟩,
    ⟨0, 1, true, ((mkRat (452013) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (103253) 200000))⟩,
    ⟨3, 1, false, ((mkRat (206957) 250000))⟩,
    ⟨7, 0, false, ((mkRat (35631) 40000))⟩,
    ⟨10, 7, true, ((mkRat (25553) 100000))⟩,
    ⟨13, 7, false, ((mkRat (265953) 500000))⟩,
    ⟨14, 13, false, ((mkRat (792907) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (190491) 250000))⟩,
    ⟨18, 5, false, ((mkRat (121753) 250000))⟩],
    [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (452013) 1000000), (mkRat (206957) 250000)), ((mkRat (28083) 250000), (mkRat (102873) 500000)), ((mkRat (104391) 1000000), (mkRat (143041) 500000)), ((mkRat (119247) 1000000), (mkRat (199183) 1000000)), ((mkRat (251489) 1000000), (mkRat (121753) 250000)), ((mkRat (194057) 500000), (mkRat (190491) 250000)), ((mkRat (25553) 100000), (mkRat (265953) 500000)), ((mkRat (6721) 8000), 1), ((mkRat (10173) 20000), (mkRat (219979) 250000)), ((mkRat (103253) 200000), (mkRat (878843) 1000000)), ((mkRat (229859) 250000), 1), ((mkRat (448293) 1000000), (mkRat (1282017) 2000000)), ((mkRat (28599) 50000), (mkRat (792907) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmmmLStage0Input : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379753) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (838323) 1000000), 1), ((mkRat (497139) 1000000), (mkRat (35199) 40000)), ((mkRat (256953) 500000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (218059) 500000), (mkRat (1282017) 2000000)), ((mkRat (475041) 1000000), (mkRat (198409) 250000))]

def bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts0
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData1 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts1
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts1 bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData2 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts2
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts2 bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData3 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts3
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts3 bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData4 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts4
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts4 bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData5 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmmLStage0.signs = some bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmLStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLStage0Signs4_checked (bittt_node_rmmppppmmmmpppmmmmmmLStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.seeds (64,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds_checked : bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds0_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds1_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds2_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds3_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds4_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds5_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds6_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds7_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds8_checked]

def bittt_node_rmmppppmmmmpppmmmmmmLStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (54739) 125000))⟩,
    ⟨26, true, ((mkRat (6746745967) 62500000000))⟩,
    ⟨29, true, ((mkRat (26003269299) 125000000000))⟩,
    ⟨34, true, ((mkRat (117354431629) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (145114918409) 200000000000))⟩,
    ⟨39, true, ((mkRat (677818767693) 2000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (35813716941) 200000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (184820708589) 500000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (182952195159) 500000000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (111473) 125000))⟩,
    ⟨17, false, ((mkRat (111473) 125000))⟩,
    ⟨19, false, ((mkRat (142910281041) 250000000000))⟩,
    ⟨28, false, ((mkRat (839769) 1000000))⟩,
    ⟨34, false, ((mkRat (98845127053) 100000000000))⟩,
    ⟨35, false, ((mkRat (119944875683) 250000000000))⟩,
    ⟨37, false, ((mkRat (393568717167) 500000000000))⟩,
    ⟨38, false, ((mkRat (235772255437) 250000000000))⟩,
    ⟨49, false, ((mkRat (118293769863) 200000000000))⟩,
    ⟨135, false, ((mkRat (292843877949) 500000000000))⟩,
    ⟨138, false, ((mkRat (81874502409) 100000000000))⟩,
    ⟨345, false, ((mkRat (175715412513) 250000000000))⟩,
    ⟨347, false, ((mkRat (137802707319) 200000000000))⟩,
    ⟨357, false, ((mkRat (339749446809) 500000000000))⟩,
    ⟨358, false, ((mkRat (385743414779) 500000000000))⟩,
    ⟨359, false, ((mkRat (561553488157) 1000000000000))⟩,
    ⟨159, false, ((mkRat (192821) 500000))⟩,
    ⟨57, true, ((mkRat (32009) 250000))⟩,
    ⟨25, true, ((mkRat (25391) 250000))⟩,
    ⟨48, true, ((mkRat (322627) 1000000))⟩,
    ⟨35, true, ((mkRat (200907) 1000000))⟩,
    ⟨346, true, ((mkRat (116581) 1000000))⟩,
    ⟨139, true, ((mkRat (126693) 1000000))⟩,
    ⟨36, true, ((mkRat (78773) 500000))⟩,
    ⟨368, true, ((mkRat (168893) 1000000))⟩,
    ⟨458, true, ((mkRat (4109) 20000))⟩,
    ⟨379, true, ((mkRat (19567) 200000))⟩,
    ⟨158, true, ((mkRat (95569) 500000))⟩,
    ⟨68, true, ((mkRat (172401) 1000000))⟩,
    ⟨156, true, ((mkRat (130087) 1000000))⟩,
    ⟨456, true, ((mkRat (14419) 100000))⟩,
    ⟨159, true, ((mkRat (119387) 1000000))⟩,
    ⟨459, true, ((mkRat (16529) 125000))⟩,
    ⟨79, true, ((mkRat (123477) 1000000))⟩,
    ⟨16, true, ((mkRat (316087) 1000000))⟩,
    ⟨19, true, ((mkRat (305387) 1000000))⟩,
    ⟨39, true, ((mkRat (220183) 500000))⟩,
    ⟨37, true, ((mkRat (171773) 500000))⟩,
    ⟨48, true, ((mkRat (7829) 20000))⟩,
    ⟨49, true, ((mkRat (39779) 125000))⟩,
    ⟨135, true, ((mkRat (316087) 1000000))⟩,
    ⟨159, true, ((mkRat (142577) 1000000))⟩,
    ⟨458, true, ((mkRat (10909) 50000))⟩,
    ⟨459, true, ((mkRat (5401) 31250))⟩,
    ⟨346, true, ((mkRat (129541) 1000000))⟩,
    ⟨489, true, ((mkRat (124123) 1000000))⟩,
    ⟨57, true, ((mkRat (66497) 500000))⟩,
    ⟨367, true, ((mkRat (60373) 500000))⟩,
    ⟨568, true, ((mkRat (40247) 200000))⟩,
    ⟨569, true, ((mkRat (4599) 40000))⟩,
    ⟨146, true, ((mkRat (108733) 1000000))⟩,
    ⟨149, true, ((mkRat (101487) 1000000))⟩,
    ⟨35, true, ((mkRat (216859) 1000000))⟩,
    ⟨135, false, ((mkRat (563267) 1000000))⟩,
    ⟨159, false, ((mkRat (375919) 1000000))⟩,
    ⟨345, false, ((mkRat (662989) 1000000))⟩,
    ⟨368, true, ((mkRat (35123) 200000))⟩,
    ⟨26, true, ((mkRat (28611) 200000))⟩,
    ⟨36, true, ((mkRat (34813) 200000))⟩,
    ⟨169, true, ((mkRat (120339) 1000000))⟩,
    ⟨146, true, ((mkRat (2309) 20000))⟩,
    ⟨149, true, ((mkRat (827) 8000))⟩,
    ⟨48, true, ((mkRat (20209) 50000))⟩,
    ⟨49, true, ((mkRat (22427) 62500))⟩,
    ⟨167, true, ((mkRat (306339) 1000000))⟩,
    ⟨348, true, ((mkRat (310123) 1000000))⟩,
    ⟨359, true, ((mkRat (12039) 40000))⟩,
    ⟨29, true, ((mkRat (45771) 200000))⟩,
    ⟨25, true, ((mkRat (104839) 1000000))⟩,
    ⟨345, true, ((mkRat (94077) 250000))⟩,
    ⟨346, true, ((mkRat (66429) 500000))⟩,
    ⟨139, true, ((mkRat (145073) 1000000))⟩,
    ⟨36, true, ((mkRat (3503) 20000))⟩,
    ⟨379, true, ((mkRat (110349) 1000000))⟩,
    ⟨68, true, ((mkRat (179629) 1000000))⟩,
    ⟨156, true, ((mkRat (67527) 500000))⟩,
    ⟨456, true, ((mkRat (18613) 125000))⟩,
    ⟨159, true, ((mkRat (164929) 1000000))⟩,
    ⟨79, true, ((mkRat (126909) 1000000))⟩,
    ⟨16, true, ((mkRat (160527) 500000))⟩,
    ⟨19, true, ((mkRat (350929) 1000000))⟩,
    ⟨37, true, ((mkRat (12153) 31250))⟩,
    ⟨135, true, ((mkRat (160527) 500000))⟩,
    ⟨345, true, ((mkRat (190769) 500000))⟩,
    ⟨458, true, ((mkRat (227671) 1000000))⟩,
    ⟨459, true, ((mkRat (7649) 40000))⟩,
    ⟨346, true, ((mkRat (33269) 250000))⟩,
    ⟨489, true, ((mkRat (125451) 1000000))⟩,
    ⟨57, true, ((mkRat (133553) 1000000))⟩,
    ⟨367, true, ((mkRat (15721) 125000))⟩,
    ⟨568, true, ((mkRat (41079) 200000))⟩,
    ⟨569, true, ((mkRat (29393) 250000))⟩,
    ⟨159, false, ((mkRat (375623) 1000000))⟩,
    ⟨26, true, ((mkRat (71879) 500000))⟩,
    ⟨36, true, ((mkRat (87611) 500000))⟩,
    ⟨368, true, ((mkRat (91401) 500000))⟩,
    ⟨169, true, ((mkRat (125391) 1000000))⟩,
    ⟨146, true, ((mkRat (57957) 500000))⟩,
    ⟨48, true, ((mkRat (413671) 1000000))⟩,
    ⟨49, true, ((mkRat (15089) 40000))⟩,
    ⟨167, true, ((mkRat (311391) 1000000))⟩,
    ⟨348, true, ((mkRat (311451) 1000000))⟩,
    ⟨359, true, ((mkRat (75893) 250000))⟩,
    ⟨29, true, ((mkRat (115293) 500000))⟩,
    ⟨25, true, ((mkRat (105111) 1000000))⟩,
    ⟨346, true, ((mkRat (133091) 1000000))⟩,
    ⟨36, true, ((mkRat (175227) 1000000))⟩,
    ⟨379, true, ((mkRat (111079) 1000000))⟩,
    ⟨68, true, ((mkRat (8983) 50000))⟩,
    ⟨156, true, ((mkRat (135707) 1000000))⟩,
    ⟨456, true, ((mkRat (29931) 200000))⟩,
    ⟨159, true, ((mkRat (172707) 1000000))⟩,
    ⟨79, true, ((mkRat (126997) 1000000))⟩,
    ⟨16, true, ((mkRat (321707) 1000000))⟩,
    ⟨19, true, ((mkRat (358707) 1000000))⟩,
    ⟨37, true, ((mkRat (78799) 200000))⟩,
    ⟨135, true, ((mkRat (321707) 1000000))⟩,
    ⟨345, true, ((mkRat (15289) 40000))⟩,
    ⟨458, true, ((mkRat (231461) 1000000))⟩,
    ⟨459, true, ((mkRat (39611) 200000))⟩,
    ⟨346, true, ((mkRat (33273) 250000))⟩,
    ⟨489, true, ((mkRat (126441) 1000000))⟩,
    ⟨57, true, ((mkRat (133567) 1000000))⟩,
    ⟨367, true, ((mkRat (126333) 1000000))⟩,
    ⟨568, true, ((mkRat (205413) 1000000))⟩,
    ⟨569, true, ((mkRat (117879) 1000000))⟩,
    ⟨26, true, ((mkRat (143813) 1000000))⟩,
    ⟨368, true, ((mkRat (36601) 200000))⟩,
    ⟨169, true, ((mkRat (126171) 1000000))⟩,
    ⟨146, true, ((mkRat (28979) 250000))⟩,
    ⟨37, true, ((mkRat (1233) 3125))⟩,
    ⟨48, true, ((mkRat (417461) 1000000))⟩,
    ⟨49, true, ((mkRat (76811) 200000))⟩,
    ⟨167, true, ((mkRat (312171) 1000000))⟩,
    ⟨234, true, ((mkRat (79773) 250000))⟩,
    ⟨348, true, ((mkRat (312441) 1000000))⟩,
    ⟨359, true, ((mkRat (303879) 1000000))⟩,
    ⟨29, true, ((mkRat (231229) 1000000))⟩,
    ⟨25, true, ((mkRat (26303) 250000))⟩,
    ⟨379, true, ((mkRat (22231) 200000))⟩,
    ⟨156, true, ((mkRat (67893) 500000))⟩,
    ⟨456, true, ((mkRat (149739) 1000000))⟩,
    ⟨159, true, ((mkRat (175179) 1000000))⟩,
    ⟨79, true, ((mkRat (63503) 500000))⟩,
    ⟨19, true, ((mkRat (361179) 1000000))⟩,
    ⟨135, true, ((mkRat (160893) 500000))⟩,
    ⟨458, true, ((mkRat (232961) 1000000))⟩,
    ⟨459, true, ((mkRat (40109) 200000))⟩,
    ⟨489, true, ((mkRat (31709) 250000))⟩,
    ⟨57, true, ((mkRat (133569) 1000000))⟩,
    ⟨367, true, ((mkRat (31599) 250000))⟩,
    ⟨569, true, ((mkRat (23583) 200000))⟩,
    ⟨26, true, ((mkRat (143833) 1000000))⟩,
    ⟨169, true, ((mkRat (126279) 1000000))⟩,
    ⟨37, true, ((mkRat (394623) 1000000))⟩,
    ⟨48, true, ((mkRat (418961) 1000000))⟩,
    ⟨49, true, ((mkRat (77309) 200000))⟩,
    ⟨167, true, ((mkRat (312279) 1000000))⟩,
    ⟨348, true, ((mkRat (78209) 250000))⟩,
    ⟨359, true, ((mkRat (60783) 200000))⟩,
    ⟨379, true, ((mkRat (27791) 250000))⟩,
    ⟨156, true, ((mkRat (27159) 200000))⟩,
    ⟨159, true, ((mkRat (8801) 50000))⟩,
    ⟨79, true, ((mkRat (127007) 1000000))⟩,
    ⟨19, true, ((mkRat (18101) 50000))⟩,
    ⟨135, true, ((mkRat (64359) 200000))⟩,
    ⟨458, true, ((mkRat (116773) 500000))⟩,
    ⟨459, true, ((mkRat (100723) 500000))⟩,
    ⟨489, true, ((mkRat (7937) 62500))⟩,
    ⟨367, true, ((mkRat (126403) 1000000))⟩,
    ⟨569, true, ((mkRat (117919) 1000000))⟩,
    ⟨169, true, ((mkRat (63147) 500000))⟩,
    ⟨48, true, ((mkRat (209773) 500000))⟩,
    ⟨49, true, ((mkRat (193723) 500000))⟩,
    ⟨167, true, ((mkRat (156147) 500000))⟩,
    ⟨348, true, ((mkRat (9781) 31250))⟩,
    ⟨359, true, ((mkRat (303919) 1000000))⟩,
    ⟨379, true, ((mkRat (22233) 200000))⟩,
    ⟨156, true, ((mkRat (33949) 250000))⟩,
    ⟨159, true, ((mkRat (176317) 1000000))⟩,
    ⟨19, true, ((mkRat (362317) 1000000))⟩,
    ⟨135, true, ((mkRat (80449) 250000))⟩,
    ⟨458, true, ((mkRat (116887) 500000))⟩,
    ⟨459, true, ((mkRat (50443) 250000))⟩,
    ⟨489, true, ((mkRat (127053) 1000000))⟩,
    ⟨169, true, ((mkRat (15787) 125000))⟩,
    ⟨48, true, ((mkRat (209887) 500000))⟩,
    ⟨49, true, ((mkRat (96943) 250000))⟩,
    ⟨167, true, ((mkRat (39037) 125000))⟩,
    ⟨348, true, ((mkRat (313053) 1000000))⟩,
    ⟨156, true, ((mkRat (135797) 1000000))⟩,
    ⟨159, true, ((mkRat (176423) 1000000))⟩,
    ⟨19, true, ((mkRat (362423) 1000000))⟩,
    ⟨135, true, ((mkRat (321797) 1000000))⟩,
    ⟨458, true, ((mkRat (233863) 1000000))⟩,
    ⟨459, true, ((mkRat (20189) 100000))⟩,
    ⟨489, true, ((mkRat (127077) 1000000))⟩,
    ⟨567, true, ((mkRat (128677) 1000000))⟩,
    ⟨48, true, ((mkRat (419863) 1000000))⟩,
    ⟨49, true, ((mkRat (38789) 100000))⟩,
    ⟨348, true, ((mkRat (313077) 1000000))⟩,
    ⟨357, true, ((mkRat (4351) 12500))⟩,
    ⟨159, true, ((mkRat (88231) 500000))⟩,
    ⟨19, true, ((mkRat (181231) 500000))⟩,
    ⟨458, true, ((mkRat (116949) 500000))⟩,
    ⟨459, true, ((mkRat (50483) 250000))⟩,
    ⟨489, true, ((mkRat (127087) 1000000))⟩,
    ⟨48, true, ((mkRat (209949) 500000))⟩,
    ⟨49, true, ((mkRat (96983) 250000))⟩,
    ⟨348, true, ((mkRat (313087) 1000000))⟩,
    ⟨368, true, ((mkRat (36647) 200000))⟩,
    ⟨458, true, ((mkRat (233911) 1000000))⟩,
    ⟨459, true, ((mkRat (50487) 250000))⟩,
    ⟨48, true, ((mkRat (419911) 1000000))⟩,
    ⟨49, true, ((mkRat (96987) 250000))⟩,
    ⟨46, true, ((mkRat (22351) 62500))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Records_eq : bittt_node_rmmppppmmmmpppmmmmmmLStage0Records = bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area0_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area1_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area2_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area3_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area4_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area5_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area6_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area7_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area8_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area9_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area10_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area11_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area12_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area13_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area14_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area15_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area16_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records (192,8) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Area_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmmLStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 8)] bittt_node_rmmppppmmmmpppmmmmmmLStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmmLStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area0_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area1_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area2_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area3_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area4_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area5_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area6_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area7_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area8_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area9_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area10_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area11_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area12_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area13_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area14_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area15_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Area16_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors (16,4)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Factors_checked : bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLStage0Factors0_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Factors1_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage0Factors2_checked]

def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (167277) 200000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (7781) 31250), (mkRat (246349) 500000)), ((mkRat (379753) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (838323) 1000000), 1), ((mkRat (504789) 1000000), (mkRat (35199) 40000)), ((mkRat (515047) 1000000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (218059) 500000), (mkRat (1282017) 2000000)), ((mkRat (570973) 1000000), (mkRat (198409) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData1 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (167277) 200000)), ((mkRat (55371) 500000), (mkRat (208859) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (7781) 31250), (mkRat (490731) 1000000)), ((mkRat (191661) 500000), (mkRat (766487) 1000000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (838323) 1000000), 1), ((mkRat (504789) 1000000), (mkRat (35199) 40000)), ((mkRat (515047) 1000000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (447491) 1000000), (mkRat (1282017) 2000000)), ((mkRat (570973) 1000000), (mkRat (198409) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox1 bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData2 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (111319) 250000), (mkRat (167277) 200000)), ((mkRat (13899) 125000), (mkRat (208859) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (200779) 1000000)), ((mkRat (7781) 31250), (mkRat (490731) 1000000)), ((mkRat (191661) 500000), (mkRat (766487) 1000000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (838323) 1000000), 1), ((mkRat (504789) 1000000), (mkRat (35199) 40000)), ((mkRat (128841) 250000), (mkRat (175821) 200000)), ((mkRat (57207) 62500), 1), ((mkRat (447491) 1000000), (mkRat (1282017) 2000000)), ((mkRat (570973) 1000000), (mkRat (198409) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox2 bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData3 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (111319) 250000), (mkRat (166627) 200000)), ((mkRat (13899) 125000), (mkRat (208859) 1000000)), ((mkRat (20857) 200000), (mkRat (71751) 250000)), ((mkRat (58327) 500000), (mkRat (200779) 1000000)), ((mkRat (7781) 31250), (mkRat (490731) 1000000)), ((mkRat (191661) 500000), (mkRat (766487) 1000000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (209803) 250000), 1), ((mkRat (504789) 1000000), (mkRat (879961) 1000000)), ((mkRat (128841) 250000), (mkRat (87903) 100000)), ((mkRat (57207) 62500), 1), ((mkRat (447491) 1000000), (mkRat (1282017) 2000000)), ((mkRat (570973) 1000000), (mkRat (198409) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox3 bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData4 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (5571) 6250)), ((mkRat (111319) 250000), (mkRat (166627) 200000)), ((mkRat (13899) 125000), (mkRat (208859) 1000000)), ((mkRat (20857) 200000), (mkRat (71751) 250000)), ((mkRat (59483) 500000), (mkRat (200779) 1000000)), ((mkRat (7781) 31250), (mkRat (490731) 1000000)), ((mkRat (191661) 500000), (mkRat (766487) 1000000)), ((mkRat (252901) 1000000), (mkRat (21631) 40000)), ((mkRat (209803) 250000), 1), ((mkRat (505239) 1000000), (mkRat (879961) 1000000)), ((mkRat (128841) 250000), (mkRat (87903) 100000)), ((mkRat (57207) 62500), 1), ((mkRat (447491) 1000000), (mkRat (1282017) 2000000)), ((mkRat (285621) 500000), (mkRat (198409) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox4 bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData5 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (5571) 6250)), ((mkRat (111319) 250000), (mkRat (166627) 200000)), ((mkRat (13899) 125000), (mkRat (208859) 1000000)), ((mkRat (20857) 200000), (mkRat (71751) 250000)), ((mkRat (59483) 500000), (mkRat (200779) 1000000)), ((mkRat (251101) 1000000), (mkRat (490731) 1000000)), ((mkRat (383989) 1000000), (mkRat (764769) 1000000)), ((mkRat (252901) 1000000), (mkRat (536743) 1000000)), ((mkRat (209803) 250000), 1), ((mkRat (505239) 1000000), (mkRat (879961) 1000000)), ((mkRat (128841) 250000), (mkRat (87903) 100000)), ((mkRat (57207) 62500), 1), ((mkRat (447491) 1000000), (mkRat (1282017) 2000000)), ((mkRat (285621) 500000), (mkRat (39663) 50000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox5 bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData6 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (5571) 6250)), ((mkRat (111319) 250000), (mkRat (166627) 200000)), ((mkRat (13899) 125000), (mkRat (206113) 1000000)), ((mkRat (20857) 200000), (mkRat (71751) 250000)), ((mkRat (59483) 500000), (mkRat (200137) 1000000)), ((mkRat (251101) 1000000), (mkRat (488369) 1000000)), ((mkRat (383989) 1000000), (mkRat (764769) 1000000)), ((mkRat (252901) 1000000), (mkRat (536743) 1000000)), ((mkRat (209803) 250000), 1), ((mkRat (505239) 1000000), (mkRat (879961) 1000000)), ((mkRat (128841) 250000), (mkRat (87903) 100000)), ((mkRat (28691) 31250), 1), ((mkRat (447519) 1000000), (mkRat (1282017) 2000000)), ((mkRat (285621) 500000), (mkRat (39663) 50000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox6 bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData7 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (5571) 6250)), ((mkRat (56401) 125000), (mkRat (415301) 500000)), ((mkRat (55813) 500000), (mkRat (206113) 1000000)), ((mkRat (52167) 500000), (mkRat (71751) 250000)), ((mkRat (59483) 500000), (mkRat (200137) 1000000)), ((mkRat (251101) 1000000), (mkRat (488369) 1000000)), ((mkRat (383989) 1000000), (mkRat (764769) 1000000)), ((mkRat (252901) 1000000), (mkRat (536743) 1000000)), ((mkRat (209803) 250000), 1), ((mkRat (505239) 1000000), (mkRat (879961) 1000000)), ((mkRat (64457) 125000), (mkRat (87903) 100000)), ((mkRat (28691) 31250), 1), ((mkRat (447519) 1000000), (mkRat (1282017) 2000000)), ((mkRat (285621) 500000), (mkRat (39663) 50000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox7 bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData8 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData9 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (222743) 250000)), ((mkRat (56401) 125000), (mkRat (415301) 500000)), ((mkRat (55813) 500000), (mkRat (206113) 1000000)), ((mkRat (52167) 500000), (mkRat (17887) 62500)), ((mkRat (59483) 500000), (mkRat (200137) 1000000)), ((mkRat (251101) 1000000), (mkRat (488369) 1000000)), ((mkRat (383989) 1000000), (mkRat (764769) 1000000)), ((mkRat (252901) 1000000), (mkRat (536743) 1000000)), ((mkRat (209993) 250000), 1), ((mkRat (505239) 1000000), (mkRat (879943) 1000000)), ((mkRat (64457) 125000), (mkRat (10987) 12500)), ((mkRat (28691) 31250), 1), ((mkRat (447519) 1000000), (mkRat (1282017) 2000000)), ((mkRat (285621) 500000), (mkRat (39663) 50000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox8 bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData9 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData10 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (222743) 250000)), ((mkRat (56401) 125000), (mkRat (415301) 500000)), ((mkRat (55813) 500000), (mkRat (206113) 1000000)), ((mkRat (52167) 500000), (mkRat (17887) 62500)), ((mkRat (59599) 500000), (mkRat (200137) 1000000)), ((mkRat (251361) 1000000), (mkRat (488369) 1000000)), ((mkRat (383989) 1000000), (mkRat (764769) 1000000)), ((mkRat (127211) 500000), (mkRat (536743) 1000000)), ((mkRat (209993) 250000), 1), ((mkRat (506707) 1000000), (mkRat (879943) 1000000)), ((mkRat (64457) 125000), (mkRat (10987) 12500)), ((mkRat (28691) 31250), 1), ((mkRat (447519) 1000000), (mkRat (1282017) 2000000)), ((mkRat (71441) 125000), (mkRat (39663) 50000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox9 bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData10 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData11 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (222743) 250000)), ((mkRat (56401) 125000), (mkRat (415301) 500000)), ((mkRat (55813) 500000), (mkRat (206113) 1000000)), ((mkRat (52167) 500000), (mkRat (17887) 62500)), ((mkRat (59599) 500000), (mkRat (200137) 1000000)), ((mkRat (251361) 1000000), (mkRat (488369) 1000000)), ((mkRat (2401) 6250), (mkRat (381737) 500000)), ((mkRat (127211) 500000), (mkRat (267497) 500000)), ((mkRat (209993) 250000), 1), ((mkRat (506707) 1000000), (mkRat (879943) 1000000)), ((mkRat (64457) 125000), (mkRat (10987) 12500)), ((mkRat (28691) 31250), 1), ((mkRat (447577) 1000000), (mkRat (1282017) 2000000)), ((mkRat (71441) 125000), (mkRat (793037) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox10 bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData11 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData12 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.updates.drop 55).take 4
def bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (222743) 250000)), ((mkRat (56401) 125000), (mkRat (415301) 500000)), ((mkRat (55813) 500000), (mkRat (8233) 40000)), ((mkRat (52167) 500000), (mkRat (17887) 62500)), ((mkRat (59599) 500000), (mkRat (199759) 1000000)), ((mkRat (251361) 1000000), (mkRat (243771) 500000)), ((mkRat (2401) 6250), (mkRat (381737) 500000)), ((mkRat (127211) 500000), (mkRat (267497) 500000)), ((mkRat (209993) 250000), 1), ((mkRat (506707) 1000000), (mkRat (879943) 1000000)), ((mkRat (64457) 125000), (mkRat (10987) 12500)), ((mkRat (459373) 500000), 1), ((mkRat (447577) 1000000), (mkRat (1282017) 2000000)), ((mkRat (71441) 125000), (mkRat (793037) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox11 bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData12 = some bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox12 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData5 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData6 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData7 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData8 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData9 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData10 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData11 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage0CutData12)))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmmmmLStage0CutBox12 = bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage0Input updates = some bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut11_checked (bittt_node_rmmppppmmmmpppmmmmmmLStage0Cut12_checked)))))))))))))

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input bittt_node_rmmppppmmmmpppmmmmmmLStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmLStage0Factors_checked bittt_node_rmmppppmmmmpppmmmmmmLStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage0_checked : bittt_node_rmmppppmmmmpppmmmmmmLStage0.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage0Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmLStage0Signs_checked bittt_node_rmmppppmmmmpppmmmmmmLStage0Area_checked (bittt_node_rmmppppmmmmpppmmmmmmLStage0Records_eq ▸ bittt_node_rmmppppmmmmpppmmmmmmLStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmmmmmmLStage1Input : Box := [((mkRat (347) 500), (mkRat (222743) 250000)), ((mkRat (56401) 125000), (mkRat (415301) 500000)), ((mkRat (55813) 500000), (mkRat (8233) 40000)), ((mkRat (52167) 500000), (mkRat (17887) 62500)), ((mkRat (59599) 500000), (mkRat (199759) 1000000)), ((mkRat (251361) 1000000), (mkRat (243771) 500000)), ((mkRat (2401) 6250), (mkRat (381737) 500000)), ((mkRat (127211) 500000), (mkRat (267497) 500000)), ((mkRat (209993) 250000), 1), ((mkRat (506707) 1000000), (mkRat (879943) 1000000)), ((mkRat (64457) 125000), (mkRat (10987) 12500)), ((mkRat (459373) 500000), 1), ((mkRat (447577) 1000000), (mkRat (1282017) 2000000)), ((mkRat (71441) 125000), (mkRat (793037) 1000000))]

def bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts0
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts0 bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData1 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts1
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts1 bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData2 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts2
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts2 bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData3 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts3
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts3 bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData4 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts4
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts4 bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData5 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts0 bittt_node_rmmppppmmmmpppmmmmmmLStage1.signs = some bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmLStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLStage1Signs4_checked (bittt_node_rmmppppmmmmpppmmmmmmLStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.seeds (64,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds_checked : bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds0_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds1_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds2_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds3_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds4_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds5_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds6_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds7_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds8_checked]

def bittt_node_rmmppppmmmmpppmmmmmmLStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (56401) 125000))⟩,
    ⟨26, true, ((mkRat (7174827611) 62500000000))⟩,
    ⟨29, true, ((mkRat (4029343841) 15625000000))⟩,
    ⟨34, true, ((mkRat (2352736329) 2500000000))⟩,
    ⟨36, true, ((mkRat (1945599279) 20000000000))⟩,
    ⟨38, true, ((mkRat (368917029) 500000000))⟩,
    ⟨39, true, ((mkRat (35167394039) 80000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (90256063549) 500000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (47634270179) 125000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (187109059039) 500000000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (100591467309) 1000000000000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (222743) 250000))⟩,
    ⟨17, false, ((mkRat (222743) 250000))⟩,
    ⟨19, false, ((mkRat (285560312631) 500000000000))⟩,
    ⟨28, false, ((mkRat (415301) 500000))⟩,
    ⟨34, false, ((mkRat (247088403229) 250000000000))⟩,
    ⟨35, false, ((mkRat (118559101013) 250000000000))⟩,
    ⟨37, false, ((mkRat (98272535691) 125000000000))⟩,
    ⟨38, false, ((mkRat (58902461459) 62500000000))⟩,
    ⟨49, false, ((mkRat (36336168603) 62500000000))⟩,
    ⟨135, false, ((mkRat (278971423947) 500000000000))⟩,
    ⟨138, false, ((mkRat (5111771569) 6250000000))⟩,
    ⟨345, false, ((mkRat (170684408767) 250000000000))⟩,
    ⟨347, false, ((mkRat (344077707061) 500000000000))⟩,
    ⟨357, false, ((mkRat (338367575117) 500000000000))⟩,
    ⟨358, false, ((mkRat (191392017887) 250000000000))⟩,
    ⟨359, false, ((mkRat (1100048988739) 2000000000000))⟩,
    ⟨159, false, ((mkRat (385121) 1000000))⟩,
    ⟨49, true, ((mkRat (286591) 1000000))⟩,
    ⟨156, false, ((mkRat (371943) 1000000))⟩,
    ⟨57, true, ((mkRat (128153) 1000000))⟩,
    ⟨25, true, ((mkRat (28357) 250000))⟩,
    ⟨48, true, ((mkRat (65849) 200000))⟩,
    ⟨35, true, ((mkRat (220861) 1000000))⟩,
    ⟨346, true, ((mkRat (5897) 50000))⟩,
    ⟨139, true, ((mkRat (145589) 1000000))⟩,
    ⟨36, true, ((mkRat (33269) 200000))⟩,
    ⟨368, true, ((mkRat (179197) 1000000))⟩,
    ⟨458, true, ((mkRat (104741) 500000))⟩,
    ⟨367, true, ((mkRat (46507) 500000))⟩,
    ⟨379, true, ((mkRat (10253) 100000))⟩,
    ⟨158, true, ((mkRat (194101) 1000000))⟩,
    ⟨68, true, ((mkRat (44183) 250000))⟩,
    ⟨156, true, ((mkRat (130259) 1000000))⟩,
    ⟨456, true, ((mkRat (36397) 250000))⟩,
    ⟨159, true, ((mkRat (26203) 200000))⟩,
    ⟨169, true, ((mkRat (94583) 1000000))⟩,
    ⟨459, true, ((mkRat (33177) 250000))⟩,
    ⟨79, true, ((mkRat (25783) 200000))⟩,
    ⟨16, true, ((mkRat (316259) 1000000))⟩,
    ⟨19, true, ((mkRat (63403) 200000))⟩,
    ⟨39, true, ((mkRat (90543) 200000))⟩,
    ⟨37, true, ((mkRat (352359) 1000000))⟩,
    ⟨48, true, ((mkRat (197741) 500000))⟩,
    ⟨49, true, ((mkRat (79677) 250000))⟩,
    ⟨135, true, ((mkRat (316259) 1000000))⟩,
    ⟨167, true, ((mkRat (280583) 1000000))⟩,
    ⟨159, true, ((mkRat (146219) 1000000))⟩,
    ⟨458, true, ((mkRat (219783) 1000000))⟩,
    ⟨459, true, ((mkRat (173117) 1000000))⟩,
    ⟨346, true, ((mkRat (131933) 1000000))⟩,
    ⟨489, true, ((mkRat (124573) 1000000))⟩,
    ⟨57, true, ((mkRat (134001) 1000000))⟩,
    ⟨367, true, ((mkRat (122039) 1000000))⟩,
    ⟨568, true, ((mkRat (203449) 1000000))⟩,
    ⟨569, true, ((mkRat (57501) 500000))⟩,
    ⟨146, true, ((mkRat (10941) 100000))⟩,
    ⟨149, true, ((mkRat (20327) 200000))⟩,
    ⟨35, true, ((mkRat (2787) 12500))⟩,
    ⟨135, false, ((mkRat (3461) 6250))⟩,
    ⟨159, false, ((mkRat (74429) 200000))⟩,
    ⟨345, false, ((mkRat (328637) 500000))⟩,
    ⟨368, true, ((mkRat (3611) 20000))⟩,
    ⟨26, true, ((mkRat (18473) 125000))⟩,
    ⟨36, true, ((mkRat (22239) 125000))⟩,
    ⟨169, true, ((mkRat (24159) 200000))⟩,
    ⟨146, true, ((mkRat (3633) 31250))⟩,
    ⟨149, true, ((mkRat (10363) 100000))⟩,
    ⟨48, true, ((mkRat (405783) 1000000))⟩,
    ⟨49, true, ((mkRat (359117) 1000000))⟩,
    ⟨167, true, ((mkRat (61359) 200000))⟩,
    ⟨348, true, ((mkRat (310573) 1000000))⟩,
    ⟨359, true, ((mkRat (150501) 500000))⟩,
    ⟨345, true, ((mkRat (189611) 500000))⟩,
    ⟨346, true, ((mkRat (134277) 1000000))⟩,
    ⟨139, true, ((mkRat (73993) 500000))⟩,
    ⟨36, true, ((mkRat (44677) 250000))⟩,
    ⟨134, true, ((mkRat (1461) 8000))⟩,
    ⟨379, true, ((mkRat (112203) 1000000))⟩,
    ⟨68, true, ((mkRat (181829) 1000000))⟩,
    ⟨156, true, ((mkRat (67679) 500000))⟩,
    ⟨456, true, ((mkRat (74921) 500000))⟩,
    ⟨159, true, ((mkRat (166261) 1000000))⟩,
    ⟨79, true, ((mkRat (26069) 200000))⟩,
    ⟨16, true, ((mkRat (160679) 500000))⟩,
    ⟨19, true, ((mkRat (352261) 1000000))⟩,
    ⟨37, true, ((mkRat (393747) 1000000))⟩,
    ⟨78, true, ((mkRat (63269) 200000))⟩,
    ⟨135, true, ((mkRat (160679) 500000))⟩,
    ⟨345, true, ((mkRat (385137) 1000000))⟩,
    ⟨458, true, ((mkRat (9141) 40000))⟩,
    ⟨459, true, ((mkRat (191643) 1000000))⟩,
    ⟨346, true, ((mkRat (67431) 500000))⟩,
    ⟨489, true, ((mkRat (7853) 62500))⟩,
    ⟨57, true, ((mkRat (67117) 500000))⟩,
    ⟨367, true, ((mkRat (126673) 1000000))⟩,
    ⟨568, true, ((mkRat (103187) 500000))⟩,
    ⟨569, true, ((mkRat (23521) 200000))⟩,
    ⟨159, false, ((mkRat (185913) 500000))⟩,
    ⟨26, true, ((mkRat (1183) 8000))⟩,
    ⟨36, true, ((mkRat (89453) 500000))⟩,
    ⟨368, true, ((mkRat (186341) 1000000))⟩,
    ⟨678, true, ((mkRat (32791) 250000))⟩,
    ⟨169, true, ((mkRat (31421) 250000))⟩,
    ⟨146, true, ((mkRat (2929) 25000))⟩,
    ⟨149, true, ((mkRat (103887) 1000000))⟩,
    ⟨48, true, ((mkRat (16581) 40000))⟩,
    ⟨49, true, ((mkRat (377643) 1000000))⟩,
    ⟨167, true, ((mkRat (77921) 250000))⟩,
    ⟨348, true, ((mkRat (9739) 31250))⟩,
    ⟨359, true, ((mkRat (60721) 200000))⟩,
    ⟨346, true, ((mkRat (67451) 500000))⟩,
    ⟨139, true, ((mkRat (148953) 1000000))⟩,
    ⟨36, true, ((mkRat (4473) 25000))⟩,
    ⟨134, true, ((mkRat (183041) 1000000))⟩,
    ⟨379, true, ((mkRat (14149) 125000))⟩,
    ⟨156, true, ((mkRat (135989) 1000000))⟩,
    ⟨456, true, ((mkRat (4709) 31250))⟩,
    ⟨159, true, ((mkRat (87069) 500000))⟩,
    ⟨68, true, ((mkRat (9103) 50000))⟩,
    ⟨79, true, ((mkRat (65233) 500000))⟩,
    ⟨16, true, ((mkRat (321989) 1000000))⟩,
    ⟨19, true, ((mkRat (180069) 500000))⟩,
    ⟨37, true, ((mkRat (398593) 1000000))⟩,
    ⟨78, true, ((mkRat (158233) 500000))⟩,
    ⟨135, true, ((mkRat (321989) 1000000))⟩,
    ⟨345, true, ((mkRat (385907) 1000000))⟩,
    ⟨458, true, ((mkRat (116009) 500000))⟩,
    ⟨459, true, ((mkRat (198591) 1000000))⟩,
    ⟨346, true, ((mkRat (134989) 1000000))⟩,
    ⟨489, true, ((mkRat (791) 6250))⟩,
    ⟨57, true, ((mkRat (67127) 500000))⟩,
    ⟨367, true, ((mkRat (7951) 62500))⟩,
    ⟨568, true, ((mkRat (25803) 125000))⟩,
    ⟨569, true, ((mkRat (117913) 1000000))⟩,
    ⟨159, false, ((mkRat (74357) 200000))⟩,
    ⟨26, true, ((mkRat (147879) 1000000))⟩,
    ⟨36, true, ((mkRat (178949) 1000000))⟩,
    ⟨368, true, ((mkRat (186627) 1000000))⟩,
    ⟨678, true, ((mkRat (82) 625))⟩,
    ⟨169, true, ((mkRat (126527) 1000000))⟩,
    ⟨146, true, ((mkRat (58639) 500000))⟩,
    ⟨149, true, ((mkRat (51969) 500000))⟩,
    ⟨48, true, ((mkRat (209009) 500000))⟩,
    ⟨49, true, ((mkRat (384591) 1000000))⟩,
    ⟨167, true, ((mkRat (312527) 1000000))⟩,
    ⟨348, true, ((mkRat (3907) 12500))⟩,
    ⟨359, true, ((mkRat (303913) 1000000))⟩,
    ⟨346, true, ((mkRat (26999) 200000))⟩,
    ⟨139, true, ((mkRat (18643) 125000))⟩,
    ⟨36, true, ((mkRat (178951) 1000000))⟩,
    ⟨134, true, ((mkRat (45781) 250000))⟩,
    ⟨379, true, ((mkRat (113329) 1000000))⟩,
    ⟨156, true, ((mkRat (68033) 500000))⟩,
    ⟨456, true, ((mkRat (75399) 500000))⟩,
    ⟨159, true, ((mkRat (88321) 500000))⟩,
    ⟨68, true, ((mkRat (22761) 125000))⟩,
    ⟨79, true, ((mkRat (65241) 500000))⟩,
    ⟨16, true, ((mkRat (161033) 500000))⟩,
    ⟨19, true, ((mkRat (181321) 500000))⟩,
    ⟨37, true, ((mkRat (399167) 1000000))⟩,
    ⟨78, true, ((mkRat (158241) 500000))⟩,
    ⟨135, true, ((mkRat (161033) 500000))⟩,
    ⟨345, true, ((mkRat (386009) 1000000))⟩,
    ⟨458, true, ((mkRat (58351) 250000))⟩,
    ⟨459, true, ((mkRat (10057) 50000))⟩,
    ⟨346, true, ((mkRat (33753) 250000))⟩,
    ⟨489, true, ((mkRat (5077) 40000))⟩,
    ⟨57, true, ((mkRat (8391) 62500))⟩,
    ⟨367, true, ((mkRat (1591) 12500))⟩,
    ⟨568, true, ((mkRat (206431) 1000000))⟩,
    ⟨569, true, ((mkRat (117949) 1000000))⟩,
    ⟨159, false, ((mkRat (371777) 1000000))⟩,
    ⟨26, true, ((mkRat (3697) 25000))⟩,
    ⟨36, true, ((mkRat (178957) 1000000))⟩,
    ⟨368, true, ((mkRat (186781) 1000000))⟩,
    ⟨678, true, ((mkRat (65603) 500000))⟩,
    ⟨169, true, ((mkRat (25333) 200000))⟩,
    ⟨146, true, ((mkRat (117301) 1000000))⟩,
    ⟨149, true, ((mkRat (25987) 250000))⟩,
    ⟨37, true, ((mkRat (399237) 1000000))⟩,
    ⟨48, true, ((mkRat (104851) 250000))⟩,
    ⟨49, true, ((mkRat (19357) 50000))⟩,
    ⟨167, true, ((mkRat (62533) 200000))⟩,
    ⟨348, true, ((mkRat (12517) 40000))⟩,
    ⟨359, true, ((mkRat (303949) 1000000))⟩,
    ⟨346, true, ((mkRat (135013) 1000000))⟩,
    ⟨139, true, ((mkRat (74591) 500000))⟩,
    ⟨134, true, ((mkRat (9157) 50000))⟩,
    ⟨379, true, ((mkRat (2267) 20000))⟩,
    ⟨156, true, ((mkRat (5443) 40000))⟩,
    ⟨456, true, ((mkRat (75407) 500000))⟩,
    ⟨159, true, ((mkRat (177503) 1000000))⟩,
    ⟨68, true, ((mkRat (45523) 250000))⟩,
    ⟨79, true, ((mkRat (26097) 200000))⟩,
    ⟨16, true, ((mkRat (12883) 40000))⟩,
    ⟨19, true, ((mkRat (363503) 1000000))⟩,
    ⟨78, true, ((mkRat (63297) 200000))⟩,
    ⟨135, true, ((mkRat (12883) 40000))⟩,
    ⟨458, true, ((mkRat (116973) 500000))⟩,
    ⟨459, true, ((mkRat (202067) 1000000))⟩,
    ⟨346, true, ((mkRat (16877) 125000))⟩,
    ⟨489, true, ((mkRat (12707) 100000))⟩,
    ⟨57, true, ((mkRat (134257) 1000000))⟩,
    ⟨367, true, ((mkRat (15911) 125000))⟩,
    ⟨568, true, ((mkRat (206433) 1000000))⟩,
    ⟨569, true, ((mkRat (117953) 1000000))⟩,
    ⟨159, false, ((mkRat (14871) 40000))⟩,
    ⟨36, true, ((mkRat (89479) 500000))⟩,
    ⟨368, true, ((mkRat (186837) 1000000))⟩,
    ⟨678, true, ((mkRat (131207) 1000000))⟩,
    ⟨169, true, ((mkRat (126689) 1000000))⟩,
    ⟨146, true, ((mkRat (23461) 200000))⟩,
    ⟨149, true, ((mkRat (2079) 20000))⟩,
    ⟨37, true, ((mkRat (199623) 500000))⟩,
    ⟨48, true, ((mkRat (209973) 500000))⟩,
    ⟨49, true, ((mkRat (388067) 1000000))⟩,
    ⟨167, true, ((mkRat (312689) 1000000))⟩,
    ⟨348, true, ((mkRat (31307) 100000))⟩,
    ⟨359, true, ((mkRat (303953) 1000000))⟩,
    ⟨139, true, ((mkRat (149189) 1000000))⟩,
    ⟨134, true, ((mkRat (183143) 1000000))⟩,
    ⟨379, true, ((mkRat (56677) 500000))⟩,
    ⟨156, true, ((mkRat (34019) 250000))⟩,
    ⟨159, true, ((mkRat (177809) 1000000))⟩,
    ⟨68, true, ((mkRat (182093) 1000000))⟩,
    ⟨16, true, ((mkRat (80519) 250000))⟩,
    ⟨19, true, ((mkRat (363809) 1000000))⟩,
    ⟨135, true, ((mkRat (80519) 250000))⟩,
    ⟨458, true, ((mkRat (117079) 500000))⟩,
    ⟨459, true, ((mkRat (202403) 1000000))⟩,
    ⟨346, true, ((mkRat (135017) 1000000))⟩,
    ⟨489, true, ((mkRat (63563) 500000))⟩,
    ⟨367, true, ((mkRat (127289) 1000000))⟩,
    ⟨169, true, ((mkRat (126693) 1000000))⟩,
    ⟨48, true, ((mkRat (210079) 500000))⟩,
    ⟨49, true, ((mkRat (388403) 1000000))⟩,
    ⟨167, true, ((mkRat (312693) 1000000))⟩,
    ⟨234, true, ((mkRat (321017) 1000000))⟩,
    ⟨348, true, ((mkRat (156563) 500000))⟩,
    ⟨159, true, ((mkRat (88959) 500000))⟩,
    ⟨19, true, ((mkRat (181959) 500000))⟩,
    ⟨458, true, ((mkRat (732) 3125))⟩,
    ⟨459, true, ((mkRat (50631) 250000))⟩,
    ⟨489, true, ((mkRat (31787) 250000))⟩,
    ⟨567, true, ((mkRat (64387) 500000))⟩,
    ⟨48, true, ((mkRat (5253) 12500))⟩,
    ⟨49, true, ((mkRat (97131) 250000))⟩,
    ⟨348, true, ((mkRat (78287) 250000))⟩,
    ⟨357, true, ((mkRat (349063) 1000000))⟩,
    ⟨159, true, ((mkRat (88979) 500000))⟩,
    ⟨19, true, ((mkRat (181979) 500000))⟩,
    ⟨458, true, ((mkRat (7321) 31250))⟩,
    ⟨459, true, ((mkRat (25321) 125000))⟩,
    ⟨489, true, ((mkRat (127157) 1000000))⟩,
    ⟨48, true, ((mkRat (26267) 62500))⟩,
    ⟨49, true, ((mkRat (48571) 125000))⟩,
    ⟨348, true, ((mkRat (313157) 1000000))⟩,
    ⟨159, true, ((mkRat (44493) 250000))⟩,
    ⟨19, true, ((mkRat (90993) 250000))⟩,
    ⟨458, true, ((mkRat (46857) 200000))⟩,
    ⟨459, true, ((mkRat (25323) 125000))⟩,
    ⟨489, true, ((mkRat (3179) 25000))⟩,
    ⟨48, true, ((mkRat (84057) 200000))⟩,
    ⟨49, true, ((mkRat (48573) 125000))⟩,
    ⟨348, true, ((mkRat (7829) 25000))⟩,
    ⟨368, true, ((mkRat (186871) 1000000))⟩,
    ⟨46, true, ((mkRat (90361) 250000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Records_eq : bittt_node_rmmppppmmmmpppmmmmmmLStage1Records = bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area0_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area1_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area2_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area3_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area4_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area5_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area6_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area7_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area8_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area9_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area10_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area11_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area12_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area13_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area14_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area15_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area16_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area17_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area18_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area19_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area20_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records (240,11) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Area_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmmLStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 11)] bittt_node_rmmppppmmmmpppmmmmmmLStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmmLStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area0_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area1_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area2_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area3_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area4_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area5_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area6_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area7_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area8_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area9_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area10_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area11_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area12_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area13_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area14_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area15_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area16_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area17_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area18_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area19_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Area20_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors (16,4)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Factors_checked : bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLStage1Factors0_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Factors1_checked, bittt_node_rmmppppmmmmpppmmmmmmLStage1Factors2_checked]

def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (222743) 250000)), ((mkRat (1412) 3125), (mkRat (413951) 500000)), ((mkRat (55983) 500000), (mkRat (8233) 40000)), ((mkRat (5219) 50000), (mkRat (17887) 62500)), ((mkRat (59599) 500000), (mkRat (199759) 1000000)), ((mkRat (251361) 1000000), (mkRat (243771) 500000)), ((mkRat (2401) 6250), (mkRat (381737) 500000)), ((mkRat (127211) 500000), (mkRat (267497) 500000)), ((mkRat (209993) 250000), 1), ((mkRat (506707) 1000000), (mkRat (879943) 1000000)), ((mkRat (516141) 1000000), (mkRat (10987) 12500)), ((mkRat (459373) 500000), 1), ((mkRat (447577) 1000000), (mkRat (1282017) 2000000)), ((mkRat (71441) 125000), (mkRat (793037) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData1 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (890877) 1000000)), ((mkRat (1412) 3125), (mkRat (413951) 500000)), ((mkRat (55983) 500000), (mkRat (8233) 40000)), ((mkRat (5219) 50000), (mkRat (143051) 500000)), ((mkRat (59599) 500000), (mkRat (199759) 1000000)), ((mkRat (251361) 1000000), (mkRat (243771) 500000)), ((mkRat (2401) 6250), (mkRat (381737) 500000)), ((mkRat (127211) 500000), (mkRat (267497) 500000)), ((mkRat (168019) 200000), 1), ((mkRat (506707) 1000000), (mkRat (879927) 1000000)), ((mkRat (516141) 1000000), (mkRat (878903) 1000000)), ((mkRat (459373) 500000), 1), ((mkRat (447577) 1000000), (mkRat (1282017) 2000000)), ((mkRat (71441) 125000), (mkRat (793037) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox1 bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData2 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (890877) 1000000)), ((mkRat (1412) 3125), (mkRat (413951) 500000)), ((mkRat (55983) 500000), (mkRat (8233) 40000)), ((mkRat (5219) 50000), (mkRat (143051) 500000)), ((mkRat (119237) 1000000), (mkRat (199759) 1000000)), ((mkRat (125719) 500000), (mkRat (243771) 500000)), ((mkRat (2401) 6250), (mkRat (381737) 500000)), ((mkRat (31873) 125000), (mkRat (267497) 500000)), ((mkRat (168019) 200000), 1), ((mkRat (508267) 1000000), (mkRat (879927) 1000000)), ((mkRat (516141) 1000000), (mkRat (878903) 1000000)), ((mkRat (459373) 500000), 1), ((mkRat (447577) 1000000), (mkRat (1282017) 2000000)), ((mkRat (114351) 200000), (mkRat (793037) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox2 bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData3 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (890877) 1000000)), ((mkRat (1412) 3125), (mkRat (413951) 500000)), ((mkRat (55983) 500000), (mkRat (8233) 40000)), ((mkRat (5219) 50000), (mkRat (143051) 500000)), ((mkRat (119237) 1000000), (mkRat (199759) 1000000)), ((mkRat (125719) 500000), (mkRat (243771) 500000)), ((mkRat (388059) 1000000), (mkRat (762173) 1000000)), ((mkRat (31873) 125000), (mkRat (133677) 250000)), ((mkRat (168019) 200000), 1), ((mkRat (508267) 1000000), (mkRat (879927) 1000000)), ((mkRat (516141) 1000000), (mkRat (878903) 1000000)), ((mkRat (459373) 500000), 1), ((mkRat (448263) 1000000), (mkRat (1282017) 2000000)), ((mkRat (114351) 200000), (mkRat (792977) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox3 bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData4 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (890877) 1000000)), ((mkRat (90393) 200000), (mkRat (413951) 500000)), ((mkRat (55983) 500000), (mkRat (25721) 125000)), ((mkRat (5219) 50000), (mkRat (143051) 500000)), ((mkRat (119237) 1000000), (mkRat (4987) 25000)), ((mkRat (125719) 500000), (mkRat (243559) 500000)), ((mkRat (388059) 1000000), (mkRat (762173) 1000000)), ((mkRat (31873) 125000), (mkRat (133677) 250000)), ((mkRat (168019) 200000), 1), ((mkRat (508267) 1000000), (mkRat (879927) 1000000)), ((mkRat (516141) 1000000), (mkRat (878903) 1000000)), ((mkRat (183819) 200000), 1), ((mkRat (448263) 1000000), (mkRat (1282017) 2000000)), ((mkRat (114351) 200000), (mkRat (792977) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox4 bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData5 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (890877) 1000000)), ((mkRat (90393) 200000), (mkRat (103481) 125000)), ((mkRat (28083) 250000), (mkRat (25721) 125000)), ((mkRat (104391) 1000000), (mkRat (143041) 500000)), ((mkRat (119237) 1000000), (mkRat (4987) 25000)), ((mkRat (125719) 500000), (mkRat (243559) 500000)), ((mkRat (388059) 1000000), (mkRat (762173) 1000000)), ((mkRat (31873) 125000), (mkRat (133677) 250000)), ((mkRat (168019) 200000), 1), ((mkRat (508267) 1000000), (mkRat (879927) 1000000)), ((mkRat (25811) 50000), (mkRat (878903) 1000000)), ((mkRat (183819) 200000), 1), ((mkRat (448263) 1000000), (mkRat (1282017) 2000000)), ((mkRat (114351) 200000), (mkRat (792977) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox5 bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData6 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (890821) 1000000)), ((mkRat (90393) 200000), (mkRat (103481) 125000)), ((mkRat (28083) 250000), (mkRat (25721) 125000)), ((mkRat (104391) 1000000), (mkRat (143041) 500000)), ((mkRat (119237) 1000000), (mkRat (4987) 25000)), ((mkRat (125719) 500000), (mkRat (243559) 500000)), ((mkRat (388059) 1000000), (mkRat (762173) 1000000)), ((mkRat (31873) 125000), (mkRat (133677) 250000)), ((mkRat (6721) 8000), 1), ((mkRat (10173) 20000), (mkRat (219979) 250000)), ((mkRat (25811) 50000), (mkRat (878843) 1000000)), ((mkRat (183819) 200000), 1), ((mkRat (448263) 1000000), (mkRat (1282017) 2000000)), ((mkRat (114351) 200000), (mkRat (792977) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox6 bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData7 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData8 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (890821) 1000000)), ((mkRat (90393) 200000), (mkRat (103481) 125000)), ((mkRat (28083) 250000), (mkRat (25721) 125000)), ((mkRat (104391) 1000000), (mkRat (143041) 500000)), ((mkRat (119247) 1000000), (mkRat (4987) 25000)), ((mkRat (251489) 1000000), (mkRat (243559) 500000)), ((mkRat (388059) 1000000), (mkRat (762173) 1000000)), ((mkRat (63871) 250000), (mkRat (531981) 1000000)), ((mkRat (6721) 8000), 1), ((mkRat (10173) 20000), (mkRat (219979) 250000)), ((mkRat (25811) 50000), (mkRat (878843) 1000000)), ((mkRat (183819) 200000), 1), ((mkRat (448263) 1000000), (mkRat (1282017) 2000000)), ((mkRat (28599) 50000), (mkRat (792977) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox7 bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData8 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData9 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (890821) 1000000)), ((mkRat (90393) 200000), (mkRat (103481) 125000)), ((mkRat (28083) 250000), (mkRat (25721) 125000)), ((mkRat (104391) 1000000), (mkRat (143041) 500000)), ((mkRat (119247) 1000000), (mkRat (4987) 25000)), ((mkRat (251489) 1000000), (mkRat (97411) 200000)), ((mkRat (194057) 500000), (mkRat (761977) 1000000)), ((mkRat (63871) 250000), (mkRat (531981) 1000000)), ((mkRat (6721) 8000), 1), ((mkRat (10173) 20000), (mkRat (219979) 250000)), ((mkRat (25811) 50000), (mkRat (878843) 1000000)), ((mkRat (183819) 200000), 1), ((mkRat (448293) 1000000), (mkRat (1282017) 2000000)), ((mkRat (28599) 50000), (mkRat (792933) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox8 bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData9 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData10 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (890821) 1000000)), ((mkRat (452013) 1000000), (mkRat (103481) 125000)), ((mkRat (28083) 250000), (mkRat (102873) 500000)), ((mkRat (104391) 1000000), (mkRat (143041) 500000)), ((mkRat (119247) 1000000), (mkRat (199183) 1000000)), ((mkRat (251489) 1000000), (mkRat (97411) 200000)), ((mkRat (194057) 500000), (mkRat (761977) 1000000)), ((mkRat (63871) 250000), (mkRat (531981) 1000000)), ((mkRat (6721) 8000), 1), ((mkRat (10173) 20000), (mkRat (219979) 250000)), ((mkRat (103253) 200000), (mkRat (878843) 1000000)), ((mkRat (229859) 250000), 1), ((mkRat (448293) 1000000), (mkRat (1282017) 2000000)), ((mkRat (28599) 50000), (mkRat (792933) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox9 bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData10 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData11 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (452013) 1000000), (mkRat (206957) 250000)), ((mkRat (28083) 250000), (mkRat (102873) 500000)), ((mkRat (104391) 1000000), (mkRat (143041) 500000)), ((mkRat (119247) 1000000), (mkRat (199183) 1000000)), ((mkRat (251489) 1000000), (mkRat (97411) 200000)), ((mkRat (194057) 500000), (mkRat (761977) 1000000)), ((mkRat (25553) 100000), (mkRat (265953) 500000)), ((mkRat (6721) 8000), 1), ((mkRat (10173) 20000), (mkRat (219979) 250000)), ((mkRat (103253) 200000), (mkRat (878843) 1000000)), ((mkRat (229859) 250000), 1), ((mkRat (448293) 1000000), (mkRat (1282017) 2000000)), ((mkRat (28599) 50000), (mkRat (792907) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox10 bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData11 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData12 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.updates.drop 55).take 2
def bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (452013) 1000000), (mkRat (206957) 250000)), ((mkRat (28083) 250000), (mkRat (102873) 500000)), ((mkRat (104391) 1000000), (mkRat (143041) 500000)), ((mkRat (119247) 1000000), (mkRat (199183) 1000000)), ((mkRat (251489) 1000000), (mkRat (121753) 250000)), ((mkRat (194057) 500000), (mkRat (190491) 250000)), ((mkRat (25553) 100000), (mkRat (265953) 500000)), ((mkRat (6721) 8000), 1), ((mkRat (10173) 20000), (mkRat (219979) 250000)), ((mkRat (103253) 200000), (mkRat (878843) 1000000)), ((mkRat (229859) 250000), 1), ((mkRat (448293) 1000000), (mkRat (1282017) 2000000)), ((mkRat (28599) 50000), (mkRat (792907) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox11 bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData12 = some bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox12 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData5 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData6 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData7 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData8 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData9 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData10 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData11 ++ (bittt_node_rmmppppmmmmpppmmmmmmLStage1CutData12)))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmmmmLStage1CutBox12 = bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage1Input updates = some bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut11_checked (bittt_node_rmmppppmmmmpppmmmmmmLStage1Cut12_checked)))))))))))))

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input bittt_node_rmmppppmmmmpppmmmmmmLStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmLStage1Factors_checked bittt_node_rmmppppmmmmpppmmmmmmLStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmLStage1_checked : bittt_node_rmmppppmmmmpppmmmmmmLStage1.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLStage1Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmLStage1Signs_checked bittt_node_rmmppppmmmmpppmmmmmmLStage1Area_checked (bittt_node_rmmppppmmmmpppmmmmmmLStage1Records_eq ▸ bittt_node_rmmppppmmmmpppmmmmmmLStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
