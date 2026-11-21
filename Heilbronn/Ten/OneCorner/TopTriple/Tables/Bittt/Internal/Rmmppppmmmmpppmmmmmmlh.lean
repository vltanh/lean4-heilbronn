module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmpppmmmmmmLH in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmmmmLHStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-105253947241) 500000000000)),
    .box (0, 3, 6) true ((mkRat (-12344869357) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-440095065159) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-58986316927) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-110728289813) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-27084153963) 200000000000)),
    .box (1, 3, 5) false ((mkRat (-22782405689) 250000000000)),
    .box (1, 3, 9) true ((mkRat (11701294503) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (3500414689) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-2739544489) 20000000000)),
    .box (1, 5, 8) true ((mkRat (-8358951657) 62500000000)),
    .box (1, 5, 9) true ((mkRat (-2140217557) 31250000000)),
    .box (1, 6, 7) true ((mkRat (101016113) 20000000000)),
    .box (1, 6, 8) true ((mkRat (-85589163307) 500000000000)),
    .box (1, 6, 9) true ((mkRat (82031852763) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-14137656147) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-89964103573) 500000000000)),
    .box (2, 4, 9) false ((mkRat (1741678073) 25000000000)),
    .box (2, 5, 6) false ((mkRat (26754168859) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-549060717751) 2000000000000)),
    .box (2, 5, 8) false ((mkRat (-86252052921) 250000000000)),
    .box (2, 5, 9) false ((mkRat (-7938407161) 50000000000)),
    .box (2, 7, 9) true ((mkRat (-20411875347) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-93823211159) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-21773843811) 50000000000)),
    .box (3, 5, 9) false ((mkRat (-34527498029) 250000000000)),
    .box (3, 6, 8) false ((mkRat (5421410573) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-29465259) 100000000)),
    .box (4, 5, 9) true ((mkRat (-4048338843) 40000000000)),
    .box (4, 6, 7) true ((mkRat (-10647088723) 500000000000)),
    .box (6, 7, 9) true ((mkRat (69895926131) 1000000000000)),
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (21126622211) 31250000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (1279841) 2000000))),
    (.floor (0, 2, 6) true, ((mkRat (32703777073) 200000000000))),
    (.floor (0, 2, 9) true, ((mkRat (36602172759) 100000000000))),
    (.floor (0, 3, 4) true, ((mkRat (235284943207) 250000000000))),
    (.floor (0, 3, 6) true, ((mkRat (12344869357) 125000000000))),
    (.floor (0, 3, 8) true, ((mkRat (369308784061) 500000000000))),
    (.floor (0, 3, 9) true, ((mkRat (440095065159) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (13030736771) 80000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (180735862339) 1000000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (76463499337) 200000000000))),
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
    (.floor (3, 4, 5) true, ((mkRat (93823211159) 250000000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (4, 5, 9) true, ((mkRat (4048338843) 40000000000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (35631) 40000))),
    (.cap (0, 1, 7) false .box, ((mkRat (35631) 40000))),
    (.cap (0, 1, 9) false .box, ((mkRat (45679547727) 80000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (206957) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247068387547) 250000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (118404186499) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (1571086157) 2000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47100346001) 50000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (29064946791) 50000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (557598346837) 1000000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (204298712531) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (470262552507) 1000000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (341234783439) 500000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (21126622211) 31250000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (152991281871) 200000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (1098924585619) 2000000000000)))], #[⟨.relation (.fan (0, 1, 9) 5), [55, 2, 16], ⟨areaIndex (1, 5, 9), false, ((mkRat (76999) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [45, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (35901) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [62, 39, 24], ⟨areaIndex (1, 5, 6), false, ((mkRat (371599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [3, 16, 2, 18, 55], ⟨areaIndex (0, 5, 7), true, ((mkRat (128181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [5, 16, 7, 12, 61], ⟨areaIndex (0, 2, 5), true, ((mkRat (160937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 15, 10, 12, 58], ⟨areaIndex (0, 4, 8), true, ((mkRat (329839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 16, 11, 12, 61], ⟨areaIndex (0, 3, 5), true, ((mkRat (110489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 9, 24, 8, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (14787) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 22, 11, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (2278) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [76, 75, 39, 8, 65], ⟨areaIndex (0, 3, 6), true, ((mkRat (20819) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [36, 15, 40, 12, 58], ⟨areaIndex (4, 5, 8), true, ((mkRat (209967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [39, 29, 24, 48, 71], ⟨areaIndex (3, 6, 7), true, ((mkRat (931) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [41, 30, 77, 50, 69], ⟨areaIndex (3, 7, 9), true, ((mkRat (102613) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [23, 74, 40, 1, 25, 12, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (97201) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [49, 78, 43, 14, 40, 17, 66], ⟨areaIndex (0, 6, 8), true, ((mkRat (44249) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [23, 17, 39, 3, 24, 72, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (2037) 15625))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [36, 17, 39, 13, 76, 72, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (29179) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 70, 23, 11, 26, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (131247) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 33, 24, 5, 78, 20, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (321487) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [23, 47, 40, 28, 82, 38, 63], ⟨areaIndex (4, 5, 9), true, ((mkRat (66427) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [75, 52, 15, 81, 10, 50, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (64569) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [86, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (317247) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [38, 8, 61], ⟨areaIndex (0, 3, 9), true, ((mkRat (11321) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [80, 78, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (88163) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [79, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (395967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [88, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (159427) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [39, 24, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (19773) 62500))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [95, 68], ⟨areaIndex (1, 5, 9), true, ((mkRat (146443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 95, 75, 2, 93, 27, 37], ⟨areaIndex (4, 5, 8), true, ((mkRat (11001) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 95, 75, 2, 94, 28, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (86607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 24, 78, 87, 8, 22], ⟨areaIndex (3, 4, 6), true, ((mkRat (132051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 30, 89, 90, 93, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (12463) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [55, 96, 16, 2, 3, 89], ⟨areaIndex (0, 5, 7), true, ((mkRat (134067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [56, 35, 83, 6, 92, 32, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (122169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [59, 102, 17, 78, 16, 41, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (5751) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [60, 44, 19, 91, 1, 22, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (101661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [61, 98, 16, 12, 8, 91], ⟨areaIndex (0, 3, 5), true, ((mkRat (223017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [61, 98, 16, 12, 55, 104], ⟨areaIndex (1, 5, 9), false, ((mkRat (93007) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [61, 98, 16, 12, 57, 38], ⟨areaIndex (3, 4, 5), false, ((mkRat (328587) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [64, 99, 33, 31, 21, 95, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (137173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [107, 85, 39, 99, 4, 5, 73], ⟨areaIndex (0, 2, 6), true, ((mkRat (11503) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [107, 85, 39, 99, 8, 105], ⟨areaIndex (0, 3, 6), true, ((mkRat (177997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [67, 51, 44, 41, 22, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (51833) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [97, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (20301) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [98, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (179607) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [39, 24, 108], ⟨areaIndex (1, 3, 5), true, ((mkRat (323173) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 100], ⟨areaIndex (3, 4, 8), true, ((mkRat (31063) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [39, 42, 103], ⟨areaIndex (3, 5, 9), true, ((mkRat (15051) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [22, 105, 114, 8, 53], ⟨areaIndex (3, 4, 5), true, ((mkRat (193347) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 110, 24, 8, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (134373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 22, 91, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (148123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [118, 105, 39, 8, 107], ⟨areaIndex (0, 3, 6), true, ((mkRat (35757) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 111, 8, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (45679) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [116, 30, 119, 50, 106], ⟨areaIndex (3, 7, 9), true, ((mkRat (112277) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [49, 120, 43, 14, 40, 17, 66], ⟨areaIndex (0, 6, 8), true, ((mkRat (36409) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [117, 17, 39, 13, 118, 101, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (1207) 8000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 113, 114, 91, 26, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (168831) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 33, 24, 5, 120, 20, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (81431) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [105, 52, 15, 122, 10, 50, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (130561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [125, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (354831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [102, 120, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (196977) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [127, 19, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (316561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 114, 105, 2, 112, 27, 115], ⟨areaIndex (4, 5, 8), true, ((mkRat (57321) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 114, 105, 2, 113, 111, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (48063) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 24, 120, 126, 8, 121], ⟨areaIndex (3, 4, 6), true, ((mkRat (13493) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 30, 127, 128, 112, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (1571) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [55, 125, 16, 2, 3, 127], ⟨areaIndex (0, 5, 7), true, ((mkRat (134299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [56, 35, 123, 109, 129, 32, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (126809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [59, 136, 17, 120, 16, 116, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (117627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [61, 132, 16, 12, 55, 111], ⟨areaIndex (1, 5, 9), false, ((mkRat (371707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [64, 133, 33, 31, 21, 114, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (138519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [107, 124, 39, 133, 4, 5, 73], ⟨areaIndex (0, 2, 6), true, ((mkRat (92173) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [107, 124, 39, 133, 8, 105], ⟨areaIndex (0, 3, 6), true, ((mkRat (89487) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [107, 124, 39, 133, 43, 46, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (131189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [67, 51, 44, 116, 121, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (103907) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [131, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (103821) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [132, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (94563) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [39, 24, 139], ⟨areaIndex (1, 3, 5), true, ((mkRat (324519) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 134], ⟨areaIndex (3, 4, 8), true, ((mkRat (974) 3125))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [39, 42, 137], ⟨areaIndex (3, 5, 9), true, ((mkRat (303627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [121, 105, 146, 8, 53], ⟨areaIndex (3, 4, 5), true, ((mkRat (97153) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [121, 141, 24, 8, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (134969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 121, 91, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (14903) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [150, 105, 39, 8, 107], ⟨areaIndex (0, 3, 6), true, ((mkRat (44747) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 143, 8, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (183107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [148, 30, 151, 50, 138], ⟨areaIndex (3, 7, 9), true, ((mkRat (113253) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [149, 17, 39, 13, 150, 135, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (37811) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 145, 146, 91, 26, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (175571) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 33, 24, 5, 152, 20, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (162897) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [17, 40, 142, 105, 130, 39, 66], ⟨areaIndex (0, 6, 8), true, ((mkRat (182293) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [105, 52, 15, 154, 10, 50, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (3267) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [156, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (361571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [136, 152, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (398797) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [159, 19, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (7917) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 146, 105, 2, 144, 27, 147], ⟨areaIndex (4, 5, 8), true, ((mkRat (116621) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 146, 105, 2, 145, 143, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (199651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 24, 152, 157, 8, 153], ⟨areaIndex (3, 4, 6), true, ((mkRat (2701) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 30, 159, 160, 144, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (126647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [55, 156, 16, 2, 3, 159], ⟨areaIndex (0, 5, 7), true, ((mkRat (67159) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [56, 35, 158, 140, 161, 32, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (127353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [59, 168, 17, 152, 16, 148, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (7371) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [61, 164, 16, 12, 55, 143], ⟨areaIndex (1, 5, 9), false, ((mkRat (92917) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [64, 165, 33, 31, 21, 146, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (27757) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [107, 155, 39, 165, 4, 5, 73], ⟨areaIndex (0, 2, 6), true, ((mkRat (92179) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [107, 155, 39, 165, 8, 105], ⟨areaIndex (0, 3, 6), true, ((mkRat (35803) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [107, 155, 39, 165, 43, 46, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (131223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [67, 51, 44, 148, 153, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (51977) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [163, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (209621) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [164, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (385651) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [39, 24, 171], ⟨areaIndex (1, 3, 5), true, ((mkRat (64957) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 166], ⟨areaIndex (3, 4, 8), true, ((mkRat (312647) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [39, 42, 169], ⟨areaIndex (3, 5, 9), true, ((mkRat (4749) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [153, 105, 178, 8, 53], ⟨areaIndex (3, 4, 5), true, ((mkRat (388991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [153, 173, 24, 8, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (8441) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 153, 91, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (149209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [182, 105, 39, 8, 107], ⟨areaIndex (0, 3, 6), true, ((mkRat (179017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 175, 8, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (183183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [180, 30, 183, 50, 170], ⟨areaIndex (3, 7, 9), true, ((mkRat (113387) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [181, 17, 39, 13, 182, 167, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (151307) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 177, 178, 91, 26, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (35621) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 33, 24, 5, 184, 20, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (81451) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [17, 40, 174, 105, 162, 39, 66], ⟨areaIndex (0, 6, 8), true, ((mkRat (2279) 12500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [105, 52, 15, 186, 10, 50, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (16337) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [188, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (72821) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [168, 184, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (39937) 100000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [191, 19, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (39587) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 178, 105, 2, 176, 27, 179], ⟨areaIndex (4, 5, 8), true, ((mkRat (117441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 178, 105, 2, 177, 175, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (40489) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 24, 184, 189, 8, 185], ⟨areaIndex (3, 4, 6), true, ((mkRat (4221) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 30, 191, 192, 176, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (6353) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [55, 188, 16, 2, 3, 191], ⟨areaIndex (0, 5, 7), true, ((mkRat (134321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [56, 35, 190, 172, 193, 32, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (63709) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [59, 200, 17, 184, 16, 180, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (29493) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [61, 196, 16, 12, 55, 175], ⟨areaIndex (1, 5, 9), false, ((mkRat (371661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [64, 197, 33, 31, 21, 178, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (69419) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [107, 187, 39, 197, 4, 5, 73], ⟨areaIndex (0, 2, 6), true, ((mkRat (4609) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [107, 187, 39, 197, 8, 105], ⟨areaIndex (0, 3, 6), true, ((mkRat (179023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [107, 187, 39, 197, 43, 46, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (131229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [67, 51, 44, 180, 185, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (25991) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [200, 205, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (399441) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [195, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (210441) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [196, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (77689) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [39, 24, 203], ⟨areaIndex (1, 3, 5), true, ((mkRat (162419) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 198], ⟨areaIndex (3, 4, 8), true, ((mkRat (15653) 50000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [39, 42, 201], ⟨areaIndex (3, 5, 9), true, ((mkRat (75993) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [185, 105, 211, 8, 53], ⟨areaIndex (3, 4, 5), true, ((mkRat (194533) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [185, 205, 24, 8, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (135073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 185, 91, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (37311) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 207, 8, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (183199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [213, 30, 216, 50, 202], ⟨areaIndex (3, 7, 9), true, ((mkRat (113407) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [214, 17, 39, 13, 215, 199, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (151319) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 210, 211, 91, 26, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (44761) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 33, 24, 5, 205, 20, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (162903) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [17, 40, 206, 105, 194, 39, 66], ⟨areaIndex (0, 6, 8), true, ((mkRat (45581) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [105, 52, 15, 218, 10, 50, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (65349) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [220, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (91261) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 211, 105, 2, 209, 27, 212], ⟨areaIndex (4, 5, 8), true, ((mkRat (235543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 211, 105, 2, 210, 207, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (50871) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 24, 205, 221, 8, 217], ⟨areaIndex (3, 4, 6), true, ((mkRat (33769) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 30, 223, 224, 209, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (1988) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [56, 35, 222, 204, 208, 32, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (63713) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [59, 229, 17, 205, 16, 213, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (14747) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [61, 226, 16, 12, 55, 207], ⟨areaIndex (1, 5, 9), false, ((mkRat (371659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [64, 227, 33, 31, 21, 211, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (4339) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [107, 219, 39, 227, 8, 105], ⟨areaIndex (0, 3, 6), true, ((mkRat (11189) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [67, 51, 44, 213, 217, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (20793) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [225, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (421543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [226, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (97371) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [39, 24, 232], ⟨areaIndex (1, 3, 5), true, ((mkRat (20303) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 228], ⟨areaIndex (3, 4, 8), true, ((mkRat (19577) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [39, 42, 230], ⟨areaIndex (3, 5, 9), true, ((mkRat (37997) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [38, 0, 217, 91, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (37313) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 234, 8, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (183201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [239, 30, 240, 50, 231], ⟨areaIndex (3, 7, 9), true, ((mkRat (11341) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 236, 237, 91, 26, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (179389) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [105, 52, 15, 242, 10, 50, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (130699) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [243, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (365389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 237, 105, 2, 235, 27, 238], ⟨areaIndex (4, 5, 8), true, ((mkRat (117903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 237, 105, 2, 236, 234, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (203867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 24, 233, 221, 8, 241], ⟨areaIndex (3, 4, 6), true, ((mkRat (135077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 30, 244, 245, 235, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (127301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [64, 248, 33, 31, 21, 237, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (2777) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [67, 51, 44, 239, 241, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (51983) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [246, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (210903) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [247, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (389867) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [39, 24, 250], ⟨areaIndex (1, 3, 5), true, ((mkRat (6497) 20000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [31, 33, 248], ⟨areaIndex (2, 3, 4), true, ((mkRat (321077) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 249], ⟨areaIndex (3, 4, 8), true, ((mkRat (313301) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 253, 254, 91, 26, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (44879) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [257, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (91379) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 254, 105, 2, 252, 27, 256], ⟨areaIndex (4, 5, 8), true, ((mkRat (235909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 254, 105, 2, 253, 251, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (204007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 30, 244, 258, 252, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (3979) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [64, 248, 33, 31, 21, 254, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (138851) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [259, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (421909) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [260, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (390007) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [39, 24, 262], ⟨areaIndex (1, 3, 5), true, ((mkRat (324851) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 261], ⟨areaIndex (3, 4, 8), true, ((mkRat (19583) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 264, 265, 91, 26, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (89781) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [267, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (182781) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 265, 105, 2, 263, 27, 266], ⟨areaIndex (4, 5, 8), true, ((mkRat (4719) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 265, 105, 2, 264, 251, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (204059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 30, 244, 268, 263, 27, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (127339) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [269, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (8439) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [270, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (390059) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 271], ⟨areaIndex (3, 4, 8), true, ((mkRat (313339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [53, 265, 105, 2, 272, 27, 274], ⟨areaIndex (4, 5, 8), true, ((mkRat (117983) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 265, 105, 2, 273, 251, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (102039) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [275, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (210983) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [276, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (195039) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 277 (0, 4, 8) false, [((mkRat (-210983) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 255 (2, 3, 4) true, [((mkRat (678923) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 34 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 38 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 33 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 35 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 278 (0, 4, 9) false, [((mkRat (-195039) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 265 (1, 3, 5) false, [((mkRat (-324851) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 39 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 24 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 30 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 40 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩],
    [⟨0, 2, true, ((mkRat (56171) 500000))⟩,
    ⟨1, 10, true, ((mkRat (258973) 500000))⟩,
    ⟨2, 3, true, ((mkRat (104403) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (827749) 1000000))⟩,
    ⟨4, 3, false, ((mkRat (26043) 100000))⟩,
    ⟨4, 8, true, ((mkRat (86271) 100000))⟩,
    ⟨4, 9, true, ((mkRat (623547) 1000000))⟩,
    ⟨5, 13, true, ((mkRat (71499) 125000))⟩,
    ⟨6, 6, true, ((mkRat (17923) 40000))⟩,
    ⟨7, 6, false, ((mkRat (761927) 1000000))⟩,
    ⟨8, 12, true, ((mkRat (89959) 200000))⟩,
    ⟨9, 5, false, ((mkRat (484237) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (3511) 31250))⟩,
    ⟨1, 10, true, ((mkRat (517957) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (255553) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (490831) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (792891) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (470071) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (189957) 250000))⟩,
    ⟨13, 4, false, ((mkRat (3112) 15625))⟩,
    ⟨13, 11, true, ((mkRat (919453) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (63971) 250000))⟩,
    ⟨11, 7, false, ((mkRat (475763) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (478141) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (379529) 500000))⟩],
    [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (1279841) 2000000), (mkRat (827749) 1000000)), ((mkRat (3511) 31250), (mkRat (102873) 500000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (119247) 1000000), (mkRat (3112) 15625)), ((mkRat (251489) 1000000), (mkRat (484237) 1000000)), ((mkRat (478141) 1000000), (mkRat (379529) 500000)), ((mkRat (63971) 250000), (mkRat (475763) 1000000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (517957) 1000000), (mkRat (878843) 1000000)), ((mkRat (919453) 1000000), 1), ((mkRat (89959) 200000), (mkRat (1282017) 2000000)), ((mkRat (71499) 125000), (mkRat (792891) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-3289234073) 15625000000)),
    .box (0, 3, 6) true ((mkRat (-24927713183) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-440107065159) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-35423804191) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-24330239687) 100000000000)),
    .box (0, 6, 8) true ((mkRat (-2688399333) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-68396915829) 500000000000)),
    .box (1, 3, 5) false ((mkRat (-1467458299) 15625000000)),
    .box (1, 3, 9) true ((mkRat (2132076189) 200000000000)),
    .box (1, 5, 6) true ((mkRat (-2607520619) 200000000000)),
    .box (1, 5, 7) true ((mkRat (-83466327313) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-67766404041) 500000000000)),
    .box (1, 5, 9) true ((mkRat (-70050259241) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-33699332249) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-110417852341) 500000000000)),
    .box (1, 6, 9) true ((mkRat (27652231937) 500000000000)),
    .box (1, 8, 9) false ((mkRat (-7248984511) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-72574044941) 400000000000)),
    .box (2, 4, 9) false ((mkRat (6681508819) 125000000000)),
    .box (2, 5, 6) false ((mkRat (2112327123) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-330859007683) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-346191969033) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-320082204473) 2000000000000)),
    .box (2, 7, 9) true ((mkRat (-31619115769) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-377797832791) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-437314767111) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (-140074376017) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-19284800469) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (713631747) 8000000000)),
    .box (4, 5, 7) true ((mkRat (-19874395353) 62500000000)),
    .box (4, 5, 9) true ((mkRat (-110355372053) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-32006863469) 250000000000)),
    .box (6, 7, 9) true ((mkRat (57633396853) 2000000000000)),
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (169008573923) 250000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (165914927) 500000000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (1279841) 2000000))),
    (.floor (0, 2, 6) true, ((mkRat (81872708611) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (47320878461) 50000000000))),
    (.floor (0, 3, 6) true, ((mkRat (24927713183) 250000000000))),
    (.floor (0, 3, 7) true, ((mkRat (417801) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (369317284061) 500000000000))),
    (.floor (0, 3, 9) true, ((mkRat (440107065159) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (180744082687) 1000000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (383493565753) 1000000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (377797832791) 1000000000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (4, 5, 9) true, ((mkRat (110355372053) 1000000000000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (35631) 40000))),
    (.cap (0, 1, 5) false .box, ((mkRat (13860459) 78125000))),
    (.cap (0, 1, 7) false .box, ((mkRat (35631) 40000))),
    (.cap (0, 1, 9) false .box, ((mkRat (45679547727) 80000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (85153022877) 500000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (827749) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (30883441067) 31250000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (14713730033) 31250000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (2446840019) 3125000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (29431452973) 31250000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (72661352403) 125000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (51073579579) 62500000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (9412168889) 50000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (94052016711) 200000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (339448543927) 500000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (169008573923) 250000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (152988243487) 200000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (1098875531063) 2000000000000)))], #[⟨.relation (.fan (0, 1, 9) 5), [53, 2, 17], ⟨areaIndex (1, 5, 9), false, ((mkRat (76999) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [43, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (59271) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [4, 17, 2, 19, 53], ⟨areaIndex (0, 5, 7), true, ((mkRat (128181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 16, 11, 13, 57], ⟨areaIndex (0, 4, 8), true, ((mkRat (33283) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 17, 12, 13, 60], ⟨areaIndex (0, 3, 5), true, ((mkRat (55457) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 9, 24, 8, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (119041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 22, 12, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (72899) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [73, 72, 37, 8, 64], ⟨areaIndex (0, 3, 6), true, ((mkRat (168543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [34, 16, 38, 13, 57], ⟨areaIndex (4, 5, 8), true, ((mkRat (211701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [39, 29, 74, 47, 68], ⟨areaIndex (3, 7, 9), true, ((mkRat (51307) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [23, 71, 38, 1, 25, 13, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (195357) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [46, 75, 41, 15, 38, 18, 65], ⟨areaIndex (0, 6, 8), true, ((mkRat (177823) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [23, 18, 37, 4, 24, 70, 58], ⟨areaIndex (1, 5, 6), true, ((mkRat (130793) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [34, 18, 37, 14, 73, 70, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (146791) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [36, 2, 69, 23, 12, 26, 56], ⟨areaIndex (1, 5, 9), true, ((mkRat (133831) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [23, 45, 38, 28, 78, 36, 61], ⟨areaIndex (4, 5, 9), true, ((mkRat (66483) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [72, 49, 16, 77, 11, 47, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (64623) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [82, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (319831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 8, 60], ⟨areaIndex (0, 3, 9), true, ((mkRat (229063) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [76, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (397701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [83, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (159483) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [37, 24, 80], ⟨areaIndex (1, 3, 5), true, ((mkRat (316793) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [89, 67], ⟨areaIndex (1, 5, 9), true, ((mkRat (18331) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 89, 72, 2, 87, 27, 35], ⟨areaIndex (4, 5, 8), true, ((mkRat (110391) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 89, 72, 2, 88, 28, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (173361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 24, 75, 3, 8, 22], ⟨areaIndex (3, 4, 6), true, ((mkRat (133007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 29, 84, 85, 87, 27, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (124811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [53, 90, 17, 2, 4, 84], ⟨areaIndex (0, 5, 7), true, ((mkRat (26817) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [55, 33, 79, 7, 10, 31, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (32373) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [58, 96, 18, 75, 17, 39, 47], ⟨areaIndex (5, 6, 9), true, ((mkRat (28773) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [59, 42, 20, 86, 1, 22, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (3177) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [60, 92, 17, 13, 8, 86], ⟨areaIndex (0, 3, 5), true, ((mkRat (224711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [60, 92, 17, 13, 53, 98], ⟨areaIndex (1, 5, 9), false, ((mkRat (46503) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [60, 92, 17, 13, 56, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (657167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [63, 93, 32, 30, 21, 89, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (137257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [101, 81, 37, 93, 8, 99], ⟨areaIndex (0, 3, 6), true, ((mkRat (89707) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [66, 48, 42, 39, 22, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (103667) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [91, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (203391) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [92, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (359361) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [37, 24, 102], ⟨areaIndex (1, 3, 5), true, ((mkRat (323257) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 42, 94], ⟨areaIndex (3, 4, 8), true, ((mkRat (310811) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [37, 40, 97], ⟨areaIndex (3, 5, 9), true, ((mkRat (75273) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [22, 99, 107, 8, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (97261) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 103, 24, 8, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (135213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 22, 86, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (74547) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [111, 99, 37, 8, 101], ⟨areaIndex (0, 3, 6), true, ((mkRat (22521) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 104, 8, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (91831) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [109, 29, 112, 47, 100], ⟨areaIndex (3, 7, 9), true, ((mkRat (112539) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [110, 18, 37, 14, 111, 95, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (75897) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [36, 2, 106, 107, 86, 26, 56], ⟨areaIndex (1, 5, 9), true, ((mkRat (169407) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [99, 49, 16, 115, 11, 47, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (130803) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [117, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (355407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 107, 99, 2, 105, 27, 108], ⟨areaIndex (4, 5, 8), true, ((mkRat (229609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 107, 99, 2, 106, 104, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (192351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 24, 113, 3, 8, 114], ⟨areaIndex (3, 4, 6), true, ((mkRat (33989) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 29, 118, 119, 105, 27, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (125759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [53, 117, 17, 2, 4, 118], ⟨areaIndex (0, 5, 7), true, ((mkRat (67169) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [58, 96, 18, 113, 17, 109, 47], ⟨areaIndex (5, 6, 9), true, ((mkRat (29429) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [60, 121, 17, 13, 53, 104], ⟨areaIndex (1, 5, 9), false, ((mkRat (46463) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [63, 122, 32, 30, 21, 107, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (17317) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [101, 116, 37, 122, 8, 99], ⟨areaIndex (0, 3, 6), true, ((mkRat (90211) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [66, 48, 42, 109, 114, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (52011) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [120, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (415609) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [121, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (378351) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [37, 24, 127], ⟨areaIndex (1, 3, 5), true, ((mkRat (40567) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 42, 123], ⟨areaIndex (3, 4, 8), true, ((mkRat (311759) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [37, 40, 125], ⟨areaIndex (3, 5, 9), true, ((mkRat (75929) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [114, 99, 132, 8, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (391139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [114, 128, 24, 8, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (136009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 114, 86, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (150447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [136, 99, 37, 8, 101], ⟨areaIndex (0, 3, 6), true, ((mkRat (4511) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 129, 8, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (2303) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [134, 29, 137, 47, 126], ⟨areaIndex (3, 7, 9), true, ((mkRat (113631) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [135, 18, 37, 14, 136, 124, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (152223) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 132, 54, 62, 63, 51, 56], ⟨areaIndex (1, 2, 5), true, ((mkRat (93281) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [36, 2, 131, 132, 86, 26, 56], ⟨areaIndex (1, 5, 9), true, ((mkRat (44027) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [99, 49, 16, 140, 11, 47, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (16367) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [143, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (90527) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 132, 99, 2, 130, 27, 133], ⟨areaIndex (4, 5, 8), true, ((mkRat (1867) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 132, 99, 2, 131, 129, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (99871) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 24, 138, 3, 8, 139], ⟨areaIndex (3, 4, 6), true, ((mkRat (136129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 29, 144, 145, 130, 27, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (126681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [53, 143, 17, 2, 4, 144], ⟨areaIndex (0, 5, 7), true, ((mkRat (3359) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [58, 96, 18, 138, 17, 134, 47], ⟨areaIndex (5, 6, 9), true, ((mkRat (118027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [60, 147, 17, 13, 53, 129], ⟨areaIndex (1, 5, 9), false, ((mkRat (371647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [63, 148, 32, 30, 142, 132, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (13887) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [101, 141, 37, 148, 8, 99], ⟨areaIndex (0, 3, 6), true, ((mkRat (180481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [66, 48, 42, 134, 139, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (26023) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [146, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (671) 1600))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [147, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (192871) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [37, 24, 153], ⟨areaIndex (1, 3, 5), true, ((mkRat (32487) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 42, 149], ⟨areaIndex (3, 4, 8), true, ((mkRat (312681) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [37, 40, 151], ⟨areaIndex (3, 5, 9), true, ((mkRat (304027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [139, 99, 158, 8, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (9791) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [139, 154, 24, 8, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (68069) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 139, 86, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (30143) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [162, 99, 37, 8, 101], ⟨areaIndex (0, 3, 6), true, ((mkRat (45121) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 155, 8, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (92177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [160, 29, 163, 47, 152], ⟨areaIndex (3, 7, 9), true, ((mkRat (113793) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [161, 18, 37, 14, 162, 150, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (38077) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 158, 54, 62, 63, 51, 56], ⟨areaIndex (1, 2, 5), true, ((mkRat (46749) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [36, 2, 157, 158, 86, 26, 56], ⟨areaIndex (1, 5, 9), true, ((mkRat (89333) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [99, 49, 16, 166, 11, 47, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (32739) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [169, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (182333) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 158, 99, 2, 156, 27, 159], ⟨areaIndex (4, 5, 8), true, ((mkRat (117483) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 158, 99, 2, 157, 155, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (101281) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 24, 164, 3, 8, 165], ⟨areaIndex (3, 4, 6), true, ((mkRat (68081) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 29, 170, 171, 156, 27, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (63537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [53, 169, 17, 2, 4, 170], ⟨areaIndex (0, 5, 7), true, ((mkRat (134363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [58, 96, 18, 164, 17, 160, 47], ⟨areaIndex (5, 6, 9), true, ((mkRat (7379) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [60, 173, 17, 13, 53, 155], ⟨areaIndex (1, 5, 9), false, ((mkRat (92909) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [63, 174, 32, 30, 168, 158, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (138999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [101, 167, 37, 174, 8, 99], ⟨areaIndex (0, 3, 6), true, ((mkRat (45123) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [66, 48, 42, 160, 165, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (52053) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [172, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (210483) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [173, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (194281) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [37, 24, 179], ⟨areaIndex (1, 3, 5), true, ((mkRat (324999) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 42, 175], ⟨areaIndex (3, 4, 8), true, ((mkRat (156537) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [37, 40, 177], ⟨areaIndex (3, 5, 9), true, ((mkRat (4751) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [165, 99, 184, 8, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (195903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [165, 180, 24, 8, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (136163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 165, 86, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (150767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [188, 99, 37, 8, 101], ⟨areaIndex (0, 3, 6), true, ((mkRat (180493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 181, 8, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (184377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [186, 29, 189, 47, 178], ⟨areaIndex (3, 7, 9), true, ((mkRat (113819) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [187, 18, 37, 14, 188, 176, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (152333) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 184, 54, 62, 63, 51, 56], ⟨areaIndex (1, 2, 5), true, ((mkRat (93581) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [36, 2, 183, 184, 86, 26, 56], ⟨areaIndex (1, 5, 9), true, ((mkRat (44911) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [99, 49, 16, 192, 11, 47, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (130959) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [195, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (91411) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 184, 99, 2, 182, 27, 185], ⟨areaIndex (4, 5, 8), true, ((mkRat (117817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 184, 99, 2, 183, 181, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (203637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 24, 190, 3, 8, 191], ⟨areaIndex (3, 4, 6), true, ((mkRat (17021) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 29, 196, 197, 182, 27, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (3181) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, false⟩, [53, 195, 17, 2, 4, 196], ⟨areaIndex (0, 5, 7), true, ((mkRat (33591) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [58, 96, 18, 190, 17, 186, 47], ⟨areaIndex (5, 6, 9), true, ((mkRat (118069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [63, 200, 32, 30, 194, 184, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (139049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [101, 193, 37, 200, 8, 99], ⟨areaIndex (0, 3, 6), true, ((mkRat (90247) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [66, 48, 42, 186, 191, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (104109) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [198, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (210817) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [199, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (389637) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [37, 24, 204], ⟨areaIndex (1, 3, 5), true, ((mkRat (325049) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 42, 201], ⟨areaIndex (3, 4, 8), true, ((mkRat (7831) 25000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [37, 40, 203], ⟨areaIndex (3, 5, 9), true, ((mkRat (304069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [191, 99, 209, 8, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (78373) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 206, 8, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (92191) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [212, 18, 37, 14, 200, 202, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (152341) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 209, 54, 62, 63, 51, 56], ⟨areaIndex (1, 2, 5), true, ((mkRat (93613) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [36, 2, 208, 209, 86, 26, 56], ⟨areaIndex (1, 5, 9), true, ((mkRat (180017) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [216, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (366017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 209, 99, 2, 207, 27, 210], ⟨areaIndex (4, 5, 8), true, ((mkRat (117957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 209, 99, 2, 208, 206, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (102023) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 24, 205, 3, 8, 213], ⟨areaIndex (3, 4, 6), true, ((mkRat (136169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 29, 196, 217, 207, 27, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (12731) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 9, false⟩, [60, 219, 17, 13, 53, 206], ⟨areaIndex (1, 5, 9), false, ((mkRat (371633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [63, 220, 32, 30, 215, 209, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (34767) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [101, 214, 37, 220, 8, 99], ⟨areaIndex (0, 3, 6), true, ((mkRat (36099) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [66, 48, 42, 211, 213, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (10411) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [218, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (210957) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [219, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (195023) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [37, 24, 223], ⟨areaIndex (1, 3, 5), true, ((mkRat (81267) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 42, 221], ⟨areaIndex (3, 4, 8), true, ((mkRat (31331) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [213, 224, 24, 8, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (13617) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 213, 86, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (7539) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [211, 29, 231, 47, 222], ⟨areaIndex (3, 7, 9), true, ((mkRat (3557) 31250))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 228, 54, 62, 63, 51, 56], ⟨areaIndex (1, 2, 5), true, ((mkRat (46813) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [36, 2, 227, 228, 86, 26, 56], ⟨areaIndex (1, 5, 9), true, ((mkRat (180159) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [99, 49, 16, 232, 11, 47, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (1637) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [234, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (366159) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [30, 32, 230], ⟨areaIndex (2, 3, 4), true, ((mkRat (32217) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 228, 99, 2, 226, 27, 229], ⟨areaIndex (4, 5, 8), true, ((mkRat (23603) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 228, 99, 2, 227, 225, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (102101) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 29, 235, 236, 226, 27, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (127339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [63, 230, 32, 30, 233, 228, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (5563) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [238, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (42203) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [239, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (195101) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [37, 24, 241], ⟨areaIndex (1, 3, 5), true, ((mkRat (13003) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 42, 240], ⟨areaIndex (3, 4, 8), true, ((mkRat (313339) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 244, 54, 62, 63, 51, 56], ⟨areaIndex (1, 2, 5), true, ((mkRat (9363) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [36, 2, 243, 244, 86, 26, 56], ⟨areaIndex (1, 5, 9), true, ((mkRat (180213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [247, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (366213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 244, 99, 2, 242, 27, 245], ⟨areaIndex (4, 5, 8), true, ((mkRat (118039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 244, 99, 2, 243, 225, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (102131) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 29, 235, 248, 242, 27, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (127351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [63, 230, 32, 30, 246, 244, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (69539) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [249, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (211039) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [250, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (195131) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [37, 24, 252], ⟨areaIndex (1, 3, 5), true, ((mkRat (162539) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 42, 251], ⟨areaIndex (3, 4, 8), true, ((mkRat (313351) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 255, 54, 62, 63, 51, 56], ⟨areaIndex (1, 2, 5), true, ((mkRat (1463) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 255, 99, 2, 253, 27, 256], ⟨areaIndex (4, 5, 8), true, ((mkRat (118049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 255, 99, 2, 254, 225, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (51071) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [63, 230, 32, 30, 257, 255, 26], ⟨areaIndex (1, 5, 6), true, ((mkRat (139079) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [258, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (211049) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [259, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (97571) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [37, 24, 260], ⟨areaIndex (1, 3, 5), true, ((mkRat (325079) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 261 (0, 4, 8) false, [((mkRat (-211049) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 237 (2, 3, 4) true, [((mkRat (67783) 100000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 37 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 24 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 32 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 33 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 262 (0, 4, 9) false, [((mkRat (-97571) 250000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 263 (1, 3, 5) false, [((mkRat (-325079) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 41 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 36 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 17 (0, 5, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 38 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 27 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 13 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 29 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩],
    [⟨0, 10, true, ((mkRat (518091) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (826373) 1000000))⟩,
    ⟨2, 7, true, ((mkRat (128003) 500000))⟩,
    ⟨3, 7, false, ((mkRat (94047) 200000))⟩,
    ⟨4, 6, true, ((mkRat (481101) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (758047) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (450001) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (484009) 1000000))⟩,
    ⟨8, 2, true, ((mkRat (112539) 1000000))⟩,
    ⟨9, 10, false, ((mkRat (109851) 125000))⟩,
    ⟨10, 13, true, ((mkRat (57211) 100000))⟩,
    ⟨2, 7, true, ((mkRat (256301) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (251513) 1000000))⟩,
    ⟨3, 7, false, ((mkRat (468207) 1000000))⟩,
    ⟨4, 6, true, ((mkRat (482187) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (189481) 250000))⟩,
    ⟨6, 12, true, ((mkRat (225007) 500000))⟩,
    ⟨12, 4, false, ((mkRat (24877) 125000))⟩,
    ⟨12, 11, true, ((mkRat (114953) 125000))⟩,
    ⟨0, 10, true, ((mkRat (518109) 1000000))⟩,
    ⟨13, 0, false, ((mkRat (111343) 125000))⟩,
    ⟨2, 7, true, ((mkRat (256327) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (59629) 500000))⟩,
    ⟨11, 5, true, ((mkRat (251523) 1000000))⟩,
    ⟨3, 7, false, ((mkRat (467447) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (99109) 125000))⟩,
    ⟨4, 6, true, ((mkRat (241297) 500000))⟩,
    ⟨5, 6, false, ((mkRat (189471) 250000))⟩,
    ⟨7, 5, false, ((mkRat (241987) 500000))⟩,
    ⟨12, 2, false, ((mkRat (205727) 1000000))⟩,
    ⟨12, 11, true, ((mkRat (183927) 200000))⟩],
    [((mkRat (347) 500), (mkRat (111343) 125000)), ((mkRat (1279841) 2000000), (mkRat (826373) 1000000)), ((mkRat (112539) 1000000), (mkRat (205727) 1000000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (59629) 500000), (mkRat (24877) 125000)), ((mkRat (251523) 1000000), (mkRat (241987) 500000)), ((mkRat (241297) 500000), (mkRat (189471) 250000)), ((mkRat (256327) 1000000), (mkRat (467447) 1000000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (518109) 1000000), (mkRat (109851) 125000)), ((mkRat (183927) 200000), 1), ((mkRat (225007) 500000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (99109) 125000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input : Box := [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (1279841) 2000000), (mkRat (206957) 250000)), ((mkRat (28083) 250000), (mkRat (102873) 500000)), ((mkRat (104391) 1000000), (mkRat (143041) 500000)), ((mkRat (119247) 1000000), (mkRat (199183) 1000000)), ((mkRat (251489) 1000000), (mkRat (121753) 250000)), ((mkRat (194057) 500000), (mkRat (190491) 250000)), ((mkRat (25553) 100000), (mkRat (265953) 500000)), ((mkRat (6721) 8000), 1), ((mkRat (10173) 20000), (mkRat (219979) 250000)), ((mkRat (103253) 200000), (mkRat (878843) 1000000)), ((mkRat (229859) 250000), 1), ((mkRat (448293) 1000000), (mkRat (1282017) 2000000)), ((mkRat (28599) 50000), (mkRat (792907) 1000000))]

def bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts0
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData1 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts1
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts1 bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData2 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts2
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts2 bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData3 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts3
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts3 bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData4 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts4
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts4 bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData5 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmmLHStage0.signs = some bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmLHStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage0Signs4_checked (bittt_node_rmmppppmmmmpppmmmmmmLHStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.seeds (64,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds_checked : bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds0_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds1_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds2_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds3_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds4_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds5_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds6_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds7_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds8_checked]

def bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (1279841) 2000000))⟩,
    ⟨26, true, ((mkRat (32703777073) 200000000000))⟩,
    ⟨29, true, ((mkRat (36602172759) 100000000000))⟩,
    ⟨34, true, ((mkRat (235284943207) 250000000000))⟩,
    ⟨36, true, ((mkRat (12344869357) 125000000000))⟩,
    ⟨38, true, ((mkRat (369308784061) 500000000000))⟩,
    ⟨39, true, ((mkRat (440095065159) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (13030736771) 80000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (180735862339) 1000000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (76463499337) 200000000000))⟩,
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
    ⟨345, true, ((mkRat (93823211159) 250000000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (4048338843) 40000000000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (35631) 40000))⟩,
    ⟨17, false, ((mkRat (35631) 40000))⟩,
    ⟨19, false, ((mkRat (45679547727) 80000000000))⟩,
    ⟨28, false, ((mkRat (206957) 250000))⟩,
    ⟨34, false, ((mkRat (247068387547) 250000000000))⟩,
    ⟨35, false, ((mkRat (118404186499) 250000000000))⟩,
    ⟨37, false, ((mkRat (1571086157) 2000000000))⟩,
    ⟨38, false, ((mkRat (47100346001) 50000000000))⟩,
    ⟨49, false, ((mkRat (29064946791) 50000000000))⟩,
    ⟨135, false, ((mkRat (557598346837) 1000000000000))⟩,
    ⟨138, false, ((mkRat (204298712531) 250000000000))⟩,
    ⟨234, false, ((mkRat (470262552507) 1000000000000))⟩,
    ⟨345, false, ((mkRat (341234783439) 500000000000))⟩,
    ⟨357, false, ((mkRat (21126622211) 31250000000))⟩,
    ⟨358, false, ((mkRat (152991281871) 200000000000))⟩,
    ⟨359, false, ((mkRat (1098924585619) 2000000000000))⟩,
    ⟨159, false, ((mkRat (76999) 200000))⟩,
    ⟨49, true, ((mkRat (35901) 125000))⟩,
    ⟨156, false, ((mkRat (371599) 1000000))⟩,
    ⟨57, true, ((mkRat (128181) 1000000))⟩,
    ⟨25, true, ((mkRat (160937) 1000000))⟩,
    ⟨48, true, ((mkRat (329839) 1000000))⟩,
    ⟨35, true, ((mkRat (110489) 500000))⟩,
    ⟨346, true, ((mkRat (14787) 125000))⟩,
    ⟨139, true, ((mkRat (2278) 15625))⟩,
    ⟨36, true, ((mkRat (20819) 125000))⟩,
    ⟨458, true, ((mkRat (209967) 1000000))⟩,
    ⟨367, true, ((mkRat (931) 10000))⟩,
    ⟨379, true, ((mkRat (102613) 1000000))⟩,
    ⟨158, true, ((mkRat (97201) 500000))⟩,
    ⟨68, true, ((mkRat (44249) 250000))⟩,
    ⟨156, true, ((mkRat (2037) 15625))⟩,
    ⟨456, true, ((mkRat (29179) 200000))⟩,
    ⟨159, true, ((mkRat (131247) 1000000))⟩,
    ⟨16, true, ((mkRat (321487) 1000000))⟩,
    ⟨459, true, ((mkRat (66427) 500000))⟩,
    ⟨79, true, ((mkRat (64569) 500000))⟩,
    ⟨19, true, ((mkRat (317247) 1000000))⟩,
    ⟨39, true, ((mkRat (11321) 25000))⟩,
    ⟨37, true, ((mkRat (88163) 250000))⟩,
    ⟨48, true, ((mkRat (395967) 1000000))⟩,
    ⟨49, true, ((mkRat (159427) 500000))⟩,
    ⟨135, true, ((mkRat (19773) 62500))⟩,
    ⟨159, true, ((mkRat (146443) 1000000))⟩,
    ⟨458, true, ((mkRat (11001) 50000))⟩,
    ⟨459, true, ((mkRat (86607) 500000))⟩,
    ⟨346, true, ((mkRat (132051) 1000000))⟩,
    ⟨489, true, ((mkRat (12463) 100000))⟩,
    ⟨57, true, ((mkRat (134067) 1000000))⟩,
    ⟨367, true, ((mkRat (122169) 1000000))⟩,
    ⟨569, true, ((mkRat (5751) 50000))⟩,
    ⟨149, true, ((mkRat (101661) 1000000))⟩,
    ⟨35, true, ((mkRat (223017) 1000000))⟩,
    ⟨159, false, ((mkRat (93007) 250000))⟩,
    ⟨345, false, ((mkRat (328587) 500000))⟩,
    ⟨156, true, ((mkRat (137173) 1000000))⟩,
    ⟨26, true, ((mkRat (11503) 62500))⟩,
    ⟨36, true, ((mkRat (177997) 1000000))⟩,
    ⟨149, true, ((mkRat (51833) 500000))⟩,
    ⟨48, true, ((mkRat (20301) 50000))⟩,
    ⟨49, true, ((mkRat (179607) 500000))⟩,
    ⟨135, true, ((mkRat (323173) 1000000))⟩,
    ⟨348, true, ((mkRat (31063) 100000))⟩,
    ⟨359, true, ((mkRat (15051) 50000))⟩,
    ⟨345, true, ((mkRat (193347) 500000))⟩,
    ⟨346, true, ((mkRat (134373) 1000000))⟩,
    ⟨139, true, ((mkRat (148123) 1000000))⟩,
    ⟨36, true, ((mkRat (35757) 200000))⟩,
    ⟨134, true, ((mkRat (45679) 250000))⟩,
    ⟨379, true, ((mkRat (112277) 1000000))⟩,
    ⟨68, true, ((mkRat (36409) 200000))⟩,
    ⟨456, true, ((mkRat (1207) 8000))⟩,
    ⟨159, true, ((mkRat (168831) 1000000))⟩,
    ⟨16, true, ((mkRat (81431) 250000))⟩,
    ⟨79, true, ((mkRat (130561) 1000000))⟩,
    ⟨19, true, ((mkRat (354831) 1000000))⟩,
    ⟨37, true, ((mkRat (196977) 500000))⟩,
    ⟨78, true, ((mkRat (316561) 1000000))⟩,
    ⟨458, true, ((mkRat (57321) 250000))⟩,
    ⟨459, true, ((mkRat (48063) 250000))⟩,
    ⟨346, true, ((mkRat (13493) 100000))⟩,
    ⟨489, true, ((mkRat (1571) 12500))⟩,
    ⟨57, true, ((mkRat (134299) 1000000))⟩,
    ⟨367, true, ((mkRat (126809) 1000000))⟩,
    ⟨569, true, ((mkRat (117627) 1000000))⟩,
    ⟨159, false, ((mkRat (371707) 1000000))⟩,
    ⟨156, true, ((mkRat (138519) 1000000))⟩,
    ⟨26, true, ((mkRat (92173) 500000))⟩,
    ⟨36, true, ((mkRat (89487) 500000))⟩,
    ⟨678, true, ((mkRat (131189) 1000000))⟩,
    ⟨149, true, ((mkRat (103907) 1000000))⟩,
    ⟨48, true, ((mkRat (103821) 250000))⟩,
    ⟨49, true, ((mkRat (94563) 250000))⟩,
    ⟨135, true, ((mkRat (324519) 1000000))⟩,
    ⟨348, true, ((mkRat (974) 3125))⟩,
    ⟨359, true, ((mkRat (303627) 1000000))⟩,
    ⟨345, true, ((mkRat (97153) 250000))⟩,
    ⟨346, true, ((mkRat (134969) 1000000))⟩,
    ⟨139, true, ((mkRat (14903) 100000))⟩,
    ⟨36, true, ((mkRat (44747) 250000))⟩,
    ⟨134, true, ((mkRat (183107) 1000000))⟩,
    ⟨379, true, ((mkRat (113253) 1000000))⟩,
    ⟨456, true, ((mkRat (37811) 250000))⟩,
    ⟨159, true, ((mkRat (175571) 1000000))⟩,
    ⟨16, true, ((mkRat (162897) 500000))⟩,
    ⟨68, true, ((mkRat (182293) 1000000))⟩,
    ⟨79, true, ((mkRat (3267) 25000))⟩,
    ⟨19, true, ((mkRat (361571) 1000000))⟩,
    ⟨37, true, ((mkRat (398797) 1000000))⟩,
    ⟨78, true, ((mkRat (7917) 25000))⟩,
    ⟨458, true, ((mkRat (116621) 500000))⟩,
    ⟨459, true, ((mkRat (199651) 1000000))⟩,
    ⟨346, true, ((mkRat (2701) 20000))⟩,
    ⟨489, true, ((mkRat (126647) 1000000))⟩,
    ⟨57, true, ((mkRat (67159) 500000))⟩,
    ⟨367, true, ((mkRat (127353) 1000000))⟩,
    ⟨569, true, ((mkRat (7371) 62500))⟩,
    ⟨159, false, ((mkRat (92917) 250000))⟩,
    ⟨156, true, ((mkRat (27757) 200000))⟩,
    ⟨26, true, ((mkRat (92179) 500000))⟩,
    ⟨36, true, ((mkRat (35803) 200000))⟩,
    ⟨678, true, ((mkRat (131223) 1000000))⟩,
    ⟨149, true, ((mkRat (51977) 500000))⟩,
    ⟨48, true, ((mkRat (209621) 500000))⟩,
    ⟨49, true, ((mkRat (385651) 1000000))⟩,
    ⟨135, true, ((mkRat (64957) 200000))⟩,
    ⟨348, true, ((mkRat (312647) 1000000))⟩,
    ⟨359, true, ((mkRat (4749) 15625))⟩,
    ⟨345, true, ((mkRat (388991) 1000000))⟩,
    ⟨346, true, ((mkRat (8441) 62500))⟩,
    ⟨139, true, ((mkRat (149209) 1000000))⟩,
    ⟨36, true, ((mkRat (179017) 1000000))⟩,
    ⟨134, true, ((mkRat (183183) 1000000))⟩,
    ⟨379, true, ((mkRat (113387) 1000000))⟩,
    ⟨456, true, ((mkRat (151307) 1000000))⟩,
    ⟨159, true, ((mkRat (35621) 200000))⟩,
    ⟨16, true, ((mkRat (81451) 250000))⟩,
    ⟨68, true, ((mkRat (2279) 12500))⟩,
    ⟨79, true, ((mkRat (16337) 125000))⟩,
    ⟨19, true, ((mkRat (72821) 200000))⟩,
    ⟨37, true, ((mkRat (39937) 100000))⟩,
    ⟨78, true, ((mkRat (39587) 125000))⟩,
    ⟨458, true, ((mkRat (117441) 500000))⟩,
    ⟨459, true, ((mkRat (40489) 200000))⟩,
    ⟨346, true, ((mkRat (4221) 31250))⟩,
    ⟨489, true, ((mkRat (6353) 50000))⟩,
    ⟨57, true, ((mkRat (134321) 1000000))⟩,
    ⟨367, true, ((mkRat (63709) 500000))⟩,
    ⟨569, true, ((mkRat (29493) 250000))⟩,
    ⟨159, false, ((mkRat (371661) 1000000))⟩,
    ⟨156, true, ((mkRat (69419) 500000))⟩,
    ⟨26, true, ((mkRat (4609) 25000))⟩,
    ⟨36, true, ((mkRat (179023) 1000000))⟩,
    ⟨678, true, ((mkRat (131229) 1000000))⟩,
    ⟨149, true, ((mkRat (25991) 250000))⟩,
    ⟨37, true, ((mkRat (399441) 1000000))⟩,
    ⟨48, true, ((mkRat (210441) 500000))⟩,
    ⟨49, true, ((mkRat (77689) 200000))⟩,
    ⟨135, true, ((mkRat (162419) 500000))⟩,
    ⟨348, true, ((mkRat (15653) 50000))⟩,
    ⟨359, true, ((mkRat (75993) 250000))⟩,
    ⟨345, true, ((mkRat (194533) 500000))⟩,
    ⟨346, true, ((mkRat (135073) 1000000))⟩,
    ⟨139, true, ((mkRat (37311) 250000))⟩,
    ⟨134, true, ((mkRat (183199) 1000000))⟩,
    ⟨379, true, ((mkRat (113407) 1000000))⟩,
    ⟨456, true, ((mkRat (151319) 1000000))⟩,
    ⟨159, true, ((mkRat (44761) 250000))⟩,
    ⟨16, true, ((mkRat (162903) 500000))⟩,
    ⟨68, true, ((mkRat (45581) 250000))⟩,
    ⟨79, true, ((mkRat (65349) 500000))⟩,
    ⟨19, true, ((mkRat (91261) 250000))⟩,
    ⟨458, true, ((mkRat (235543) 1000000))⟩,
    ⟨459, true, ((mkRat (50871) 250000))⟩,
    ⟨346, true, ((mkRat (33769) 250000))⟩,
    ⟨489, true, ((mkRat (1988) 15625))⟩,
    ⟨367, true, ((mkRat (63713) 500000))⟩,
    ⟨569, true, ((mkRat (14747) 125000))⟩,
    ⟨159, false, ((mkRat (371659) 1000000))⟩,
    ⟨156, true, ((mkRat (4339) 31250))⟩,
    ⟨36, true, ((mkRat (11189) 62500))⟩,
    ⟨149, true, ((mkRat (20793) 200000))⟩,
    ⟨48, true, ((mkRat (421543) 1000000))⟩,
    ⟨49, true, ((mkRat (97371) 250000))⟩,
    ⟨135, true, ((mkRat (20303) 62500))⟩,
    ⟨348, true, ((mkRat (19577) 62500))⟩,
    ⟨359, true, ((mkRat (37997) 125000))⟩,
    ⟨139, true, ((mkRat (37313) 250000))⟩,
    ⟨134, true, ((mkRat (183201) 1000000))⟩,
    ⟨379, true, ((mkRat (11341) 100000))⟩,
    ⟨159, true, ((mkRat (179389) 1000000))⟩,
    ⟨79, true, ((mkRat (130699) 1000000))⟩,
    ⟨19, true, ((mkRat (365389) 1000000))⟩,
    ⟨458, true, ((mkRat (117903) 500000))⟩,
    ⟨459, true, ((mkRat (203867) 1000000))⟩,
    ⟨346, true, ((mkRat (135077) 1000000))⟩,
    ⟨489, true, ((mkRat (127301) 1000000))⟩,
    ⟨156, true, ((mkRat (2777) 20000))⟩,
    ⟨149, true, ((mkRat (51983) 500000))⟩,
    ⟨48, true, ((mkRat (210903) 500000))⟩,
    ⟨49, true, ((mkRat (389867) 1000000))⟩,
    ⟨135, true, ((mkRat (6497) 20000))⟩,
    ⟨234, true, ((mkRat (321077) 1000000))⟩,
    ⟨348, true, ((mkRat (313301) 1000000))⟩,
    ⟨159, true, ((mkRat (44879) 250000))⟩,
    ⟨19, true, ((mkRat (91379) 250000))⟩,
    ⟨458, true, ((mkRat (235909) 1000000))⟩,
    ⟨459, true, ((mkRat (204007) 1000000))⟩,
    ⟨489, true, ((mkRat (3979) 31250))⟩,
    ⟨156, true, ((mkRat (138851) 1000000))⟩,
    ⟨48, true, ((mkRat (421909) 1000000))⟩,
    ⟨49, true, ((mkRat (390007) 1000000))⟩,
    ⟨135, true, ((mkRat (324851) 1000000))⟩,
    ⟨348, true, ((mkRat (19583) 62500))⟩,
    ⟨159, true, ((mkRat (89781) 500000))⟩,
    ⟨19, true, ((mkRat (182781) 500000))⟩,
    ⟨458, true, ((mkRat (4719) 20000))⟩,
    ⟨459, true, ((mkRat (204059) 1000000))⟩,
    ⟨489, true, ((mkRat (127339) 1000000))⟩,
    ⟨48, true, ((mkRat (8439) 20000))⟩,
    ⟨49, true, ((mkRat (390059) 1000000))⟩,
    ⟨348, true, ((mkRat (313339) 1000000))⟩,
    ⟨458, true, ((mkRat (117983) 500000))⟩,
    ⟨459, true, ((mkRat (102039) 500000))⟩,
    ⟨48, true, ((mkRat (210983) 500000))⟩,
    ⟨49, true, ((mkRat (195039) 500000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records_eq : bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records = bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area0_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area1_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area2_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area3_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area4_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area5_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area6_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area7_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area8_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area9_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area10_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area11_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area12_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area13_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area14_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area15_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area16_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area17_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records (204,6) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 6)] bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmmLHStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area0_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area1_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area2_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area3_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area4_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area5_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area6_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area7_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area8_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area9_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area10_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area11_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area12_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area13_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area14_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area15_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area16_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area17_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.factors (8,6)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Factors_checked : bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Factors0_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage0Factors1_checked]

def bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (1279841) 2000000), (mkRat (827749) 1000000)), ((mkRat (56171) 500000), (mkRat (102873) 500000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (119247) 1000000), (mkRat (199183) 1000000)), ((mkRat (251489) 1000000), (mkRat (121753) 250000)), ((mkRat (194057) 500000), (mkRat (190491) 250000)), ((mkRat (25553) 100000), (mkRat (265953) 500000)), ((mkRat (6721) 8000), 1), ((mkRat (10173) 20000), (mkRat (219979) 250000)), ((mkRat (258973) 500000), (mkRat (878843) 1000000)), ((mkRat (229859) 250000), 1), ((mkRat (448293) 1000000), (mkRat (1282017) 2000000)), ((mkRat (28599) 50000), (mkRat (792907) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutData1 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (1279841) 2000000), (mkRat (827749) 1000000)), ((mkRat (56171) 500000), (mkRat (102873) 500000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (119247) 1000000), (mkRat (199183) 1000000)), ((mkRat (251489) 1000000), (mkRat (121753) 250000)), ((mkRat (17923) 40000), (mkRat (761927) 1000000)), ((mkRat (25553) 100000), (mkRat (265953) 500000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (258973) 500000), (mkRat (878843) 1000000)), ((mkRat (229859) 250000), 1), ((mkRat (448293) 1000000), (mkRat (1282017) 2000000)), ((mkRat (71499) 125000), (mkRat (792907) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutBox1 bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutData2 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (1279841) 2000000), (mkRat (827749) 1000000)), ((mkRat (3511) 31250), (mkRat (102873) 500000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (119247) 1000000), (mkRat (199183) 1000000)), ((mkRat (251489) 1000000), (mkRat (484237) 1000000)), ((mkRat (17923) 40000), (mkRat (761927) 1000000)), ((mkRat (255553) 1000000), (mkRat (265953) 500000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (517957) 1000000), (mkRat (878843) 1000000)), ((mkRat (229859) 250000), 1), ((mkRat (89959) 200000), (mkRat (1282017) 2000000)), ((mkRat (71499) 125000), (mkRat (792907) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutBox2 bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutData3 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (1279841) 2000000), (mkRat (827749) 1000000)), ((mkRat (3511) 31250), (mkRat (102873) 500000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (119247) 1000000), (mkRat (3112) 15625)), ((mkRat (251489) 1000000), (mkRat (484237) 1000000)), ((mkRat (470071) 1000000), (mkRat (189957) 250000)), ((mkRat (255553) 1000000), (mkRat (490831) 1000000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (517957) 1000000), (mkRat (878843) 1000000)), ((mkRat (229859) 250000), 1), ((mkRat (89959) 200000), (mkRat (1282017) 2000000)), ((mkRat (71499) 125000), (mkRat (792891) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutBox3 bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutData4 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (1279841) 2000000), (mkRat (827749) 1000000)), ((mkRat (3511) 31250), (mkRat (102873) 500000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (119247) 1000000), (mkRat (3112) 15625)), ((mkRat (251489) 1000000), (mkRat (484237) 1000000)), ((mkRat (478141) 1000000), (mkRat (379529) 500000)), ((mkRat (63971) 250000), (mkRat (475763) 1000000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (517957) 1000000), (mkRat (878843) 1000000)), ((mkRat (919453) 1000000), 1), ((mkRat (89959) 200000), (mkRat (1282017) 2000000)), ((mkRat (71499) 125000), (mkRat (792891) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutBox4 bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutData5 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutBox5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutData5))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmmmmLHStage0CutBox5 = bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input updates = some bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage0Cut4_checked (bittt_node_rmmppppmmmmpppmmmmmmLHStage0Cut5_checked))))))

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input bittt_node_rmmppppmmmmpppmmmmmmLHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmLHStage0Factors_checked bittt_node_rmmppppmmmmpppmmmmmmLHStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage0_checked : bittt_node_rmmppppmmmmpppmmmmmmLHStage0.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage0Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmLHStage0Signs_checked bittt_node_rmmppppmmmmpppmmmmmmLHStage0Area_checked (bittt_node_rmmppppmmmmpppmmmmmmLHStage0Records_eq ▸ bittt_node_rmmppppmmmmpppmmmmmmLHStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input : Box := [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (1279841) 2000000), (mkRat (827749) 1000000)), ((mkRat (3511) 31250), (mkRat (102873) 500000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (119247) 1000000), (mkRat (3112) 15625)), ((mkRat (251489) 1000000), (mkRat (484237) 1000000)), ((mkRat (478141) 1000000), (mkRat (379529) 500000)), ((mkRat (63971) 250000), (mkRat (475763) 1000000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (517957) 1000000), (mkRat (878843) 1000000)), ((mkRat (919453) 1000000), 1), ((mkRat (89959) 200000), (mkRat (1282017) 2000000)), ((mkRat (71499) 125000), (mkRat (792891) 1000000))]

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts0
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts0 bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData1 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts1
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts1 bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData2 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts2
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts2 bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData3 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts3
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts3 bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData4 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts4
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts4 bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData5 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts0 bittt_node_rmmppppmmmmpppmmmmmmLHStage1.signs = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmLHStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage1Signs4_checked (bittt_node_rmmppppmmmmpppmmmmmmLHStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.seeds (64,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds_checked : bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds0_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds1_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds2_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds3_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds4_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds5_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds6_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds7_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds8_checked]

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (165914927) 500000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (1279841) 2000000))⟩,
    ⟨26, true, ((mkRat (81872708611) 500000000000))⟩,
    ⟨34, true, ((mkRat (47320878461) 50000000000))⟩,
    ⟨36, true, ((mkRat (24927713183) 250000000000))⟩,
    ⟨37, true, ((mkRat (417801) 1000000))⟩,
    ⟨38, true, ((mkRat (369317284061) 500000000000))⟩,
    ⟨39, true, ((mkRat (440107065159) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (180744082687) 1000000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (383493565753) 1000000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (377797832791) 1000000000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (110355372053) 1000000000000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (35631) 40000))⟩,
    ⟨15, false, ((mkRat (13860459) 78125000))⟩,
    ⟨17, false, ((mkRat (35631) 40000))⟩,
    ⟨19, false, ((mkRat (45679547727) 80000000000))⟩,
    ⟨23, false, ((mkRat (85153022877) 500000000000))⟩,
    ⟨28, false, ((mkRat (827749) 1000000))⟩,
    ⟨34, false, ((mkRat (30883441067) 31250000000))⟩,
    ⟨35, false, ((mkRat (14713730033) 31250000000))⟩,
    ⟨37, false, ((mkRat (2446840019) 3125000000))⟩,
    ⟨38, false, ((mkRat (29431452973) 31250000000))⟩,
    ⟨49, false, ((mkRat (72661352403) 125000000000))⟩,
    ⟨138, false, ((mkRat (51073579579) 62500000000))⟩,
    ⟨145, false, ((mkRat (9412168889) 50000000000))⟩,
    ⟨234, false, ((mkRat (94052016711) 200000000000))⟩,
    ⟨345, false, ((mkRat (339448543927) 500000000000))⟩,
    ⟨357, false, ((mkRat (169008573923) 250000000000))⟩,
    ⟨358, false, ((mkRat (152988243487) 200000000000))⟩,
    ⟨359, false, ((mkRat (1098875531063) 2000000000000))⟩,
    ⟨159, false, ((mkRat (76999) 200000))⟩,
    ⟨49, true, ((mkRat (59271) 200000))⟩,
    ⟨57, true, ((mkRat (128181) 1000000))⟩,
    ⟨48, true, ((mkRat (33283) 100000))⟩,
    ⟨35, true, ((mkRat (55457) 250000))⟩,
    ⟨346, true, ((mkRat (119041) 1000000))⟩,
    ⟨139, true, ((mkRat (72899) 500000))⟩,
    ⟨36, true, ((mkRat (168543) 1000000))⟩,
    ⟨458, true, ((mkRat (211701) 1000000))⟩,
    ⟨379, true, ((mkRat (51307) 500000))⟩,
    ⟨158, true, ((mkRat (195357) 1000000))⟩,
    ⟨68, true, ((mkRat (177823) 1000000))⟩,
    ⟨156, true, ((mkRat (130793) 1000000))⟩,
    ⟨456, true, ((mkRat (146791) 1000000))⟩,
    ⟨159, true, ((mkRat (133831) 1000000))⟩,
    ⟨459, true, ((mkRat (66483) 500000))⟩,
    ⟨79, true, ((mkRat (64623) 500000))⟩,
    ⟨19, true, ((mkRat (319831) 1000000))⟩,
    ⟨39, true, ((mkRat (229063) 500000))⟩,
    ⟨48, true, ((mkRat (397701) 1000000))⟩,
    ⟨49, true, ((mkRat (159483) 500000))⟩,
    ⟨135, true, ((mkRat (316793) 1000000))⟩,
    ⟨159, true, ((mkRat (18331) 125000))⟩,
    ⟨458, true, ((mkRat (110391) 500000))⟩,
    ⟨459, true, ((mkRat (173361) 1000000))⟩,
    ⟨346, true, ((mkRat (133007) 1000000))⟩,
    ⟨489, true, ((mkRat (124811) 1000000))⟩,
    ⟨57, true, ((mkRat (26817) 200000))⟩,
    ⟨367, true, ((mkRat (32373) 250000))⟩,
    ⟨569, true, ((mkRat (28773) 250000))⟩,
    ⟨149, true, ((mkRat (3177) 31250))⟩,
    ⟨35, true, ((mkRat (224711) 1000000))⟩,
    ⟨159, false, ((mkRat (46503) 125000))⟩,
    ⟨345, false, ((mkRat (657167) 1000000))⟩,
    ⟨156, true, ((mkRat (137257) 1000000))⟩,
    ⟨36, true, ((mkRat (89707) 500000))⟩,
    ⟨149, true, ((mkRat (103667) 1000000))⟩,
    ⟨48, true, ((mkRat (203391) 500000))⟩,
    ⟨49, true, ((mkRat (359361) 1000000))⟩,
    ⟨135, true, ((mkRat (323257) 1000000))⟩,
    ⟨348, true, ((mkRat (310811) 1000000))⟩,
    ⟨359, true, ((mkRat (75273) 250000))⟩,
    ⟨345, true, ((mkRat (97261) 250000))⟩,
    ⟨346, true, ((mkRat (135213) 1000000))⟩,
    ⟨139, true, ((mkRat (74547) 500000))⟩,
    ⟨36, true, ((mkRat (22521) 125000))⟩,
    ⟨134, true, ((mkRat (91831) 500000))⟩,
    ⟨379, true, ((mkRat (112539) 1000000))⟩,
    ⟨456, true, ((mkRat (75897) 500000))⟩,
    ⟨159, true, ((mkRat (169407) 1000000))⟩,
    ⟨79, true, ((mkRat (130803) 1000000))⟩,
    ⟨19, true, ((mkRat (355407) 1000000))⟩,
    ⟨458, true, ((mkRat (229609) 1000000))⟩,
    ⟨459, true, ((mkRat (192351) 1000000))⟩,
    ⟨346, true, ((mkRat (33989) 250000))⟩,
    ⟨489, true, ((mkRat (125759) 1000000))⟩,
    ⟨57, true, ((mkRat (67169) 500000))⟩,
    ⟨569, true, ((mkRat (29429) 250000))⟩,
    ⟨159, false, ((mkRat (46463) 125000))⟩,
    ⟨156, true, ((mkRat (17317) 125000))⟩,
    ⟨36, true, ((mkRat (90211) 500000))⟩,
    ⟨149, true, ((mkRat (52011) 500000))⟩,
    ⟨48, true, ((mkRat (415609) 1000000))⟩,
    ⟨49, true, ((mkRat (378351) 1000000))⟩,
    ⟨135, true, ((mkRat (40567) 125000))⟩,
    ⟨348, true, ((mkRat (311759) 1000000))⟩,
    ⟨359, true, ((mkRat (75929) 250000))⟩,
    ⟨345, true, ((mkRat (391139) 1000000))⟩,
    ⟨346, true, ((mkRat (136009) 1000000))⟩,
    ⟨139, true, ((mkRat (150447) 1000000))⟩,
    ⟨36, true, ((mkRat (4511) 25000))⟩,
    ⟨134, true, ((mkRat (2303) 12500))⟩,
    ⟨379, true, ((mkRat (113631) 1000000))⟩,
    ⟨456, true, ((mkRat (152223) 1000000))⟩,
    ⟨125, true, ((mkRat (93281) 1000000))⟩,
    ⟨159, true, ((mkRat (44027) 250000))⟩,
    ⟨79, true, ((mkRat (16367) 125000))⟩,
    ⟨19, true, ((mkRat (90527) 250000))⟩,
    ⟨458, true, ((mkRat (1867) 8000))⟩,
    ⟨459, true, ((mkRat (99871) 500000))⟩,
    ⟨346, true, ((mkRat (136129) 1000000))⟩,
    ⟨489, true, ((mkRat (126681) 1000000))⟩,
    ⟨57, true, ((mkRat (3359) 25000))⟩,
    ⟨569, true, ((mkRat (118027) 1000000))⟩,
    ⟨159, false, ((mkRat (371647) 1000000))⟩,
    ⟨156, true, ((mkRat (13887) 100000))⟩,
    ⟨36, true, ((mkRat (180481) 1000000))⟩,
    ⟨149, true, ((mkRat (26023) 250000))⟩,
    ⟨48, true, ((mkRat (671) 1600))⟩,
    ⟨49, true, ((mkRat (192871) 500000))⟩,
    ⟨135, true, ((mkRat (32487) 100000))⟩,
    ⟨348, true, ((mkRat (312681) 1000000))⟩,
    ⟨359, true, ((mkRat (304027) 1000000))⟩,
    ⟨345, true, ((mkRat (9791) 25000))⟩,
    ⟨346, true, ((mkRat (68069) 500000))⟩,
    ⟨139, true, ((mkRat (30143) 200000))⟩,
    ⟨36, true, ((mkRat (45121) 250000))⟩,
    ⟨134, true, ((mkRat (92177) 500000))⟩,
    ⟨379, true, ((mkRat (113793) 1000000))⟩,
    ⟨456, true, ((mkRat (38077) 250000))⟩,
    ⟨125, true, ((mkRat (46749) 500000))⟩,
    ⟨159, true, ((mkRat (89333) 500000))⟩,
    ⟨79, true, ((mkRat (32739) 250000))⟩,
    ⟨19, true, ((mkRat (182333) 500000))⟩,
    ⟨458, true, ((mkRat (117483) 500000))⟩,
    ⟨459, true, ((mkRat (101281) 500000))⟩,
    ⟨346, true, ((mkRat (68081) 500000))⟩,
    ⟨489, true, ((mkRat (63537) 500000))⟩,
    ⟨57, true, ((mkRat (134363) 1000000))⟩,
    ⟨569, true, ((mkRat (7379) 62500))⟩,
    ⟨159, false, ((mkRat (92909) 250000))⟩,
    ⟨156, true, ((mkRat (138999) 1000000))⟩,
    ⟨36, true, ((mkRat (45123) 250000))⟩,
    ⟨149, true, ((mkRat (52053) 500000))⟩,
    ⟨48, true, ((mkRat (210483) 500000))⟩,
    ⟨49, true, ((mkRat (194281) 500000))⟩,
    ⟨135, true, ((mkRat (324999) 1000000))⟩,
    ⟨348, true, ((mkRat (156537) 500000))⟩,
    ⟨359, true, ((mkRat (4751) 15625))⟩,
    ⟨345, true, ((mkRat (195903) 500000))⟩,
    ⟨346, true, ((mkRat (136163) 1000000))⟩,
    ⟨139, true, ((mkRat (150767) 1000000))⟩,
    ⟨36, true, ((mkRat (180493) 1000000))⟩,
    ⟨134, true, ((mkRat (184377) 1000000))⟩,
    ⟨379, true, ((mkRat (113819) 1000000))⟩,
    ⟨456, true, ((mkRat (152333) 1000000))⟩,
    ⟨125, true, ((mkRat (93581) 1000000))⟩,
    ⟨159, true, ((mkRat (44911) 250000))⟩,
    ⟨79, true, ((mkRat (130959) 1000000))⟩,
    ⟨19, true, ((mkRat (91411) 250000))⟩,
    ⟨458, true, ((mkRat (117817) 500000))⟩,
    ⟨459, true, ((mkRat (203637) 1000000))⟩,
    ⟨346, true, ((mkRat (17021) 125000))⟩,
    ⟨489, true, ((mkRat (3181) 25000))⟩,
    ⟨57, true, ((mkRat (33591) 250000))⟩,
    ⟨569, true, ((mkRat (118069) 1000000))⟩,
    ⟨156, true, ((mkRat (139049) 1000000))⟩,
    ⟨36, true, ((mkRat (90247) 500000))⟩,
    ⟨149, true, ((mkRat (104109) 1000000))⟩,
    ⟨48, true, ((mkRat (210817) 500000))⟩,
    ⟨49, true, ((mkRat (389637) 1000000))⟩,
    ⟨135, true, ((mkRat (325049) 1000000))⟩,
    ⟨348, true, ((mkRat (7831) 25000))⟩,
    ⟨359, true, ((mkRat (304069) 1000000))⟩,
    ⟨345, true, ((mkRat (78373) 200000))⟩,
    ⟨134, true, ((mkRat (92191) 500000))⟩,
    ⟨456, true, ((mkRat (152341) 1000000))⟩,
    ⟨125, true, ((mkRat (93613) 1000000))⟩,
    ⟨159, true, ((mkRat (180017) 1000000))⟩,
    ⟨19, true, ((mkRat (366017) 1000000))⟩,
    ⟨458, true, ((mkRat (117957) 500000))⟩,
    ⟨459, true, ((mkRat (102023) 500000))⟩,
    ⟨346, true, ((mkRat (136169) 1000000))⟩,
    ⟨489, true, ((mkRat (12731) 100000))⟩,
    ⟨159, false, ((mkRat (371633) 1000000))⟩,
    ⟨156, true, ((mkRat (34767) 250000))⟩,
    ⟨36, true, ((mkRat (36099) 200000))⟩,
    ⟨149, true, ((mkRat (10411) 100000))⟩,
    ⟨48, true, ((mkRat (210957) 500000))⟩,
    ⟨49, true, ((mkRat (195023) 500000))⟩,
    ⟨135, true, ((mkRat (81267) 250000))⟩,
    ⟨348, true, ((mkRat (31331) 100000))⟩,
    ⟨346, true, ((mkRat (13617) 100000))⟩,
    ⟨139, true, ((mkRat (7539) 50000))⟩,
    ⟨379, true, ((mkRat (3557) 31250))⟩,
    ⟨125, true, ((mkRat (46813) 500000))⟩,
    ⟨159, true, ((mkRat (180159) 1000000))⟩,
    ⟨79, true, ((mkRat (1637) 12500))⟩,
    ⟨19, true, ((mkRat (366159) 1000000))⟩,
    ⟨234, true, ((mkRat (32217) 100000))⟩,
    ⟨458, true, ((mkRat (23603) 100000))⟩,
    ⟨459, true, ((mkRat (102101) 500000))⟩,
    ⟨489, true, ((mkRat (127339) 1000000))⟩,
    ⟨156, true, ((mkRat (5563) 40000))⟩,
    ⟨48, true, ((mkRat (42203) 100000))⟩,
    ⟨49, true, ((mkRat (195101) 500000))⟩,
    ⟨135, true, ((mkRat (13003) 40000))⟩,
    ⟨348, true, ((mkRat (313339) 1000000))⟩,
    ⟨125, true, ((mkRat (9363) 100000))⟩,
    ⟨159, true, ((mkRat (180213) 1000000))⟩,
    ⟨19, true, ((mkRat (366213) 1000000))⟩,
    ⟨458, true, ((mkRat (118039) 500000))⟩,
    ⟨459, true, ((mkRat (102131) 500000))⟩,
    ⟨489, true, ((mkRat (127351) 1000000))⟩,
    ⟨156, true, ((mkRat (69539) 500000))⟩,
    ⟨48, true, ((mkRat (211039) 500000))⟩,
    ⟨49, true, ((mkRat (195131) 500000))⟩,
    ⟨135, true, ((mkRat (162539) 500000))⟩,
    ⟨348, true, ((mkRat (313351) 1000000))⟩,
    ⟨125, true, ((mkRat (1463) 15625))⟩,
    ⟨458, true, ((mkRat (118049) 500000))⟩,
    ⟨459, true, ((mkRat (51071) 250000))⟩,
    ⟨156, true, ((mkRat (139079) 1000000))⟩,
    ⟨48, true, ((mkRat (211049) 500000))⟩,
    ⟨49, true, ((mkRat (97571) 250000))⟩,
    ⟨135, true, ((mkRat (325079) 1000000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records_eq : bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records = bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area0_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area1_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area2_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area3_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area4_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area5_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area6_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area7_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area8_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area9_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area10_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area11_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area12_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area13_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area14_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area15_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area16_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records (192,4) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 4)] bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmmLHStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area0_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area1_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area2_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area3_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area4_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area5_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area6_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area7_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area8_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area9_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area10_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area11_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area12_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area13_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area14_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area15_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area16_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Factors_checked : bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Factors0_checked, bittt_node_rmmppppmmmmpppmmmmmmLHStage1Factors1_checked]

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (1279841) 2000000), (mkRat (826373) 1000000)), ((mkRat (3511) 31250), (mkRat (102873) 500000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (119247) 1000000), (mkRat (3112) 15625)), ((mkRat (251489) 1000000), (mkRat (484237) 1000000)), ((mkRat (481101) 1000000), (mkRat (379529) 500000)), ((mkRat (128003) 500000), (mkRat (94047) 200000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (518091) 1000000), (mkRat (878843) 1000000)), ((mkRat (919453) 1000000), 1), ((mkRat (89959) 200000), (mkRat (1282017) 2000000)), ((mkRat (71499) 125000), (mkRat (792891) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData1 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (1279841) 2000000), (mkRat (826373) 1000000)), ((mkRat (112539) 1000000), (mkRat (102873) 500000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (119247) 1000000), (mkRat (3112) 15625)), ((mkRat (251489) 1000000), (mkRat (484009) 1000000)), ((mkRat (481101) 1000000), (mkRat (758047) 1000000)), ((mkRat (128003) 500000), (mkRat (94047) 200000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (518091) 1000000), (mkRat (109851) 125000)), ((mkRat (919453) 1000000), 1), ((mkRat (450001) 1000000), (mkRat (1282017) 2000000)), ((mkRat (71499) 125000), (mkRat (792891) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox1 bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData2 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (1279841) 2000000), (mkRat (826373) 1000000)), ((mkRat (112539) 1000000), (mkRat (102873) 500000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (119247) 1000000), (mkRat (3112) 15625)), ((mkRat (251513) 1000000), (mkRat (484009) 1000000)), ((mkRat (482187) 1000000), (mkRat (758047) 1000000)), ((mkRat (256301) 1000000), (mkRat (468207) 1000000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (518091) 1000000), (mkRat (109851) 125000)), ((mkRat (919453) 1000000), 1), ((mkRat (450001) 1000000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (792891) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox2 bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData3 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (1279841) 2000000), (mkRat (826373) 1000000)), ((mkRat (112539) 1000000), (mkRat (102873) 500000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (119247) 1000000), (mkRat (24877) 125000)), ((mkRat (251513) 1000000), (mkRat (484009) 1000000)), ((mkRat (482187) 1000000), (mkRat (189481) 250000)), ((mkRat (256301) 1000000), (mkRat (468207) 1000000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (518109) 1000000), (mkRat (109851) 125000)), ((mkRat (114953) 125000), 1), ((mkRat (225007) 500000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (792891) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox3 bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData4 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (111343) 125000)), ((mkRat (1279841) 2000000), (mkRat (826373) 1000000)), ((mkRat (112539) 1000000), (mkRat (102873) 500000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (59629) 500000), (mkRat (24877) 125000)), ((mkRat (251523) 1000000), (mkRat (484009) 1000000)), ((mkRat (482187) 1000000), (mkRat (189481) 250000)), ((mkRat (256327) 1000000), (mkRat (467447) 1000000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (518109) 1000000), (mkRat (109851) 125000)), ((mkRat (114953) 125000), 1), ((mkRat (225007) 500000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (792891) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox4 bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData5 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (111343) 125000)), ((mkRat (1279841) 2000000), (mkRat (826373) 1000000)), ((mkRat (112539) 1000000), (mkRat (205727) 1000000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (59629) 500000), (mkRat (24877) 125000)), ((mkRat (251523) 1000000), (mkRat (241987) 500000)), ((mkRat (241297) 500000), (mkRat (189471) 250000)), ((mkRat (256327) 1000000), (mkRat (467447) 1000000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (518109) 1000000), (mkRat (109851) 125000)), ((mkRat (114953) 125000), 1), ((mkRat (225007) 500000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (99109) 125000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData6 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.updates.drop 30).take 1
def bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (111343) 125000)), ((mkRat (1279841) 2000000), (mkRat (826373) 1000000)), ((mkRat (112539) 1000000), (mkRat (205727) 1000000)), ((mkRat (104403) 1000000), (mkRat (26043) 100000)), ((mkRat (59629) 500000), (mkRat (24877) 125000)), ((mkRat (251523) 1000000), (mkRat (241987) 500000)), ((mkRat (241297) 500000), (mkRat (189471) 250000)), ((mkRat (256327) 1000000), (mkRat (467447) 1000000)), ((mkRat (86271) 100000), 1), ((mkRat (623547) 1000000), (mkRat (219979) 250000)), ((mkRat (518109) 1000000), (mkRat (109851) 125000)), ((mkRat (183927) 200000), 1), ((mkRat (225007) 500000), (mkRat (1282017) 2000000)), ((mkRat (57211) 100000), (mkRat (99109) 125000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox6 bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData7 = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox7 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData5 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData6 ++ (bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutData7))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmmmmLHStage1CutBox7 = bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input updates = some bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cut6_checked (bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cut7_checked))))))))

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLHStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input bittt_node_rmmppppmmmmpppmmmmmmLHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmLHStage1Factors_checked bittt_node_rmmppppmmmmpppmmmmmmLHStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmLHStage1_checked : bittt_node_rmmppppmmmmpppmmmmmmLHStage1.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLHStage1Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmLHStage1Signs_checked bittt_node_rmmppppmmmmpppmmmmmmLHStage1Area_checked (bittt_node_rmmppppmmmmpppmmmmmmLHStage1Records_eq ▸ bittt_node_rmmppppmmmmpppmmmmmmLHStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
