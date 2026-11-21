module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmpppmmmmmmLL of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmmmmLLEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-105253947241) 500000000000)),
    .box (0, 3, 6) true ((mkRat (-12344869357) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-440095065159) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-58986316927) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-110728289813) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-78129896511) 400000000000)),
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
    .box (2, 4, 5) true ((mkRat (-10441739317) 125000000000)),
    .box (2, 4, 9) false ((mkRat (-1076104523) 100000000000)),
    .box (2, 5, 6) false ((mkRat (10011133803) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-56551969567) 250000000000)),
    .box (2, 5, 8) false ((mkRat (-62154918777) 250000000000)),
    .box (2, 5, 9) false ((mkRat (-3570050469) 25000000000)),
    .box (2, 7, 9) true ((mkRat (-27846068691) 500000000000)),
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
    .capacity ⟨(0, 2, 8), [6], 9, ((2, 8, 9), false)⟩ true ((mkRat (1279841) 2000000)),
    .capacity ⟨(2, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (7918899761) 12500000000)),
    .plucker ⟨2, 0, 6, 8, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), false)],
    ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (452013) 1000000))),
    (.floor (0, 2, 6) true, ((mkRat (11550288189) 100000000000))),
    (.floor (0, 2, 8) true, ((mkRat (103899256167) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (235284943207) 250000000000))),
    (.floor (0, 3, 8) true, ((mkRat (369308784061) 500000000000))),
    (.floor (0, 3, 9) true, ((mkRat (440095065159) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (2847200259) 20000000000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 2, 8) true, ((mkRat (115046978167) 250000000000))),
    (.floor (1, 3, 4) true, ((mkRat (180735862339) 1000000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (76463499337) 200000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (199913443191) 500000000000))),
    (.floor (2, 3, 9) true, ((mkRat (102867210381) 500000000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (93823211159) 250000000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (35631) 40000))),
    (.cap (0, 1, 7) false .box, ((mkRat (35631) 40000))),
    (.cap (0, 1, 9) false .box, ((mkRat (45679547727) 80000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (131661083193) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (1279841) 2000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (281538143339) 500000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (1279841) 2000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247068387547) 250000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (118404186499) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (1571086157) 2000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47100346001) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (18938030357) 20000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (29064946791) 50000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (885866590833) 1000000000000))),
    (.cap (1, 2, 9) true .box, ((mkRat (1053513476607) 2000000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (637991096827) 1000000000000))),
    (.cap (1, 6, 7) true .box, ((mkRat (315515235037) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (154877209003) 250000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (33798090271) 62500000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (193613) 250000))),
    (.cap (2, 4, 9) false .box, ((mkRat (232313708577) 500000000000))),
    (.cap (2, 5, 9) false .box, ((mkRat (826751063841) 2000000000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (2576526101) 5000000000))),
    (.cap (3, 4, 9) false .box, ((mkRat (290863828353) 1000000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (21126622211) 31250000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (152991281871) 200000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (7338654741) 15625000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (133717844059) 200000000000))),
    (.cap (4, 8, 9) false .box, ((mkRat (4143511813) 12500000000))),
    (.cap (5, 8, 9) false .box, ((mkRat (526607052577) 2000000000000)))], #[⟨.relation (.fan (0, 1, 9) 5), [56, 2, 15], ⟨areaIndex (1, 5, 9), false, ((mkRat (76999) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [60, 36, 6], ⟨areaIndex (0, 6, 8), false, ((mkRat (215709) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [37, 6, 17], ⟨areaIndex (0, 2, 9), true, ((mkRat (150751) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [32, 39, 47], ⟨areaIndex (2, 3, 8), true, ((mkRat (195867) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [72, 39, 47], ⟨areaIndex (2, 3, 9), false, ((mkRat (35477) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [74, 33, 37], ⟨areaIndex (4, 6, 9), false, ((mkRat (69657) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [79, 43, 46], ⟨areaIndex (5, 6, 8), false, ((mkRat (392957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [3, 15, 2, 19, 56], ⟨areaIndex (0, 5, 7), true, ((mkRat (128181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [5, 15, 86, 11, 66], ⟨areaIndex (0, 2, 5), true, ((mkRat (15069) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 14, 9, 11, 62], ⟨areaIndex (0, 4, 8), true, ((mkRat (329839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 15, 10, 11, 66], ⟨areaIndex (0, 3, 5), true, ((mkRat (110489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [33, 86, 37, 5, 74], ⟨areaIndex (0, 2, 6), true, ((mkRat (150823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 6, 9⟩), [31, 37, 32, 33, 74], ⟨areaIndex (2, 3, 6), true, ((mkRat (121209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [42, 0, 23, 10, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (2278) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [87, 8, 41, 4, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (418917) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [43, 9, 46, 94, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (85197) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 8⟩), [34, 93, 48, 5, 65], ⟨areaIndex (2, 4, 8), true, ((mkRat (286139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [34, 28, 48, 20, 73], ⟨areaIndex (1, 4, 7), true, ((mkRat (50217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [40, 14, 44, 11, 62], ⟨areaIndex (4, 5, 8), true, ((mkRat (209967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [46, 16, 99, 51, 80], ⟨areaIndex (0, 6, 8), true, ((mkRat (156463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [48, 3, 101, 18, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (97753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 5, 9⟩), [30, 91, 3, 50, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (119849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 6, 8⟩), [104, 16, 3, 51, 70], ⟨areaIndex (0, 7, 8), true, ((mkRat (321247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 5⟩), [87, 14, 44, 7, 64], ⟨areaIndex (2, 5, 8), true, ((mkRat (172427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [44, 103, 46, 14, 64], ⟨areaIndex (5, 6, 8), true, ((mkRat (71407) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [39, 26, 47, 22, 72], ⟨areaIndex (1, 8, 9), true, ((mkRat (144891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 5, 9⟩), [39, 44, 107, 47, 72], ⟨areaIndex (5, 8, 9), true, ((mkRat (178659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 9⟩), [47, 108, 44, 52, 83], ⟨areaIndex (3, 6, 8), true, ((mkRat (147783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [45, 30, 97, 50, 84], ⟨areaIndex (3, 7, 9), true, ((mkRat (102613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 4, 8⟩), [35, 47, 39, 42, 88], ⟨areaIndex (4, 8, 9), true, ((mkRat (24379) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [20, 99, 33, 0, 27, 4, 61], ⟨areaIndex (1, 2, 6), true, ((mkRat (24651) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 8 9), [22, 10, 39, 0, 109, 4, 64], ⟨areaIndex (1, 2, 9), true, ((mkRat (148907) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [33, 10, 37, 8, 89, 57, 74], ⟨areaIndex (0, 3, 6), true, ((mkRat (197513) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 2 3 8 9), [47, 92, 39, 94, 32, 14, 72], ⟨areaIndex (0, 5, 9), true, ((mkRat (23529) 250000))⟩⟩,
    ⟨.relation (.six 0 5 2 4 7 8), [34, 14, 48, 92, 38, 11, 73], ⟨areaIndex (0, 5, 7), true, ((mkRat (131319) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [114, 105, 37, 3, 115, 16, 59], ⟨areaIndex (1, 6, 9), true, ((mkRat (184799) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [24, 16, 43, 3, 25, 118, 63], ⟨areaIndex (1, 5, 6), true, ((mkRat (130739) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [33, 106, 36, 12, 100, 16, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (107471) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [33, 105, 37, 12, 35, 16, 59], ⟨areaIndex (4, 6, 9), true, ((mkRat (180499) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [43, 106, 111, 118, 44, 16, 63], ⟨areaIndex (5, 6, 8), true, ((mkRat (42401) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [43, 106, 111, 118, 44, 16, 90], ⟨areaIndex (0, 3, 7), true, ((mkRat (42381) 125000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [121, 105, 52, 12, 113, 16, 89], ⟨areaIndex (0, 7, 8), true, ((mkRat (178323) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [0, 33, 23, 95, 1, 96, 61], ⟨areaIndex (1, 2, 6), true, ((mkRat (13037) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 7 9), [3, 37, 30, 95, 105, 126, 56], ⟨areaIndex (2, 6, 7), true, ((mkRat (15949) 100000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 6 7), [116, 38, 16, 87, 124, 36, 60], ⟨areaIndex (3, 6, 7), true, ((mkRat (96159) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 6 9), [116, 39, 17, 87, 10, 36, 60], ⟨areaIndex (3, 6, 9), true, ((mkRat (74797) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 5 7 9), [29, 39, 50, 22, 30, 107, 76], ⟨areaIndex (1, 5, 9), true, ((mkRat (195643) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [16, 44, 51, 94, 125, 43, 78], ⟨areaIndex (0, 6, 8), true, ((mkRat (9429) 40000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [16, 44, 51, 94, 125, 43, 85], ⟨areaIndex (3, 5, 7), true, ((mkRat (369393) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 8), [4, 123, 87, 13, 7, 43, 64], ⟨areaIndex (2, 5, 6), true, ((mkRat (1507) 15625))⟩⟩,
    ⟨.relation (.six 6 7 0 3 5 8), [94, 51, 44, 16, 14, 128, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (3059) 20000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 5 8), [94, 52, 44, 17, 14, 129, 64], ⟨areaIndex (5, 6, 9), true, ((mkRat (1051) 10000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [94, 53, 14, 112, 9, 50, 79], ⟨areaIndex (0, 7, 9), true, ((mkRat (64569) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 113, 8, 39, 5, 47, 71], ⟨areaIndex (0, 8, 9), true, ((mkRat (223777) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 3 5 6 7), [43, 53, 134, 47, 132, 52, 83], ⟨areaIndex (3, 6, 7), true, ((mkRat (217341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [130, 2, 117], ⟨areaIndex (0, 1, 9), true, ((mkRat (382759) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [127, 95, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (403313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [37, 95, 17], ⟨areaIndex (0, 2, 9), true, ((mkRat (336823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [42, 8, 66], ⟨areaIndex (0, 3, 9), true, ((mkRat (11321) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [47, 142, 137], ⟨areaIndex (0, 3, 8), true, ((mkRat (769617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [47, 64, 137], ⟨areaIndex (0, 3, 9), false, ((mkRat (62523) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [102, 11, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (395967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [82, 66, 137], ⟨areaIndex (0, 4, 8), false, ((mkRat (689003) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [37, 126, 119], ⟨areaIndex (1, 2, 9), true, ((mkRat (76419) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [43, 25, 120], ⟨areaIndex (1, 3, 5), true, ((mkRat (316739) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [30, 130, 50], ⟨areaIndex (1, 5, 7), true, ((mkRat (381643) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [33, 36, 121], ⟨areaIndex (2, 4, 8), true, ((mkRat (200471) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [33, 37, 122], ⟨areaIndex (2, 4, 9), true, ((mkRat (366499) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 9)), [133, 37, 135], ⟨areaIndex (2, 5, 9), true, ((mkRat (73637) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [43, 129, 135], ⟨areaIndex (3, 5, 9), true, ((mkRat (173847) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [47, 129, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (167797) 500000))⟩⟩,
    ⟨.relation (.affine (5, 7, 8, 9)), [53, 50, 110], ⟨areaIndex (5, 7, 8), true, ((mkRat (364659) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (9, 4, 1, 5, 2) true)) ⟨areaIndex (2, 4, 9), areaIndex (2, 5, 9), areaIndex (4, 5, 9), (mkRat (1023) 1000)⟩, [151, 75], ⟨areaIndex (4, 5, 9), true, ((mkRat (218403) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 5, 1, 4, 9) false)) ⟨areaIndex (2, 5, 9), areaIndex (2, 4, 9), areaIndex (2, 4, 5), (mkRat (1023) 1000)⟩, [152, 74], ⟨areaIndex (2, 4, 5), true, ((mkRat (160769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [54, 148, 94, 2, 8, 23], ⟨areaIndex (3, 4, 5), true, ((mkRat (379483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 4, 8, true⟩, [55, 149, 118, 2, 145, 28, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (111401) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 7, false⟩, [55, 30, 136, 139, 140, 21], ⟨areaIndex (2, 7, 9), true, ((mkRat (71359) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 5, 9, true⟩, [59, 127, 16, 95, 117, 152, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (31651) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [63, 138, 16, 116, 14, 44, 155], ⟨areaIndex (5, 6, 8), true, ((mkRat (29057) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [64, 47, 137, 142, 57, 60], ⟨areaIndex (0, 2, 9), false, ((mkRat (228003) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 5, true⟩, [64, 47, 137, 142, 94, 14], ⟨areaIndex (0, 5, 9), true, ((mkRat (243) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [146, 159, 14, 11, 8, 143], ⟨areaIndex (0, 3, 5), true, ((mkRat (230913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 3, false⟩, [146, 159, 14, 11, 4, 98, 87], ⟨areaIndex (2, 3, 5), true, ((mkRat (177313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [66, 156, 164, 11, 5, 141], ⟨areaIndex (0, 2, 5), true, ((mkRat (129469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 9, true⟩, [66, 156, 164, 11, 163, 74], ⟨areaIndex (2, 5, 9), false, ((mkRat (77411) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 9, true⟩, [66, 156, 164, 11, 144, 77], ⟨areaIndex (3, 5, 9), false, ((mkRat (117323) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [67, 160, 30, 147, 28, 150, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (7833) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 0, 4, false⟩, [68, 37, 119, 126, 1, 58, 66], ⟨areaIndex (0, 4, 6), false, ((mkRat (99783) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 2, true⟩, [72, 47, 39, 32, 57, 60], ⟨areaIndex (0, 2, 9), false, ((mkRat (22123) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 3, true⟩, [72, 47, 39, 32, 4, 64], ⟨areaIndex (0, 3, 9), false, ((mkRat (301003) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [72, 47, 39, 32, 5, 8, 145], ⟨areaIndex (0, 4, 9), true, ((mkRat (249681) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 5, true⟩, [72, 47, 39, 32, 167, 165, 14], ⟨areaIndex (0, 5, 9), true, ((mkRat (122989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 4, 5, false⟩, [72, 47, 39, 32, 157, 158, 159], ⟨areaIndex (4, 5, 9), true, ((mkRat (221983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [74, 122, 37, 33, 5, 141], ⟨areaIndex (0, 2, 6), true, ((mkRat (157893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 3, false⟩, [74, 122, 37, 33, 57, 8, 142], ⟨areaIndex (0, 3, 6), true, ((mkRat (40013) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 5), 6, 3, 9, false⟩, [168, 161, 37, 133, 32, 153], ⟨areaIndex (3, 6, 9), true, ((mkRat (150837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 3, 8, true⟩, [79, 162, 154, 43, 79], ⟨areaIndex (3, 6, 8), false, ((mkRat (439501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [169, 161, 179, 43, 8, 11, 174], ⟨areaIndex (0, 4, 6), true, ((mkRat (402337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 2, 5, true⟩, [169, 161, 179, 43, 166, 152], ⟨areaIndex (2, 5, 6), true, ((mkRat (21241) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 4, true⟩, [180, 52, 47, 179, 8, 181, 145], ⟨areaIndex (0, 4, 9), true, ((mkRat (20507) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [81, 50, 49, 176, 181, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (34007) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 8, 7, 6, 0), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (4, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (6, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 4, 8) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (4, 6, 8) true .box), ((mkRat (14413907011) 25000000000))⟩, ⟨.seed (.cost (0, 4, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 6, 8) true .box), ((mkRat (12600856091) 20000000000))⟩⟩) ⟨areaIndex (0, 4, 8), areaIndex (0, 4, 6), areaIndex (4, 6, 8), (mkRat (20164) 15625)⟩, [145, 171], ⟨areaIndex (4, 6, 8), true, ((mkRat (242883) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [37, 177, 184], ⟨areaIndex (0, 2, 9), true, ((mkRat (386921) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [172, 37, 184], ⟨areaIndex (0, 2, 6), false, ((mkRat (26679) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [154, 178, 131], ⟨areaIndex (0, 3, 8), true, ((mkRat (96423) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [179, 178, 184], ⟨areaIndex (0, 3, 9), true, ((mkRat (48693) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [159, 11, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (204401) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [66, 11, 175], ⟨areaIndex (4, 5, 9), false, ((mkRat (36531) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [33, 36, 185], ⟨areaIndex (2, 4, 8), true, ((mkRat (428883) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 9) 6), [182, 37, 161], ⟨areaIndex (2, 5, 9), true, ((mkRat (325809) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 170], ⟨areaIndex (3, 4, 8), true, ((mkRat (9729) 31250))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [43, 179, 161], ⟨areaIndex (3, 5, 9), true, ((mkRat (370441) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [47, 179, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (336837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [186, 8, 57, 66, 173], ⟨areaIndex (0, 2, 4), true, ((mkRat (119439) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 175, 189, 11, 66], ⟨areaIndex (0, 3, 5), true, ((mkRat (8657) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [87, 8, 194, 4, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (422109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [43, 188, 196, 198, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (53941) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 9⟩), [192, 47, 39, 194, 72], ⟨areaIndex (4, 8, 9), true, ((mkRat (127299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 8⟩), [201, 184, 183, 52, 89], ⟨areaIndex (0, 8, 9), true, ((mkRat (58317) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 5, 8⟩), [39, 195, 193, 47, 83], ⟨areaIndex (2, 3, 9), true, ((mkRat (122959) 500000))⟩⟩,
    ⟨.relation (.six 0 4 2 3 8 9), [47, 197, 39, 8, 203, 190, 66], ⟨areaIndex (2, 3, 8), true, ((mkRat (399947) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 6 9), [200, 39, 184, 204, 189, 36, 60], ⟨areaIndex (3, 6, 9), true, ((mkRat (187139) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 9), [37, 8, 184, 199, 187, 77, 172], ⟨areaIndex (3, 4, 6), true, ((mkRat (93641) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [52, 198, 202, 43, 184, 44, 169], ⟨areaIndex (0, 6, 8), true, ((mkRat (151143) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 9), [11, 205, 175, 206, 183, 43, 191], ⟨areaIndex (0, 3, 6), true, ((mkRat (241209) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [64, 208, 207], ⟨areaIndex (3, 6, 8), false, ((mkRat (24907) 62500))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [47, 205, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (373139) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [47, 209, 52], ⟨areaIndex (3, 6, 9), false, ((mkRat (6641) 31250))⟩⟩]⟩, .baryZero ⟨(0, 3, 8), 6, 6, 9, false⟩ [64, 210, 207, 208, 184, 211, 52]⟩

def bittt_node_rmmppppmmmmpppmmmmmmLLEndInput : Box := [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (452013) 1000000), (mkRat (1279841) 2000000)), ((mkRat (28083) 250000), (mkRat (102873) 500000)), ((mkRat (104391) 1000000), (mkRat (143041) 500000)), ((mkRat (119247) 1000000), (mkRat (199183) 1000000)), ((mkRat (251489) 1000000), (mkRat (121753) 250000)), ((mkRat (194057) 500000), (mkRat (190491) 250000)), ((mkRat (25553) 100000), (mkRat (265953) 500000)), ((mkRat (6721) 8000), 1), ((mkRat (10173) 20000), (mkRat (219979) 250000)), ((mkRat (103253) 200000), (mkRat (878843) 1000000)), ((mkRat (229859) 250000), 1), ((mkRat (448293) 1000000), (mkRat (1282017) 2000000)), ((mkRat (28599) 50000), (mkRat (792907) 1000000))]

def bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLLEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts0
theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts0 bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData1 = some bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLLEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts1
theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts1 bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData2 = some bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLLEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts2
theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts2 bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData3 = some bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLLEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts3
theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts3 bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData4 = some bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmLLEnd.signs.drop 32).take 7
def bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts4
theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts4 bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData5 = some bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts0 bittt_node_rmmppppmmmmpppmmmmmmLLEnd.signs = some bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmLLEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmLLEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLLEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLLEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLLEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmLLEndSigns4_checked (bittt_node_rmmppppmmmmpppmmmmmmLLEndSigns5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds9_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds10_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.seeds (80,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds_checked : bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds0_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds1_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds2_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds3_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds4_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds5_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds6_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds7_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds8_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds9_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds10_checked]

def bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (452013) 1000000))⟩,
    ⟨26, true, ((mkRat (11550288189) 100000000000))⟩,
    ⟨28, true, ((mkRat (103899256167) 250000000000))⟩,
    ⟨34, true, ((mkRat (235284943207) 250000000000))⟩,
    ⟨38, true, ((mkRat (369308784061) 500000000000))⟩,
    ⟨39, true, ((mkRat (440095065159) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (2847200259) 20000000000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨128, true, ((mkRat (115046978167) 250000000000))⟩,
    ⟨134, true, ((mkRat (180735862339) 1000000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (76463499337) 200000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (199913443191) 500000000000))⟩,
    ⟨239, true, ((mkRat (102867210381) 500000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (93823211159) 250000000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (35631) 40000))⟩,
    ⟨17, false, ((mkRat (35631) 40000))⟩,
    ⟨19, false, ((mkRat (45679547727) 80000000000))⟩,
    ⟨23, false, ((mkRat (131661083193) 1000000000000))⟩,
    ⟨24, false, ((mkRat (1279841) 2000000))⟩,
    ⟨27, false, ((mkRat (281538143339) 500000000000))⟩,
    ⟨28, false, ((mkRat (1279841) 2000000))⟩,
    ⟨34, false, ((mkRat (247068387547) 250000000000))⟩,
    ⟨35, false, ((mkRat (118404186499) 250000000000))⟩,
    ⟨37, false, ((mkRat (1571086157) 2000000000))⟩,
    ⟨38, false, ((mkRat (47100346001) 50000000000))⟩,
    ⟨47, false, ((mkRat (18938030357) 20000000000))⟩,
    ⟨49, false, ((mkRat (29064946791) 50000000000))⟩,
    ⟨127, false, ((mkRat (885866590833) 1000000000000))⟩,
    ⟨129, false, ((mkRat (1053513476607) 2000000000000))⟩,
    ⟨157, false, ((mkRat (637991096827) 1000000000000))⟩,
    ⟨167, false, ((mkRat (315515235037) 500000000000))⟩,
    ⟨234, false, ((mkRat (154877209003) 250000000000))⟩,
    ⟨238, false, ((mkRat (33798090271) 62500000000))⟩,
    ⟨248, false, ((mkRat (193613) 250000))⟩,
    ⟨249, false, ((mkRat (232313708577) 500000000000))⟩,
    ⟨259, false, ((mkRat (826751063841) 2000000000000))⟩,
    ⟨278, false, ((mkRat (2576526101) 5000000000))⟩,
    ⟨349, false, ((mkRat (290863828353) 1000000000000))⟩,
    ⟨357, false, ((mkRat (21126622211) 31250000000))⟩,
    ⟨358, false, ((mkRat (152991281871) 200000000000))⟩,
    ⟨367, false, ((mkRat (7338654741) 15625000000))⟩,
    ⟨457, false, ((mkRat (133717844059) 200000000000))⟩,
    ⟨489, false, ((mkRat (4143511813) 12500000000))⟩,
    ⟨589, false, ((mkRat (526607052577) 2000000000000))⟩,
    ⟨159, false, ((mkRat (76999) 200000))⟩,
    ⟨68, false, ((mkRat (215709) 500000))⟩,
    ⟨29, true, ((mkRat (150751) 500000))⟩,
    ⟨238, true, ((mkRat (195867) 500000))⟩,
    ⟨239, false, ((mkRat (35477) 100000))⟩,
    ⟨469, false, ((mkRat (69657) 250000))⟩,
    ⟨568, false, ((mkRat (392957) 1000000))⟩,
    ⟨57, true, ((mkRat (128181) 1000000))⟩,
    ⟨25, true, ((mkRat (15069) 125000))⟩,
    ⟨48, true, ((mkRat (329839) 1000000))⟩,
    ⟨35, true, ((mkRat (110489) 500000))⟩,
    ⟨26, true, ((mkRat (150823) 1000000))⟩,
    ⟨236, true, ((mkRat (121209) 1000000))⟩,
    ⟨139, true, ((mkRat (2278) 15625))⟩,
    ⟨234, true, ((mkRat (418917) 1000000))⟩,
    ⟨36, true, ((mkRat (85197) 500000))⟩,
    ⟨248, true, ((mkRat (286139) 1000000))⟩,
    ⟨147, true, ((mkRat (50217) 500000))⟩,
    ⟨458, true, ((mkRat (209967) 1000000))⟩,
    ⟨68, true, ((mkRat (156463) 1000000))⟩,
    ⟨178, true, ((mkRat (97753) 1000000))⟩,
    ⟨79, true, ((mkRat (119849) 1000000))⟩,
    ⟨78, true, ((mkRat (321247) 1000000))⟩,
    ⟨258, true, ((mkRat (172427) 500000))⟩,
    ⟨568, true, ((mkRat (71407) 500000))⟩,
    ⟨189, true, ((mkRat (144891) 1000000))⟩,
    ⟨589, true, ((mkRat (178659) 1000000))⟩,
    ⟨368, true, ((mkRat (147783) 500000))⟩,
    ⟨379, true, ((mkRat (102613) 1000000))⟩,
    ⟨489, true, ((mkRat (24379) 250000))⟩,
    ⟨126, true, ((mkRat (24651) 250000))⟩,
    ⟨129, true, ((mkRat (148907) 500000))⟩,
    ⟨36, true, ((mkRat (197513) 1000000))⟩,
    ⟨59, true, ((mkRat (23529) 250000))⟩,
    ⟨57, true, ((mkRat (131319) 1000000))⟩,
    ⟨169, true, ((mkRat (184799) 1000000))⟩,
    ⟨156, true, ((mkRat (130739) 1000000))⟩,
    ⟨468, true, ((mkRat (107471) 500000))⟩,
    ⟨469, true, ((mkRat (180499) 1000000))⟩,
    ⟨568, true, ((mkRat (42401) 250000))⟩,
    ⟨37, true, ((mkRat (42381) 125000))⟩,
    ⟨78, true, ((mkRat (178323) 500000))⟩,
    ⟨126, true, ((mkRat (13037) 125000))⟩,
    ⟨267, true, ((mkRat (15949) 100000))⟩,
    ⟨367, true, ((mkRat (96159) 500000))⟩,
    ⟨369, true, ((mkRat (74797) 500000))⟩,
    ⟨159, true, ((mkRat (195643) 1000000))⟩,
    ⟨68, true, ((mkRat (9429) 40000))⟩,
    ⟨357, true, ((mkRat (369393) 1000000))⟩,
    ⟨256, true, ((mkRat (1507) 15625))⟩,
    ⟨567, true, ((mkRat (3059) 20000))⟩,
    ⟨569, true, ((mkRat (1051) 10000))⟩,
    ⟨79, true, ((mkRat (64569) 500000))⟩,
    ⟨89, true, ((mkRat (223777) 1000000))⟩,
    ⟨367, true, ((mkRat (217341) 1000000))⟩,
    ⟨19, true, ((mkRat (382759) 1000000))⟩,
    ⟨27, true, ((mkRat (403313) 1000000))⟩,
    ⟨29, true, ((mkRat (336823) 1000000))⟩,
    ⟨39, true, ((mkRat (11321) 25000))⟩,
    ⟨38, true, ((mkRat (769617) 1000000))⟩,
    ⟨39, false, ((mkRat (62523) 100000))⟩,
    ⟨48, true, ((mkRat (395967) 1000000))⟩,
    ⟨48, false, ((mkRat (689003) 1000000))⟩,
    ⟨129, true, ((mkRat (76419) 200000))⟩,
    ⟨135, true, ((mkRat (316739) 1000000))⟩,
    ⟨157, true, ((mkRat (381643) 1000000))⟩,
    ⟨248, true, ((mkRat (200471) 500000))⟩,
    ⟨249, true, ((mkRat (366499) 1000000))⟩,
    ⟨259, true, ((mkRat (73637) 250000))⟩,
    ⟨359, true, ((mkRat (173847) 500000))⟩,
    ⟨368, true, ((mkRat (167797) 500000))⟩,
    ⟨578, true, ((mkRat (364659) 1000000))⟩,
    ⟨459, true, ((mkRat (218403) 1000000))⟩,
    ⟨245, true, ((mkRat (160769) 1000000))⟩,
    ⟨345, true, ((mkRat (379483) 1000000))⟩,
    ⟨458, true, ((mkRat (111401) 500000))⟩,
    ⟨279, true, ((mkRat (71359) 500000))⟩,
    ⟨569, true, ((mkRat (31651) 250000))⟩,
    ⟨568, true, ((mkRat (29057) 125000))⟩,
    ⟨29, false, ((mkRat (228003) 500000))⟩,
    ⟨59, true, ((mkRat (243) 2500))⟩,
    ⟨35, true, ((mkRat (230913) 1000000))⟩,
    ⟨235, true, ((mkRat (177313) 1000000))⟩,
    ⟨25, true, ((mkRat (129469) 1000000))⟩,
    ⟨259, false, ((mkRat (77411) 200000))⟩,
    ⟨359, false, ((mkRat (117323) 250000))⟩,
    ⟨489, true, ((mkRat (7833) 62500))⟩,
    ⟨46, false, ((mkRat (99783) 200000))⟩,
    ⟨29, false, ((mkRat (22123) 50000))⟩,
    ⟨39, false, ((mkRat (301003) 500000))⟩,
    ⟨49, true, ((mkRat (249681) 500000))⟩,
    ⟨59, true, ((mkRat (122989) 1000000))⟩,
    ⟨459, true, ((mkRat (221983) 1000000))⟩,
    ⟨26, true, ((mkRat (157893) 1000000))⟩,
    ⟨36, true, ((mkRat (40013) 200000))⟩,
    ⟨369, true, ((mkRat (150837) 1000000))⟩,
    ⟨368, false, ((mkRat (439501) 1000000))⟩,
    ⟨46, true, ((mkRat (402337) 1000000))⟩,
    ⟨256, true, ((mkRat (21241) 200000))⟩,
    ⟨49, true, ((mkRat (20507) 40000))⟩,
    ⟨69, true, ((mkRat (34007) 250000))⟩,
    ⟨468, true, ((mkRat (242883) 1000000))⟩,
    ⟨29, true, ((mkRat (386921) 1000000))⟩,
    ⟨26, false, ((mkRat (26679) 125000))⟩,
    ⟨38, true, ((mkRat (96423) 125000))⟩,
    ⟨39, true, ((mkRat (48693) 100000))⟩,
    ⟨48, true, ((mkRat (204401) 500000))⟩,
    ⟨459, false, ((mkRat (36531) 100000))⟩,
    ⟨248, true, ((mkRat (428883) 1000000))⟩,
    ⟨259, true, ((mkRat (325809) 1000000))⟩,
    ⟨348, true, ((mkRat (9729) 31250))⟩,
    ⟨359, true, ((mkRat (370441) 1000000))⟩,
    ⟨368, true, ((mkRat (336837) 1000000))⟩,
    ⟨24, true, ((mkRat (119439) 250000))⟩,
    ⟨35, true, ((mkRat (8657) 31250))⟩,
    ⟨234, true, ((mkRat (422109) 1000000))⟩,
    ⟨36, true, ((mkRat (53941) 250000))⟩,
    ⟨489, true, ((mkRat (127299) 1000000))⟩,
    ⟨89, true, ((mkRat (58317) 250000))⟩,
    ⟨239, true, ((mkRat (122959) 500000))⟩,
    ⟨238, true, ((mkRat (399947) 1000000))⟩,
    ⟨369, true, ((mkRat (187139) 1000000))⟩,
    ⟨346, true, ((mkRat (93641) 500000))⟩,
    ⟨68, true, ((mkRat (151143) 500000))⟩,
    ⟨36, true, ((mkRat (241209) 1000000))⟩,
    ⟨368, false, ((mkRat (24907) 62500))⟩,
    ⟨368, true, ((mkRat (373139) 1000000))⟩,
    ⟨369, false, ((mkRat (6641) 31250))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords_eq : bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords = bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndArea0_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndArea1_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndArea2_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndArea3_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndArea4_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndArea5_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndArea6_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndArea7_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndArea8_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndArea9_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndArea10_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords (120,8) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEndArea_checked :
    bittt_node_rmmppppmmmmpppmmmmmmLLEnd.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput bittt_node_rmmppppmmmmpppmmmmmmLLEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 8)] bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmmLLEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmLLEndArea0_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndArea1_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndArea2_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndArea3_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndArea4_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndArea5_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndArea6_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndArea7_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndArea8_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndArea9_checked, bittt_node_rmmppppmmmmpppmmmmmmLLEndArea10_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmmLLEnd_checked : bittt_node_rmmppppmmmmpppmmmmmmLLEnd.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmLLEndSigns_checked bittt_node_rmmppppmmmmpppmmmmmmLLEndArea_checked
  rw [← bittt_node_rmmppppmmmmpppmmmmmmLLEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmLL : Branch :=
  .area bittt_node_rmmppppmmmmpppmmmmmmLLEnd

theorem bittt_node_rmmppppmmmmpppmmmmmmLL_checked : bittt_node_rmmppppmmmmpppmmmmmmLL.check .bittt [((mkRat (347) 500), (mkRat (35631) 40000)), ((mkRat (452013) 1000000), (mkRat (1279841) 2000000)), ((mkRat (28083) 250000), (mkRat (102873) 500000)), ((mkRat (104391) 1000000), (mkRat (143041) 500000)), ((mkRat (119247) 1000000), (mkRat (199183) 1000000)), ((mkRat (251489) 1000000), (mkRat (121753) 250000)), ((mkRat (194057) 500000), (mkRat (190491) 250000)), ((mkRat (25553) 100000), (mkRat (265953) 500000)), ((mkRat (6721) 8000), 1), ((mkRat (10173) 20000), (mkRat (219979) 250000)), ((mkRat (103253) 200000), (mkRat (878843) 1000000)), ((mkRat (229859) 250000), 1), ((mkRat (448293) 1000000), (mkRat (1282017) 2000000)), ((mkRat (28599) 50000), (mkRat (792907) 1000000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  change bittt_node_rmmppppmmmmpppmmmmmmLLEnd.check .bittt bittt_node_rmmppppmmmmpppmmmmmmLLEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true
  rw [bittt_node_rmmppppmmmmpppmmmmmmLLEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
