module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmmmmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rppmmmmpEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (1306063791) 25000000000)),
    .box (0, 3, 9) true ((mkRat (-16708943751) 31250000000)),
    .box (0, 4, 6) false ((mkRat (-256790230289) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-130226890937) 500000000000)),
    .box (0, 6, 8) true ((mkRat (35450173603) 500000000000)),
    .box (0, 6, 9) true ((mkRat (73814433019) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (-174936713513) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-46678157077) 200000000000)),
    .box (1, 3, 9) true ((mkRat (-98624939247) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (240921861) 62500000000)),
    .box (1, 6, 8) true ((mkRat (-177674635153) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-14742111393) 500000000000)),
    .box (1, 7, 9) true ((mkRat (73372420427) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-3983384897) 100000000000)),
    .box (2, 7, 9) true ((mkRat (-79051991671) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-177340869) 200000000000)),
    .box (3, 6, 9) false ((mkRat (42499342323) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-3185471) 195312500)),
    .box (4, 6, 9) true ((mkRat (14450263197) 250000000000)),
    .box (6, 7, 9) true ((mkRat (-384533907) 62500000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(6, 8, 9), [], 2, ((2, 6, 9), true)⟩ 0 2 true], ⟨[(.floor (0, 1, 3) false, ((mkRat (153967) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (132670438527) 250000000000))),
    (.floor (0, 1, 9) false, ((mkRat (69756442987) 250000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408613) 1000000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (348574266071) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (118702730261) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (16706279303) 25000000000))),
    (.floor (0, 4, 7) false, ((mkRat (363578672811) 500000000000))),
    (.floor (0, 4, 9) false, ((mkRat (130226890937) 500000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (26903273003) 200000000000))),
    (.floor (1, 2, 8) true, ((mkRat (472953119747) 1000000000000))),
    (.floor (1, 3, 4) true, ((mkRat (85698491479) 500000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (2, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (179583) 200000))),
    (.cap (0, 1, 4) false .box, ((mkRat (39804392367) 200000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (29205044541) 40000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (256449732263) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (10245326843) 20000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (1865857771) 2000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (16384104983) 20000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (476702819829) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (362483556641) 500000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (72474100089) 100000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (623888089649) 1000000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (779011477291) 1000000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (20733434643) 40000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (82596088449) 125000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (11384040471) 20000000000))),
    (.cap (2, 3, 9) true .box, ((mkRat (254508657069) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (388327701399) 500000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (709781) 1000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (500340139389) 1000000000000))),
    (.cap (2, 7, 9) true .box, ((mkRat (246930873117) 500000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (389795400237) 1000000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [23, 3, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (18601) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [40, 23, 15], ⟨areaIndex (0, 1, 9), false, ((mkRat (544127) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 13, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (446453) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [46, 36, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (67371) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [26, 7, 27, 6, 56], ⟨areaIndex (0, 2, 6), true, ((mkRat (116649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [18, 9, 19, 8, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (116107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [30, 10, 33, 8, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (178101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 21, 8, 62], ⟨areaIndex (1, 3, 4), true, ((mkRat (89953) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [35, 1, 21, 12, 62], ⟨areaIndex (1, 4, 7), true, ((mkRat (141519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [65, 61, 34, 8, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (90323) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [35, 61, 36, 12, 58], ⟨areaIndex (0, 4, 9), true, ((mkRat (280007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [33, 2, 22, 10, 47], ⟨areaIndex (1, 3, 7), true, ((mkRat (175503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 8⟩), [28, 12, 34, 6, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (90361) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [33, 12, 34, 10, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (40143) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 7⟩), [28, 61, 34, 7, 47], ⟨areaIndex (2, 4, 8), true, ((mkRat (306057) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [34, 4, 28, 8, 73, 10, 43], ⟨areaIndex (2, 4, 7), true, ((mkRat (403333) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [67, 15, 35, 59, 21, 71, 46], ⟨areaIndex (1, 7, 9), true, ((mkRat (4967) 40000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [8, 22, 72, 59, 10, 20, 45], ⟨areaIndex (1, 3, 8), true, ((mkRat (201503) 500000))⟩⟩,
    ⟨.relation (.six 1 8 2 4 7 9), [74, 23, 35, 17, 29, 20, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (207281) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 75, 72, 3, 10, 21, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (104819) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 7 8), [2, 27, 22, 63, 59, 26, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (43169) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 8), [12, 27, 34, 63, 61, 26, 47], ⟨areaIndex (2, 4, 6), true, ((mkRat (39101) 200000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [8, 28, 68, 6, 61, 25, 43], ⟨areaIndex (2, 4, 7), true, ((mkRat (6821) 15625))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [26, 68, 28, 64, 27, 72, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (32031) 250000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 7 8), [28, 19, 22, 24, 17, 32, 49], ⟨areaIndex (3, 6, 8), true, ((mkRat (123077) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [59, 35, 23, 12, 15, 67, 58], ⟨areaIndex (0, 1, 9), true, ((mkRat (318203) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [10, 36, 33, 69, 11, 35, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (157483) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 82, 76, 14, 59, 32, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (17111) 100000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [8, 82, 68, 14, 61, 32, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (210937) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [5, 37, 81, 15, 6, 36, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (21931) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 37, 72, 15, 10, 36, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (4357) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [23, 84, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (504203) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [26, 63, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (302649) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [85, 8, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (287899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 92, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (473899) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [26, 79, 86], ⟨areaIndex (1, 2, 7), true, ((mkRat (218393) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [89, 78, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (221031) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [75, 23, 37], ⟨areaIndex (1, 7, 8), true, ((mkRat (12407) 40000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [80, 26, 87], ⟨areaIndex (2, 4, 7), true, ((mkRat (249721) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [77, 88, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (25621) 62500))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [26, 27, 82], ⟨areaIndex (2, 7, 8), true, ((mkRat (78531) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [40, 23, 15, 84, 38, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (809637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [40, 23, 15, 84, 1, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (132109) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 4, false⟩, [40, 23, 15, 84, 5, 16, 55], ⟨areaIndex (2, 4, 9), false, ((mkRat (459783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [40, 23, 15, 84, 11, 95], ⟨areaIndex (3, 8, 9), true, ((mkRat (70713) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 7, true⟩, [41, 26, 14, 63, 2, 94], ⟨areaIndex (1, 6, 7), true, ((mkRat (175423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [41, 26, 14, 63, 90, 17, 96], ⟨areaIndex (1, 6, 8), true, ((mkRat (374871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 4, 7, true⟩, [41, 26, 14, 63, 12, 97], ⟨areaIndex (4, 6, 7), true, ((mkRat (222409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [42, 32, 14, 9, 15, 103, 37], ⟨areaIndex (6, 8, 9), true, ((mkRat (101791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [46, 36, 15, 92, 63, 80, 27], ⟨areaIndex (2, 6, 9), true, ((mkRat (109183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [46, 36, 15, 92, 91, 97, 99], ⟨areaIndex (2, 7, 9), true, ((mkRat (6649) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 36, 15, 92, 10, 72, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (65339) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 8, false⟩, [48, 24, 19, 79, 96, 99, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (31667) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [48, 24, 19, 79, 75, 109, 110], ⟨areaIndex (6, 7, 9), true, ((mkRat (157021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 8), 9, 3, 6, true⟩, [50, 37, 23, 75, 19, 32, 83], ⟨areaIndex (3, 6, 9), true, ((mkRat (20041) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [52, 83, 27, 24, 5, 8, 93], ⟨areaIndex (0, 4, 6), true, ((mkRat (507673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 1, 4, true⟩, [53, 113, 108, 24, 16, 66, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (59907) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 2, false⟩, [54, 106, 26, 80, 5, 91], ⟨areaIndex (0, 2, 6), true, ((mkRat (125113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 4, 7, false⟩, [56, 111, 27, 26, 54, 34], ⟨areaIndex (4, 6, 7), false, ((mkRat (218039) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [58, 37, 36, 35, 16, 94, 17], ⟨areaIndex (1, 2, 9), true, ((mkRat (14369) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [58, 37, 36, 35, 66, 70, 95], ⟨areaIndex (1, 3, 9), true, ((mkRat (4803) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [58, 37, 36, 35, 115, 104, 105], ⟨areaIndex (1, 6, 9), true, ((mkRat (96967) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 4, true⟩, [58, 37, 36, 35, 97, 98], ⟨areaIndex (2, 4, 9), true, ((mkRat (43393) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [26, 116, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (311113) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [88, 118, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (98007) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [103, 119, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (29661) 62500))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [23, 120, 107], ⟨areaIndex (1, 6, 8), true, ((mkRat (15549) 40000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [80, 26, 106], ⟨areaIndex (2, 4, 7), true, ((mkRat (255457) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [121, 88, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (20981) 50000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [26, 27, 111], ⟨areaIndex (2, 7, 8), true, ((mkRat (68867) 200000))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [26, 108, 112], ⟨areaIndex (2, 7, 9), true, ((mkRat (89801) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [85, 103, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (391909) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [33, 0, 124, 10, 43], ⟨areaIndex (1, 3, 7), true, ((mkRat (203319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [130, 10, 33, 8, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (211867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [85, 1, 21, 8, 101], ⟨areaIndex (1, 3, 4), true, ((mkRat (4871) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [35, 1, 21, 12, 101], ⟨areaIndex (1, 4, 7), true, ((mkRat (7217) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 7⟩), [80, 14, 26, 114, 117], ⟨areaIndex (0, 2, 6), true, ((mkRat (74981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 8⟩), [128, 12, 34, 122, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (434151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [129, 12, 35, 122, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (74713) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [124, 15, 23, 11, 40], ⟨areaIndex (3, 8, 9), true, ((mkRat (145567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [129, 36, 88, 35, 102], ⟨areaIndex (7, 8, 9), true, ((mkRat (18967) 200000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 7 8), [34, 135, 128, 114, 127, 14, 54], ⟨areaIndex (0, 6, 8), true, ((mkRat (164599) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [134, 15, 35, 90, 21, 136, 46], ⟨areaIndex (1, 7, 9), true, ((mkRat (138889) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 4 7 9), [12, 23, 35, 90, 137, 20, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (71989) 250000))⟩⟩,
    ⟨.relation (.six 1 8 2 4 7 9), [126, 23, 35, 123, 129, 20, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (244039) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 7 8), [2, 27, 96, 135, 90, 26, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (98489) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 8), [12, 27, 34, 135, 93, 26, 47], ⟨areaIndex (2, 4, 6), true, ((mkRat (211851) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [8, 128, 130, 122, 93, 25, 43], ⟨areaIndex (2, 4, 7), true, ((mkRat (528431) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 6 8), [19, 128, 125, 25, 124, 26, 49], ⟨areaIndex (3, 6, 8), true, ((mkRat (14417) 100000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [90, 35, 23, 12, 15, 134, 58], ⟨areaIndex (0, 1, 9), true, ((mkRat (328223) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [10, 36, 33, 142, 11, 35, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (158503) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 111, 124, 14, 90, 32, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (101047) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [8, 111, 130, 14, 93, 32, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (247477) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [5, 139, 146, 15, 122, 36, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (122537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [23, 148, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (514223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [26, 135, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (167981) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [149, 8, 100], ⟨areaIndex (0, 4, 9), true, ((mkRat (298487) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 155, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (484487) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [26, 144, 150], ⟨areaIndex (1, 2, 7), true, ((mkRat (61509) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [152, 118, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (502917) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [138, 119, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (478717) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [141, 23, 139], ⟨areaIndex (1, 7, 8), true, ((mkRat (81681) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [145, 26, 151], ⟨areaIndex (2, 4, 7), true, ((mkRat (69041) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [143, 152, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (57447) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [40, 23, 15, 148, 11, 159], ⟨areaIndex (3, 8, 9), true, ((mkRat (29219) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 4, 7, true⟩, [40, 23, 15, 148, 12, 134, 58], ⟨areaIndex (4, 7, 9), false, ((mkRat (5609) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 7, 8, false⟩, [40, 23, 15, 148, 136, 160], ⟨areaIndex (7, 8, 9), true, ((mkRat (24229) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [41, 26, 14, 135, 153, 158, 160], ⟨areaIndex (1, 6, 8), true, ((mkRat (392669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [42, 32, 14, 9, 15, 163, 165], ⟨areaIndex (6, 8, 9), true, ((mkRat (2067) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [43, 147, 140, 9, 1, 133, 20], ⟨areaIndex (1, 4, 6), true, ((mkRat (25787) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [46, 36, 15, 155, 135, 145, 27], ⟨areaIndex (2, 6, 9), true, ((mkRat (115553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [46, 36, 15, 155, 154, 161, 128], ⟨areaIndex (2, 7, 9), true, ((mkRat (73433) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 36, 15, 155, 10, 132, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (33027) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 8, false⟩, [48, 24, 19, 144, 160, 128, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (33061) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [48, 24, 19, 144, 141, 170, 171], ⟨areaIndex (6, 7, 9), true, ((mkRat (168157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [52, 147, 27, 24, 5, 8, 156], ⟨areaIndex (0, 4, 6), true, ((mkRat (509403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 4, 7, false⟩, [57, 173, 169, 26, 54, 35], ⟨areaIndex (4, 6, 7), false, ((mkRat (431169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [58, 165, 36, 35, 16, 157, 158], ⟨areaIndex (1, 2, 9), true, ((mkRat (307719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [58, 165, 36, 35, 133, 131, 159], ⟨areaIndex (1, 3, 9), true, ((mkRat (16537) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [58, 165, 36, 35, 168, 150, 166], ⟨areaIndex (1, 6, 9), true, ((mkRat (209313) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [152, 176, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (65407) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [163, 177, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (503687) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [23, 178, 167], ⟨areaIndex (1, 6, 8), true, ((mkRat (405663) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [141, 23, 165], ⟨areaIndex (1, 7, 8), true, ((mkRat (65761) 200000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [26, 27, 172], ⟨areaIndex (2, 7, 8), true, ((mkRat (70261) 200000))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [26, 169, 173], ⟨areaIndex (2, 7, 9), true, ((mkRat (37671) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [149, 163, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (198799) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 36, 165], ⟨areaIndex (4, 7, 8), true, ((mkRat (70729) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [33, 0, 180, 10, 43], ⟨areaIndex (1, 3, 7), true, ((mkRat (8481) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [185, 10, 33, 8, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (3337) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [149, 1, 21, 8, 101], ⟨areaIndex (1, 3, 4), true, ((mkRat (9751) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 7⟩), [145, 14, 26, 174, 175], ⟨areaIndex (0, 2, 6), true, ((mkRat (155569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 8⟩), [183, 12, 186, 154, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (225649) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [180, 15, 23, 11, 40], ⟨areaIndex (3, 8, 9), true, ((mkRat (5971) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [184, 36, 152, 35, 102], ⟨areaIndex (7, 8, 9), true, ((mkRat (50491) 500000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 7 8), [186, 190, 183, 174, 162, 14, 54], ⟨areaIndex (0, 6, 8), true, ((mkRat (8553) 25000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [134, 15, 35, 153, 21, 191, 46], ⟨areaIndex (1, 7, 9), true, ((mkRat (71187) 500000))⟩⟩,
    ⟨.relation (.six 1 8 2 4 7 9), [161, 23, 35, 179, 184, 20, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (260571) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 7 8), [2, 27, 182, 190, 153, 26, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (204663) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 8), [12, 27, 186, 190, 156, 26, 47], ⟨areaIndex (2, 4, 6), true, ((mkRat (216209) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 6 8), [19, 183, 181, 25, 180, 26, 49], ⟨areaIndex (3, 6, 8), true, ((mkRat (150499) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [153, 35, 23, 12, 15, 134, 58], ⟨areaIndex (0, 1, 9), true, ((mkRat (165307) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [10, 36, 33, 155, 11, 35, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (31971) 200000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 172, 180, 14, 153, 32, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (52649) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [8, 172, 185, 14, 156, 32, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (128097) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [5, 193, 161, 15, 154, 36, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (129927) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [23, 200, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (258307) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [26, 190, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (341569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [201, 8, 100], ⟨areaIndex (0, 4, 9), true, ((mkRat (299839) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 207, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (485839) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [26, 197, 202], ⟨areaIndex (1, 2, 7), true, ((mkRat (508259) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [204, 176, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (265323) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [192, 177, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (506867) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [195, 23, 193], ⟨areaIndex (1, 7, 8), true, ((mkRat (84089) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [198, 26, 203], ⟨areaIndex (2, 4, 7), true, ((mkRat (565403) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [196, 204, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (241749) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 193], ⟨areaIndex (4, 7, 8), true, ((mkRat (143491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [40, 23, 15, 200, 11, 211], ⟨areaIndex (3, 8, 9), true, ((mkRat (1871) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [42, 32, 14, 9, 15, 216, 193], ⟨areaIndex (6, 8, 9), true, ((mkRat (104739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [43, 199, 194, 9, 1, 189, 20], ⟨areaIndex (1, 4, 6), true, ((mkRat (32603) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [46, 36, 15, 207, 190, 198, 27], ⟨areaIndex (2, 6, 9), true, ((mkRat (116831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 36, 15, 207, 10, 188, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (132327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 8, false⟩, [48, 24, 19, 197, 212, 183, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (8389) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [48, 24, 19, 197, 195, 184, 220], ⟨areaIndex (6, 7, 9), true, ((mkRat (170253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [52, 199, 27, 24, 5, 8, 208], ⟨areaIndex (0, 4, 6), true, ((mkRat (63703) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 4, 7, false⟩, [57, 222, 219, 26, 54, 35], ⟨areaIndex (4, 6, 7), false, ((mkRat (429159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [58, 193, 36, 35, 16, 209, 210], ⟨areaIndex (1, 2, 9), true, ((mkRat (318197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [58, 193, 36, 35, 189, 187, 211], ⟨areaIndex (1, 3, 9), true, ((mkRat (273479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [58, 193, 36, 35, 218, 202, 181], ⟨areaIndex (1, 6, 9), true, ((mkRat (107607) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [204, 225, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (135281) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [216, 226, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (516159) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [23, 227, 217], ⟨areaIndex (1, 6, 8), true, ((mkRat (412953) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [26, 27, 221], ⟨areaIndex (2, 7, 8), true, ((mkRat (17689) 50000))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [26, 219, 222], ⟨areaIndex (2, 7, 9), true, ((mkRat (95021) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [201, 216, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (80507) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [33, 0, 229, 10, 43], ⟨areaIndex (1, 3, 7), true, ((mkRat (43151) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [233, 10, 33, 8, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (43009) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [201, 1, 21, 8, 101], ⟨areaIndex (1, 3, 4), true, ((mkRat (195257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [235, 207, 35, 8, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (8013) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 7⟩), [198, 14, 26, 223, 224], ⟨areaIndex (0, 2, 6), true, ((mkRat (15729) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [232, 36, 204, 35, 102], ⟨areaIndex (7, 8, 9), true, ((mkRat (103159) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 7 8), [215, 238, 231, 223, 214, 14, 54], ⟨areaIndex (0, 6, 8), true, ((mkRat (174079) 500000))⟩⟩,
    ⟨.relation (.six 1 8 2 4 7 9), [213, 23, 35, 228, 232, 20, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (33341) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 7 8), [2, 27, 212, 238, 205, 26, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (207389) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 8), [12, 27, 215, 238, 208, 26, 47], ⟨areaIndex (2, 4, 6), true, ((mkRat (217937) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 6 8), [19, 231, 230, 25, 229, 26, 49], ⟨areaIndex (3, 6, 8), true, ((mkRat (76577) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 7 9), [134, 204, 35, 228, 21, 231, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (143677) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [205, 35, 23, 12, 15, 134, 58], ⟨areaIndex (0, 1, 9), true, ((mkRat (20699) 62500))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 221, 229, 14, 205, 32, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (13357) 62500))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [8, 221, 233, 14, 208, 32, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (12967) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [5, 239, 213, 15, 206, 36, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (66341) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 239, 235, 15, 10, 36, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (150941) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [23, 246, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (8081) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [26, 238, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (34329) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [237, 8, 100], ⟨areaIndex (0, 4, 9), true, ((mkRat (75061) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 253, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (121561) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [26, 242, 247], ⟨areaIndex (1, 2, 7), true, ((mkRat (514101) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [249, 225, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (543879) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [250, 226, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (25871) 50000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [245, 23, 239], ⟨areaIndex (1, 7, 8), true, ((mkRat (84959) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [243, 26, 248], ⟨areaIndex (2, 4, 7), true, ((mkRat (570277) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [241, 249, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (49241) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 239], ⟨areaIndex (4, 7, 8), true, ((mkRat (289159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [40, 23, 15, 246, 11, 257], ⟨areaIndex (3, 8, 9), true, ((mkRat (6041) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [42, 32, 14, 9, 15, 262, 239], ⟨areaIndex (6, 8, 9), true, ((mkRat (52689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [43, 244, 240, 9, 1, 236, 20], ⟨areaIndex (1, 4, 6), true, ((mkRat (131161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [46, 36, 15, 253, 238, 243, 27], ⟨areaIndex (2, 6, 9), true, ((mkRat (58637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 36, 15, 253, 10, 235, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (33129) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 8, false⟩, [48, 24, 19, 242, 258, 231, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (168667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [48, 24, 19, 242, 245, 232, 266], ⟨areaIndex (6, 7, 9), true, ((mkRat (171083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [52, 244, 27, 24, 5, 8, 254], ⟨areaIndex (0, 4, 6), true, ((mkRat (50969) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 4, 7, false⟩, [57, 268, 265, 26, 54, 35], ⟨areaIndex (4, 6, 7), false, ((mkRat (214231) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [58, 239, 36, 35, 16, 255, 256], ⟨areaIndex (1, 2, 9), true, ((mkRat (80687) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [58, 239, 36, 35, 236, 234, 257], ⟨areaIndex (1, 3, 9), true, ((mkRat (277011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [58, 239, 36, 35, 264, 247, 230], ⟨areaIndex (1, 6, 9), true, ((mkRat (27261) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [249, 271, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (54843) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [262, 272, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (130259) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [23, 273, 263], ⟨areaIndex (1, 6, 8), true, ((mkRat (208233) 500000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [26, 27, 267], ⟨areaIndex (2, 7, 8), true, ((mkRat (354667) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [26, 265, 268], ⟨areaIndex (2, 7, 9), true, ((mkRat (381357) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [237, 262, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (80857) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [33, 0, 275, 10, 43], ⟨areaIndex (1, 3, 7), true, ((mkRat (217213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [279, 10, 33, 8, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (13473) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [237, 1, 21, 8, 101], ⟨areaIndex (1, 3, 4), true, ((mkRat (195329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [281, 253, 35, 8, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (160517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 7⟩), [243, 14, 26, 269, 270], ⟨areaIndex (0, 2, 6), true, ((mkRat (31587) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [278, 36, 249, 35, 102], ⟨areaIndex (7, 8, 9), true, ((mkRat (51987) 500000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 7 8), [261, 284, 277, 269, 260, 14, 54], ⟨areaIndex (0, 6, 8), true, ((mkRat (350519) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 2 4 7 9), [259, 23, 35, 274, 278, 20, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (134571) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 7 8), [2, 27, 258, 284, 251, 26, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (5213) 25000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 8), [12, 27, 261, 284, 254, 26, 47], ⟨areaIndex (2, 4, 6), true, ((mkRat (218719) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [8, 277, 279, 252, 254, 25, 54], ⟨areaIndex (0, 3, 8), true, ((mkRat (41911) 62500))⟩⟩,
    ⟨.relation (.six 2 7 1 3 6 8), [19, 277, 276, 25, 275, 26, 49], ⟨areaIndex (3, 6, 8), true, ((mkRat (154261) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 7 9), [134, 249, 35, 274, 21, 277, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (145311) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [251, 35, 23, 12, 15, 134, 58], ⟨areaIndex (0, 1, 9), true, ((mkRat (8283) 25000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 267, 275, 14, 251, 32, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (5371) 25000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [8, 267, 279, 14, 254, 32, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (130229) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [5, 285, 259, 15, 252, 36, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (5347) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 285, 281, 15, 10, 36, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (37951) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [23, 293, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (12933) 25000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [26, 284, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (68787) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [283, 8, 100], ⟨areaIndex (0, 4, 9), true, ((mkRat (300501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 300, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (486501) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [26, 288, 294], ⟨areaIndex (1, 2, 7), true, ((mkRat (12909) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [296, 271, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (549423) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [297, 272, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (104363) 200000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [292, 23, 285], ⟨areaIndex (1, 7, 8), true, ((mkRat (68457) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [289, 26, 295], ⟨areaIndex (2, 4, 7), true, ((mkRat (572177) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [287, 296, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (495817) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 285], ⟨areaIndex (4, 7, 8), true, ((mkRat (144987) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [40, 23, 15, 293, 290, 304], ⟨areaIndex (3, 8, 9), true, ((mkRat (151881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [42, 32, 14, 9, 15, 309, 285], ⟨areaIndex (6, 8, 9), true, ((mkRat (105681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [43, 291, 286, 9, 1, 282, 20], ⟨areaIndex (1, 4, 6), true, ((mkRat (65723) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [46, 36, 15, 300, 284, 289, 27], ⟨areaIndex (2, 6, 9), true, ((mkRat (117457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 36, 15, 300, 10, 281, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (132583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 8, false⟩, [48, 24, 19, 288, 305, 277, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (33833) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [48, 24, 19, 288, 292, 278, 313], ⟨areaIndex (6, 7, 9), true, ((mkRat (171563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [52, 291, 27, 24, 5, 8, 301], ⟨areaIndex (0, 4, 6), true, ((mkRat (127433) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 4, 7, false⟩, [57, 315, 312, 26, 54, 35], ⟨areaIndex (4, 6, 7), false, ((mkRat (17127) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [58, 285, 36, 35, 16, 302, 303], ⟨areaIndex (1, 2, 9), true, ((mkRat (32461) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [58, 285, 36, 35, 282, 280, 304], ⟨areaIndex (1, 3, 9), true, ((mkRat (55689) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [58, 285, 36, 35, 311, 294, 276], ⟨areaIndex (1, 6, 9), true, ((mkRat (13709) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [296, 318, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (110257) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [309, 319, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (261663) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [23, 320, 310], ⟨areaIndex (1, 6, 8), true, ((mkRat (16721) 40000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [26, 27, 314], ⟨areaIndex (2, 7, 8), true, ((mkRat (71033) 200000))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [26, 312, 315], ⟨areaIndex (2, 7, 9), true, ((mkRat (19101) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [283, 309, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (202699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [33, 0, 322, 10, 43], ⟨areaIndex (1, 3, 7), true, ((mkRat (108949) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [326, 10, 33, 8, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (215901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [283, 1, 21, 8, 101], ⟨areaIndex (1, 3, 4), true, ((mkRat (97687) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [328, 300, 35, 8, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (4017) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 7⟩), [289, 14, 26, 316, 317], ⟨areaIndex (0, 2, 6), true, ((mkRat (7911) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [325, 36, 296, 35, 102], ⟨areaIndex (7, 8, 9), true, ((mkRat (104309) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 7 8), [308, 331, 324, 316, 307, 14, 54], ⟨areaIndex (0, 6, 8), true, ((mkRat (70309) 200000))⟩⟩,
    ⟨.relation (.six 1 8 2 4 7 9), [306, 23, 35, 321, 325, 20, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (135057) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 7 8), [2, 27, 305, 331, 298, 26, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (104603) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 8), [12, 27, 308, 331, 301, 26, 47], ⟨areaIndex (2, 4, 6), true, ((mkRat (219043) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [8, 324, 326, 299, 301, 25, 54], ⟨areaIndex (0, 3, 8), true, ((mkRat (134409) 200000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 6 8), [19, 324, 323, 25, 322, 26, 49], ⟨areaIndex (3, 6, 8), true, ((mkRat (7739) 50000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 7 9), [134, 296, 35, 321, 21, 324, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (4561) 31250))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [298, 35, 23, 12, 15, 134, 58], ⟨areaIndex (0, 1, 9), true, ((mkRat (331353) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 314, 322, 14, 298, 32, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (215411) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [8, 314, 326, 14, 301, 32, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (261101) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [5, 332, 306, 15, 299, 36, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (134067) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 332, 328, 15, 10, 36, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (15217) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [23, 340, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (517353) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [26, 331, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (17211) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [330, 8, 100], ⟨areaIndex (0, 4, 9), true, ((mkRat (37583) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 347, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (60833) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [26, 335, 341], ⟨areaIndex (1, 2, 7), true, ((mkRat (517617) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [343, 318, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (551677) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [344, 319, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (104723) 200000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [339, 23, 332], ⟨areaIndex (1, 7, 8), true, ((mkRat (343261) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [336, 26, 342], ⟨areaIndex (2, 4, 7), true, ((mkRat (71643) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [334, 343, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (497181) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 332], ⟨areaIndex (4, 7, 8), true, ((mkRat (290309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [40, 23, 15, 340, 337, 351], ⟨areaIndex (3, 8, 9), true, ((mkRat (152297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [42, 32, 14, 9, 15, 356, 332], ⟨areaIndex (6, 8, 9), true, ((mkRat (52909) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [43, 338, 333, 9, 1, 329, 20], ⟨areaIndex (1, 4, 6), true, ((mkRat (16447) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [46, 36, 15, 347, 331, 336, 27], ⟨areaIndex (2, 6, 9), true, ((mkRat (23507) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 36, 15, 347, 10, 328, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (66313) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 8, false⟩, [48, 24, 19, 335, 352, 324, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (21173) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [48, 24, 19, 335, 339, 325, 360], ⟨areaIndex (6, 7, 9), true, ((mkRat (42947) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [52, 338, 27, 24, 5, 8, 348], ⟨areaIndex (0, 4, 6), true, ((mkRat (509759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 4, 7, false⟩, [57, 362, 359, 26, 54, 35], ⟨areaIndex (4, 6, 7), false, ((mkRat (107013) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [58, 332, 36, 35, 16, 349, 350], ⟨areaIndex (1, 2, 9), true, ((mkRat (40681) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [58, 332, 36, 35, 329, 327, 351], ⟨areaIndex (1, 3, 9), true, ((mkRat (279061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [58, 332, 36, 35, 358, 341, 323], ⟨areaIndex (1, 6, 9), true, ((mkRat (2749) 12500))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [343, 365, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (110503) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [356, 366, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (262179) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [23, 367, 357], ⟨areaIndex (1, 6, 8), true, ((mkRat (209369) 500000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [26, 27, 361], ⟨areaIndex (2, 7, 8), true, ((mkRat (44423) 125000))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [26, 359, 362], ⟨areaIndex (2, 7, 9), true, ((mkRat (382323) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [330, 356, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (405977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [33, 0, 369, 10, 43], ⟨areaIndex (1, 3, 7), true, ((mkRat (109103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [373, 10, 33, 8, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (108037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [330, 1, 21, 8, 101], ⟨areaIndex (1, 3, 4), true, ((mkRat (195403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [375, 347, 35, 8, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (160771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 7⟩), [336, 14, 26, 363, 364], ⟨areaIndex (0, 2, 6), true, ((mkRat (158341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [369, 15, 23, 337, 40], ⟨areaIndex (3, 8, 9), true, ((mkRat (19049) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [372, 36, 343, 35, 102], ⟨areaIndex (7, 8, 9), true, ((mkRat (104449) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 7 8), [355, 378, 371, 363, 354, 14, 54], ⟨areaIndex (0, 6, 8), true, ((mkRat (175989) 500000))⟩⟩,
    ⟨.relation (.six 1 8 2 4 7 9), [353, 23, 35, 368, 372, 20, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (135281) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 7 8), [2, 27, 352, 378, 345, 26, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (209481) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 8), [12, 27, 355, 378, 348, 26, 47], ⟨areaIndex (2, 4, 6), true, ((mkRat (109593) 500000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [8, 371, 373, 346, 348, 25, 54], ⟨areaIndex (0, 3, 8), true, ((mkRat (672737) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 6 8), [19, 371, 370, 25, 369, 26, 49], ⟨areaIndex (3, 6, 8), true, ((mkRat (31003) 200000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 7 9), [134, 343, 35, 368, 21, 371, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (73111) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [345, 35, 23, 12, 15, 134, 58], ⟨areaIndex (0, 1, 9), true, ((mkRat (331361) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 361, 369, 14, 345, 32, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (215661) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [8, 361, 373, 14, 348, 32, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (130699) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [5, 380, 353, 15, 346, 36, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (134249) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [23, 388, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (517361) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [26, 378, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (344341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [377, 8, 100], ⟨areaIndex (0, 4, 9), true, ((mkRat (60151) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 394, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (97351) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [26, 383, 389], ⟨areaIndex (1, 2, 7), true, ((mkRat (259071) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [391, 365, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (552697) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [379, 366, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (524453) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [387, 23, 380], ⟨areaIndex (1, 7, 8), true, ((mkRat (343671) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [384, 26, 390], ⟨areaIndex (2, 4, 7), true, ((mkRat (35849) 62500))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [382, 391, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (497811) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 380], ⟨areaIndex (4, 7, 8), true, ((mkRat (290449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [40, 23, 15, 388, 385, 398], ⟨areaIndex (3, 8, 9), true, ((mkRat (38123) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [42, 32, 14, 9, 15, 403, 380], ⟨areaIndex (6, 8, 9), true, ((mkRat (105879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [43, 386, 381, 9, 1, 376, 20], ⟨areaIndex (1, 4, 6), true, ((mkRat (65817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [46, 36, 15, 394, 378, 384, 27], ⟨areaIndex (2, 6, 9), true, ((mkRat (117569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 36, 15, 394, 10, 375, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (16581) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 8, false⟩, [48, 24, 19, 383, 399, 371, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (84739) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [48, 24, 19, 383, 387, 372, 407], ⟨areaIndex (6, 7, 9), true, ((mkRat (171889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [52, 386, 27, 24, 5, 8, 395], ⟨areaIndex (0, 4, 6), true, ((mkRat (509773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 4, 7, false⟩, [57, 409, 406, 26, 54, 35], ⟨areaIndex (4, 6, 7), false, ((mkRat (427999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [58, 380, 36, 35, 16, 396, 397], ⟨areaIndex (1, 2, 9), true, ((mkRat (40727) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [58, 380, 36, 35, 376, 374, 398], ⟨areaIndex (1, 3, 9), true, ((mkRat (5587) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [58, 380, 36, 35, 405, 389, 370], ⟨areaIndex (1, 6, 9), true, ((mkRat (11009) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [391, 412, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (110613) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [403, 413, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (262421) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [23, 414, 404], ⟨areaIndex (1, 6, 8), true, ((mkRat (419059) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [26, 27, 408], ⟨areaIndex (2, 7, 8), true, ((mkRat (177739) 500000))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [26, 406, 409], ⟨areaIndex (2, 7, 9), true, ((mkRat (191229) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [377, 403, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (406263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [33, 0, 416, 10, 43], ⟨areaIndex (1, 3, 7), true, ((mkRat (218351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [420, 10, 33, 8, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (1351) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [377, 1, 21, 8, 101], ⟨areaIndex (1, 3, 4), true, ((mkRat (195419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [422, 394, 35, 8, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (160819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 7⟩), [384, 14, 26, 410, 411], ⟨areaIndex (0, 2, 6), true, ((mkRat (31679) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [416, 15, 23, 385, 40], ⟨areaIndex (3, 8, 9), true, ((mkRat (152541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [419, 36, 391, 35, 102], ⟨areaIndex (7, 8, 9), true, ((mkRat (104513) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 7 8), [402, 425, 418, 410, 401, 14, 54], ⟨areaIndex (0, 6, 8), true, ((mkRat (35217) 100000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 7 8), [2, 27, 399, 425, 392, 26, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (209597) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 8), [12, 27, 402, 425, 395, 26, 47], ⟨areaIndex (2, 4, 6), true, ((mkRat (877) 4000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [8, 418, 420, 393, 395, 25, 54], ⟨areaIndex (0, 3, 8), true, ((mkRat (673053) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 6 8), [19, 418, 417, 25, 416, 26, 49], ⟨areaIndex (3, 6, 8), true, ((mkRat (77561) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 7 9), [134, 391, 35, 415, 21, 418, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (146343) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [60, 58, 392, 35, 15, 134, 12], ⟨areaIndex (1, 8, 9), false, ((mkRat (207053) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [392, 35, 23, 12, 15, 134, 58], ⟨areaIndex (0, 1, 9), true, ((mkRat (331363) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 408, 416, 14, 392, 32, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (215773) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [8, 408, 420, 14, 395, 32, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (261531) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [5, 427, 400, 15, 393, 36, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (134331) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [23, 435, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (517363) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [26, 425, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (68879) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [424, 8, 100], ⟨areaIndex (0, 4, 9), true, ((mkRat (300803) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 441, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (486803) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [26, 429, 436], ⟨areaIndex (1, 2, 7), true, ((mkRat (51837) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [438, 412, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (553147) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [426, 413, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (524891) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [433, 23, 427], ⟨areaIndex (1, 7, 8), true, ((mkRat (21491) 62500))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [430, 26, 437], ⟨areaIndex (2, 4, 7), true, ((mkRat (573781) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 427], ⟨areaIndex (4, 7, 8), true, ((mkRat (290513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [40, 23, 15, 435, 431, 445], ⟨areaIndex (3, 8, 9), true, ((mkRat (38147) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [42, 32, 14, 9, 15, 449, 427], ⟨areaIndex (6, 8, 9), true, ((mkRat (26477) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [43, 432, 428, 9, 1, 423, 20], ⟨areaIndex (1, 4, 6), true, ((mkRat (65831) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [46, 36, 15, 441, 425, 430, 27], ⟨areaIndex (2, 6, 9), true, ((mkRat (7349) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 36, 15, 441, 10, 422, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (132659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 8, false⟩, [48, 24, 19, 429, 446, 418, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (2119) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [48, 24, 19, 429, 433, 419, 453], ⟨areaIndex (6, 7, 9), true, ((mkRat (34387) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [52, 432, 27, 24, 5, 8, 442], ⟨areaIndex (0, 4, 6), true, ((mkRat (509781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 4, 7, false⟩, [57, 455, 452, 26, 54, 35], ⟨areaIndex (4, 6, 7), false, ((mkRat (17119) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [58, 427, 36, 35, 16, 443, 444], ⟨areaIndex (1, 2, 9), true, ((mkRat (162989) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [58, 427, 36, 35, 423, 421, 445], ⟨areaIndex (1, 3, 9), true, ((mkRat (279497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [58, 427, 36, 35, 451, 436, 417], ⟨areaIndex (1, 6, 9), true, ((mkRat (110149) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [438, 458, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (553309) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [449, 459, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (105017) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [23, 460, 450], ⟨areaIndex (1, 6, 8), true, ((mkRat (209603) 500000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [26, 27, 454], ⟨areaIndex (2, 7, 8), true, ((mkRat (1111) 3125))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [26, 452, 455], ⟨areaIndex (2, 7, 9), true, ((mkRat (382519) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [424, 449, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (406407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [33, 0, 462, 10, 43], ⟨areaIndex (1, 3, 7), true, ((mkRat (27303) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [466, 10, 33, 8, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (216203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [468, 441, 35, 8, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (160843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 7⟩), [430, 14, 26, 456, 457], ⟨areaIndex (0, 2, 6), true, ((mkRat (7921) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [465, 36, 438, 35, 102], ⟨areaIndex (7, 8, 9), true, ((mkRat (52271) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 7 8), [2, 27, 446, 470, 439, 26, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (209649) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 8), [12, 27, 448, 470, 442, 26, 47], ⟨areaIndex (2, 4, 6), true, ((mkRat (2741) 12500))⟩⟩,
    ⟨.relation (.six 2 7 1 3 6 8), [19, 464, 463, 25, 462, 26, 49], ⟨areaIndex (3, 6, 8), true, ((mkRat (77587) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 7 9), [134, 438, 35, 461, 21, 464, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (146397) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [5, 471, 447, 15, 440, 36, 45], ⟨areaIndex (2, 8, 9), true, ((mkRat (4199) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [26, 470, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (17221) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [469, 8, 100], ⟨areaIndex (0, 4, 9), true, ((mkRat (300827) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [36, 478, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (486827) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [475, 23, 471], ⟨areaIndex (1, 7, 8), true, ((mkRat (343939) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 471], ⟨areaIndex (4, 7, 8), true, ((mkRat (145271) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [40, 23, 15, 435, 10, 467, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (132667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [46, 36, 15, 478, 470, 473, 27], ⟨areaIndex (2, 6, 9), true, ((mkRat (117591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 8, false⟩, [48, 24, 19, 472, 480, 464, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (84769) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [48, 24, 19, 472, 475, 465, 482], ⟨areaIndex (6, 7, 9), true, ((mkRat (171957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [52, 474, 27, 24, 5, 8, 479], ⟨areaIndex (0, 4, 6), true, ((mkRat (101957) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 4, 7, false⟩, [57, 485, 483, 26, 54, 35], ⟨areaIndex (4, 6, 7), false, ((mkRat (106991) 250000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [26, 27, 484], ⟨areaIndex (2, 7, 8), true, ((mkRat (177769) 500000))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [26, 483, 485], ⟨areaIndex (2, 7, 9), true, ((mkRat (95637) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 7⟩), [473, 14, 26, 486, 487], ⟨areaIndex (0, 2, 6), true, ((mkRat (158431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 8⟩), [488, 12, 481, 477, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (115431) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [489, 36, 476, 35, 102], ⟨areaIndex (7, 8, 9), true, ((mkRat (26139) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [26, 490, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (344431) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [58, 35, 492], ⟨areaIndex (4, 8, 9), false, ((mkRat (2403) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 8, true⟩, [58, 492, 36, 35, 46, 491], ⟨areaIndex (0, 8, 9), false, ((mkRat (268871) 1000000))⟩⟩]⟩, .lift ⟨[.rectangle 1 9 true false,
    .rectangle 1 9 false true,
    .rectangle 1 11 false false,
    .rectangle 3 9 true false,
    .rectangle 3 11 false false,
    .rectangle 3 13 true false,
    .rectangle 8 11 false true,
    .rectangle 9 10 false false,
    .rectangle 8 13 false true,
    .rectangle 9 12 true true,
    .rectangle 10 13 false false,
    .rectangle 11 12 false true,
    .rectangle 0 3 false true,
    .rectangle 0 10 false true,
    .rectangle 0 12 false false,
    .identity [(1, [.coordinate 1, .coordinate 9]), (-1, [.coordinate 1, .coordinate 11]), (1, [.coordinate 8, .coordinate 11]), (-1, [.coordinate 9, .coordinate 10]), (-1, [.area (2, 7, 8) true])],
    .identity [(1, [.coordinate 3, .coordinate 9]), (-1, [.coordinate 3, .coordinate 13]), (-1, [.coordinate 8]), (1, [.coordinate 8, .coordinate 13]), (-1, [.coordinate 9, .coordinate 12]), (1, [.coordinate 12]), (-1, [.area (4, 7, 9) true])],
    .identity [(-1, [.coordinate 3, .coordinate 11]), (1, [.coordinate 3, .coordinate 13]), (1, [.coordinate 10]), (-1, [.coordinate 10, .coordinate 13]), (1, [.coordinate 11, .coordinate 12]), (-1, [.coordinate 12]), (-1, [.area (4, 8, 9) false])],
    .identity [(1, [.coordinate 0, .coordinate 10]), (-1, [.coordinate 0, .coordinate 12]), (-1, [.coordinate 10, .coordinate 13]), (1, [.coordinate 11, .coordinate 12]), (-1, [.area (1, 8, 9) false])],
    .identity [(1, [.coordinate 1, .coordinate 9]), (-1, [.area (0, 2, 7) true])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.area (0, 1, 4) false])],
    .identity [(1, [.coordinate 10, .coordinate 13]), (-1, [.coordinate 11, .coordinate 12]), (-1, [.area (0, 8, 9) true])]], [96, 74, 91, 78, 100, 22, 55, 91, 78, 78, 98, 98, 37, 45, 45, 91, 78, 100, 45, 78, 37, 47], [((mkRat (12461568000503) 500000000000), []), ((mkRat (883) 62500), [0]), ((mkRat (312707) 500000), [1]), (-1, [1, 9]), ((mkRat (-319801) 1000000), [3]), ((mkRat (917987) 40000), [8]), (36, [8, 11]), ((mkRat (490559) 1000000), [9]), ((mkRat (16821) 1000000), [10]), ((mkRat (13301) 40000), [11]), ((mkRat (429631) 1000000), [12]), ((mkRat (293279) 500000), [13]), (-37, [28]), (-78, [41]), (-47, [103]), (-45, [203]), (-91, [292]), (-78, [493]), (-100, [503])], [1, 15, 23, 35, 36, 39, 41, 56, 164, 434, 488, 493, 494, 495]⟩⟩

def ppmp_node_rppmmmmpEndInput : Box := [((mkRat (153967) 250000), (mkRat (179583) 200000)), ((mkRat (408613) 1000000), (mkRat (845083) 1000000)), ((mkRat (2197) 20000), (mkRat (28411) 125000)), ((mkRat (51677) 500000), (mkRat (221649) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (359777) 1000000), (mkRat (162581) 200000)), ((mkRat (132521) 1000000), (mkRat (464639) 1000000)), ((mkRat (861681) 1000000), 1), ((mkRat (450823) 1000000), (mkRat (303461) 500000)), ((mkRat (61057) 100000), (mkRat (162627) 200000)), ((mkRat (853067) 1000000), 1), ((mkRat (453061) 1000000), (mkRat (173809) 250000)), ((mkRat (138541) 200000), (mkRat (434487) 500000))]

def ppmp_node_rppmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))))

def ppmp_node_rppmmmmpEndSignData1 : List SignStep := (ppmp_node_rppmmmmpEnd.signs.drop 0).take 8
def ppmp_node_rppmmmmpEndFacts1 : List SFact := ppmp_node_rppmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmmmpEndFacts0
theorem ppmp_node_rppmmmmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts0 ppmp_node_rppmmmmpEndSignData1 = some ppmp_node_rppmmmmpEndFacts1 := by
  decide +kernel

def ppmp_node_rppmmmmpEndSignData2 : List SignStep := (ppmp_node_rppmmmmpEnd.signs.drop 8).take 8
def ppmp_node_rppmmmmpEndFacts2 : List SFact := ppmp_node_rppmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmmmpEndFacts1
theorem ppmp_node_rppmmmmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts1 ppmp_node_rppmmmmpEndSignData2 = some ppmp_node_rppmmmmpEndFacts2 := by
  decide +kernel

def ppmp_node_rppmmmmpEndSignData3 : List SignStep := (ppmp_node_rppmmmmpEnd.signs.drop 16).take 7
def ppmp_node_rppmmmmpEndFacts3 : List SFact := ppmp_node_rppmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmmmpEndFacts2
theorem ppmp_node_rppmmmmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts2 ppmp_node_rppmmmmpEndSignData3 = some ppmp_node_rppmmmmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts0 ppmp_node_rppmmmmpEnd.signs = some ppmp_node_rppmmmmpEndFacts3 := by
  let chunks := ppmp_node_rppmmmmpEndSignData1 ++ (ppmp_node_rppmmmmpEndSignData2 ++ (ppmp_node_rppmmmmpEndSignData3))
  have hSteps : chunks = ppmp_node_rppmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts0 steps = some ppmp_node_rppmmmmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rppmmmmpEndSigns1_checked (replaySigns_compose ppmp_node_rppmmmmpEndSigns2_checked (ppmp_node_rppmmmmpEndSigns3_checked)))

theorem ppmp_node_rppmmmmpEndSeeds0_checked :
    (listSlice ppmp_node_rppmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndSeeds1_checked :
    (listSlice ppmp_node_rppmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndSeeds2_checked :
    (listSlice ppmp_node_rppmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndSeeds3_checked :
    (listSlice ppmp_node_rppmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndSeeds4_checked :
    (listSlice ppmp_node_rppmmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndSeeds5_checked :
    (listSlice ppmp_node_rppmmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndSeeds6_checked :
    (listSlice ppmp_node_rppmmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndSeeds7_checked :
    (listSlice ppmp_node_rppmmmmpEnd.area.seeds (56,3)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndSeeds_checked : ppmp_node_rppmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmmmmpEndSeeds0_checked, ppmp_node_rppmmmmpEndSeeds1_checked, ppmp_node_rppmmmmpEndSeeds2_checked, ppmp_node_rppmmmmpEndSeeds3_checked, ppmp_node_rppmmmmpEndSeeds4_checked, ppmp_node_rppmmmmpEndSeeds5_checked, ppmp_node_rppmmmmpEndSeeds6_checked, ppmp_node_rppmmmmpEndSeeds7_checked]

def ppmp_node_rppmmmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (153967) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (132670438527) 250000000000))⟩,
    ⟨19, true, ((mkRat (69756442987) 250000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408613) 1000000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨28, true, ((mkRat (348574266071) 1000000000000))⟩,
    ⟨34, true, ((mkRat (118702730261) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (16706279303) 25000000000))⟩,
    ⟨47, true, ((mkRat (363578672811) 500000000000))⟩,
    ⟨49, true, ((mkRat (130226890937) 500000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (26903273003) 200000000000))⟩,
    ⟨128, true, ((mkRat (472953119747) 1000000000000))⟩,
    ⟨134, true, ((mkRat (85698491479) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨279, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (179583) 200000))⟩,
    ⟨14, false, ((mkRat (39804392367) 200000000000))⟩,
    ⟨18, false, ((mkRat (29205044541) 40000000000))⟩,
    ⟨27, false, ((mkRat (256449732263) 500000000000))⟩,
    ⟨37, false, ((mkRat (10245326843) 20000000000))⟩,
    ⟨38, false, ((mkRat (1865857771) 2000000000))⟩,
    ⟨39, false, ((mkRat (16384104983) 20000000000))⟩,
    ⟨47, false, ((mkRat (476702819829) 500000000000))⟩,
    ⟨48, false, ((mkRat (362483556641) 500000000000))⟩,
    ⟨78, false, ((mkRat (72474100089) 100000000000))⟩,
    ⟨123, false, ((mkRat (623888089649) 1000000000000))⟩,
    ⟨127, false, ((mkRat (779011477291) 1000000000000))⟩,
    ⟨178, false, ((mkRat (20733434643) 40000000000))⟩,
    ⟨234, false, ((mkRat (82596088449) 125000000000))⟩,
    ⟨238, false, ((mkRat (11384040471) 20000000000))⟩,
    ⟨239, false, ((mkRat (254508657069) 500000000000))⟩,
    ⟨247, false, ((mkRat (388327701399) 500000000000))⟩,
    ⟨248, false, ((mkRat (709781) 1000000))⟩,
    ⟨278, false, ((mkRat (500340139389) 1000000000000))⟩,
    ⟨279, false, ((mkRat (246930873117) 500000000000))⟩,
    ⟨478, false, ((mkRat (389795400237) 1000000000000))⟩,
    ⟨18, true, ((mkRat (18601) 40000))⟩,
    ⟨19, false, ((mkRat (544127) 1000000))⟩,
    ⟨48, true, ((mkRat (446453) 1000000))⟩,
    ⟨49, false, ((mkRat (67371) 125000))⟩,
    ⟨26, true, ((mkRat (116649) 1000000))⟩,
    ⟨346, true, ((mkRat (116107) 1000000))⟩,
    ⟨347, true, ((mkRat (178101) 1000000))⟩,
    ⟨134, true, ((mkRat (89953) 500000))⟩,
    ⟨147, true, ((mkRat (141519) 1000000))⟩,
    ⟨348, true, ((mkRat (90323) 250000))⟩,
    ⟨49, true, ((mkRat (280007) 1000000))⟩,
    ⟨137, true, ((mkRat (175503) 1000000))⟩,
    ⟨78, true, ((mkRat (90361) 250000))⟩,
    ⟨347, true, ((mkRat (40143) 200000))⟩,
    ⟨248, true, ((mkRat (306057) 1000000))⟩,
    ⟨247, true, ((mkRat (403333) 1000000))⟩,
    ⟨179, true, ((mkRat (4967) 40000))⟩,
    ⟨138, true, ((mkRat (201503) 500000))⟩,
    ⟨249, true, ((mkRat (207281) 1000000))⟩,
    ⟨139, true, ((mkRat (104819) 500000))⟩,
    ⟨126, true, ((mkRat (43169) 250000))⟩,
    ⟨246, true, ((mkRat (39101) 200000))⟩,
    ⟨247, true, ((mkRat (6821) 15625))⟩,
    ⟨678, true, ((mkRat (32031) 250000))⟩,
    ⟨368, true, ((mkRat (123077) 1000000))⟩,
    ⟨19, true, ((mkRat (318203) 1000000))⟩,
    ⟨349, true, ((mkRat (157483) 1000000))⟩,
    ⟨167, true, ((mkRat (17111) 100000))⟩,
    ⟨467, true, ((mkRat (210937) 1000000))⟩,
    ⟨289, true, ((mkRat (21931) 200000))⟩,
    ⟨389, true, ((mkRat (4357) 31250))⟩,
    ⟨18, true, ((mkRat (504203) 1000000))⟩,
    ⟨27, true, ((mkRat (302649) 1000000))⟩,
    ⟨49, true, ((mkRat (287899) 1000000))⟩,
    ⟨48, true, ((mkRat (473899) 1000000))⟩,
    ⟨127, true, ((mkRat (218393) 500000))⟩,
    ⟨138, true, ((mkRat (221031) 500000))⟩,
    ⟨178, true, ((mkRat (12407) 40000))⟩,
    ⟨247, true, ((mkRat (249721) 500000))⟩,
    ⟨248, true, ((mkRat (25621) 62500))⟩,
    ⟨278, true, ((mkRat (78531) 250000))⟩,
    ⟨39, false, ((mkRat (809637) 1000000))⟩,
    ⟨49, false, ((mkRat (132109) 250000))⟩,
    ⟨249, false, ((mkRat (459783) 1000000))⟩,
    ⟨389, true, ((mkRat (70713) 500000))⟩,
    ⟨167, true, ((mkRat (175423) 1000000))⟩,
    ⟨168, true, ((mkRat (374871) 1000000))⟩,
    ⟨467, true, ((mkRat (222409) 1000000))⟩,
    ⟨689, true, ((mkRat (101791) 1000000))⟩,
    ⟨269, true, ((mkRat (109183) 1000000))⟩,
    ⟨279, true, ((mkRat (6649) 20000))⟩,
    ⟨379, true, ((mkRat (65339) 500000))⟩,
    ⟨678, true, ((mkRat (31667) 200000))⟩,
    ⟨679, true, ((mkRat (157021) 1000000))⟩,
    ⟨369, true, ((mkRat (20041) 200000))⟩,
    ⟨46, true, ((mkRat (507673) 1000000))⟩,
    ⟨146, true, ((mkRat (59907) 500000))⟩,
    ⟨26, true, ((mkRat (125113) 1000000))⟩,
    ⟨467, false, ((mkRat (218039) 500000))⟩,
    ⟨129, true, ((mkRat (14369) 50000))⟩,
    ⟨139, true, ((mkRat (4803) 20000))⟩,
    ⟨169, true, ((mkRat (96967) 500000))⟩,
    ⟨249, true, ((mkRat (43393) 200000))⟩,
    ⟨27, true, ((mkRat (311113) 1000000))⟩,
    ⟨128, true, ((mkRat (98007) 200000))⟩,
    ⟨138, true, ((mkRat (29661) 62500))⟩,
    ⟨168, true, ((mkRat (15549) 40000))⟩,
    ⟨247, true, ((mkRat (255457) 500000))⟩,
    ⟨248, true, ((mkRat (20981) 50000))⟩,
    ⟨278, true, ((mkRat (68867) 200000))⟩,
    ⟨279, true, ((mkRat (89801) 250000))⟩,
    ⟨348, true, ((mkRat (391909) 1000000))⟩,
    ⟨137, true, ((mkRat (203319) 1000000))⟩,
    ⟨347, true, ((mkRat (211867) 1000000))⟩,
    ⟨134, true, ((mkRat (4871) 25000))⟩,
    ⟨147, true, ((mkRat (7217) 50000))⟩,
    ⟨26, true, ((mkRat (74981) 500000))⟩,
    ⟨78, true, ((mkRat (434151) 1000000))⟩,
    ⟨79, true, ((mkRat (74713) 200000))⟩,
    ⟨389, true, ((mkRat (145567) 1000000))⟩,
    ⟨789, true, ((mkRat (18967) 200000))⟩,
    ⟨68, true, ((mkRat (164599) 500000))⟩,
    ⟨179, true, ((mkRat (138889) 1000000))⟩,
    ⟨49, true, ((mkRat (71989) 250000))⟩,
    ⟨249, true, ((mkRat (244039) 1000000))⟩,
    ⟨126, true, ((mkRat (98489) 500000))⟩,
    ⟨246, true, ((mkRat (211851) 1000000))⟩,
    ⟨247, true, ((mkRat (528431) 1000000))⟩,
    ⟨368, true, ((mkRat (14417) 100000))⟩,
    ⟨19, true, ((mkRat (328223) 1000000))⟩,
    ⟨349, true, ((mkRat (158503) 1000000))⟩,
    ⟨167, true, ((mkRat (101047) 500000))⟩,
    ⟨467, true, ((mkRat (247477) 1000000))⟩,
    ⟨289, true, ((mkRat (122537) 1000000))⟩,
    ⟨18, true, ((mkRat (514223) 1000000))⟩,
    ⟨27, true, ((mkRat (167981) 500000))⟩,
    ⟨49, true, ((mkRat (298487) 1000000))⟩,
    ⟨48, true, ((mkRat (484487) 1000000))⟩,
    ⟨127, true, ((mkRat (61509) 125000))⟩,
    ⟨128, true, ((mkRat (502917) 1000000))⟩,
    ⟨138, true, ((mkRat (478717) 1000000))⟩,
    ⟨178, true, ((mkRat (81681) 250000))⟩,
    ⟨247, true, ((mkRat (69041) 125000))⟩,
    ⟨248, true, ((mkRat (57447) 125000))⟩,
    ⟨389, true, ((mkRat (29219) 200000))⟩,
    ⟨479, false, ((mkRat (5609) 31250))⟩,
    ⟨789, true, ((mkRat (24229) 250000))⟩,
    ⟨168, true, ((mkRat (392669) 1000000))⟩,
    ⟨689, true, ((mkRat (2067) 20000))⟩,
    ⟨146, true, ((mkRat (25787) 200000))⟩,
    ⟨269, true, ((mkRat (115553) 1000000))⟩,
    ⟨279, true, ((mkRat (73433) 200000))⟩,
    ⟨379, true, ((mkRat (33027) 250000))⟩,
    ⟨678, true, ((mkRat (33061) 200000))⟩,
    ⟨679, true, ((mkRat (168157) 1000000))⟩,
    ⟨46, true, ((mkRat (509403) 1000000))⟩,
    ⟨467, false, ((mkRat (431169) 1000000))⟩,
    ⟨129, true, ((mkRat (307719) 1000000))⟩,
    ⟨139, true, ((mkRat (16537) 62500))⟩,
    ⟨169, true, ((mkRat (209313) 1000000))⟩,
    ⟨128, true, ((mkRat (65407) 125000))⟩,
    ⟨138, true, ((mkRat (503687) 1000000))⟩,
    ⟨168, true, ((mkRat (405663) 1000000))⟩,
    ⟨178, true, ((mkRat (65761) 200000))⟩,
    ⟨278, true, ((mkRat (70261) 200000))⟩,
    ⟨279, true, ((mkRat (37671) 100000))⟩,
    ⟨348, true, ((mkRat (198799) 500000))⟩,
    ⟨478, true, ((mkRat (70729) 250000))⟩,
    ⟨137, true, ((mkRat (8481) 40000))⟩,
    ⟨347, true, ((mkRat (3337) 15625))⟩,
    ⟨134, true, ((mkRat (9751) 50000))⟩,
    ⟨26, true, ((mkRat (155569) 1000000))⟩,
    ⟨78, true, ((mkRat (225649) 500000))⟩,
    ⟨389, true, ((mkRat (5971) 40000))⟩,
    ⟨789, true, ((mkRat (50491) 500000))⟩,
    ⟨68, true, ((mkRat (8553) 25000))⟩,
    ⟨179, true, ((mkRat (71187) 500000))⟩,
    ⟨249, true, ((mkRat (260571) 1000000))⟩,
    ⟨126, true, ((mkRat (204663) 1000000))⟩,
    ⟨246, true, ((mkRat (216209) 1000000))⟩,
    ⟨368, true, ((mkRat (150499) 1000000))⟩,
    ⟨19, true, ((mkRat (165307) 500000))⟩,
    ⟨349, true, ((mkRat (31971) 200000))⟩,
    ⟨167, true, ((mkRat (52649) 250000))⟩,
    ⟨467, true, ((mkRat (128097) 500000))⟩,
    ⟨289, true, ((mkRat (129927) 1000000))⟩,
    ⟨18, true, ((mkRat (258307) 500000))⟩,
    ⟨27, true, ((mkRat (341569) 1000000))⟩,
    ⟨49, true, ((mkRat (299839) 1000000))⟩,
    ⟨48, true, ((mkRat (485839) 1000000))⟩,
    ⟨127, true, ((mkRat (508259) 1000000))⟩,
    ⟨128, true, ((mkRat (265323) 500000))⟩,
    ⟨138, true, ((mkRat (506867) 1000000))⟩,
    ⟨178, true, ((mkRat (84089) 250000))⟩,
    ⟨247, true, ((mkRat (565403) 1000000))⟩,
    ⟨248, true, ((mkRat (241749) 500000))⟩,
    ⟨478, true, ((mkRat (143491) 500000))⟩,
    ⟨389, true, ((mkRat (1871) 12500))⟩,
    ⟨689, true, ((mkRat (104739) 1000000))⟩,
    ⟨146, true, ((mkRat (32603) 250000))⟩,
    ⟨269, true, ((mkRat (116831) 1000000))⟩,
    ⟨379, true, ((mkRat (132327) 1000000))⟩,
    ⟨678, true, ((mkRat (8389) 50000))⟩,
    ⟨679, true, ((mkRat (170253) 1000000))⟩,
    ⟨46, true, ((mkRat (63703) 125000))⟩,
    ⟨467, false, ((mkRat (429159) 1000000))⟩,
    ⟨129, true, ((mkRat (318197) 1000000))⟩,
    ⟨139, true, ((mkRat (273479) 1000000))⟩,
    ⟨169, true, ((mkRat (107607) 500000))⟩,
    ⟨128, true, ((mkRat (135281) 250000))⟩,
    ⟨138, true, ((mkRat (516159) 1000000))⟩,
    ⟨168, true, ((mkRat (412953) 1000000))⟩,
    ⟨278, true, ((mkRat (17689) 50000))⟩,
    ⟨279, true, ((mkRat (95021) 250000))⟩,
    ⟨348, true, ((mkRat (80507) 200000))⟩,
    ⟨137, true, ((mkRat (43151) 200000))⟩,
    ⟨347, true, ((mkRat (43009) 200000))⟩,
    ⟨134, true, ((mkRat (195257) 1000000))⟩,
    ⟨349, true, ((mkRat (8013) 50000))⟩,
    ⟨26, true, ((mkRat (15729) 100000))⟩,
    ⟨789, true, ((mkRat (103159) 1000000))⟩,
    ⟨68, true, ((mkRat (174079) 500000))⟩,
    ⟨249, true, ((mkRat (33341) 125000))⟩,
    ⟨126, true, ((mkRat (207389) 1000000))⟩,
    ⟨246, true, ((mkRat (217937) 1000000))⟩,
    ⟨368, true, ((mkRat (76577) 500000))⟩,
    ⟨179, true, ((mkRat (143677) 1000000))⟩,
    ⟨19, true, ((mkRat (20699) 62500))⟩,
    ⟨167, true, ((mkRat (13357) 62500))⟩,
    ⟨467, true, ((mkRat (12967) 50000))⟩,
    ⟨289, true, ((mkRat (66341) 500000))⟩,
    ⟨389, true, ((mkRat (150941) 1000000))⟩,
    ⟨18, true, ((mkRat (8081) 15625))⟩,
    ⟨27, true, ((mkRat (34329) 100000))⟩,
    ⟨49, true, ((mkRat (75061) 250000))⟩,
    ⟨48, true, ((mkRat (121561) 250000))⟩,
    ⟨127, true, ((mkRat (514101) 1000000))⟩,
    ⟨128, true, ((mkRat (543879) 1000000))⟩,
    ⟨138, true, ((mkRat (25871) 50000))⟩,
    ⟨178, true, ((mkRat (84959) 250000))⟩,
    ⟨247, true, ((mkRat (570277) 1000000))⟩,
    ⟨248, true, ((mkRat (49241) 100000))⟩,
    ⟨478, true, ((mkRat (289159) 1000000))⟩,
    ⟨389, true, ((mkRat (6041) 40000))⟩,
    ⟨689, true, ((mkRat (52689) 500000))⟩,
    ⟨146, true, ((mkRat (131161) 1000000))⟩,
    ⟨269, true, ((mkRat (58637) 500000))⟩,
    ⟨379, true, ((mkRat (33129) 250000))⟩,
    ⟨678, true, ((mkRat (168667) 1000000))⟩,
    ⟨679, true, ((mkRat (171083) 1000000))⟩,
    ⟨46, true, ((mkRat (50969) 100000))⟩,
    ⟨467, false, ((mkRat (214231) 500000))⟩,
    ⟨129, true, ((mkRat (80687) 250000))⟩,
    ⟨139, true, ((mkRat (277011) 1000000))⟩,
    ⟨169, true, ((mkRat (27261) 125000))⟩,
    ⟨128, true, ((mkRat (54843) 100000))⟩,
    ⟨138, true, ((mkRat (130259) 250000))⟩,
    ⟨168, true, ((mkRat (208233) 500000))⟩,
    ⟨278, true, ((mkRat (354667) 1000000))⟩,
    ⟨279, true, ((mkRat (381357) 1000000))⟩,
    ⟨348, true, ((mkRat (80857) 200000))⟩,
    ⟨137, true, ((mkRat (217213) 1000000))⟩,
    ⟨347, true, ((mkRat (13473) 62500))⟩,
    ⟨134, true, ((mkRat (195329) 1000000))⟩,
    ⟨349, true, ((mkRat (160517) 1000000))⟩,
    ⟨26, true, ((mkRat (31587) 200000))⟩,
    ⟨789, true, ((mkRat (51987) 500000))⟩,
    ⟨68, true, ((mkRat (350519) 1000000))⟩,
    ⟨249, true, ((mkRat (134571) 500000))⟩,
    ⟨126, true, ((mkRat (5213) 25000))⟩,
    ⟨246, true, ((mkRat (218719) 1000000))⟩,
    ⟨38, true, ((mkRat (41911) 62500))⟩,
    ⟨368, true, ((mkRat (154261) 1000000))⟩,
    ⟨179, true, ((mkRat (145311) 1000000))⟩,
    ⟨19, true, ((mkRat (8283) 25000))⟩,
    ⟨167, true, ((mkRat (5371) 25000))⟩,
    ⟨467, true, ((mkRat (130229) 500000))⟩,
    ⟨289, true, ((mkRat (5347) 40000))⟩,
    ⟨389, true, ((mkRat (37951) 250000))⟩,
    ⟨18, true, ((mkRat (12933) 25000))⟩,
    ⟨27, true, ((mkRat (68787) 200000))⟩,
    ⟨49, true, ((mkRat (300501) 1000000))⟩,
    ⟨48, true, ((mkRat (486501) 1000000))⟩,
    ⟨127, true, ((mkRat (12909) 25000))⟩,
    ⟨128, true, ((mkRat (549423) 1000000))⟩,
    ⟨138, true, ((mkRat (104363) 200000))⟩,
    ⟨178, true, ((mkRat (68457) 200000))⟩,
    ⟨247, true, ((mkRat (572177) 1000000))⟩,
    ⟨248, true, ((mkRat (495817) 1000000))⟩,
    ⟨478, true, ((mkRat (144987) 500000))⟩,
    ⟨389, true, ((mkRat (151881) 1000000))⟩,
    ⟨689, true, ((mkRat (105681) 1000000))⟩,
    ⟨146, true, ((mkRat (65723) 500000))⟩,
    ⟨269, true, ((mkRat (117457) 1000000))⟩,
    ⟨379, true, ((mkRat (132583) 1000000))⟩,
    ⟨678, true, ((mkRat (33833) 200000))⟩,
    ⟨679, true, ((mkRat (171563) 1000000))⟩,
    ⟨46, true, ((mkRat (127433) 250000))⟩,
    ⟨467, false, ((mkRat (17127) 40000))⟩,
    ⟨129, true, ((mkRat (32461) 100000))⟩,
    ⟨139, true, ((mkRat (55689) 200000))⟩,
    ⟨169, true, ((mkRat (13709) 62500))⟩,
    ⟨128, true, ((mkRat (110257) 200000))⟩,
    ⟨138, true, ((mkRat (261663) 500000))⟩,
    ⟨168, true, ((mkRat (16721) 40000))⟩,
    ⟨278, true, ((mkRat (71033) 200000))⟩,
    ⟨279, true, ((mkRat (19101) 50000))⟩,
    ⟨348, true, ((mkRat (202699) 500000))⟩,
    ⟨137, true, ((mkRat (108949) 500000))⟩,
    ⟨347, true, ((mkRat (215901) 1000000))⟩,
    ⟨134, true, ((mkRat (97687) 500000))⟩,
    ⟨349, true, ((mkRat (4017) 25000))⟩,
    ⟨26, true, ((mkRat (7911) 50000))⟩,
    ⟨789, true, ((mkRat (104309) 1000000))⟩,
    ⟨68, true, ((mkRat (70309) 200000))⟩,
    ⟨249, true, ((mkRat (135057) 500000))⟩,
    ⟨126, true, ((mkRat (104603) 500000))⟩,
    ⟨246, true, ((mkRat (219043) 1000000))⟩,
    ⟨38, true, ((mkRat (134409) 200000))⟩,
    ⟨368, true, ((mkRat (7739) 50000))⟩,
    ⟨179, true, ((mkRat (4561) 31250))⟩,
    ⟨19, true, ((mkRat (331353) 1000000))⟩,
    ⟨167, true, ((mkRat (215411) 1000000))⟩,
    ⟨467, true, ((mkRat (261101) 1000000))⟩,
    ⟨289, true, ((mkRat (134067) 1000000))⟩,
    ⟨389, true, ((mkRat (15217) 100000))⟩,
    ⟨18, true, ((mkRat (517353) 1000000))⟩,
    ⟨27, true, ((mkRat (17211) 50000))⟩,
    ⟨49, true, ((mkRat (37583) 125000))⟩,
    ⟨48, true, ((mkRat (60833) 125000))⟩,
    ⟨127, true, ((mkRat (517617) 1000000))⟩,
    ⟨128, true, ((mkRat (551677) 1000000))⟩,
    ⟨138, true, ((mkRat (104723) 200000))⟩,
    ⟨178, true, ((mkRat (343261) 1000000))⟩,
    ⟨247, true, ((mkRat (71643) 125000))⟩,
    ⟨248, true, ((mkRat (497181) 1000000))⟩,
    ⟨478, true, ((mkRat (290309) 1000000))⟩,
    ⟨389, true, ((mkRat (152297) 1000000))⟩,
    ⟨689, true, ((mkRat (52909) 500000))⟩,
    ⟨146, true, ((mkRat (16447) 125000))⟩,
    ⟨269, true, ((mkRat (23507) 200000))⟩,
    ⟨379, true, ((mkRat (66313) 500000))⟩,
    ⟨678, true, ((mkRat (21173) 125000))⟩,
    ⟨679, true, ((mkRat (42947) 250000))⟩,
    ⟨46, true, ((mkRat (509759) 1000000))⟩,
    ⟨467, false, ((mkRat (107013) 250000))⟩,
    ⟨129, true, ((mkRat (40681) 125000))⟩,
    ⟨139, true, ((mkRat (279061) 1000000))⟩,
    ⟨169, true, ((mkRat (2749) 12500))⟩,
    ⟨128, true, ((mkRat (110503) 200000))⟩,
    ⟨138, true, ((mkRat (262179) 500000))⟩,
    ⟨168, true, ((mkRat (209369) 500000))⟩,
    ⟨278, true, ((mkRat (44423) 125000))⟩,
    ⟨279, true, ((mkRat (382323) 1000000))⟩,
    ⟨348, true, ((mkRat (405977) 1000000))⟩,
    ⟨137, true, ((mkRat (109103) 500000))⟩,
    ⟨347, true, ((mkRat (108037) 500000))⟩,
    ⟨134, true, ((mkRat (195403) 1000000))⟩,
    ⟨349, true, ((mkRat (160771) 1000000))⟩,
    ⟨26, true, ((mkRat (158341) 1000000))⟩,
    ⟨389, true, ((mkRat (19049) 125000))⟩,
    ⟨789, true, ((mkRat (104449) 1000000))⟩,
    ⟨68, true, ((mkRat (175989) 500000))⟩,
    ⟨249, true, ((mkRat (135281) 500000))⟩,
    ⟨126, true, ((mkRat (209481) 1000000))⟩,
    ⟨246, true, ((mkRat (109593) 500000))⟩,
    ⟨38, true, ((mkRat (672737) 1000000))⟩,
    ⟨368, true, ((mkRat (31003) 200000))⟩,
    ⟨179, true, ((mkRat (73111) 500000))⟩,
    ⟨19, true, ((mkRat (331361) 1000000))⟩,
    ⟨167, true, ((mkRat (215661) 1000000))⟩,
    ⟨467, true, ((mkRat (130699) 500000))⟩,
    ⟨289, true, ((mkRat (134249) 1000000))⟩,
    ⟨18, true, ((mkRat (517361) 1000000))⟩,
    ⟨27, true, ((mkRat (344341) 1000000))⟩,
    ⟨49, true, ((mkRat (60151) 200000))⟩,
    ⟨48, true, ((mkRat (97351) 200000))⟩,
    ⟨127, true, ((mkRat (259071) 500000))⟩,
    ⟨128, true, ((mkRat (552697) 1000000))⟩,
    ⟨138, true, ((mkRat (524453) 1000000))⟩,
    ⟨178, true, ((mkRat (343671) 1000000))⟩,
    ⟨247, true, ((mkRat (35849) 62500))⟩,
    ⟨248, true, ((mkRat (497811) 1000000))⟩,
    ⟨478, true, ((mkRat (290449) 1000000))⟩,
    ⟨389, true, ((mkRat (38123) 250000))⟩,
    ⟨689, true, ((mkRat (105879) 1000000))⟩,
    ⟨146, true, ((mkRat (65817) 500000))⟩,
    ⟨269, true, ((mkRat (117569) 1000000))⟩,
    ⟨379, true, ((mkRat (16581) 125000))⟩,
    ⟨678, true, ((mkRat (84739) 500000))⟩,
    ⟨679, true, ((mkRat (171889) 1000000))⟩,
    ⟨46, true, ((mkRat (509773) 1000000))⟩,
    ⟨467, false, ((mkRat (427999) 1000000))⟩,
    ⟨129, true, ((mkRat (40727) 125000))⟩,
    ⟨139, true, ((mkRat (5587) 20000))⟩,
    ⟨169, true, ((mkRat (11009) 50000))⟩,
    ⟨128, true, ((mkRat (110613) 200000))⟩,
    ⟨138, true, ((mkRat (262421) 500000))⟩,
    ⟨168, true, ((mkRat (419059) 1000000))⟩,
    ⟨278, true, ((mkRat (177739) 500000))⟩,
    ⟨279, true, ((mkRat (191229) 500000))⟩,
    ⟨348, true, ((mkRat (406263) 1000000))⟩,
    ⟨137, true, ((mkRat (218351) 1000000))⟩,
    ⟨347, true, ((mkRat (1351) 6250))⟩,
    ⟨134, true, ((mkRat (195419) 1000000))⟩,
    ⟨349, true, ((mkRat (160819) 1000000))⟩,
    ⟨26, true, ((mkRat (31679) 200000))⟩,
    ⟨389, true, ((mkRat (152541) 1000000))⟩,
    ⟨789, true, ((mkRat (104513) 1000000))⟩,
    ⟨68, true, ((mkRat (35217) 100000))⟩,
    ⟨126, true, ((mkRat (209597) 1000000))⟩,
    ⟨246, true, ((mkRat (877) 4000))⟩,
    ⟨38, true, ((mkRat (673053) 1000000))⟩,
    ⟨368, true, ((mkRat (77561) 500000))⟩,
    ⟨179, true, ((mkRat (146343) 1000000))⟩,
    ⟨189, false, ((mkRat (207053) 1000000))⟩,
    ⟨19, true, ((mkRat (331363) 1000000))⟩,
    ⟨167, true, ((mkRat (215773) 1000000))⟩,
    ⟨467, true, ((mkRat (261531) 1000000))⟩,
    ⟨289, true, ((mkRat (134331) 1000000))⟩,
    ⟨18, true, ((mkRat (517363) 1000000))⟩,
    ⟨27, true, ((mkRat (68879) 200000))⟩,
    ⟨49, true, ((mkRat (300803) 1000000))⟩,
    ⟨48, true, ((mkRat (486803) 1000000))⟩,
    ⟨127, true, ((mkRat (51837) 100000))⟩,
    ⟨128, true, ((mkRat (553147) 1000000))⟩,
    ⟨138, true, ((mkRat (524891) 1000000))⟩,
    ⟨178, true, ((mkRat (21491) 62500))⟩,
    ⟨247, true, ((mkRat (573781) 1000000))⟩,
    ⟨478, true, ((mkRat (290513) 1000000))⟩,
    ⟨389, true, ((mkRat (38147) 250000))⟩,
    ⟨689, true, ((mkRat (26477) 250000))⟩,
    ⟨146, true, ((mkRat (65831) 500000))⟩,
    ⟨269, true, ((mkRat (7349) 62500))⟩,
    ⟨379, true, ((mkRat (132659) 1000000))⟩,
    ⟨678, true, ((mkRat (2119) 12500))⟩,
    ⟨679, true, ((mkRat (34387) 200000))⟩,
    ⟨46, true, ((mkRat (509781) 1000000))⟩,
    ⟨467, false, ((mkRat (17119) 40000))⟩,
    ⟨129, true, ((mkRat (162989) 500000))⟩,
    ⟨139, true, ((mkRat (279497) 1000000))⟩,
    ⟨169, true, ((mkRat (110149) 500000))⟩,
    ⟨128, true, ((mkRat (553309) 1000000))⟩,
    ⟨138, true, ((mkRat (105017) 200000))⟩,
    ⟨168, true, ((mkRat (209603) 500000))⟩,
    ⟨278, true, ((mkRat (1111) 3125))⟩,
    ⟨279, true, ((mkRat (382519) 1000000))⟩,
    ⟨348, true, ((mkRat (406407) 1000000))⟩,
    ⟨137, true, ((mkRat (27303) 125000))⟩,
    ⟨347, true, ((mkRat (216203) 1000000))⟩,
    ⟨349, true, ((mkRat (160843) 1000000))⟩,
    ⟨26, true, ((mkRat (7921) 50000))⟩,
    ⟨789, true, ((mkRat (52271) 500000))⟩,
    ⟨126, true, ((mkRat (209649) 1000000))⟩,
    ⟨246, true, ((mkRat (2741) 12500))⟩,
    ⟨368, true, ((mkRat (77587) 500000))⟩,
    ⟨179, true, ((mkRat (146397) 1000000))⟩,
    ⟨289, true, ((mkRat (4199) 31250))⟩,
    ⟨27, true, ((mkRat (17221) 50000))⟩,
    ⟨49, true, ((mkRat (300827) 1000000))⟩,
    ⟨48, true, ((mkRat (486827) 1000000))⟩,
    ⟨178, true, ((mkRat (343939) 1000000))⟩,
    ⟨478, true, ((mkRat (145271) 500000))⟩,
    ⟨379, true, ((mkRat (132667) 1000000))⟩,
    ⟨269, true, ((mkRat (117591) 1000000))⟩,
    ⟨678, true, ((mkRat (84769) 500000))⟩,
    ⟨679, true, ((mkRat (171957) 1000000))⟩,
    ⟨46, true, ((mkRat (101957) 200000))⟩,
    ⟨467, false, ((mkRat (106991) 250000))⟩,
    ⟨278, true, ((mkRat (177769) 500000))⟩,
    ⟨279, true, ((mkRat (95637) 250000))⟩,
    ⟨26, true, ((mkRat (158431) 1000000))⟩,
    ⟨78, true, ((mkRat (115431) 250000))⟩,
    ⟨789, true, ((mkRat (26139) 250000))⟩,
    ⟨27, true, ((mkRat (344431) 1000000))⟩,
    ⟨489, false, ((mkRat (2403) 12500))⟩,
    ⟨89, false, ((mkRat (268871) 1000000))⟩]
theorem ppmp_node_rppmmmmpEndRecords_eq : ppmp_node_rppmmmmpEndRecords = ppmp_node_rppmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rppmmmmpEndArea0_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea1_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea2_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea3_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea4_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea5_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea6_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea7_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea8_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea9_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea10_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea11_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea12_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea13_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea14_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea15_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea16_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea17_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (204,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea18_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (216,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea19_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (228,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea20_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (240,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea21_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (252,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea22_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (264,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea23_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (276,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea24_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (288,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea25_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (300,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea26_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (312,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea27_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (324,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea28_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (336,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea29_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (348,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea30_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (360,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea31_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (372,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea32_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (384,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea33_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (396,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea34_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (408,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea35_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (420,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea36_checked :
    ppmp_node_rppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 ppmp_node_rppmmmmpEndRecords (432,5) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmpEndArea_checked :
    ppmp_node_rppmmmmpEnd.area.check .ppmp ppmp_node_rppmmmmpEndInput ppmp_node_rppmmmmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rppmmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 5)] ppmp_node_rppmmmmpEndRecords_eq (by decide +kernel) ppmp_node_rppmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmmmmpEndArea0_checked, ppmp_node_rppmmmmpEndArea1_checked, ppmp_node_rppmmmmpEndArea2_checked, ppmp_node_rppmmmmpEndArea3_checked, ppmp_node_rppmmmmpEndArea4_checked, ppmp_node_rppmmmmpEndArea5_checked, ppmp_node_rppmmmmpEndArea6_checked, ppmp_node_rppmmmmpEndArea7_checked, ppmp_node_rppmmmmpEndArea8_checked, ppmp_node_rppmmmmpEndArea9_checked, ppmp_node_rppmmmmpEndArea10_checked, ppmp_node_rppmmmmpEndArea11_checked, ppmp_node_rppmmmmpEndArea12_checked, ppmp_node_rppmmmmpEndArea13_checked, ppmp_node_rppmmmmpEndArea14_checked, ppmp_node_rppmmmmpEndArea15_checked, ppmp_node_rppmmmmpEndArea16_checked, ppmp_node_rppmmmmpEndArea17_checked, ppmp_node_rppmmmmpEndArea18_checked, ppmp_node_rppmmmmpEndArea19_checked, ppmp_node_rppmmmmpEndArea20_checked, ppmp_node_rppmmmmpEndArea21_checked, ppmp_node_rppmmmmpEndArea22_checked, ppmp_node_rppmmmmpEndArea23_checked, ppmp_node_rppmmmmpEndArea24_checked, ppmp_node_rppmmmmpEndArea25_checked, ppmp_node_rppmmmmpEndArea26_checked, ppmp_node_rppmmmmpEndArea27_checked, ppmp_node_rppmmmmpEndArea28_checked, ppmp_node_rppmmmmpEndArea29_checked, ppmp_node_rppmmmmpEndArea30_checked, ppmp_node_rppmmmmpEndArea31_checked, ppmp_node_rppmmmmpEndArea32_checked, ppmp_node_rppmmmmpEndArea33_checked, ppmp_node_rppmmmmpEndArea34_checked, ppmp_node_rppmmmmpEndArea35_checked, ppmp_node_rppmmmmpEndArea36_checked]

theorem ppmp_node_rppmmmmpEnd_checked : ppmp_node_rppmmmmpEnd.check .ppmp ppmp_node_rppmmmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))))) = true := by
  apply WeightedLeaf.check_of_parts ppmp_node_rppmmmmpEndSigns_checked ppmp_node_rppmmmmpEndArea_checked
  rw [← ppmp_node_rppmmmmpEndRecords_eq]
  decide +kernel

def ppmp_node_rppmmmmp : Branch :=
  .weighted ppmp_node_rppmmmmpEnd

theorem ppmp_node_rppmmmmp_checked : ppmp_node_rppmmmmp.check .ppmp [((mkRat (153967) 250000), (mkRat (179583) 200000)), ((mkRat (408613) 1000000), (mkRat (845083) 1000000)), ((mkRat (2197) 20000), (mkRat (28411) 125000)), ((mkRat (51677) 500000), (mkRat (221649) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (359777) 1000000), (mkRat (162581) 200000)), ((mkRat (132521) 1000000), (mkRat (464639) 1000000)), ((mkRat (861681) 1000000), 1), ((mkRat (450823) 1000000), (mkRat (303461) 500000)), ((mkRat (61057) 100000), (mkRat (162627) 200000)), ((mkRat (853067) 1000000), 1), ((mkRat (453061) 1000000), (mkRat (173809) 250000)), ((mkRat (138541) 200000), (mkRat (434487) 500000))] (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))))) = true := by
  change ppmp_node_rppmmmmpEnd.check .ppmp ppmp_node_rppmmmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))))) = true
  rw [ppmp_node_rppmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
