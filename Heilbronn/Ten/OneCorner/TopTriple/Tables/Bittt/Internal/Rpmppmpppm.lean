module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmppmpppm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmppmpppmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1116326173) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-53595778387) 125000000000)),
    .box (0, 4, 5) false ((mkRat (-89614346389) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-24358842507) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-15437002753) 100000000000)),
    .box (0, 5, 8) true ((mkRat (2453356499) 125000000000)),
    .box (0, 5, 9) true ((mkRat (-98608117) 31250000000)),
    .box (0, 7, 9) true ((mkRat (1814644737) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-33215585049) 250000000000)),
    .box (1, 3, 5) false ((mkRat (-11623416981) 500000000000)),
    .box (1, 3, 9) true ((mkRat (2987121753) 125000000000)),
    .box (1, 5, 7) true ((mkRat (-5193784617) 25000000000)),
    .box (1, 5, 8) true ((mkRat (-9170022339) 50000000000)),
    .box (1, 5, 9) true ((mkRat (-7540923321) 62500000000)),
    .box (1, 6, 8) true ((mkRat (63593941537) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (28195842537) 500000000000)),
    .box (2, 4, 9) false ((mkRat (14653839251) 250000000000)),
    .box (2, 5, 7) false ((mkRat (46169323593) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-14722134173) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-51643254799) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-80404548923) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-5518969177) 31250000000)),
    .box (4, 5, 7) true ((mkRat (-166780687023) 500000000000)),
    .box (4, 5, 9) true ((mkRat (3269190029) 500000000000)),
    .box (4, 6, 7) true ((mkRat (32259355679) 500000000000)),
    .box (5, 7, 9) true ((mkRat (448388431) 100000000000)),
    .box (6, 7, 9) true ((mkRat (30764355549) 500000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 8, ((0, 6, 8), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 8), [6], 9, ((5, 8, 9), true)⟩ false ((mkRat (346631030399) 500000000000)),
    .plucker ⟨6, 0, 1, 5, 9⟩ ((0, 6, 9), true),
    .plucker ⟨8, 2, 3, 5, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (915158659637) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (89614346389) 500000000000))),
    (.floor (0, 4, 7) false, ((mkRat (89243916621) 125000000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989654549003) 1000000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (603112253277) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (787080277551) 1000000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (414922634879) 500000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (295443779851) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (476903408069) 500000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (381804112487) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (699612094413) 1000000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (346631030399) 500000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (146776809361) 250000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (390450752017) 500000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (146556457597) 250000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [41, 4, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (358713) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [46, 29, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (581807) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [46, 33, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (581807) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [51, 29, 35], ⟨areaIndex (4, 5, 6), false, ((mkRat (204451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 11, 4, 9, 43], ⟨areaIndex (0, 4, 5), true, ((mkRat (48123) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 10, 4, 13, 42], ⟨areaIndex (0, 5, 8), true, ((mkRat (24271) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [21, 9, 33, 3, 48], ⟨areaIndex (0, 4, 9), true, ((mkRat (108279) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [21, 27, 17, 33, 48], ⟨areaIndex (4, 5, 9), true, ((mkRat (129341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [17, 11, 27, 4, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (7657) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [18, 13, 30, 5, 54], ⟨areaIndex (3, 6, 8), true, ((mkRat (148657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [29, 36, 30, 35, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (12691) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [27, 12, 29, 11, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (94871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 14, 33, 7, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (15553) 100000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [36, 9, 30, 11, 28, 12, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (154911) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 20, 36, 3, 58, 18, 53], ⟨areaIndex (0, 6, 8), true, ((mkRat (17053) 100000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [23, 33, 38, 19, 24, 32, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (623) 6250))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [5, 38, 25, 58, 7, 36, 49], ⟨areaIndex (0, 6, 9), true, ((mkRat (29361) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 57], ⟨areaIndex (3, 4, 5), false, ((mkRat (704163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [61, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (16957) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [25, 44, 69], ⟨areaIndex (0, 3, 6), false, ((mkRat (590041) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [33, 46, 59], ⟨areaIndex (0, 7, 9), false, ((mkRat (644249) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 69, 39], ⟨areaIndex (0, 7, 9), true, ((mkRat (66561) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 22, 66], ⟨areaIndex (3, 4, 5), true, ((mkRat (340911) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 65, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (34153) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 68, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (3571) 12500))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [22, 62, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (334657) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [51, 66, 64], ⟨areaIndex (4, 6, 7), false, ((mkRat (6639) 12500))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [34, 60, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (315341) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [64, 36, 63], ⟨areaIndex (5, 7, 8), true, ((mkRat (314781) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [64, 37, 39], ⟨areaIndex (5, 7, 9), true, ((mkRat (280871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 75, 57, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (17367) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [72, 22, 10, 4, 54, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (76749) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 33, 74, 59, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (264001) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [50, 37, 25, 22, 3, 57, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (310777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [50, 37, 25, 22, 26, 81, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (12813) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [79, 39, 33, 31, 66, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (29729) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [52, 87, 36, 64, 27, 80], ⟨areaIndex (4, 5, 6), true, ((mkRat (16113) 100000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [52, 87, 36, 64, 51, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (64449) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 18, 86], ⟨areaIndex (0, 3, 6), false, ((mkRat (292939) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 67, 87], ⟨areaIndex (0, 7, 8), true, ((mkRat (19583) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 22, 89], ⟨areaIndex (3, 4, 5), true, ((mkRat (34713) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [34, 88, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (66929) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 86, 91], ⟨areaIndex (0, 4, 5), true, ((mkRat (973) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 10, 4, 67, 91], ⟨areaIndex (0, 5, 8), true, ((mkRat (8577) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 10, 4, 69, 91], ⟨areaIndex (0, 5, 9), true, ((mkRat (66733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [33, 89, 27, 31, 90], ⟨areaIndex (4, 5, 9), true, ((mkRat (38561) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [93, 11, 27, 4, 83], ⟨areaIndex (3, 5, 7), true, ((mkRat (87113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [27, 36, 94, 64, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (82127) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [29, 36, 30, 64, 84], ⟨areaIndex (6, 7, 8), true, ((mkRat (13659) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 74, 33, 7, 85], ⟨areaIndex (3, 7, 9), true, ((mkRat (180857) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 92, 30, 71, 77, 12, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (33049) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 9), [37, 71, 25, 11, 24, 12, 73], ⟨areaIndex (3, 5, 6), true, ((mkRat (20531) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 77, 36, 3, 96, 18, 70], ⟨areaIndex (0, 6, 8), true, ((mkRat (176721) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [10, 21, 37, 3, 97, 18, 70], ⟨areaIndex (0, 6, 9), true, ((mkRat (18847) 125000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [64, 21, 82, 18, 37, 76, 70], ⟨areaIndex (6, 7, 9), true, ((mkRat (94731) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [78, 33, 38, 76, 24, 32, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (28439) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 95], ⟨areaIndex (3, 4, 5), false, ((mkRat (140411) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [99, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (180113) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 105, 101], ⟨areaIndex (0, 7, 8), true, ((mkRat (406311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 106, 107], ⟨areaIndex (0, 7, 9), true, ((mkRat (338507) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 104, 100], ⟨areaIndex (3, 4, 5), true, ((mkRat (359909) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 102, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (366857) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 108, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (74939) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [104, 103, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (3609) 10000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [104, 25, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (57731) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [34, 98, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (85061) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 107], ⟨areaIndex (4, 6, 7), true, ((mkRat (280731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 113, 95, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (268373) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [91, 104, 10, 4, 54, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (382337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 119, 12, 86, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (145019) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [46, 119, 12, 86, 11, 27], ⟨areaIndex (5, 6, 7), true, ((mkRat (297) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 33, 112, 59, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (5223) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [50, 37, 25, 104, 3, 95, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (156289) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [90, 107, 33, 31, 100, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (154807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [52, 101, 36, 123, 27, 118], ⟨areaIndex (4, 5, 6), true, ((mkRat (82629) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [52, 101, 36, 123, 51, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (25767) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 18, 125], ⟨areaIndex (0, 3, 6), false, ((mkRat (584077) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 104, 127], ⟨areaIndex (3, 4, 5), true, ((mkRat (360913) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [34, 126, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (340807) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [123, 37, 107], ⟨areaIndex (5, 7, 9), true, ((mkRat (282771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 125, 129], ⟨areaIndex (0, 4, 5), true, ((mkRat (195487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 10, 4, 105, 129], ⟨areaIndex (0, 5, 8), true, ((mkRat (138641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 10, 4, 106, 129], ⟨areaIndex (0, 5, 9), true, ((mkRat (134509) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [33, 127, 27, 31, 128], ⟨areaIndex (4, 5, 9), true, ((mkRat (19383) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [130, 11, 27, 4, 120], ⟨areaIndex (3, 5, 7), true, ((mkRat (9139) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [27, 36, 131, 123, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (165349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [119, 36, 30, 123, 121], ⟨areaIndex (6, 7, 8), true, ((mkRat (68819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 112, 33, 7, 124], ⟨areaIndex (3, 7, 9), true, ((mkRat (91923) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 111, 30, 110, 115, 12, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (87107) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 110, 141, 11, 116, 12, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (109043) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 115, 36, 3, 134, 18, 109], ⟨areaIndex (0, 6, 8), true, ((mkRat (179303) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [10, 21, 37, 3, 135, 18, 109], ⟨areaIndex (0, 6, 9), true, ((mkRat (151367) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [123, 21, 132, 18, 37, 114, 109], ⟨areaIndex (6, 7, 9), true, ((mkRat (24661) 250000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [116, 33, 38, 114, 117, 32, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (121047) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 133], ⟨areaIndex (3, 4, 5), false, ((mkRat (43823) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [137, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (18439) 50000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 143, 139], ⟨areaIndex (0, 7, 8), true, ((mkRat (409941) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 144, 145], ⟨areaIndex (0, 7, 9), true, ((mkRat (343011) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 142, 138], ⟨areaIndex (3, 4, 5), true, ((mkRat (11481) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 140, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (184923) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 146, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (307047) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [142, 141, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (376257) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [142, 25, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (295043) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [34, 136, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (42633) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 145], ⟨areaIndex (4, 6, 7), true, ((mkRat (71161) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 151, 133, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (529263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [129, 142, 10, 4, 122, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (380543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 157, 12, 125, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (576163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [46, 157, 12, 125, 11, 27], ⟨areaIndex (5, 6, 7), true, ((mkRat (95421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 33, 150, 59, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (129449) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [50, 37, 25, 142, 3, 133, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (313399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [128, 145, 33, 31, 138, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (155081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [52, 139, 36, 161, 27, 156], ⟨areaIndex (4, 5, 6), true, ((mkRat (165613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [52, 139, 36, 161, 51, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (128693) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 18, 163], ⟨areaIndex (0, 3, 6), false, ((mkRat (72907) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 142, 165], ⟨areaIndex (3, 4, 5), true, ((mkRat (45957) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [34, 164, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (341081) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [161, 37, 145], ⟨areaIndex (5, 7, 9), true, ((mkRat (57413) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 163, 167], ⟨areaIndex (0, 4, 5), true, ((mkRat (195893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 10, 4, 143, 167], ⟨areaIndex (0, 5, 8), true, ((mkRat (139247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 10, 4, 144, 167], ⟨areaIndex (0, 5, 9), true, ((mkRat (134793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [33, 165, 27, 31, 166], ⟨areaIndex (4, 5, 9), true, ((mkRat (155299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [168, 11, 27, 4, 158], ⟨areaIndex (3, 5, 7), true, ((mkRat (186549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [27, 36, 169, 161, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (33123) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [157, 36, 30, 161, 159], ⟨areaIndex (6, 7, 8), true, ((mkRat (69761) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 150, 33, 7, 162], ⟨areaIndex (3, 7, 9), true, ((mkRat (93127) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 149, 30, 148, 153, 12, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (177781) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 148, 179, 11, 154, 12, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (11239) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 153, 36, 3, 172, 18, 147], ⟨areaIndex (0, 6, 8), true, ((mkRat (180577) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [10, 21, 37, 3, 173, 18, 147], ⟨areaIndex (0, 6, 9), true, ((mkRat (37899) 250000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [161, 21, 170, 18, 37, 152, 147], ⟨areaIndex (6, 7, 9), true, ((mkRat (49893) 500000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [154, 33, 38, 152, 155, 32, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (123993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 171], ⟨areaIndex (3, 4, 5), false, ((mkRat (350381) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [180, 4, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (29839) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [175, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (372549) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 181, 177], ⟨areaIndex (0, 7, 8), true, ((mkRat (413099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 182, 183], ⟨areaIndex (0, 7, 9), true, ((mkRat (172191) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 180, 176], ⟨areaIndex (3, 4, 5), true, ((mkRat (74201) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 178, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (186127) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 184, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (309993) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [180, 179, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (383171) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [34, 174, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (341299) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 183], ⟨areaIndex (4, 6, 7), true, ((mkRat (142893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 190, 171, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (10513) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 18, 163, 186, 7, 21], ⟨areaIndex (3, 6, 9), true, ((mkRat (93257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [167, 180, 10, 4, 160, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (377597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 195, 12, 163, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (575021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [46, 195, 12, 163, 11, 27], ⟨areaIndex (5, 6, 7), true, ((mkRat (95533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 33, 189, 59, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (20657) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [50, 37, 197, 180, 3, 171, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (313783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [52, 177, 36, 200, 27, 194], ⟨areaIndex (4, 5, 6), true, ((mkRat (41429) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [52, 177, 36, 200, 51, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (102921) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 18, 202], ⟨areaIndex (0, 3, 6), false, ((mkRat (72859) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 180, 203], ⟨areaIndex (3, 4, 5), true, ((mkRat (185553) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [180, 197, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (298647) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [200, 37, 183], ⟨areaIndex (5, 7, 9), true, ((mkRat (288319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 202, 205], ⟨areaIndex (0, 4, 5), true, ((mkRat (196083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 10, 4, 181, 205], ⟨areaIndex (0, 5, 8), true, ((mkRat (69771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [33, 203, 27, 31, 204], ⟨areaIndex (4, 5, 9), true, ((mkRat (19421) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [206, 11, 27, 4, 196], ⟨areaIndex (3, 5, 7), true, ((mkRat (94221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [195, 36, 30, 200, 198], ⟨areaIndex (6, 7, 8), true, ((mkRat (5639) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 189, 33, 7, 201], ⟨areaIndex (3, 7, 9), true, ((mkRat (46749) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 188, 30, 187, 192, 12, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (179479) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 187, 215, 11, 193, 12, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (56949) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 192, 36, 3, 210, 18, 185], ⟨areaIndex (0, 6, 8), true, ((mkRat (22639) 125000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [200, 21, 208, 18, 37, 191, 185], ⟨areaIndex (6, 7, 9), true, ((mkRat (12543) 125000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [193, 33, 38, 191, 207, 32, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (31383) 250000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [186, 38, 197, 210, 7, 36, 49], ⟨areaIndex (0, 6, 9), true, ((mkRat (75949) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 209], ⟨areaIndex (3, 4, 5), false, ((mkRat (175143) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [216, 4, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (149949) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [212, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (187221) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 217, 213], ⟨areaIndex (0, 7, 8), true, ((mkRat (415087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 220, 218], ⟨areaIndex (0, 7, 9), true, ((mkRat (172621) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 216, 203], ⟨areaIndex (3, 4, 5), true, ((mkRat (186307) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 214, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (93249) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 219, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (77883) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [216, 215, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (386377) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [34, 211, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (42671) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 218], ⟨areaIndex (4, 6, 7), true, ((mkRat (35793) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 226, 209, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (524041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 18, 202, 222, 7, 21], ⟨areaIndex (3, 6, 9), true, ((mkRat (46699) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [205, 216, 10, 4, 199, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (23543) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 231, 12, 202, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (574463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [46, 231, 12, 202, 11, 27], ⟨areaIndex (5, 6, 7), true, ((mkRat (95587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 33, 225, 59, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (103113) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [50, 37, 233, 216, 3, 209, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (313959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [52, 213, 36, 236, 27, 230], ⟨areaIndex (4, 5, 6), true, ((mkRat (165759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [52, 213, 36, 236, 51, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (128631) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 18, 238], ⟨areaIndex (0, 3, 6), false, ((mkRat (72837) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 216, 239], ⟨areaIndex (3, 4, 5), true, ((mkRat (372657) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [216, 233, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (37537) 125000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [236, 37, 218], ⟨areaIndex (5, 7, 9), true, ((mkRat (288931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 238, 241], ⟨areaIndex (0, 4, 5), true, ((mkRat (19617) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 10, 4, 217, 241], ⟨areaIndex (0, 5, 8), true, ((mkRat (13967) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [33, 239, 27, 31, 240], ⟨areaIndex (4, 5, 9), true, ((mkRat (155401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [242, 11, 27, 4, 232], ⟨areaIndex (3, 5, 7), true, ((mkRat (11831) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [231, 36, 30, 236, 234], ⟨areaIndex (6, 7, 8), true, ((mkRat (141493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 225, 33, 7, 237], ⟨areaIndex (3, 7, 9), true, ((mkRat (187463) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 224, 30, 223, 228, 12, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (180377) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 223, 251, 11, 229, 12, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (28657) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 228, 36, 3, 246, 18, 221], ⟨areaIndex (0, 6, 8), true, ((mkRat (90691) 500000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [236, 21, 244, 18, 37, 227, 221], ⟨areaIndex (6, 7, 9), true, ((mkRat (50279) 500000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [229, 33, 38, 227, 243, 32, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (126199) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [222, 38, 233, 246, 7, 36, 49], ⟨areaIndex (0, 6, 9), true, ((mkRat (76073) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 245], ⟨areaIndex (3, 4, 5), false, ((mkRat (140097) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [252, 4, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (75157) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [248, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (5864) 15625))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 253, 249], ⟨areaIndex (0, 7, 8), true, ((mkRat (3327) 8000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 256, 254], ⟨areaIndex (0, 7, 9), true, ((mkRat (43213) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 252, 239], ⟨areaIndex (3, 4, 5), true, ((mkRat (373387) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 250, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (373463) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 255, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (312199) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [252, 251, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (77601) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [34, 247, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (341401) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 254], ⟨areaIndex (4, 6, 7), true, ((mkRat (143279) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 262, 245, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (130817) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 18, 238, 258, 7, 21], ⟨areaIndex (3, 6, 9), true, ((mkRat (93467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [241, 252, 10, 4, 235, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (47031) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 267, 12, 238, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (574249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [46, 267, 12, 238, 11, 27], ⟨areaIndex (5, 6, 7), true, ((mkRat (11951) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 33, 261, 59, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (515103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [50, 37, 269, 252, 3, 245, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (314041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [52, 249, 36, 272, 27, 266], ⟨areaIndex (4, 5, 6), true, ((mkRat (10361) 62500))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [52, 249, 36, 272, 51, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (514493) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 18, 274], ⟨areaIndex (0, 3, 6), false, ((mkRat (291307) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 252, 275], ⟨areaIndex (3, 4, 5), true, ((mkRat (93351) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [252, 269, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (60219) 200000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [272, 37, 254], ⟨areaIndex (5, 7, 9), true, ((mkRat (144583) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 274, 277], ⟨areaIndex (0, 4, 5), true, ((mkRat (196211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 10, 4, 253, 277], ⟨areaIndex (0, 5, 8), true, ((mkRat (139733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [33, 275, 27, 31, 276], ⟨areaIndex (4, 5, 9), true, ((mkRat (155413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [278, 11, 27, 4, 268], ⟨areaIndex (3, 5, 7), true, ((mkRat (47427) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [267, 36, 30, 272, 270], ⟨areaIndex (6, 7, 8), true, ((mkRat (141727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 261, 33, 7, 273], ⟨areaIndex (3, 7, 9), true, ((mkRat (93857) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 260, 30, 259, 264, 12, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (5649) 31250))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 259, 287, 11, 265, 12, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (57489) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 264, 36, 3, 282, 18, 257], ⟨areaIndex (0, 6, 8), true, ((mkRat (90751) 500000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [272, 21, 280, 18, 37, 263, 257], ⟨areaIndex (6, 7, 9), true, ((mkRat (100667) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [265, 33, 38, 263, 279, 32, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (126543) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [258, 38, 269, 282, 7, 36, 49], ⟨areaIndex (0, 6, 9), true, ((mkRat (76133) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 281], ⟨areaIndex (3, 4, 5), false, ((mkRat (175111) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [288, 4, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (150489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [284, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (93927) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 289, 285], ⟨areaIndex (0, 7, 8), true, ((mkRat (416229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 292, 290], ⟨areaIndex (0, 7, 9), true, ((mkRat (345933) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 288, 275], ⟨areaIndex (3, 4, 5), true, ((mkRat (186877) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 286, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (186857) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 291, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (312543) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [288, 287, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (194373) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [34, 283, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (341413) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 290], ⟨areaIndex (4, 6, 7), true, ((mkRat (286667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 298, 281, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (522901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 18, 274, 294, 7, 21], ⟨areaIndex (3, 6, 9), true, ((mkRat (187) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [277, 288, 10, 4, 271, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (15043) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 303, 12, 274, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (28707) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [46, 303, 12, 274, 11, 27], ⟨areaIndex (5, 6, 7), true, ((mkRat (47809) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 33, 297, 59, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (257437) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [50, 37, 305, 288, 3, 281, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (314079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [52, 285, 36, 308, 27, 302], ⟨areaIndex (4, 5, 6), true, ((mkRat (20723) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [52, 285, 36, 308, 51, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (257239) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 18, 310], ⟨areaIndex (0, 3, 6), false, ((mkRat (36411) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 288, 311], ⟨areaIndex (3, 4, 5), true, ((mkRat (186881) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [288, 305, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (150739) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [308, 37, 290], ⟨areaIndex (5, 7, 9), true, ((mkRat (57857) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 310, 313], ⟨areaIndex (0, 4, 5), true, ((mkRat (19623) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 10, 4, 289, 313], ⟨areaIndex (0, 5, 8), true, ((mkRat (139761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [33, 311, 27, 31, 312], ⟨areaIndex (4, 5, 9), true, ((mkRat (155419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [314, 11, 27, 4, 304], ⟨areaIndex (3, 5, 7), true, ((mkRat (37981) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [303, 36, 30, 308, 306], ⟨areaIndex (6, 7, 8), true, ((mkRat (70913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 297, 33, 7, 309], ⟨areaIndex (3, 7, 9), true, ((mkRat (187839) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 296, 30, 295, 300, 12, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (180957) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 295, 323, 11, 301, 12, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (115141) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 300, 36, 3, 318, 18, 293], ⟨areaIndex (0, 6, 8), true, ((mkRat (90781) 500000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [308, 21, 316, 18, 37, 299, 293], ⟨areaIndex (6, 7, 9), true, ((mkRat (100723) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [301, 33, 38, 299, 315, 32, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (126707) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [294, 38, 305, 318, 7, 36, 49], ⟨areaIndex (0, 6, 9), true, ((mkRat (38081) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 317], ⟨areaIndex (3, 4, 5), false, ((mkRat (28017) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [324, 4, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (301141) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [320, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (75181) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 325, 321], ⟨areaIndex (0, 7, 8), true, ((mkRat (104097) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 328, 326], ⟨areaIndex (0, 7, 9), true, ((mkRat (346047) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 324, 311], ⟨areaIndex (3, 4, 5), true, ((mkRat (14957) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 322, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (373839) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 327, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (312707) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [324, 323, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (194549) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [34, 319, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (341419) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 326], ⟨areaIndex (4, 6, 7), true, ((mkRat (286723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 334, 317, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (52273) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 18, 310, 330, 7, 21], ⟨areaIndex (3, 6, 9), true, ((mkRat (18703) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [313, 324, 10, 4, 307, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (93997) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [46, 339, 12, 310, 11, 27], ⟨areaIndex (5, 6, 7), true, ((mkRat (11953) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 33, 333, 59, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (12869) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [50, 37, 341, 324, 3, 317, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (314097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [52, 321, 36, 343, 27, 338], ⟨areaIndex (4, 5, 6), true, ((mkRat (165789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [52, 321, 36, 343, 51, 32], ⟨areaIndex (4, 6, 7), false, ((mkRat (514469) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 18, 345], ⟨areaIndex (0, 3, 6), false, ((mkRat (291279) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 324, 346], ⟨areaIndex (3, 4, 5), true, ((mkRat (37393) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [324, 341, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (37707) 125000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [343, 37, 326], ⟨areaIndex (5, 7, 9), true, ((mkRat (289347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 345, 348], ⟨areaIndex (0, 4, 5), true, ((mkRat (196239) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 10, 4, 325, 348], ⟨areaIndex (0, 5, 8), true, ((mkRat (5591) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [33, 346, 27, 31, 347], ⟨areaIndex (4, 5, 9), true, ((mkRat (155423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [349, 11, 27, 4, 340], ⟨areaIndex (3, 5, 7), true, ((mkRat (189997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [339, 36, 30, 343, 342], ⟨areaIndex (6, 7, 8), true, ((mkRat (141877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 333, 33, 7, 344], ⟨areaIndex (3, 7, 9), true, ((mkRat (187901) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 332, 30, 331, 336, 12, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (90523) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 331, 358, 11, 337, 12, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (115219) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 336, 36, 3, 353, 18, 329], ⟨areaIndex (0, 6, 8), true, ((mkRat (18159) 100000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [343, 21, 351, 18, 37, 335, 329], ⟨areaIndex (6, 7, 9), true, ((mkRat (6297) 62500))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [337, 33, 38, 335, 350, 32, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (25357) 200000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [330, 38, 341, 353, 7, 36, 49], ⟨areaIndex (0, 6, 9), true, ((mkRat (152351) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 4, 352], ⟨areaIndex (3, 4, 5), false, ((mkRat (10944) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [359, 4, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (301219) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [355, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (375997) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 360, 356], ⟨areaIndex (0, 7, 8), true, ((mkRat (416467) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 363, 361], ⟨areaIndex (0, 7, 9), true, ((mkRat (346103) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 359, 346], ⟨areaIndex (3, 4, 5), true, ((mkRat (46751) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 357, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (373901) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 362, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (62557) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [359, 358, 36], ⟨areaIndex (3, 5, 8), true, ((mkRat (77853) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [34, 354, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (341423) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 361], ⟨areaIndex (4, 6, 7), true, ((mkRat (8961) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 369, 352, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (522647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [41, 18, 345, 365, 7, 21], ⟨areaIndex (3, 6, 9), true, ((mkRat (46761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [46, 374, 12, 345, 11, 27], ⟨areaIndex (5, 6, 7), true, ((mkRat (95627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 33, 368, 59, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (32169) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [50, 37, 376, 359, 3, 352, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (157053) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [52, 356, 36, 377, 27, 373], ⟨areaIndex (4, 5, 6), true, ((mkRat (165791) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 18, 379], ⟨areaIndex (0, 3, 6), false, ((mkRat (582549) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 359, 380], ⟨areaIndex (3, 4, 5), true, ((mkRat (37401) 100000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [377, 37, 361], ⟨areaIndex (5, 7, 9), true, ((mkRat (289379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 379, 381], ⟨areaIndex (0, 4, 5), true, ((mkRat (196243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 10, 4, 360, 381], ⟨areaIndex (0, 5, 8), true, ((mkRat (69891) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [382, 11, 27, 4, 375], ⟨areaIndex (3, 5, 7), true, ((mkRat (95021) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 368, 33, 7, 378], ⟨areaIndex (3, 7, 9), true, ((mkRat (46983) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 367, 30, 366, 371, 12, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (5659) 31250))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [36, 366, 388, 11, 372, 12, 47], ⟨areaIndex (3, 5, 6), true, ((mkRat (14407) 125000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [377, 21, 383, 18, 37, 370, 364], ⟨areaIndex (6, 7, 9), true, ((mkRat (50383) 500000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [365, 38, 376, 385, 7, 36, 49], ⟨areaIndex (0, 6, 9), true, ((mkRat (152363) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [389, 4, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (37657) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [386, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (188021) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 391, 390], ⟨areaIndex (0, 7, 9), true, ((mkRat (346129) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 389, 380], ⟨areaIndex (3, 4, 5), true, ((mkRat (374047) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 387, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (93483) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 31, 390], ⟨areaIndex (4, 6, 7), true, ((mkRat (143383) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [41, 395, 384, 4, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (32663) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [46, 397, 12, 379, 46], ⟨areaIndex (0, 4, 6), false, ((mkRat (574041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [46, 33, 394, 59, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (257339) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 393 (0, 3, 7) true, [((mkRat (-188021) 500000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 6 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 16 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 26 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 396 (3, 4, 7) false, [((mkRat (-343483) 250000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 32 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 30 (4, 6, 8) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 21 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 15 (1, 4, 9) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 33 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 36 (5, 6, 8) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 4 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 11 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 392 (0, 3, 6) true, [((mkRat (-37657) 125000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 7 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 398 (0, 4, 5) false, [((mkRat (32663) 62500), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 399 (0, 4, 6) false, [((mkRat (574041) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 400 (0, 4, 9) false, [((mkRat (257339) 500000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.endpoint 27 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 2, true, ((mkRat (1301) 12500))⟩,
    ⟨1, 9, true, ((mkRat (234943) 500000))⟩,
    ⟨2, 11, true, ((mkRat (373477) 500000))⟩,
    ⟨3, 0, true, ((mkRat (436449) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (99469) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (446729) 500000))⟩,
    ⟨5, 10, false, ((mkRat (440141) 500000))⟩,
    ⟨6, 9, true, ((mkRat (103863) 200000))⟩,
    ⟨7, 9, false, ((mkRat (440447) 500000))⟩,
    ⟨8, 1, true, ((mkRat (2731) 6250))⟩,
    ⟨9, 7, false, ((mkRat (642681) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (254459) 500000))⟩,
    ⟨10, 12, true, ((mkRat (338877) 1000000))⟩,
    ⟨11, 0, false, ((mkRat (934809) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (108133) 125000))⟩,
    ⟨13, 6, true, ((mkRat (5952) 15625))⟩,
    ⟨14, 5, true, ((mkRat (58187) 500000))⟩,
    ⟨15, 4, true, ((mkRat (224691) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (170451) 500000))⟩,
    ⟨17, 13, true, ((mkRat (72927) 100000))⟩,
    ⟨18, 4, false, ((mkRat (14199) 25000))⟩,
    ⟨19, 6, false, ((mkRat (355493) 500000))⟩,
    ⟨20, 12, false, ((mkRat (699009) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (53257) 250000))⟩,
    ⟨21, 5, false, ((mkRat (106391) 500000))⟩,
    ⟨21, 8, true, ((mkRat (225437) 250000))⟩,
    ⟨22, 0, true, ((mkRat (2731) 6250))⟩,
    ⟨23, 2, false, ((mkRat (398129) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (93371) 125000))⟩,
    ⟨3, 3, true, ((mkRat (19897) 200000))⟩,
    ⟨4, 1, false, ((mkRat (178689) 200000))⟩,
    ⟨8, 1, true, ((mkRat (437067) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (52279) 100000))⟩,
    ⟨10, 12, true, ((mkRat (84729) 250000))⟩,
    ⟨11, 0, false, ((mkRat (927309) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (24459) 62500))⟩,
    ⟨14, 5, true, ((mkRat (23277) 200000))⟩,
    ⟨15, 4, true, ((mkRat (112357) 500000))⟩,
    ⟨16, 7, true, ((mkRat (341987) 1000000))⟩,
    ⟨18, 4, false, ((mkRat (567937) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (710951) 1000000))⟩,
    ⟨20, 12, false, ((mkRat (698961) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (213013) 1000000))⟩,
    ⟨21, 5, false, ((mkRat (212767) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (36071) 40000))⟩,
    ⟨22, 0, true, ((mkRat (437067) 1000000))⟩,
    ⟨23, 2, false, ((mkRat (199059) 500000))⟩,
    ⟨0, 2, true, ((mkRat (104091) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (748417) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (10029) 100000))⟩,
    ⟨6, 9, true, ((mkRat (64963) 125000))⟩,
    ⟨7, 9, false, ((mkRat (880769) 1000000))⟩,
    ⟨8, 1, true, ((mkRat (437097) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (128461) 200000))⟩,
    ⟨9, 10, true, ((mkRat (524293) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (339603) 1000000))⟩,
    ⟨11, 0, false, ((mkRat (185459) 200000))⟩,
    ⟨12, 13, false, ((mkRat (21623) 25000))⟩,
    ⟨13, 6, true, ((mkRat (392023) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (899) 4000))⟩,
    ⟨16, 7, true, ((mkRat (171031) 500000))⟩,
    ⟨17, 13, true, ((mkRat (729349) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (710861) 1000000))⟩,
    ⟨20, 12, false, ((mkRat (349459) 500000))⟩,
    ⟨21, 5, false, ((mkRat (212147) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (451247) 500000))⟩,
    ⟨22, 0, true, ((mkRat (437097) 1000000))⟩,
    ⟨23, 2, false, ((mkRat (19879) 50000))⟩],
    [((mkRat (437097) 1000000), (mkRat (185459) 200000)), ((mkRat (437097) 1000000), (mkRat (178689) 200000)), ((mkRat (104091) 1000000), (mkRat (19879) 50000)), ((mkRat (10029) 100000), (mkRat (213013) 1000000)), ((mkRat (899) 4000), (mkRat (567937) 1000000)), ((mkRat (23277) 200000), (mkRat (212147) 1000000)), ((mkRat (392023) 1000000), (mkRat (710861) 1000000)), ((mkRat (171031) 500000), (mkRat (128461) 200000)), ((mkRat (451247) 500000), 1), ((mkRat (64963) 125000), (mkRat (880769) 1000000)), ((mkRat (524293) 1000000), (mkRat (440141) 500000)), ((mkRat (748417) 1000000), 1), ((mkRat (339603) 1000000), (mkRat (349459) 500000)), ((mkRat (729349) 1000000), (mkRat (21623) 25000))]⟩⟩

def bittt_node_rpmppmpppmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-2971894181) 50000000000)),
    .box (0, 3, 9) true ((mkRat (-11286829539) 25000000000)),
    .box (0, 4, 5) false ((mkRat (-179559931089) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-51040737007) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-3884094901) 25000000000)),
    .box (0, 5, 8) true ((mkRat (289726011) 15625000000)),
    .box (0, 5, 9) true ((mkRat (-3911957701) 250000000000)),
    .box (0, 7, 9) true ((mkRat (-2665486779) 62500000000)),
    .box (1, 2, 9) true ((mkRat (-27611659983) 200000000000)),
    .box (1, 3, 5) false ((mkRat (-17911785689) 500000000000)),
    .box (1, 3, 9) true ((mkRat (3610639371) 200000000000)),
    .box (1, 5, 6) true ((mkRat (52021009917) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-4431638971) 20000000000)),
    .box (1, 5, 8) true ((mkRat (-3758177607) 20000000000)),
    .box (1, 5, 9) true ((mkRat (-65222774421) 500000000000)),
    .box (1, 6, 8) true ((mkRat (7324538537) 125000000000)),
    .box (1, 6, 9) true ((mkRat (5491079067) 125000000000)),
    .box (2, 4, 9) false ((mkRat (3598100077) 62500000000)),
    .box (2, 5, 7) false ((mkRat (12214917223) 200000000000)),
    .box (2, 6, 7) false ((mkRat (40964107951) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-107696339109) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-289870066507) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-1390266837) 8000000000)),
    .box (3, 5, 9) false ((mkRat (-99395494511) 500000000000)),
    .box (3, 6, 8) false ((mkRat (4358274499) 62500000000)),
    .box (4, 5, 7) true ((mkRat (-372741096789) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-1836887873) 500000000000)),
    .box (4, 6, 7) true ((mkRat (1577612309) 250000000000)),
    .box (4, 6, 9) true ((mkRat (44731224499) 500000000000)),
    .box (5, 7, 9) true ((mkRat (-2093212237) 62500000000)),
    .box (6, 7, 9) true ((mkRat (14418049603) 500000000000)),
    .support ⟨(0, 5, 6), [], 8, ((0, 6, 8), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .capacity ⟨(3, 5, 8), [6], 9, ((5, 8, 9), true)⟩ false ((mkRat (346540819579) 500000000000)),
    .plucker ⟨6, 0, 1, 5, 9⟩ ((0, 6, 9), true),
    .plucker ⟨8, 2, 3, 5, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (45765514573) 50000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (179559931089) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (714878753003) 1000000000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (289870066507) 1000000000000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (98956071361) 100000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (601498933907) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (393413748523) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (945425817337) 1000000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (829570384127) 1000000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (11125294967) 20000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (11848486073) 12500000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (90940353841) 125000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (34939248169) 50000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (346540819579) 500000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (293065590071) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (78015776139) 100000000000))),
    (.cap (4, 6, 7) true .box, ((mkRat (557169780657) 1000000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (564211145533) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [42, 4, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (717001) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [48, 30, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (575879) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [48, 34, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (575879) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [53, 30, 36], ⟨areaIndex (4, 5, 6), false, ((mkRat (204079) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 11, 4, 9, 44], ⟨areaIndex (0, 4, 5), true, ((mkRat (96341) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 10, 4, 13, 43], ⟨areaIndex (0, 5, 8), true, ((mkRat (121681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [21, 9, 34, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (108479) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [34, 27, 28, 32, 54], ⟨areaIndex (4, 5, 9), true, ((mkRat (65681) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [17, 11, 28, 4, 47], ⟨areaIndex (3, 5, 7), true, ((mkRat (164489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [18, 13, 31, 5, 57], ⟨areaIndex (3, 6, 8), true, ((mkRat (150187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [30, 37, 31, 36, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (127141) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [28, 12, 30, 11, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (11933) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 14, 34, 7, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (157131) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [37, 9, 31, 11, 29, 12, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (162713) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 20, 37, 3, 61, 18, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (170693) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [23, 34, 39, 19, 24, 33, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (3991) 40000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [5, 39, 25, 61, 7, 37, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (146887) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [42, 4, 60], ⟨areaIndex (3, 4, 5), false, ((mkRat (703879) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [64, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (350489) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [25, 46, 72], ⟨areaIndex (0, 3, 6), false, ((mkRat (147421) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 72, 40], ⟨areaIndex (0, 7, 9), true, ((mkRat (332887) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 22, 69], ⟨areaIndex (3, 4, 5), true, ((mkRat (348713) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 68, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (343131) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 71, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (11431) 40000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [22, 65, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (336187) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [53, 69, 67], ⟨areaIndex (4, 6, 7), false, ((mkRat (521981) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [35, 63, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (158681) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [67, 37, 66], ⟨areaIndex (5, 7, 8), true, ((mkRat (63121) 200000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [67, 38, 40], ⟨areaIndex (5, 7, 9), true, ((mkRat (35183) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 77, 60, 4, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (68481) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [75, 22, 10, 4, 57, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (379567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [48, 34, 76, 62, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (65249) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [52, 38, 25, 22, 3, 60, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (311191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [52, 38, 25, 22, 26, 83, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (401) 3125))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [81, 40, 34, 32, 69, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (76319) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [55, 89, 37, 67, 28, 82], ⟨areaIndex (4, 5, 6), true, ((mkRat (16809) 100000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 89, 37, 67, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (251913) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [42, 18, 88], ⟨areaIndex (0, 3, 6), false, ((mkRat (58537) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 70, 89], ⟨areaIndex (0, 7, 8), true, ((mkRat (392013) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 22, 91], ⟨areaIndex (3, 4, 5), true, ((mkRat (35409) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [35, 90, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (169319) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 88, 93], ⟨areaIndex (0, 4, 5), true, ((mkRat (194859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 10, 4, 70, 93], ⟨areaIndex (0, 5, 8), true, ((mkRat (137377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 10, 4, 72, 93], ⟨areaIndex (0, 5, 9), true, ((mkRat (66797) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [34, 91, 28, 32, 92], ⟨areaIndex (4, 5, 9), true, ((mkRat (159131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [95, 11, 28, 4, 85], ⟨areaIndex (3, 5, 7), true, ((mkRat (88959) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [28, 37, 96, 67, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (17169) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [30, 37, 31, 67, 86], ⟨areaIndex (6, 7, 8), true, ((mkRat (13853) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 76, 34, 7, 87], ⟨areaIndex (3, 7, 9), true, ((mkRat (182953) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 94, 31, 74, 79, 12, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (169663) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 74, 105, 11, 80, 12, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (54733) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 79, 37, 3, 98, 18, 73], ⟨areaIndex (0, 6, 8), true, ((mkRat (44211) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [10, 21, 38, 3, 99, 18, 73], ⟨areaIndex (0, 6, 9), true, ((mkRat (75437) 500000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [67, 21, 84, 18, 38, 78, 73], ⟨areaIndex (6, 7, 9), true, ((mkRat (95137) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [80, 34, 39, 78, 24, 33, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (114237) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [42, 4, 97], ⟨areaIndex (3, 4, 5), false, ((mkRat (350851) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [101, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (181959) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 107, 103], ⟨areaIndex (0, 7, 8), true, ((mkRat (204187) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 108, 109], ⟨areaIndex (0, 7, 9), true, ((mkRat (339011) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 106, 102], ⟨areaIndex (3, 4, 5), true, ((mkRat (93539) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 104, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (368953) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 110, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (300237) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [106, 105, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (372129) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [106, 25, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (147733) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [35, 100, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (345131) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 109], ⟨areaIndex (4, 6, 7), true, ((mkRat (281137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 115, 97, 4, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (104481) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [93, 106, 10, 4, 57, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (9453) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 121, 12, 88, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (286871) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [48, 121, 12, 88, 11, 28], ⟨areaIndex (5, 6, 7), true, ((mkRat (47837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [48, 34, 114, 62, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (128967) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [52, 38, 25, 106, 3, 97, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (156649) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [92, 109, 34, 32, 102, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (31959) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [55, 103, 37, 125, 28, 120], ⟨areaIndex (4, 5, 6), true, ((mkRat (172917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 103, 37, 125, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (503501) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [42, 18, 127], ⟨areaIndex (0, 3, 6), false, ((mkRat (583263) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 106, 129], ⟨areaIndex (3, 4, 5), true, ((mkRat (375383) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [35, 128, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (69159) 200000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [125, 38, 109], ⟨areaIndex (5, 7, 9), true, ((mkRat (283811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 127, 131], ⟨areaIndex (0, 4, 5), true, ((mkRat (97949) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 10, 4, 107, 131], ⟨areaIndex (0, 5, 8), true, ((mkRat (69427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 9⟩), [7, 10, 4, 108, 131], ⟨areaIndex (0, 5, 9), true, ((mkRat (134713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [34, 129, 28, 32, 130], ⟨areaIndex (4, 5, 9), true, ((mkRat (1281) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [132, 11, 28, 4, 122], ⟨areaIndex (3, 5, 7), true, ((mkRat (95187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [28, 37, 133, 125, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (17303) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [121, 37, 31, 125, 123], ⟨areaIndex (6, 7, 8), true, ((mkRat (6987) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 114, 34, 7, 126], ⟨areaIndex (3, 7, 9), true, ((mkRat (186229) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 113, 31, 112, 117, 12, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (552) 3125))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 112, 143, 11, 118, 12, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (116669) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 117, 37, 3, 136, 18, 111], ⟨areaIndex (0, 6, 8), true, ((mkRat (35901) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [10, 21, 38, 3, 137, 18, 111], ⟨areaIndex (0, 6, 9), true, ((mkRat (15149) 100000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [125, 21, 134, 18, 38, 116, 111], ⟨areaIndex (6, 7, 9), true, ((mkRat (49597) 500000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [118, 34, 39, 116, 119, 33, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (123563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [42, 4, 135], ⟨areaIndex (3, 4, 5), false, ((mkRat (700663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [144, 4, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (302669) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [139, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (188187) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 145, 141], ⟨areaIndex (0, 7, 8), true, ((mkRat (82449) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 146, 147], ⟨areaIndex (0, 7, 9), true, ((mkRat (85921) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 144, 140], ⟨areaIndex (3, 4, 5), true, ((mkRat (382699) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 142, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (372229) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 148, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (309563) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [144, 143, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (386309) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [35, 138, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (2769) 8000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 147], ⟨areaIndex (4, 6, 7), true, ((mkRat (142597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 154, 135, 4, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (256931) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [42, 18, 127, 150, 7, 21], ⟨areaIndex (3, 6, 9), true, ((mkRat (23417) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [131, 144, 10, 4, 124, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (7519) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 159, 12, 127, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (113937) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [48, 159, 12, 127, 11, 28], ⟨areaIndex (5, 6, 7), true, ((mkRat (12009) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [48, 34, 153, 62, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (102239) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [52, 38, 161, 144, 3, 135, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (314237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 5, false⟩, [130, 147, 34, 32, 140, 28], ⟨areaIndex (4, 5, 9), true, ((mkRat (80073) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [55, 141, 37, 164, 28, 158], ⟨areaIndex (4, 5, 6), true, ((mkRat (17333) 100000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 141, 37, 164, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (100577) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [42, 18, 166], ⟨areaIndex (0, 3, 6), false, ((mkRat (145581) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 144, 168], ⟨areaIndex (3, 4, 5), true, ((mkRat (382999) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [144, 161, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (303337) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [35, 167, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (173073) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [164, 38, 147], ⟨areaIndex (5, 7, 9), true, ((mkRat (144133) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 166, 170], ⟨areaIndex (0, 4, 5), true, ((mkRat (49091) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 10, 4, 145, 170], ⟨areaIndex (0, 5, 8), true, ((mkRat (139503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [34, 168, 28, 32, 169], ⟨areaIndex (4, 5, 9), true, ((mkRat (160397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [171, 11, 28, 4, 160], ⟨areaIndex (3, 5, 7), true, ((mkRat (194917) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [28, 37, 173, 164, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (173333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [159, 37, 31, 164, 162], ⟨areaIndex (6, 7, 8), true, ((mkRat (70923) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 153, 34, 7, 165], ⟨areaIndex (3, 7, 9), true, ((mkRat (94391) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 152, 31, 151, 156, 12, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (181601) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 151, 182, 11, 157, 12, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (30177) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 156, 37, 3, 176, 18, 149], ⟨areaIndex (0, 6, 8), true, ((mkRat (36219) 200000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [164, 21, 174, 18, 38, 155, 149], ⟨areaIndex (6, 7, 9), true, ((mkRat (5021) 50000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [157, 34, 39, 155, 172, 33, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (63291) 500000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [150, 39, 161, 176, 7, 37, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (152589) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [42, 4, 175], ⟨areaIndex (3, 4, 5), false, ((mkRat (700197) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [183, 4, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (76677) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [178, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (380917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 184, 180], ⟨areaIndex (0, 7, 8), true, ((mkRat (415941) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 187, 185], ⟨areaIndex (0, 7, 9), true, ((mkRat (346009) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 183, 179], ⟨areaIndex (3, 4, 5), true, ((mkRat (387041) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 181, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (187391) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 186, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (156291) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [183, 182, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (395309) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [35, 177, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (346397) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 185], ⟨areaIndex (4, 6, 7), true, ((mkRat (14321) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 193, 175, 4, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (6369) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [42, 18, 166, 189, 7, 21], ⟨areaIndex (3, 6, 9), true, ((mkRat (94047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [170, 183, 10, 4, 163, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (37287) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 198, 12, 166, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (568459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [48, 198, 12, 166, 11, 28], ⟨areaIndex (5, 6, 7), true, ((mkRat (1503) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [48, 34, 192, 62, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (50887) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [52, 38, 200, 183, 3, 175, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (157339) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [55, 180, 37, 203, 28, 197], ⟨areaIndex (4, 5, 6), true, ((mkRat (3469) 20000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 180, 37, 203, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (502699) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [42, 18, 205], ⟨areaIndex (0, 3, 6), false, ((mkRat (581883) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 183, 206], ⟨areaIndex (3, 4, 5), true, ((mkRat (193579) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [183, 200, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (61551) 200000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [203, 38, 185], ⟨areaIndex (5, 7, 9), true, ((mkRat (72403) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 205, 208], ⟨areaIndex (0, 4, 5), true, ((mkRat (24573) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [6, 10, 4, 184, 208], ⟨areaIndex (0, 5, 8), true, ((mkRat (69931) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [34, 206, 28, 32, 207], ⟨areaIndex (4, 5, 9), true, ((mkRat (160479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [209, 11, 28, 4, 199], ⟨areaIndex (3, 5, 7), true, ((mkRat (98669) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [198, 37, 31, 203, 201], ⟨areaIndex (6, 7, 8), true, ((mkRat (143413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 192, 34, 7, 204], ⟨areaIndex (3, 7, 9), true, ((mkRat (190069) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 191, 31, 190, 195, 12, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (183597) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 190, 218, 11, 196, 12, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (24539) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 195, 37, 3, 213, 18, 188], ⟨areaIndex (0, 6, 8), true, ((mkRat (5677) 31250))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [203, 21, 211, 18, 38, 194, 188], ⟨areaIndex (6, 7, 9), true, ((mkRat (5051) 50000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [196, 34, 39, 194, 210, 33, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (64243) 500000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [189, 39, 200, 213, 7, 37, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (19157) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [219, 4, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (61739) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [215, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (191669) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [218, 45, 220], ⟨areaIndex (0, 3, 6), false, ((mkRat (116033) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 220, 216], ⟨areaIndex (0, 7, 8), true, ((mkRat (418077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 223, 221], ⟨areaIndex (0, 7, 9), true, ((mkRat (86819) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 219, 206], ⟨areaIndex (3, 4, 5), true, ((mkRat (77829) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 217, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (376069) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 222, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (157243) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [219, 218, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (99823) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [35, 214, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (346479) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 221], ⟨areaIndex (4, 6, 7), true, ((mkRat (14351) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 229, 212, 4, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (63427) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [42, 18, 205, 224, 7, 21], ⟨areaIndex (3, 6, 9), true, ((mkRat (47117) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [226, 219, 10, 4, 3, 205], ⟨areaIndex (0, 4, 5), true, ((mkRat (98583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 8, true⟩, [226, 219, 10, 4, 6, 220], ⟨areaIndex (0, 5, 8), true, ((mkRat (8773) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [226, 219, 10, 4, 202, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (74261) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 234, 12, 205, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (567859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [48, 234, 12, 205, 11, 28], ⟨areaIndex (5, 6, 7), true, ((mkRat (96251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [48, 34, 228, 62, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (507603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [52, 38, 236, 219, 3, 237, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (63051) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [55, 216, 37, 241, 28, 233], ⟨areaIndex (4, 5, 6), true, ((mkRat (347) 2000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 216, 37, 241, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (31413) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [42, 4, 237], ⟨areaIndex (3, 4, 5), false, ((mkRat (139879) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 219, 244], ⟨areaIndex (3, 4, 5), true, ((mkRat (77839) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [219, 236, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (309929) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [241, 38, 221], ⟨areaIndex (5, 7, 9), true, ((mkRat (290271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 243, 226], ⟨areaIndex (0, 4, 5), true, ((mkRat (98629) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [34, 244, 28, 32, 245], ⟨areaIndex (4, 5, 9), true, ((mkRat (160517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [247, 11, 28, 4, 235], ⟨areaIndex (3, 5, 7), true, ((mkRat (198529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [234, 37, 31, 241, 239], ⟨areaIndex (6, 7, 8), true, ((mkRat (36053) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 228, 34, 7, 242], ⟨areaIndex (3, 7, 9), true, ((mkRat (23847) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 227, 31, 225, 231, 12, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (92353) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 225, 255, 11, 232, 12, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (24731) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 231, 37, 3, 238, 18, 246], ⟨areaIndex (0, 6, 8), true, ((mkRat (182193) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [241, 21, 249, 18, 38, 230, 246], ⟨areaIndex (6, 7, 9), true, ((mkRat (101403) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [232, 34, 39, 230, 248, 33, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (129373) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [224, 39, 236, 238, 7, 37, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (153629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [256, 4, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (61931) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [252, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (384529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [255, 45, 257], ⟨areaIndex (0, 3, 6), false, ((mkRat (578527) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 257, 253], ⟨areaIndex (0, 7, 8), true, ((mkRat (83881) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 260, 258], ⟨areaIndex (0, 7, 9), true, ((mkRat (5438) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 256, 244], ⟨areaIndex (3, 4, 5), true, ((mkRat (78031) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 254, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (47097) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 259, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (315373) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [256, 255, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (401361) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [35, 251, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (346517) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 258], ⟨areaIndex (4, 6, 7), true, ((mkRat (287403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 266, 250, 4, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (253203) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [42, 18, 243, 261, 7, 21], ⟨areaIndex (3, 6, 9), true, ((mkRat (23581) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [263, 256, 10, 4, 3, 243], ⟨areaIndex (0, 4, 5), true, ((mkRat (197817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 8, true⟩, [263, 256, 10, 4, 6, 257], ⟨areaIndex (0, 5, 8), true, ((mkRat (2817) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [263, 256, 10, 4, 240, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (370339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 271, 12, 243, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (141869) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [48, 271, 12, 243, 11, 28], ⟨areaIndex (5, 6, 7), true, ((mkRat (96289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [48, 34, 265, 62, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (506847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [52, 38, 273, 256, 3, 274, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (157849) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [55, 253, 37, 278, 28, 270], ⟨areaIndex (4, 5, 6), true, ((mkRat (17353) 100000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 253, 37, 278, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (502549) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [42, 4, 274], ⟨areaIndex (3, 4, 5), false, ((mkRat (87343) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 256, 281], ⟨areaIndex (3, 4, 5), true, ((mkRat (78037) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [256, 273, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (310979) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [278, 38, 258], ⟨areaIndex (5, 7, 9), true, ((mkRat (72673) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 280, 263], ⟨areaIndex (0, 4, 5), true, ((mkRat (3092) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [34, 281, 28, 32, 282], ⟨areaIndex (4, 5, 9), true, ((mkRat (80271) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [284, 11, 28, 4, 272], ⟨areaIndex (3, 5, 7), true, ((mkRat (199107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [271, 37, 31, 278, 276], ⟨areaIndex (6, 7, 8), true, ((mkRat (144713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 265, 34, 7, 279], ⟨areaIndex (3, 7, 9), true, ((mkRat (191199) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 264, 31, 262, 268, 12, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (92637) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 262, 292, 11, 269, 12, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (7759) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 268, 37, 3, 275, 18, 283], ⟨areaIndex (0, 6, 8), true, ((mkRat (36509) 200000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [278, 21, 286, 18, 38, 267, 283], ⟨areaIndex (6, 7, 9), true, ((mkRat (25413) 250000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [269, 34, 39, 267, 285, 33, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (129829) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [261, 39, 273, 275, 7, 37, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (76921) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [293, 4, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (4846) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [289, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (385107) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [292, 45, 294], ⟨areaIndex (0, 3, 6), false, ((mkRat (577607) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 294, 290], ⟨areaIndex (0, 7, 8), true, ((mkRat (210129) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 297, 295], ⟨areaIndex (0, 7, 9), true, ((mkRat (174247) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 293, 281], ⟨areaIndex (3, 4, 5), true, ((mkRat (195337) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 291, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (377199) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 296, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (315829) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [293, 292, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (201209) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [35, 288, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (173271) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 295], ⟨areaIndex (4, 6, 7), true, ((mkRat (71913) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 303, 287, 4, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (505887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [42, 18, 280, 298, 7, 21], ⟨areaIndex (3, 6, 9), true, ((mkRat (9437) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [300, 293, 10, 4, 3, 280], ⟨areaIndex (0, 4, 5), true, ((mkRat (198203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 8, true⟩, [300, 293, 10, 4, 6, 294], ⟨areaIndex (0, 5, 8), true, ((mkRat (141131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [300, 293, 10, 4, 277, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (73953) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 308, 12, 280, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (567227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [48, 308, 12, 280, 11, 28], ⟨areaIndex (5, 6, 7), true, ((mkRat (96313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [48, 34, 302, 62, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (101277) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [52, 38, 310, 293, 3, 311, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (315957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [55, 290, 37, 315, 28, 307], ⟨areaIndex (4, 5, 6), true, ((mkRat (173549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 290, 37, 315, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (31407) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [42, 4, 311], ⟨areaIndex (3, 4, 5), false, ((mkRat (349179) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 293, 318], ⟨areaIndex (3, 4, 5), true, ((mkRat (390693) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [293, 310, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (155757) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [315, 38, 295], ⟨areaIndex (5, 7, 9), true, ((mkRat (58193) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 317, 300], ⟨areaIndex (0, 4, 5), true, ((mkRat (39649) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [34, 318, 28, 32, 319], ⟨areaIndex (4, 5, 9), true, ((mkRat (160557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [321, 11, 28, 4, 309], ⟨areaIndex (3, 5, 7), true, ((mkRat (39881) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [308, 37, 31, 315, 313], ⟨areaIndex (6, 7, 8), true, ((mkRat (145019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 302, 34, 7, 316], ⟨areaIndex (3, 7, 9), true, ((mkRat (95729) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 301, 31, 299, 305, 12, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (185573) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 299, 329, 11, 306, 12, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (15549) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 305, 37, 3, 312, 18, 320], ⟨areaIndex (0, 6, 8), true, ((mkRat (22843) 125000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [315, 21, 323, 18, 38, 304, 320], ⟨areaIndex (6, 7, 9), true, ((mkRat (20361) 200000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [306, 34, 39, 304, 322, 33, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (13007) 100000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [298, 39, 310, 312, 7, 37, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (30791) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [330, 4, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (38799) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [326, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (77081) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [329, 45, 331], ⟨areaIndex (0, 3, 6), false, ((mkRat (577109) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 331, 327], ⟨areaIndex (0, 7, 8), true, ((mkRat (420763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 334, 332], ⟨areaIndex (0, 7, 9), true, ((mkRat (8719) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 330, 318], ⟨areaIndex (3, 4, 5), true, ((mkRat (390941) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 328, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (188729) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 333, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (31607) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [330, 329, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (80593) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [35, 325, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (346557) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 332], ⟨areaIndex (4, 6, 7), true, ((mkRat (57561) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 340, 324, 4, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (25281) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [42, 18, 317, 335, 7, 21], ⟨areaIndex (3, 6, 9), true, ((mkRat (94393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [337, 330, 10, 4, 3, 317], ⟨areaIndex (0, 4, 5), true, ((mkRat (12401) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 8, true⟩, [337, 330, 10, 4, 6, 331], ⟨areaIndex (0, 5, 8), true, ((mkRat (28257) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 6, false⟩, [337, 330, 10, 4, 314, 18], ⟨areaIndex (4, 5, 6), false, ((mkRat (184713) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [48, 345, 12, 317, 11, 28], ⟨areaIndex (5, 6, 7), true, ((mkRat (12041) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [48, 34, 339, 62, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (506119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [52, 38, 347, 330, 3, 348, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (158049) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [55, 327, 37, 351, 28, 344], ⟨areaIndex (4, 5, 6), true, ((mkRat (173561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 7, false⟩, [55, 327, 37, 351, 53, 33], ⟨areaIndex (4, 6, 7), false, ((mkRat (502489) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [42, 4, 348], ⟨areaIndex (3, 4, 5), false, ((mkRat (139629) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [18, 330, 354], ⟨areaIndex (3, 4, 5), true, ((mkRat (390953) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [330, 347, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (62357) 200000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [351, 38, 332], ⟨areaIndex (5, 7, 9), true, ((mkRat (291133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [34, 354, 28, 32, 355], ⟨areaIndex (4, 5, 9), true, ((mkRat (160567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [357, 11, 28, 4, 346], ⟨areaIndex (3, 5, 7), true, ((mkRat (99779) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [345, 37, 31, 351, 350], ⟨areaIndex (6, 7, 8), true, ((mkRat (145201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 339, 34, 7, 352], ⟨areaIndex (3, 7, 9), true, ((mkRat (23951) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 338, 31, 336, 342, 12, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (92867) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 336, 364, 11, 343, 12, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (3113) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [10, 342, 37, 3, 349, 18, 356], ⟨areaIndex (0, 6, 8), true, ((mkRat (45713) 250000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [351, 21, 359, 18, 38, 341, 356], ⟨areaIndex (6, 7, 9), true, ((mkRat (50947) 500000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [343, 34, 39, 341, 358, 33, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (65099) 500000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [335, 39, 347, 349, 7, 37, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (77007) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [365, 4, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (7763) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [361, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (192779) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [364, 45, 366], ⟨areaIndex (0, 3, 6), false, ((mkRat (14421) 25000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 366, 362], ⟨areaIndex (0, 7, 8), true, ((mkRat (421053) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 369, 367], ⟨areaIndex (0, 7, 9), true, ((mkRat (87227) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 363, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (47201) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 368, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (158099) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [365, 364, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (201627) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [35, 360, 39], ⟨areaIndex (4, 5, 8), true, ((mkRat (346567) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 367], ⟨areaIndex (4, 6, 7), true, ((mkRat (143947) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [42, 18, 353, 370, 7, 21], ⟨areaIndex (3, 6, 9), true, ((mkRat (18881) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [372, 365, 10, 4, 3, 353], ⟨areaIndex (0, 4, 5), true, ((mkRat (198531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 8, true⟩, [372, 365, 10, 4, 6, 366], ⟨areaIndex (0, 5, 8), true, ((mkRat (17671) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [48, 379, 12, 353, 11, 28], ⟨areaIndex (5, 6, 7), true, ((mkRat (96337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [48, 34, 374, 62, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (505971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 4, true⟩, [52, 38, 380, 365, 3, 381, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (12647) 40000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [55, 362, 37, 383, 28, 378], ⟨areaIndex (4, 5, 6), true, ((mkRat (2712) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [42, 4, 381], ⟨areaIndex (3, 4, 5), false, ((mkRat (69803) 100000))⟩⟩,
    ⟨.relation (.fan (5, 7, 9) 6), [383, 38, 367], ⟨areaIndex (5, 7, 9), true, ((mkRat (291231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 10, 4, 385, 372], ⟨areaIndex (0, 4, 5), true, ((mkRat (12409) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 374, 34, 7, 384], ⟨areaIndex (3, 7, 9), true, ((mkRat (191691) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [18, 373, 31, 371, 376, 12, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (9291) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 8), [37, 371, 391, 11, 377, 12, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (31147) 250000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 9), [383, 21, 388, 18, 38, 375, 387], ⟨areaIndex (6, 7, 9), true, ((mkRat (50973) 500000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 6 9), [370, 39, 380, 382, 7, 37, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (30809) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [392, 4, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (77647) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 394, 393], ⟨areaIndex (0, 7, 9), true, ((mkRat (348991) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [18, 392, 386], ⟨areaIndex (3, 4, 5), true, ((mkRat (97789) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 390, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (377691) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [392, 391, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (25213) 62500))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [34, 32, 393], ⟨areaIndex (4, 6, 7), true, ((mkRat (143973) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [42, 397, 389, 4, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (101081) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 400, 12, 385, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (566933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [48, 34, 396, 62, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (15809) 31250))⟩⟩]⟩,
   ⟨[⟨.endpoint 6 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 16 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 26 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 398 (3, 4, 7) false, [((mkRat (-1377691) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 2 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 31 (4, 6, 8) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 21 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 15 (1, 4, 9) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 34 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 37 (5, 6, 8) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 11 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 395 (0, 3, 6) true, [((mkRat (-77647) 250000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 7 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 401 (0, 4, 5) false, [((mkRat (101081) 200000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 402 (0, 4, 6) false, [((mkRat (566933) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 403 (0, 4, 9) false, [((mkRat (15809) 31250), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.endpoint 28 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 400 (4, 6, 7) true, [((mkRat (-143973) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 4 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 399 (3, 5, 8) false, [((mkRat (-25213) 62500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 33 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 11, true, ((mkRat (374287) 500000))⟩,
    ⟨1, 1, false, ((mkRat (55833) 62500))⟩,
    ⟨2, 10, false, ((mkRat (44013) 50000))⟩,
    ⟨3, 9, true, ((mkRat (261941) 500000))⟩,
    ⟨4, 1, true, ((mkRat (3507) 8000))⟩,
    ⟨5, 7, false, ((mkRat (321147) 500000))⟩,
    ⟨5, 10, true, ((mkRat (262171) 500000))⟩,
    ⟨6, 12, true, ((mkRat (84937) 250000))⟩,
    ⟨7, 0, false, ((mkRat (463627) 500000))⟩,
    ⟨8, 13, false, ((mkRat (864901) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (196097) 500000))⟩,
    ⟨10, 4, true, ((mkRat (44969) 200000))⟩,
    ⟨11, 7, true, ((mkRat (351411) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (182341) 250000))⟩,
    ⟨13, 4, false, ((mkRat (137649) 250000))⟩,
    ⟨14, 6, false, ((mkRat (563) 800))⟩,
    ⟨15, 12, false, ((mkRat (172531) 250000))⟩,
    ⟨16, 3, false, ((mkRat (212991) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (42427) 200000))⟩,
    ⟨16, 8, true, ((mkRat (451253) 500000))⟩,
    ⟨17, 7, false, ((mkRat (320637) 500000))⟩,
    ⟨18, 0, true, ((mkRat (3507) 8000))⟩,
    ⟨19, 2, true, ((mkRat (20821) 200000))⟩,
    ⟨0, 11, true, ((mkRat (374293) 500000))⟩,
    ⟨3, 9, true, ((mkRat (65487) 125000))⟩,
    ⟨4, 1, true, ((mkRat (274) 625))⟩,
    ⟨5, 10, true, ((mkRat (265227) 500000))⟩,
    ⟨6, 12, true, ((mkRat (339771) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (462949) 500000))⟩,
    ⟨9, 6, true, ((mkRat (39691) 100000))⟩,
    ⟨20, 5, true, ((mkRat (116407) 1000000))⟩,
    ⟨10, 4, true, ((mkRat (224869) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (87977) 250000))⟩,
    ⟨14, 6, false, ((mkRat (703519) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (138021) 200000))⟩,
    ⟨21, 4, false, ((mkRat (54951) 100000))⟩,
    ⟨16, 3, false, ((mkRat (42593) 200000))⟩,
    ⟨16, 8, true, ((mkRat (90253) 100000))⟩,
    ⟨17, 7, false, ((mkRat (640649) 1000000))⟩,
    ⟨18, 0, true, ((mkRat (274) 625))⟩,
    ⟨0, 11, true, ((mkRat (374611) 500000))⟩,
    ⟨22, 3, true, ((mkRat (100443) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (8187) 15625))⟩,
    ⟨23, 9, false, ((mkRat (440371) 500000))⟩,
    ⟨5, 10, true, ((mkRat (530937) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (339901) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (231471) 250000))⟩,
    ⟨8, 13, false, ((mkRat (86487) 100000))⟩,
    ⟨9, 6, true, ((mkRat (49651) 125000))⟩,
    ⟨10, 4, true, ((mkRat (224879) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (351939) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (145877) 200000))⟩,
    ⟨14, 6, false, ((mkRat (703369) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (172519) 250000))⟩,
    ⟨21, 4, false, ((mkRat (109857) 200000))⟩,
    ⟨16, 5, false, ((mkRat (212013) 1000000))⟩,
    ⟨16, 8, true, ((mkRat (902667) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (8007) 12500))⟩,
    ⟨24, 2, false, ((mkRat (397477) 1000000))⟩],
    [((mkRat (274) 625), (mkRat (231471) 250000)), ((mkRat (274) 625), (mkRat (55833) 62500)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (100443) 1000000), (mkRat (42593) 200000)), ((mkRat (224879) 1000000), (mkRat (109857) 200000)), ((mkRat (116407) 1000000), (mkRat (212013) 1000000)), ((mkRat (49651) 125000), (mkRat (703369) 1000000)), ((mkRat (351939) 1000000), (mkRat (8007) 12500)), ((mkRat (902667) 1000000), 1), ((mkRat (8187) 15625), (mkRat (440371) 500000)), ((mkRat (530937) 1000000), (mkRat (44013) 50000)), ((mkRat (374611) 500000), 1), ((mkRat (339901) 1000000), (mkRat (172519) 250000)), ((mkRat (145877) 200000), (mkRat (86487) 100000))]⟩⟩

def bittt_node_rpmppmpppmStage0Input : Box := [((mkRat (218077) 500000), (mkRat (934957) 1000000)), ((mkRat (218077) 500000), (mkRat (446771) 500000)), ((mkRat (104057) 1000000), (mkRat (398161) 1000000)), ((mkRat (99421) 1000000), (mkRat (213083) 1000000)), ((mkRat (11229) 50000), (mkRat (301227) 500000)), ((mkRat (58169) 500000), (mkRat (106417) 500000)), ((mkRat (380539) 1000000), (mkRat (47207) 62500)), ((mkRat (318597) 1000000), (mkRat (64271) 100000)), ((mkRat (901657) 1000000), 1), ((mkRat (232311) 500000), (mkRat (110113) 125000)), ((mkRat (508783) 1000000), (mkRat (440149) 500000)), ((mkRat (746863) 1000000), 1), ((mkRat (169353) 500000), (mkRat (94333) 125000)), ((mkRat (182311) 250000), (mkRat (86509) 100000))]

def bittt_node_rpmppmpppmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmppmpppmStage0SignData1 : List SignStep := (bittt_node_rpmppmpppmStage0.signs.drop 0).take 8
def bittt_node_rpmppmpppmStage0Facts1 : List SFact := bittt_node_rpmppmpppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmStage0Facts0
theorem bittt_node_rpmppmpppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts0 bittt_node_rpmppmpppmStage0SignData1 = some bittt_node_rpmppmpppmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0SignData2 : List SignStep := (bittt_node_rpmppmpppmStage0.signs.drop 8).take 8
def bittt_node_rpmppmpppmStage0Facts2 : List SFact := bittt_node_rpmppmpppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmStage0Facts1
theorem bittt_node_rpmppmpppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts1 bittt_node_rpmppmpppmStage0SignData2 = some bittt_node_rpmppmpppmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0SignData3 : List SignStep := (bittt_node_rpmppmpppmStage0.signs.drop 16).take 8
def bittt_node_rpmppmpppmStage0Facts3 : List SFact := bittt_node_rpmppmpppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmStage0Facts2
theorem bittt_node_rpmppmpppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts2 bittt_node_rpmppmpppmStage0SignData3 = some bittt_node_rpmppmpppmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0SignData4 : List SignStep := (bittt_node_rpmppmpppmStage0.signs.drop 24).take 8
def bittt_node_rpmppmpppmStage0Facts4 : List SFact := bittt_node_rpmppmpppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmStage0Facts3
theorem bittt_node_rpmppmpppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts3 bittt_node_rpmppmpppmStage0SignData4 = some bittt_node_rpmppmpppmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0SignData5 : List SignStep := (bittt_node_rpmppmpppmStage0.signs.drop 32).take 8
def bittt_node_rpmppmpppmStage0Facts5 : List SFact := bittt_node_rpmppmpppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmStage0Facts4
theorem bittt_node_rpmppmpppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts4 bittt_node_rpmppmpppmStage0SignData5 = some bittt_node_rpmppmpppmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0SignData6 : List SignStep := (bittt_node_rpmppmpppmStage0.signs.drop 40).take 1
def bittt_node_rpmppmpppmStage0Facts6 : List SFact := bittt_node_rpmppmpppmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmStage0Facts5
theorem bittt_node_rpmppmpppmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts5 bittt_node_rpmppmpppmStage0SignData6 = some bittt_node_rpmppmpppmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts0 bittt_node_rpmppmpppmStage0.signs = some bittt_node_rpmppmpppmStage0Facts6 := by
  let chunks := bittt_node_rpmppmpppmStage0SignData1 ++ (bittt_node_rpmppmpppmStage0SignData2 ++ (bittt_node_rpmppmpppmStage0SignData3 ++ (bittt_node_rpmppmpppmStage0SignData4 ++ (bittt_node_rpmppmpppmStage0SignData5 ++ (bittt_node_rpmppmpppmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmppmpppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts0 steps = some bittt_node_rpmppmpppmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmppmpppmStage0Signs1_checked (replaySigns_compose bittt_node_rpmppmpppmStage0Signs2_checked (replaySigns_compose bittt_node_rpmppmpppmStage0Signs3_checked (replaySigns_compose bittt_node_rpmppmpppmStage0Signs4_checked (replaySigns_compose bittt_node_rpmppmpppmStage0Signs5_checked (bittt_node_rpmppmpppmStage0Signs6_checked))))))

theorem bittt_node_rpmppmpppmStage0Seeds0_checked :
    (listSlice bittt_node_rpmppmpppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Seeds1_checked :
    (listSlice bittt_node_rpmppmpppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Seeds2_checked :
    (listSlice bittt_node_rpmppmpppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Seeds3_checked :
    (listSlice bittt_node_rpmppmpppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Seeds4_checked :
    (listSlice bittt_node_rpmppmpppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Seeds5_checked :
    (listSlice bittt_node_rpmppmpppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Seeds6_checked :
    (listSlice bittt_node_rpmppmpppmStage0.area.seeds (48,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Seeds_checked : bittt_node_rpmppmpppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmStage0Seeds0_checked, bittt_node_rpmppmpppmStage0Seeds1_checked, bittt_node_rpmppmpppmStage0Seeds2_checked, bittt_node_rpmppmpppmStage0Seeds3_checked, bittt_node_rpmppmpppmStage0Seeds4_checked, bittt_node_rpmppmpppmStage0Seeds5_checked, bittt_node_rpmppmpppmStage0Seeds6_checked]

def bittt_node_rpmppmpppmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (915158659637) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (89614346389) 500000000000))⟩,
    ⟨47, true, ((mkRat (89243916621) 125000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (989654549003) 1000000000000))⟩,
    ⟨36, false, ((mkRat (603112253277) 1000000000000))⟩,
    ⟨37, false, ((mkRat (787080277551) 1000000000000))⟩,
    ⟨39, false, ((mkRat (414922634879) 500000000000))⟩,
    ⟨45, false, ((mkRat (295443779851) 500000000000))⟩,
    ⟨47, false, ((mkRat (476903408069) 500000000000))⟩,
    ⟨78, false, ((mkRat (381804112487) 500000000000))⟩,
    ⟨347, false, ((mkRat (699612094413) 1000000000000))⟩,
    ⟨358, false, ((mkRat (346631030399) 500000000000))⟩,
    ⟨359, false, ((mkRat (146776809361) 250000000000))⟩,
    ⟨457, false, ((mkRat (390450752017) 500000000000))⟩,
    ⟨578, false, ((mkRat (146556457597) 250000000000))⟩,
    ⟨345, false, ((mkRat (358713) 500000))⟩,
    ⟨46, false, ((mkRat (581807) 1000000))⟩,
    ⟨49, false, ((mkRat (581807) 1000000))⟩,
    ⟨456, false, ((mkRat (204451) 500000))⟩,
    ⟨45, true, ((mkRat (48123) 250000))⟩,
    ⟨58, true, ((mkRat (24271) 200000))⟩,
    ⟨49, true, ((mkRat (108279) 500000))⟩,
    ⟨459, true, ((mkRat (129341) 1000000))⟩,
    ⟨357, true, ((mkRat (7657) 50000))⟩,
    ⟨368, true, ((mkRat (148657) 1000000))⟩,
    ⟨678, true, ((mkRat (12691) 100000))⟩,
    ⟨567, true, ((mkRat (94871) 1000000))⟩,
    ⟨379, true, ((mkRat (15553) 100000))⟩,
    ⟨456, true, ((mkRat (154911) 1000000))⟩,
    ⟨68, true, ((mkRat (17053) 100000))⟩,
    ⟨389, true, ((mkRat (623) 6250))⟩,
    ⟨69, true, ((mkRat (29361) 200000))⟩,
    ⟨345, false, ((mkRat (704163) 1000000))⟩,
    ⟨37, true, ((mkRat (16957) 50000))⟩,
    ⟨36, false, ((mkRat (590041) 1000000))⟩,
    ⟨79, false, ((mkRat (644249) 1000000))⟩,
    ⟨79, true, ((mkRat (66561) 200000))⟩,
    ⟨345, true, ((mkRat (340911) 1000000))⟩,
    ⟨347, true, ((mkRat (34153) 100000))⟩,
    ⟨348, true, ((mkRat (3571) 12500))⟩,
    ⟨358, true, ((mkRat (334657) 1000000))⟩,
    ⟨467, false, ((mkRat (6639) 12500))⟩,
    ⟨458, true, ((mkRat (315341) 1000000))⟩,
    ⟨578, true, ((mkRat (314781) 1000000))⟩,
    ⟨579, true, ((mkRat (280871) 1000000))⟩,
    ⟨45, false, ((mkRat (17367) 31250))⟩,
    ⟨456, false, ((mkRat (76749) 200000))⟩,
    ⟨49, false, ((mkRat (264001) 500000))⟩,
    ⟨46, true, ((mkRat (310777) 1000000))⟩,
    ⟨678, true, ((mkRat (12813) 100000))⟩,
    ⟨459, true, ((mkRat (29729) 200000))⟩,
    ⟨456, true, ((mkRat (16113) 100000))⟩,
    ⟨467, false, ((mkRat (64449) 125000))⟩,
    ⟨36, false, ((mkRat (292939) 500000))⟩,
    ⟨78, true, ((mkRat (19583) 50000))⟩,
    ⟨345, true, ((mkRat (34713) 100000))⟩,
    ⟨458, true, ((mkRat (66929) 200000))⟩,
    ⟨45, true, ((mkRat (973) 5000))⟩,
    ⟨58, true, ((mkRat (8577) 62500))⟩,
    ⟨59, true, ((mkRat (66733) 500000))⟩,
    ⟨459, true, ((mkRat (38561) 250000))⟩,
    ⟨357, true, ((mkRat (87113) 500000))⟩,
    ⟨456, true, ((mkRat (82127) 500000))⟩,
    ⟨678, true, ((mkRat (13659) 100000))⟩,
    ⟨379, true, ((mkRat (180857) 1000000))⟩,
    ⟨368, true, ((mkRat (33049) 200000))⟩,
    ⟨356, true, ((mkRat (20531) 200000))⟩,
    ⟨68, true, ((mkRat (176721) 1000000))⟩,
    ⟨69, true, ((mkRat (18847) 125000))⟩,
    ⟨679, true, ((mkRat (94731) 1000000))⟩,
    ⟨389, true, ((mkRat (28439) 250000))⟩,
    ⟨345, false, ((mkRat (140411) 200000))⟩,
    ⟨37, true, ((mkRat (180113) 500000))⟩,
    ⟨78, true, ((mkRat (406311) 1000000))⟩,
    ⟨79, true, ((mkRat (338507) 1000000))⟩,
    ⟨345, true, ((mkRat (359909) 1000000))⟩,
    ⟨347, true, ((mkRat (366857) 1000000))⟩,
    ⟨348, true, ((mkRat (74939) 250000))⟩,
    ⟨358, true, ((mkRat (3609) 10000))⟩,
    ⟨359, true, ((mkRat (57731) 200000))⟩,
    ⟨458, true, ((mkRat (85061) 250000))⟩,
    ⟨467, true, ((mkRat (280731) 1000000))⟩,
    ⟨45, false, ((mkRat (268373) 500000))⟩,
    ⟨456, false, ((mkRat (382337) 1000000))⟩,
    ⟨46, false, ((mkRat (145019) 250000))⟩,
    ⟨567, true, ((mkRat (297) 3125))⟩,
    ⟨49, false, ((mkRat (5223) 10000))⟩,
    ⟨46, true, ((mkRat (156289) 500000))⟩,
    ⟨459, true, ((mkRat (154807) 1000000))⟩,
    ⟨456, true, ((mkRat (82629) 500000))⟩,
    ⟨467, false, ((mkRat (25767) 50000))⟩,
    ⟨36, false, ((mkRat (584077) 1000000))⟩,
    ⟨345, true, ((mkRat (360913) 1000000))⟩,
    ⟨458, true, ((mkRat (340807) 1000000))⟩,
    ⟨579, true, ((mkRat (282771) 1000000))⟩,
    ⟨45, true, ((mkRat (195487) 1000000))⟩,
    ⟨58, true, ((mkRat (138641) 1000000))⟩,
    ⟨59, true, ((mkRat (134509) 1000000))⟩,
    ⟨459, true, ((mkRat (19383) 125000))⟩,
    ⟨357, true, ((mkRat (9139) 50000))⟩,
    ⟨456, true, ((mkRat (165349) 1000000))⟩,
    ⟨678, true, ((mkRat (68819) 500000))⟩,
    ⟨379, true, ((mkRat (91923) 500000))⟩,
    ⟨368, true, ((mkRat (87107) 500000))⟩,
    ⟨356, true, ((mkRat (109043) 1000000))⟩,
    ⟨68, true, ((mkRat (179303) 1000000))⟩,
    ⟨69, true, ((mkRat (151367) 1000000))⟩,
    ⟨679, true, ((mkRat (24661) 250000))⟩,
    ⟨389, true, ((mkRat (121047) 1000000))⟩,
    ⟨345, false, ((mkRat (43823) 62500))⟩,
    ⟨37, true, ((mkRat (18439) 50000))⟩,
    ⟨78, true, ((mkRat (409941) 1000000))⟩,
    ⟨79, true, ((mkRat (343011) 1000000))⟩,
    ⟨345, true, ((mkRat (11481) 31250))⟩,
    ⟨347, true, ((mkRat (184923) 500000))⟩,
    ⟨348, true, ((mkRat (307047) 1000000))⟩,
    ⟨358, true, ((mkRat (376257) 1000000))⟩,
    ⟨359, true, ((mkRat (295043) 1000000))⟩,
    ⟨458, true, ((mkRat (42633) 125000))⟩,
    ⟨467, true, ((mkRat (71161) 250000))⟩,
    ⟨45, false, ((mkRat (529263) 1000000))⟩,
    ⟨456, false, ((mkRat (380543) 1000000))⟩,
    ⟨46, false, ((mkRat (576163) 1000000))⟩,
    ⟨567, true, ((mkRat (95421) 1000000))⟩,
    ⟨49, false, ((mkRat (129449) 250000))⟩,
    ⟨46, true, ((mkRat (313399) 1000000))⟩,
    ⟨459, true, ((mkRat (155081) 1000000))⟩,
    ⟨456, true, ((mkRat (165613) 1000000))⟩,
    ⟨467, false, ((mkRat (128693) 250000))⟩,
    ⟨36, false, ((mkRat (72907) 125000))⟩,
    ⟨345, true, ((mkRat (45957) 125000))⟩,
    ⟨458, true, ((mkRat (341081) 1000000))⟩,
    ⟨579, true, ((mkRat (57413) 200000))⟩,
    ⟨45, true, ((mkRat (195893) 1000000))⟩,
    ⟨58, true, ((mkRat (139247) 1000000))⟩,
    ⟨59, true, ((mkRat (134793) 1000000))⟩,
    ⟨459, true, ((mkRat (155299) 1000000))⟩,
    ⟨357, true, ((mkRat (186549) 1000000))⟩,
    ⟨456, true, ((mkRat (33123) 200000))⟩,
    ⟨678, true, ((mkRat (69761) 500000))⟩,
    ⟨379, true, ((mkRat (93127) 500000))⟩,
    ⟨368, true, ((mkRat (177781) 1000000))⟩,
    ⟨356, true, ((mkRat (11239) 100000))⟩,
    ⟨68, true, ((mkRat (180577) 1000000))⟩,
    ⟨69, true, ((mkRat (37899) 250000))⟩,
    ⟨679, true, ((mkRat (49893) 500000))⟩,
    ⟨389, true, ((mkRat (123993) 1000000))⟩,
    ⟨345, false, ((mkRat (350381) 500000))⟩,
    ⟨36, true, ((mkRat (29839) 100000))⟩,
    ⟨37, true, ((mkRat (372549) 1000000))⟩,
    ⟨78, true, ((mkRat (413099) 1000000))⟩,
    ⟨79, true, ((mkRat (172191) 500000))⟩,
    ⟨345, true, ((mkRat (74201) 200000))⟩,
    ⟨347, true, ((mkRat (186127) 500000))⟩,
    ⟨348, true, ((mkRat (309993) 1000000))⟩,
    ⟨358, true, ((mkRat (383171) 1000000))⟩,
    ⟨458, true, ((mkRat (341299) 1000000))⟩,
    ⟨467, true, ((mkRat (142893) 500000))⟩,
    ⟨45, false, ((mkRat (10513) 20000))⟩,
    ⟨369, true, ((mkRat (93257) 1000000))⟩,
    ⟨456, false, ((mkRat (377597) 1000000))⟩,
    ⟨46, false, ((mkRat (575021) 1000000))⟩,
    ⟨567, true, ((mkRat (95533) 1000000))⟩,
    ⟨49, false, ((mkRat (20657) 40000))⟩,
    ⟨46, true, ((mkRat (313783) 1000000))⟩,
    ⟨456, true, ((mkRat (41429) 250000))⟩,
    ⟨467, false, ((mkRat (102921) 200000))⟩,
    ⟨36, false, ((mkRat (72859) 125000))⟩,
    ⟨345, true, ((mkRat (185553) 500000))⟩,
    ⟨359, true, ((mkRat (298647) 1000000))⟩,
    ⟨579, true, ((mkRat (288319) 1000000))⟩,
    ⟨45, true, ((mkRat (196083) 1000000))⟩,
    ⟨58, true, ((mkRat (69771) 500000))⟩,
    ⟨459, true, ((mkRat (19421) 125000))⟩,
    ⟨357, true, ((mkRat (94221) 500000))⟩,
    ⟨678, true, ((mkRat (5639) 40000))⟩,
    ⟨379, true, ((mkRat (46749) 250000))⟩,
    ⟨368, true, ((mkRat (179479) 1000000))⟩,
    ⟨356, true, ((mkRat (56949) 500000))⟩,
    ⟨68, true, ((mkRat (22639) 125000))⟩,
    ⟨679, true, ((mkRat (12543) 125000))⟩,
    ⟨389, true, ((mkRat (31383) 250000))⟩,
    ⟨69, true, ((mkRat (75949) 500000))⟩,
    ⟨345, false, ((mkRat (175143) 250000))⟩,
    ⟨36, true, ((mkRat (149949) 500000))⟩,
    ⟨37, true, ((mkRat (187221) 500000))⟩,
    ⟨78, true, ((mkRat (415087) 1000000))⟩,
    ⟨79, true, ((mkRat (172621) 500000))⟩,
    ⟨345, true, ((mkRat (186307) 500000))⟩,
    ⟨347, true, ((mkRat (93249) 250000))⟩,
    ⟨348, true, ((mkRat (77883) 250000))⟩,
    ⟨358, true, ((mkRat (386377) 1000000))⟩,
    ⟨458, true, ((mkRat (42671) 125000))⟩,
    ⟨467, true, ((mkRat (35793) 125000))⟩,
    ⟨45, false, ((mkRat (524041) 1000000))⟩,
    ⟨369, true, ((mkRat (46699) 500000))⟩,
    ⟨456, false, ((mkRat (23543) 62500))⟩,
    ⟨46, false, ((mkRat (574463) 1000000))⟩,
    ⟨567, true, ((mkRat (95587) 1000000))⟩,
    ⟨49, false, ((mkRat (103113) 200000))⟩,
    ⟨46, true, ((mkRat (313959) 1000000))⟩,
    ⟨456, true, ((mkRat (165759) 1000000))⟩,
    ⟨467, false, ((mkRat (128631) 250000))⟩,
    ⟨36, false, ((mkRat (72837) 125000))⟩,
    ⟨345, true, ((mkRat (372657) 1000000))⟩,
    ⟨359, true, ((mkRat (37537) 125000))⟩,
    ⟨579, true, ((mkRat (288931) 1000000))⟩,
    ⟨45, true, ((mkRat (19617) 100000))⟩,
    ⟨58, true, ((mkRat (13967) 100000))⟩,
    ⟨459, true, ((mkRat (155401) 1000000))⟩,
    ⟨357, true, ((mkRat (11831) 62500))⟩,
    ⟨678, true, ((mkRat (141493) 1000000))⟩,
    ⟨379, true, ((mkRat (187463) 1000000))⟩,
    ⟨368, true, ((mkRat (180377) 1000000))⟩,
    ⟨356, true, ((mkRat (28657) 250000))⟩,
    ⟨68, true, ((mkRat (90691) 500000))⟩,
    ⟨679, true, ((mkRat (50279) 500000))⟩,
    ⟨389, true, ((mkRat (126199) 1000000))⟩,
    ⟨69, true, ((mkRat (76073) 500000))⟩,
    ⟨345, false, ((mkRat (140097) 200000))⟩,
    ⟨36, true, ((mkRat (75157) 250000))⟩,
    ⟨37, true, ((mkRat (5864) 15625))⟩,
    ⟨78, true, ((mkRat (3327) 8000))⟩,
    ⟨79, true, ((mkRat (43213) 125000))⟩,
    ⟨345, true, ((mkRat (373387) 1000000))⟩,
    ⟨347, true, ((mkRat (373463) 1000000))⟩,
    ⟨348, true, ((mkRat (312199) 1000000))⟩,
    ⟨358, true, ((mkRat (77601) 200000))⟩,
    ⟨458, true, ((mkRat (341401) 1000000))⟩,
    ⟨467, true, ((mkRat (143279) 500000))⟩,
    ⟨45, false, ((mkRat (130817) 250000))⟩,
    ⟨369, true, ((mkRat (93467) 1000000))⟩,
    ⟨456, false, ((mkRat (47031) 125000))⟩,
    ⟨46, false, ((mkRat (574249) 1000000))⟩,
    ⟨567, true, ((mkRat (11951) 125000))⟩,
    ⟨49, false, ((mkRat (515103) 1000000))⟩,
    ⟨46, true, ((mkRat (314041) 1000000))⟩,
    ⟨456, true, ((mkRat (10361) 62500))⟩,
    ⟨467, false, ((mkRat (514493) 1000000))⟩,
    ⟨36, false, ((mkRat (291307) 500000))⟩,
    ⟨345, true, ((mkRat (93351) 250000))⟩,
    ⟨359, true, ((mkRat (60219) 200000))⟩,
    ⟨579, true, ((mkRat (144583) 500000))⟩,
    ⟨45, true, ((mkRat (196211) 1000000))⟩,
    ⟨58, true, ((mkRat (139733) 1000000))⟩,
    ⟨459, true, ((mkRat (155413) 1000000))⟩,
    ⟨357, true, ((mkRat (47427) 250000))⟩,
    ⟨678, true, ((mkRat (141727) 1000000))⟩,
    ⟨379, true, ((mkRat (93857) 500000))⟩,
    ⟨368, true, ((mkRat (5649) 31250))⟩,
    ⟨356, true, ((mkRat (57489) 500000))⟩,
    ⟨68, true, ((mkRat (90751) 500000))⟩,
    ⟨679, true, ((mkRat (100667) 1000000))⟩,
    ⟨389, true, ((mkRat (126543) 1000000))⟩,
    ⟨69, true, ((mkRat (76133) 500000))⟩,
    ⟨345, false, ((mkRat (175111) 250000))⟩,
    ⟨36, true, ((mkRat (150489) 500000))⟩,
    ⟨37, true, ((mkRat (93927) 250000))⟩,
    ⟨78, true, ((mkRat (416229) 1000000))⟩,
    ⟨79, true, ((mkRat (345933) 1000000))⟩,
    ⟨345, true, ((mkRat (186877) 500000))⟩,
    ⟨347, true, ((mkRat (186857) 500000))⟩,
    ⟨348, true, ((mkRat (312543) 1000000))⟩,
    ⟨358, true, ((mkRat (194373) 500000))⟩,
    ⟨458, true, ((mkRat (341413) 1000000))⟩,
    ⟨467, true, ((mkRat (286667) 1000000))⟩,
    ⟨45, false, ((mkRat (522901) 1000000))⟩,
    ⟨369, true, ((mkRat (187) 2000))⟩,
    ⟨456, false, ((mkRat (15043) 40000))⟩,
    ⟨46, false, ((mkRat (28707) 50000))⟩,
    ⟨567, true, ((mkRat (47809) 500000))⟩,
    ⟨49, false, ((mkRat (257437) 500000))⟩,
    ⟨46, true, ((mkRat (314079) 1000000))⟩,
    ⟨456, true, ((mkRat (20723) 125000))⟩,
    ⟨467, false, ((mkRat (257239) 500000))⟩,
    ⟨36, false, ((mkRat (36411) 62500))⟩,
    ⟨345, true, ((mkRat (186881) 500000))⟩,
    ⟨359, true, ((mkRat (150739) 500000))⟩,
    ⟨579, true, ((mkRat (57857) 200000))⟩,
    ⟨45, true, ((mkRat (19623) 100000))⟩,
    ⟨58, true, ((mkRat (139761) 1000000))⟩,
    ⟨459, true, ((mkRat (155419) 1000000))⟩,
    ⟨357, true, ((mkRat (37981) 200000))⟩,
    ⟨678, true, ((mkRat (70913) 500000))⟩,
    ⟨379, true, ((mkRat (187839) 1000000))⟩,
    ⟨368, true, ((mkRat (180957) 1000000))⟩,
    ⟨356, true, ((mkRat (115141) 1000000))⟩,
    ⟨68, true, ((mkRat (90781) 500000))⟩,
    ⟨679, true, ((mkRat (100723) 1000000))⟩,
    ⟨389, true, ((mkRat (126707) 1000000))⟩,
    ⟨69, true, ((mkRat (38081) 250000))⟩,
    ⟨345, false, ((mkRat (28017) 40000))⟩,
    ⟨36, true, ((mkRat (301141) 1000000))⟩,
    ⟨37, true, ((mkRat (75181) 200000))⟩,
    ⟨78, true, ((mkRat (104097) 250000))⟩,
    ⟨79, true, ((mkRat (346047) 1000000))⟩,
    ⟨345, true, ((mkRat (14957) 40000))⟩,
    ⟨347, true, ((mkRat (373839) 1000000))⟩,
    ⟨348, true, ((mkRat (312707) 1000000))⟩,
    ⟨358, true, ((mkRat (194549) 500000))⟩,
    ⟨458, true, ((mkRat (341419) 1000000))⟩,
    ⟨467, true, ((mkRat (286723) 1000000))⟩,
    ⟨45, false, ((mkRat (52273) 100000))⟩,
    ⟨369, true, ((mkRat (18703) 200000))⟩,
    ⟨456, false, ((mkRat (93997) 250000))⟩,
    ⟨567, true, ((mkRat (11953) 125000))⟩,
    ⟨49, false, ((mkRat (12869) 25000))⟩,
    ⟨46, true, ((mkRat (314097) 1000000))⟩,
    ⟨456, true, ((mkRat (165789) 1000000))⟩,
    ⟨467, false, ((mkRat (514469) 1000000))⟩,
    ⟨36, false, ((mkRat (291279) 500000))⟩,
    ⟨345, true, ((mkRat (37393) 100000))⟩,
    ⟨359, true, ((mkRat (37707) 125000))⟩,
    ⟨579, true, ((mkRat (289347) 1000000))⟩,
    ⟨45, true, ((mkRat (196239) 1000000))⟩,
    ⟨58, true, ((mkRat (5591) 40000))⟩,
    ⟨459, true, ((mkRat (155423) 1000000))⟩,
    ⟨357, true, ((mkRat (189997) 1000000))⟩,
    ⟨678, true, ((mkRat (141877) 1000000))⟩,
    ⟨379, true, ((mkRat (187901) 1000000))⟩,
    ⟨368, true, ((mkRat (90523) 500000))⟩,
    ⟨356, true, ((mkRat (115219) 1000000))⟩,
    ⟨68, true, ((mkRat (18159) 100000))⟩,
    ⟨679, true, ((mkRat (6297) 62500))⟩,
    ⟨389, true, ((mkRat (25357) 200000))⟩,
    ⟨69, true, ((mkRat (152351) 1000000))⟩,
    ⟨345, false, ((mkRat (10944) 15625))⟩,
    ⟨36, true, ((mkRat (301219) 1000000))⟩,
    ⟨37, true, ((mkRat (375997) 1000000))⟩,
    ⟨78, true, ((mkRat (416467) 1000000))⟩,
    ⟨79, true, ((mkRat (346103) 1000000))⟩,
    ⟨345, true, ((mkRat (46751) 125000))⟩,
    ⟨347, true, ((mkRat (373901) 1000000))⟩,
    ⟨348, true, ((mkRat (62557) 200000))⟩,
    ⟨358, true, ((mkRat (77853) 200000))⟩,
    ⟨458, true, ((mkRat (341423) 1000000))⟩,
    ⟨467, true, ((mkRat (8961) 31250))⟩,
    ⟨45, false, ((mkRat (522647) 1000000))⟩,
    ⟨369, true, ((mkRat (46761) 500000))⟩,
    ⟨567, true, ((mkRat (95627) 1000000))⟩,
    ⟨49, false, ((mkRat (32169) 62500))⟩,
    ⟨46, true, ((mkRat (157053) 500000))⟩,
    ⟨456, true, ((mkRat (165791) 1000000))⟩,
    ⟨36, false, ((mkRat (582549) 1000000))⟩,
    ⟨345, true, ((mkRat (37401) 100000))⟩,
    ⟨579, true, ((mkRat (289379) 1000000))⟩,
    ⟨45, true, ((mkRat (196243) 1000000))⟩,
    ⟨58, true, ((mkRat (69891) 500000))⟩,
    ⟨357, true, ((mkRat (95021) 500000))⟩,
    ⟨379, true, ((mkRat (46983) 250000))⟩,
    ⟨368, true, ((mkRat (5659) 31250))⟩,
    ⟨356, true, ((mkRat (14407) 125000))⟩,
    ⟨679, true, ((mkRat (50383) 500000))⟩,
    ⟨69, true, ((mkRat (152363) 1000000))⟩,
    ⟨36, true, ((mkRat (37657) 125000))⟩,
    ⟨37, true, ((mkRat (188021) 500000))⟩,
    ⟨79, true, ((mkRat (346129) 1000000))⟩,
    ⟨345, true, ((mkRat (374047) 1000000))⟩,
    ⟨347, true, ((mkRat (93483) 250000))⟩,
    ⟨467, true, ((mkRat (143383) 500000))⟩,
    ⟨45, false, ((mkRat (32663) 62500))⟩,
    ⟨46, false, ((mkRat (574041) 1000000))⟩,
    ⟨49, false, ((mkRat (257339) 500000))⟩]
theorem bittt_node_rpmppmpppmStage0Records_eq : bittt_node_rpmppmpppmStage0Records = bittt_node_rpmppmpppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmppmpppmStage0Area0_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area1_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area2_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area3_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area4_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area5_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area6_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area7_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area8_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area9_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area10_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area11_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area12_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area13_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area14_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area15_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area16_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area17_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area18_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area19_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area20_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area21_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area22_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area23_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area24_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area25_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area26_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area27_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area28_checked :
    bittt_node_rpmppmpppmStage0.area.checkSlice .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Area_checked :
    bittt_node_rpmppmpppmStage0.area.check .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmppmpppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12)] bittt_node_rpmppmpppmStage0Records_eq (by decide +kernel) bittt_node_rpmppmpppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmStage0Area0_checked, bittt_node_rpmppmpppmStage0Area1_checked, bittt_node_rpmppmpppmStage0Area2_checked, bittt_node_rpmppmpppmStage0Area3_checked, bittt_node_rpmppmpppmStage0Area4_checked, bittt_node_rpmppmpppmStage0Area5_checked, bittt_node_rpmppmpppmStage0Area6_checked, bittt_node_rpmppmpppmStage0Area7_checked, bittt_node_rpmppmpppmStage0Area8_checked, bittt_node_rpmppmpppmStage0Area9_checked, bittt_node_rpmppmpppmStage0Area10_checked, bittt_node_rpmppmpppmStage0Area11_checked, bittt_node_rpmppmpppmStage0Area12_checked, bittt_node_rpmppmpppmStage0Area13_checked, bittt_node_rpmppmpppmStage0Area14_checked, bittt_node_rpmppmpppmStage0Area15_checked, bittt_node_rpmppmpppmStage0Area16_checked, bittt_node_rpmppmpppmStage0Area17_checked, bittt_node_rpmppmpppmStage0Area18_checked, bittt_node_rpmppmpppmStage0Area19_checked, bittt_node_rpmppmpppmStage0Area20_checked, bittt_node_rpmppmpppmStage0Area21_checked, bittt_node_rpmppmpppmStage0Area22_checked, bittt_node_rpmppmpppmStage0Area23_checked, bittt_node_rpmppmpppmStage0Area24_checked, bittt_node_rpmppmpppmStage0Area25_checked, bittt_node_rpmppmpppmStage0Area26_checked, bittt_node_rpmppmpppmStage0Area27_checked, bittt_node_rpmppmpppmStage0Area28_checked]

theorem bittt_node_rpmppmpppmStage0Factors0_checked :
    (listSlice bittt_node_rpmppmpppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Factors1_checked :
    (listSlice bittt_node_rpmppmpppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Factors2_checked :
    (listSlice bittt_node_rpmppmpppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Factors_checked : bittt_node_rpmppmpppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmStage0Factors0_checked, bittt_node_rpmppmpppmStage0Factors1_checked, bittt_node_rpmppmpppmStage0Factors2_checked]

def bittt_node_rpmppmpppmStage0CutData1 : List Cut := (bittt_node_rpmppmpppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmppmpppmStage0CutBox1 : Box := [((mkRat (436449) 1000000), (mkRat (934957) 1000000)), ((mkRat (218077) 500000), (mkRat (446771) 500000)), ((mkRat (1301) 12500), (mkRat (398161) 1000000)), ((mkRat (99469) 1000000), (mkRat (213083) 1000000)), ((mkRat (11229) 50000), (mkRat (301227) 500000)), ((mkRat (58169) 500000), (mkRat (106417) 500000)), ((mkRat (380539) 1000000), (mkRat (47207) 62500)), ((mkRat (318597) 1000000), (mkRat (64271) 100000)), ((mkRat (901657) 1000000), 1), ((mkRat (234943) 500000), (mkRat (110113) 125000)), ((mkRat (508783) 1000000), (mkRat (440149) 500000)), ((mkRat (373477) 500000), 1), ((mkRat (169353) 500000), (mkRat (94333) 125000)), ((mkRat (182311) 250000), (mkRat (86509) 100000))]
theorem bittt_node_rpmppmpppmStage0Cut1_checked : fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0CutData1 = some bittt_node_rpmppmpppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0CutData2 : List Cut := (bittt_node_rpmppmpppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmppmpppmStage0CutBox2 : Box := [((mkRat (436449) 1000000), (mkRat (934957) 1000000)), ((mkRat (2731) 6250), (mkRat (446729) 500000)), ((mkRat (1301) 12500), (mkRat (398161) 1000000)), ((mkRat (99469) 1000000), (mkRat (213083) 1000000)), ((mkRat (11229) 50000), (mkRat (301227) 500000)), ((mkRat (58169) 500000), (mkRat (106417) 500000)), ((mkRat (380539) 1000000), (mkRat (47207) 62500)), ((mkRat (318597) 1000000), (mkRat (64271) 100000)), ((mkRat (901657) 1000000), 1), ((mkRat (103863) 200000), (mkRat (440447) 500000)), ((mkRat (508783) 1000000), (mkRat (440141) 500000)), ((mkRat (373477) 500000), 1), ((mkRat (169353) 500000), (mkRat (94333) 125000)), ((mkRat (182311) 250000), (mkRat (86509) 100000))]
theorem bittt_node_rpmppmpppmStage0Cut2_checked : fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0CutBox1 bittt_node_rpmppmpppmStage0CutData2 = some bittt_node_rpmppmpppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0CutData3 : List Cut := (bittt_node_rpmppmpppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmppmpppmStage0CutBox3 : Box := [((mkRat (436449) 1000000), (mkRat (934809) 1000000)), ((mkRat (2731) 6250), (mkRat (446729) 500000)), ((mkRat (1301) 12500), (mkRat (398161) 1000000)), ((mkRat (99469) 1000000), (mkRat (213083) 1000000)), ((mkRat (11229) 50000), (mkRat (301227) 500000)), ((mkRat (58169) 500000), (mkRat (106417) 500000)), ((mkRat (380539) 1000000), (mkRat (47207) 62500)), ((mkRat (318597) 1000000), (mkRat (642681) 1000000)), ((mkRat (901657) 1000000), 1), ((mkRat (103863) 200000), (mkRat (440447) 500000)), ((mkRat (254459) 500000), (mkRat (440141) 500000)), ((mkRat (373477) 500000), 1), ((mkRat (338877) 1000000), (mkRat (94333) 125000)), ((mkRat (182311) 250000), (mkRat (108133) 125000))]
theorem bittt_node_rpmppmpppmStage0Cut3_checked : fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0CutBox2 bittt_node_rpmppmpppmStage0CutData3 = some bittt_node_rpmppmpppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0CutData4 : List Cut := (bittt_node_rpmppmpppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmppmpppmStage0CutBox4 : Box := [((mkRat (436449) 1000000), (mkRat (934809) 1000000)), ((mkRat (2731) 6250), (mkRat (446729) 500000)), ((mkRat (1301) 12500), (mkRat (398161) 1000000)), ((mkRat (99469) 1000000), (mkRat (213083) 1000000)), ((mkRat (224691) 1000000), (mkRat (301227) 500000)), ((mkRat (58187) 500000), (mkRat (106417) 500000)), ((mkRat (5952) 15625), (mkRat (47207) 62500)), ((mkRat (170451) 500000), (mkRat (642681) 1000000)), ((mkRat (901657) 1000000), 1), ((mkRat (103863) 200000), (mkRat (440447) 500000)), ((mkRat (254459) 500000), (mkRat (440141) 500000)), ((mkRat (373477) 500000), 1), ((mkRat (338877) 1000000), (mkRat (94333) 125000)), ((mkRat (72927) 100000), (mkRat (108133) 125000))]
theorem bittt_node_rpmppmpppmStage0Cut4_checked : fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0CutBox3 bittt_node_rpmppmpppmStage0CutData4 = some bittt_node_rpmppmpppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0CutData5 : List Cut := (bittt_node_rpmppmpppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmppmpppmStage0CutBox5 : Box := [((mkRat (436449) 1000000), (mkRat (934809) 1000000)), ((mkRat (2731) 6250), (mkRat (446729) 500000)), ((mkRat (1301) 12500), (mkRat (398161) 1000000)), ((mkRat (99469) 1000000), (mkRat (53257) 250000)), ((mkRat (224691) 1000000), (mkRat (14199) 25000)), ((mkRat (58187) 500000), (mkRat (106391) 500000)), ((mkRat (5952) 15625), (mkRat (355493) 500000)), ((mkRat (170451) 500000), (mkRat (642681) 1000000)), ((mkRat (901657) 1000000), 1), ((mkRat (103863) 200000), (mkRat (440447) 500000)), ((mkRat (254459) 500000), (mkRat (440141) 500000)), ((mkRat (373477) 500000), 1), ((mkRat (338877) 1000000), (mkRat (699009) 1000000)), ((mkRat (72927) 100000), (mkRat (108133) 125000))]
theorem bittt_node_rpmppmpppmStage0Cut5_checked : fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0CutBox4 bittt_node_rpmppmpppmStage0CutData5 = some bittt_node_rpmppmpppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0CutData6 : List Cut := (bittt_node_rpmppmpppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmppmpppmStage0CutBox6 : Box := [((mkRat (2731) 6250), (mkRat (934809) 1000000)), ((mkRat (2731) 6250), (mkRat (446729) 500000)), ((mkRat (1301) 12500), (mkRat (398129) 1000000)), ((mkRat (19897) 200000), (mkRat (53257) 250000)), ((mkRat (224691) 1000000), (mkRat (14199) 25000)), ((mkRat (58187) 500000), (mkRat (106391) 500000)), ((mkRat (5952) 15625), (mkRat (355493) 500000)), ((mkRat (170451) 500000), (mkRat (642681) 1000000)), ((mkRat (225437) 250000), 1), ((mkRat (103863) 200000), (mkRat (440447) 500000)), ((mkRat (254459) 500000), (mkRat (440141) 500000)), ((mkRat (93371) 125000), 1), ((mkRat (338877) 1000000), (mkRat (699009) 1000000)), ((mkRat (72927) 100000), (mkRat (108133) 125000))]
theorem bittt_node_rpmppmpppmStage0Cut6_checked : fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0CutBox5 bittt_node_rpmppmpppmStage0CutData6 = some bittt_node_rpmppmpppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0CutData7 : List Cut := (bittt_node_rpmppmpppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmppmpppmStage0CutBox7 : Box := [((mkRat (2731) 6250), (mkRat (927309) 1000000)), ((mkRat (437067) 1000000), (mkRat (178689) 200000)), ((mkRat (1301) 12500), (mkRat (398129) 1000000)), ((mkRat (19897) 200000), (mkRat (53257) 250000)), ((mkRat (224691) 1000000), (mkRat (14199) 25000)), ((mkRat (58187) 500000), (mkRat (106391) 500000)), ((mkRat (5952) 15625), (mkRat (355493) 500000)), ((mkRat (170451) 500000), (mkRat (642681) 1000000)), ((mkRat (225437) 250000), 1), ((mkRat (103863) 200000), (mkRat (440447) 500000)), ((mkRat (52279) 100000), (mkRat (440141) 500000)), ((mkRat (93371) 125000), 1), ((mkRat (84729) 250000), (mkRat (699009) 1000000)), ((mkRat (72927) 100000), (mkRat (108133) 125000))]
theorem bittt_node_rpmppmpppmStage0Cut7_checked : fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0CutBox6 bittt_node_rpmppmpppmStage0CutData7 = some bittt_node_rpmppmpppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0CutData8 : List Cut := (bittt_node_rpmppmpppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmppmpppmStage0CutBox8 : Box := [((mkRat (2731) 6250), (mkRat (927309) 1000000)), ((mkRat (437067) 1000000), (mkRat (178689) 200000)), ((mkRat (1301) 12500), (mkRat (398129) 1000000)), ((mkRat (19897) 200000), (mkRat (53257) 250000)), ((mkRat (112357) 500000), (mkRat (567937) 1000000)), ((mkRat (23277) 200000), (mkRat (106391) 500000)), ((mkRat (24459) 62500), (mkRat (355493) 500000)), ((mkRat (341987) 1000000), (mkRat (642681) 1000000)), ((mkRat (225437) 250000), 1), ((mkRat (103863) 200000), (mkRat (440447) 500000)), ((mkRat (52279) 100000), (mkRat (440141) 500000)), ((mkRat (93371) 125000), 1), ((mkRat (84729) 250000), (mkRat (699009) 1000000)), ((mkRat (72927) 100000), (mkRat (108133) 125000))]
theorem bittt_node_rpmppmpppmStage0Cut8_checked : fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0CutBox7 bittt_node_rpmppmpppmStage0CutData8 = some bittt_node_rpmppmpppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0CutData9 : List Cut := (bittt_node_rpmppmpppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmppmpppmStage0CutBox9 : Box := [((mkRat (2731) 6250), (mkRat (927309) 1000000)), ((mkRat (437067) 1000000), (mkRat (178689) 200000)), ((mkRat (1301) 12500), (mkRat (398129) 1000000)), ((mkRat (19897) 200000), (mkRat (213013) 1000000)), ((mkRat (112357) 500000), (mkRat (567937) 1000000)), ((mkRat (23277) 200000), (mkRat (212767) 1000000)), ((mkRat (24459) 62500), (mkRat (710951) 1000000)), ((mkRat (341987) 1000000), (mkRat (642681) 1000000)), ((mkRat (36071) 40000), 1), ((mkRat (103863) 200000), (mkRat (440447) 500000)), ((mkRat (52279) 100000), (mkRat (440141) 500000)), ((mkRat (93371) 125000), 1), ((mkRat (84729) 250000), (mkRat (698961) 1000000)), ((mkRat (72927) 100000), (mkRat (108133) 125000))]
theorem bittt_node_rpmppmpppmStage0Cut9_checked : fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0CutBox8 bittt_node_rpmppmpppmStage0CutData9 = some bittt_node_rpmppmpppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0CutData10 : List Cut := (bittt_node_rpmppmpppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmppmpppmStage0CutBox10 : Box := [((mkRat (437067) 1000000), (mkRat (927309) 1000000)), ((mkRat (437067) 1000000), (mkRat (178689) 200000)), ((mkRat (104091) 1000000), (mkRat (199059) 500000)), ((mkRat (10029) 100000), (mkRat (213013) 1000000)), ((mkRat (112357) 500000), (mkRat (567937) 1000000)), ((mkRat (23277) 200000), (mkRat (212767) 1000000)), ((mkRat (24459) 62500), (mkRat (710951) 1000000)), ((mkRat (341987) 1000000), (mkRat (642681) 1000000)), ((mkRat (36071) 40000), 1), ((mkRat (103863) 200000), (mkRat (440447) 500000)), ((mkRat (52279) 100000), (mkRat (440141) 500000)), ((mkRat (748417) 1000000), 1), ((mkRat (84729) 250000), (mkRat (698961) 1000000)), ((mkRat (72927) 100000), (mkRat (108133) 125000))]
theorem bittt_node_rpmppmpppmStage0Cut10_checked : fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0CutBox9 bittt_node_rpmppmpppmStage0CutData10 = some bittt_node_rpmppmpppmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0CutData11 : List Cut := (bittt_node_rpmppmpppmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmppmpppmStage0CutBox11 : Box := [((mkRat (437067) 1000000), (mkRat (927309) 1000000)), ((mkRat (437097) 1000000), (mkRat (178689) 200000)), ((mkRat (104091) 1000000), (mkRat (199059) 500000)), ((mkRat (10029) 100000), (mkRat (213013) 1000000)), ((mkRat (112357) 500000), (mkRat (567937) 1000000)), ((mkRat (23277) 200000), (mkRat (212767) 1000000)), ((mkRat (24459) 62500), (mkRat (710951) 1000000)), ((mkRat (341987) 1000000), (mkRat (128461) 200000)), ((mkRat (36071) 40000), 1), ((mkRat (64963) 125000), (mkRat (880769) 1000000)), ((mkRat (524293) 1000000), (mkRat (440141) 500000)), ((mkRat (748417) 1000000), 1), ((mkRat (84729) 250000), (mkRat (698961) 1000000)), ((mkRat (72927) 100000), (mkRat (108133) 125000))]
theorem bittt_node_rpmppmpppmStage0Cut11_checked : fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0CutBox10 bittt_node_rpmppmpppmStage0CutData11 = some bittt_node_rpmppmpppmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0CutData12 : List Cut := (bittt_node_rpmppmpppmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmppmpppmStage0CutBox12 : Box := [((mkRat (437067) 1000000), (mkRat (185459) 200000)), ((mkRat (437097) 1000000), (mkRat (178689) 200000)), ((mkRat (104091) 1000000), (mkRat (199059) 500000)), ((mkRat (10029) 100000), (mkRat (213013) 1000000)), ((mkRat (899) 4000), (mkRat (567937) 1000000)), ((mkRat (23277) 200000), (mkRat (212767) 1000000)), ((mkRat (392023) 1000000), (mkRat (710951) 1000000)), ((mkRat (341987) 1000000), (mkRat (128461) 200000)), ((mkRat (36071) 40000), 1), ((mkRat (64963) 125000), (mkRat (880769) 1000000)), ((mkRat (524293) 1000000), (mkRat (440141) 500000)), ((mkRat (748417) 1000000), 1), ((mkRat (339603) 1000000), (mkRat (698961) 1000000)), ((mkRat (72927) 100000), (mkRat (21623) 25000))]
theorem bittt_node_rpmppmpppmStage0Cut12_checked : fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0CutBox11 bittt_node_rpmppmpppmStage0CutData12 = some bittt_node_rpmppmpppmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0CutData13 : List Cut := (bittt_node_rpmppmpppmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmppmpppmStage0CutBox13 : Box := [((mkRat (437067) 1000000), (mkRat (185459) 200000)), ((mkRat (437097) 1000000), (mkRat (178689) 200000)), ((mkRat (104091) 1000000), (mkRat (199059) 500000)), ((mkRat (10029) 100000), (mkRat (213013) 1000000)), ((mkRat (899) 4000), (mkRat (567937) 1000000)), ((mkRat (23277) 200000), (mkRat (212147) 1000000)), ((mkRat (392023) 1000000), (mkRat (710861) 1000000)), ((mkRat (171031) 500000), (mkRat (128461) 200000)), ((mkRat (36071) 40000), 1), ((mkRat (64963) 125000), (mkRat (880769) 1000000)), ((mkRat (524293) 1000000), (mkRat (440141) 500000)), ((mkRat (748417) 1000000), 1), ((mkRat (339603) 1000000), (mkRat (349459) 500000)), ((mkRat (729349) 1000000), (mkRat (21623) 25000))]
theorem bittt_node_rpmppmpppmStage0Cut13_checked : fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0CutBox12 bittt_node_rpmppmpppmStage0CutData13 = some bittt_node_rpmppmpppmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmppmpppmStage0CutData14 : List Cut := (bittt_node_rpmppmpppmStage0.coordinate.updates.drop 65).take 3
def bittt_node_rpmppmpppmStage0CutBox14 : Box := [((mkRat (437097) 1000000), (mkRat (185459) 200000)), ((mkRat (437097) 1000000), (mkRat (178689) 200000)), ((mkRat (104091) 1000000), (mkRat (19879) 50000)), ((mkRat (10029) 100000), (mkRat (213013) 1000000)), ((mkRat (899) 4000), (mkRat (567937) 1000000)), ((mkRat (23277) 200000), (mkRat (212147) 1000000)), ((mkRat (392023) 1000000), (mkRat (710861) 1000000)), ((mkRat (171031) 500000), (mkRat (128461) 200000)), ((mkRat (451247) 500000), 1), ((mkRat (64963) 125000), (mkRat (880769) 1000000)), ((mkRat (524293) 1000000), (mkRat (440141) 500000)), ((mkRat (748417) 1000000), 1), ((mkRat (339603) 1000000), (mkRat (349459) 500000)), ((mkRat (729349) 1000000), (mkRat (21623) 25000))]
theorem bittt_node_rpmppmpppmStage0Cut14_checked : fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0CutBox13 bittt_node_rpmppmpppmStage0CutData14 = some bittt_node_rpmppmpppmStage0CutBox14 := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0.coordinate.updates = some bittt_node_rpmppmpppmStage0.coordinate.final := by
  let chunks := bittt_node_rpmppmpppmStage0CutData1 ++ (bittt_node_rpmppmpppmStage0CutData2 ++ (bittt_node_rpmppmpppmStage0CutData3 ++ (bittt_node_rpmppmpppmStage0CutData4 ++ (bittt_node_rpmppmpppmStage0CutData5 ++ (bittt_node_rpmppmpppmStage0CutData6 ++ (bittt_node_rpmppmpppmStage0CutData7 ++ (bittt_node_rpmppmpppmStage0CutData8 ++ (bittt_node_rpmppmpppmStage0CutData9 ++ (bittt_node_rpmppmpppmStage0CutData10 ++ (bittt_node_rpmppmpppmStage0CutData11 ++ (bittt_node_rpmppmpppmStage0CutData12 ++ (bittt_node_rpmppmpppmStage0CutData13 ++ (bittt_node_rpmppmpppmStage0CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rpmppmpppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmppmpppmStage0CutBox14 = bittt_node_rpmppmpppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0Input updates = some bittt_node_rpmppmpppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmppmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmppmpppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage0Cut13_checked (bittt_node_rpmppmpppmStage0Cut14_checked)))))))))))))))

theorem bittt_node_rpmppmpppmStage0Coordinate_checked :
    bittt_node_rpmppmpppmStage0.coordinate.check .bittt bittt_node_rpmppmpppmStage0Input bittt_node_rpmppmpppmStage0Facts6 bittt_node_rpmppmpppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmppmpppmStage0Factors_checked bittt_node_rpmppmpppmStage0Cuts_checked

theorem bittt_node_rpmppmpppmStage0_checked : bittt_node_rpmppmpppmStage0.check .bittt bittt_node_rpmppmpppmStage0Input (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmppmpppmStage0Signs_checked bittt_node_rpmppmpppmStage0Area_checked (bittt_node_rpmppmpppmStage0Records_eq ▸ bittt_node_rpmppmpppmStage0Coordinate_checked)

def bittt_node_rpmppmpppmStage1Input : Box := [((mkRat (437097) 1000000), (mkRat (185459) 200000)), ((mkRat (437097) 1000000), (mkRat (178689) 200000)), ((mkRat (104091) 1000000), (mkRat (19879) 50000)), ((mkRat (10029) 100000), (mkRat (213013) 1000000)), ((mkRat (899) 4000), (mkRat (567937) 1000000)), ((mkRat (23277) 200000), (mkRat (212147) 1000000)), ((mkRat (392023) 1000000), (mkRat (710861) 1000000)), ((mkRat (171031) 500000), (mkRat (128461) 200000)), ((mkRat (451247) 500000), 1), ((mkRat (64963) 125000), (mkRat (880769) 1000000)), ((mkRat (524293) 1000000), (mkRat (440141) 500000)), ((mkRat (748417) 1000000), 1), ((mkRat (339603) 1000000), (mkRat (349459) 500000)), ((mkRat (729349) 1000000), (mkRat (21623) 25000))]

def bittt_node_rpmppmpppmStage1Facts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmppmpppmStage1SignData1 : List SignStep := (bittt_node_rpmppmpppmStage1.signs.drop 0).take 8
def bittt_node_rpmppmpppmStage1Facts1 : List SFact := bittt_node_rpmppmpppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmStage1Facts0
theorem bittt_node_rpmppmpppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts0 bittt_node_rpmppmpppmStage1SignData1 = some bittt_node_rpmppmpppmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1SignData2 : List SignStep := (bittt_node_rpmppmpppmStage1.signs.drop 8).take 8
def bittt_node_rpmppmpppmStage1Facts2 : List SFact := bittt_node_rpmppmpppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmStage1Facts1
theorem bittt_node_rpmppmpppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts1 bittt_node_rpmppmpppmStage1SignData2 = some bittt_node_rpmppmpppmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1SignData3 : List SignStep := (bittt_node_rpmppmpppmStage1.signs.drop 16).take 8
def bittt_node_rpmppmpppmStage1Facts3 : List SFact := bittt_node_rpmppmpppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmStage1Facts2
theorem bittt_node_rpmppmpppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts2 bittt_node_rpmppmpppmStage1SignData3 = some bittt_node_rpmppmpppmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1SignData4 : List SignStep := (bittt_node_rpmppmpppmStage1.signs.drop 24).take 8
def bittt_node_rpmppmpppmStage1Facts4 : List SFact := bittt_node_rpmppmpppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmStage1Facts3
theorem bittt_node_rpmppmpppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts3 bittt_node_rpmppmpppmStage1SignData4 = some bittt_node_rpmppmpppmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1SignData5 : List SignStep := (bittt_node_rpmppmpppmStage1.signs.drop 32).take 8
def bittt_node_rpmppmpppmStage1Facts5 : List SFact := bittt_node_rpmppmpppmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmStage1Facts4
theorem bittt_node_rpmppmpppmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts4 bittt_node_rpmppmpppmStage1SignData5 = some bittt_node_rpmppmpppmStage1Facts5 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1SignData6 : List SignStep := (bittt_node_rpmppmpppmStage1.signs.drop 40).take 1
def bittt_node_rpmppmpppmStage1Facts6 : List SFact := bittt_node_rpmppmpppmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmppmpppmStage1Facts5
theorem bittt_node_rpmppmpppmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts5 bittt_node_rpmppmpppmStage1SignData6 = some bittt_node_rpmppmpppmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts0 bittt_node_rpmppmpppmStage1.signs = some bittt_node_rpmppmpppmStage1Facts6 := by
  let chunks := bittt_node_rpmppmpppmStage1SignData1 ++ (bittt_node_rpmppmpppmStage1SignData2 ++ (bittt_node_rpmppmpppmStage1SignData3 ++ (bittt_node_rpmppmpppmStage1SignData4 ++ (bittt_node_rpmppmpppmStage1SignData5 ++ (bittt_node_rpmppmpppmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmppmpppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts0 steps = some bittt_node_rpmppmpppmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmppmpppmStage1Signs1_checked (replaySigns_compose bittt_node_rpmppmpppmStage1Signs2_checked (replaySigns_compose bittt_node_rpmppmpppmStage1Signs3_checked (replaySigns_compose bittt_node_rpmppmpppmStage1Signs4_checked (replaySigns_compose bittt_node_rpmppmpppmStage1Signs5_checked (bittt_node_rpmppmpppmStage1Signs6_checked))))))

theorem bittt_node_rpmppmpppmStage1Seeds0_checked :
    (listSlice bittt_node_rpmppmpppmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Seeds1_checked :
    (listSlice bittt_node_rpmppmpppmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Seeds2_checked :
    (listSlice bittt_node_rpmppmpppmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Seeds3_checked :
    (listSlice bittt_node_rpmppmpppmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Seeds4_checked :
    (listSlice bittt_node_rpmppmpppmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Seeds5_checked :
    (listSlice bittt_node_rpmppmpppmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Seeds6_checked :
    (listSlice bittt_node_rpmppmpppmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Seeds_checked : bittt_node_rpmppmpppmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmStage1Seeds0_checked, bittt_node_rpmppmpppmStage1Seeds1_checked, bittt_node_rpmppmpppmStage1Seeds2_checked, bittt_node_rpmppmpppmStage1Seeds3_checked, bittt_node_rpmppmpppmStage1Seeds4_checked, bittt_node_rpmppmpppmStage1Seeds5_checked, bittt_node_rpmppmpppmStage1Seeds6_checked]

def bittt_node_rpmppmpppmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (45765514573) 50000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (179559931089) 1000000000000))⟩,
    ⟨47, true, ((mkRat (714878753003) 1000000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (289870066507) 1000000000000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (98956071361) 100000000000))⟩,
    ⟨36, false, ((mkRat (601498933907) 1000000000000))⟩,
    ⟨37, false, ((mkRat (393413748523) 500000000000))⟩,
    ⟨38, false, ((mkRat (945425817337) 1000000000000))⟩,
    ⟨39, false, ((mkRat (829570384127) 1000000000000))⟩,
    ⟨45, false, ((mkRat (11125294967) 20000000000))⟩,
    ⟨47, false, ((mkRat (11848486073) 12500000000))⟩,
    ⟨78, false, ((mkRat (90940353841) 125000000000))⟩,
    ⟨347, false, ((mkRat (34939248169) 50000000000))⟩,
    ⟨358, false, ((mkRat (346540819579) 500000000000))⟩,
    ⟨359, false, ((mkRat (293065590071) 500000000000))⟩,
    ⟨457, false, ((mkRat (78015776139) 100000000000))⟩,
    ⟨467, false, ((mkRat (557169780657) 1000000000000))⟩,
    ⟨578, false, ((mkRat (564211145533) 1000000000000))⟩,
    ⟨345, false, ((mkRat (717001) 1000000))⟩,
    ⟨46, false, ((mkRat (575879) 1000000))⟩,
    ⟨49, false, ((mkRat (575879) 1000000))⟩,
    ⟨456, false, ((mkRat (204079) 500000))⟩,
    ⟨45, true, ((mkRat (96341) 500000))⟩,
    ⟨58, true, ((mkRat (121681) 1000000))⟩,
    ⟨49, true, ((mkRat (108479) 500000))⟩,
    ⟨459, true, ((mkRat (65681) 500000))⟩,
    ⟨357, true, ((mkRat (164489) 1000000))⟩,
    ⟨368, true, ((mkRat (150187) 1000000))⟩,
    ⟨678, true, ((mkRat (127141) 1000000))⟩,
    ⟨567, true, ((mkRat (11933) 125000))⟩,
    ⟨379, true, ((mkRat (157131) 1000000))⟩,
    ⟨456, true, ((mkRat (162713) 1000000))⟩,
    ⟨68, true, ((mkRat (170693) 1000000))⟩,
    ⟨389, true, ((mkRat (3991) 40000))⟩,
    ⟨69, true, ((mkRat (146887) 1000000))⟩,
    ⟨345, false, ((mkRat (703879) 1000000))⟩,
    ⟨37, true, ((mkRat (350489) 1000000))⟩,
    ⟨36, false, ((mkRat (147421) 250000))⟩,
    ⟨79, true, ((mkRat (332887) 1000000))⟩,
    ⟨345, true, ((mkRat (348713) 1000000))⟩,
    ⟨347, true, ((mkRat (343131) 1000000))⟩,
    ⟨348, true, ((mkRat (11431) 40000))⟩,
    ⟨358, true, ((mkRat (336187) 1000000))⟩,
    ⟨467, false, ((mkRat (521981) 1000000))⟩,
    ⟨458, true, ((mkRat (158681) 500000))⟩,
    ⟨578, true, ((mkRat (63121) 200000))⟩,
    ⟨579, true, ((mkRat (35183) 125000))⟩,
    ⟨45, false, ((mkRat (68481) 125000))⟩,
    ⟨456, false, ((mkRat (379567) 1000000))⟩,
    ⟨49, false, ((mkRat (65249) 125000))⟩,
    ⟨46, true, ((mkRat (311191) 1000000))⟩,
    ⟨678, true, ((mkRat (401) 3125))⟩,
    ⟨459, true, ((mkRat (76319) 500000))⟩,
    ⟨456, true, ((mkRat (16809) 100000))⟩,
    ⟨467, false, ((mkRat (251913) 500000))⟩,
    ⟨36, false, ((mkRat (58537) 100000))⟩,
    ⟨78, true, ((mkRat (392013) 1000000))⟩,
    ⟨345, true, ((mkRat (35409) 100000))⟩,
    ⟨458, true, ((mkRat (169319) 500000))⟩,
    ⟨45, true, ((mkRat (194859) 1000000))⟩,
    ⟨58, true, ((mkRat (137377) 1000000))⟩,
    ⟨59, true, ((mkRat (66797) 500000))⟩,
    ⟨459, true, ((mkRat (159131) 1000000))⟩,
    ⟨357, true, ((mkRat (88959) 500000))⟩,
    ⟨456, true, ((mkRat (17169) 100000))⟩,
    ⟨678, true, ((mkRat (13853) 100000))⟩,
    ⟨379, true, ((mkRat (182953) 1000000))⟩,
    ⟨368, true, ((mkRat (169663) 1000000))⟩,
    ⟨356, true, ((mkRat (54733) 500000))⟩,
    ⟨68, true, ((mkRat (44211) 250000))⟩,
    ⟨69, true, ((mkRat (75437) 500000))⟩,
    ⟨679, true, ((mkRat (95137) 1000000))⟩,
    ⟨389, true, ((mkRat (114237) 1000000))⟩,
    ⟨345, false, ((mkRat (350851) 500000))⟩,
    ⟨37, true, ((mkRat (181959) 500000))⟩,
    ⟨78, true, ((mkRat (204187) 500000))⟩,
    ⟨79, true, ((mkRat (339011) 1000000))⟩,
    ⟨345, true, ((mkRat (93539) 250000))⟩,
    ⟨347, true, ((mkRat (368953) 1000000))⟩,
    ⟨348, true, ((mkRat (300237) 1000000))⟩,
    ⟨358, true, ((mkRat (372129) 1000000))⟩,
    ⟨359, true, ((mkRat (147733) 500000))⟩,
    ⟨458, true, ((mkRat (345131) 1000000))⟩,
    ⟨467, true, ((mkRat (281137) 1000000))⟩,
    ⟨45, false, ((mkRat (104481) 200000))⟩,
    ⟨456, false, ((mkRat (9453) 25000))⟩,
    ⟨46, false, ((mkRat (286871) 500000))⟩,
    ⟨567, true, ((mkRat (47837) 500000))⟩,
    ⟨49, false, ((mkRat (128967) 250000))⟩,
    ⟨46, true, ((mkRat (156649) 500000))⟩,
    ⟨459, true, ((mkRat (31959) 200000))⟩,
    ⟨456, true, ((mkRat (172917) 1000000))⟩,
    ⟨467, false, ((mkRat (503501) 1000000))⟩,
    ⟨36, false, ((mkRat (583263) 1000000))⟩,
    ⟨345, true, ((mkRat (375383) 1000000))⟩,
    ⟨458, true, ((mkRat (69159) 200000))⟩,
    ⟨579, true, ((mkRat (283811) 1000000))⟩,
    ⟨45, true, ((mkRat (97949) 500000))⟩,
    ⟨58, true, ((mkRat (69427) 500000))⟩,
    ⟨59, true, ((mkRat (134713) 1000000))⟩,
    ⟨459, true, ((mkRat (1281) 8000))⟩,
    ⟨357, true, ((mkRat (95187) 500000))⟩,
    ⟨456, true, ((mkRat (17303) 100000))⟩,
    ⟨678, true, ((mkRat (6987) 50000))⟩,
    ⟨379, true, ((mkRat (186229) 1000000))⟩,
    ⟨368, true, ((mkRat (552) 3125))⟩,
    ⟨356, true, ((mkRat (116669) 1000000))⟩,
    ⟨68, true, ((mkRat (35901) 200000))⟩,
    ⟨69, true, ((mkRat (15149) 100000))⟩,
    ⟨679, true, ((mkRat (49597) 500000))⟩,
    ⟨389, true, ((mkRat (123563) 1000000))⟩,
    ⟨345, false, ((mkRat (700663) 1000000))⟩,
    ⟨36, true, ((mkRat (302669) 1000000))⟩,
    ⟨37, true, ((mkRat (188187) 500000))⟩,
    ⟨78, true, ((mkRat (82449) 200000))⟩,
    ⟨79, true, ((mkRat (85921) 250000))⟩,
    ⟨345, true, ((mkRat (382699) 1000000))⟩,
    ⟨347, true, ((mkRat (372229) 1000000))⟩,
    ⟨348, true, ((mkRat (309563) 1000000))⟩,
    ⟨358, true, ((mkRat (386309) 1000000))⟩,
    ⟨458, true, ((mkRat (2769) 8000))⟩,
    ⟨467, true, ((mkRat (142597) 500000))⟩,
    ⟨45, false, ((mkRat (256931) 500000))⟩,
    ⟨369, true, ((mkRat (23417) 250000))⟩,
    ⟨456, false, ((mkRat (7519) 20000))⟩,
    ⟨46, false, ((mkRat (113937) 200000))⟩,
    ⟨567, true, ((mkRat (12009) 125000))⟩,
    ⟨49, false, ((mkRat (102239) 200000))⟩,
    ⟨46, true, ((mkRat (314237) 1000000))⟩,
    ⟨459, true, ((mkRat (80073) 500000))⟩,
    ⟨456, true, ((mkRat (17333) 100000))⟩,
    ⟨467, false, ((mkRat (100577) 200000))⟩,
    ⟨36, false, ((mkRat (145581) 250000))⟩,
    ⟨345, true, ((mkRat (382999) 1000000))⟩,
    ⟨359, true, ((mkRat (303337) 1000000))⟩,
    ⟨458, true, ((mkRat (173073) 500000))⟩,
    ⟨579, true, ((mkRat (144133) 500000))⟩,
    ⟨45, true, ((mkRat (49091) 250000))⟩,
    ⟨58, true, ((mkRat (139503) 1000000))⟩,
    ⟨459, true, ((mkRat (160397) 1000000))⟩,
    ⟨357, true, ((mkRat (194917) 1000000))⟩,
    ⟨456, true, ((mkRat (173333) 1000000))⟩,
    ⟨678, true, ((mkRat (70923) 500000))⟩,
    ⟨379, true, ((mkRat (94391) 500000))⟩,
    ⟨368, true, ((mkRat (181601) 1000000))⟩,
    ⟨356, true, ((mkRat (30177) 250000))⟩,
    ⟨68, true, ((mkRat (36219) 200000))⟩,
    ⟨679, true, ((mkRat (5021) 50000))⟩,
    ⟨389, true, ((mkRat (63291) 500000))⟩,
    ⟨69, true, ((mkRat (152589) 1000000))⟩,
    ⟨345, false, ((mkRat (700197) 1000000))⟩,
    ⟨36, true, ((mkRat (76677) 250000))⟩,
    ⟨37, true, ((mkRat (380917) 1000000))⟩,
    ⟨78, true, ((mkRat (415941) 1000000))⟩,
    ⟨79, true, ((mkRat (346009) 1000000))⟩,
    ⟨345, true, ((mkRat (387041) 1000000))⟩,
    ⟨347, true, ((mkRat (187391) 500000))⟩,
    ⟨348, true, ((mkRat (156291) 500000))⟩,
    ⟨358, true, ((mkRat (395309) 1000000))⟩,
    ⟨458, true, ((mkRat (346397) 1000000))⟩,
    ⟨467, true, ((mkRat (14321) 50000))⟩,
    ⟨45, false, ((mkRat (6369) 12500))⟩,
    ⟨369, true, ((mkRat (94047) 1000000))⟩,
    ⟨456, false, ((mkRat (37287) 100000))⟩,
    ⟨46, false, ((mkRat (568459) 1000000))⟩,
    ⟨567, true, ((mkRat (1503) 15625))⟩,
    ⟨49, false, ((mkRat (50887) 100000))⟩,
    ⟨46, true, ((mkRat (157339) 500000))⟩,
    ⟨456, true, ((mkRat (3469) 20000))⟩,
    ⟨467, false, ((mkRat (502699) 1000000))⟩,
    ⟨36, false, ((mkRat (581883) 1000000))⟩,
    ⟨345, true, ((mkRat (193579) 500000))⟩,
    ⟨359, true, ((mkRat (61551) 200000))⟩,
    ⟨579, true, ((mkRat (72403) 250000))⟩,
    ⟨45, true, ((mkRat (24573) 125000))⟩,
    ⟨58, true, ((mkRat (69931) 500000))⟩,
    ⟨459, true, ((mkRat (160479) 1000000))⟩,
    ⟨357, true, ((mkRat (98669) 500000))⟩,
    ⟨678, true, ((mkRat (143413) 1000000))⟩,
    ⟨379, true, ((mkRat (190069) 1000000))⟩,
    ⟨368, true, ((mkRat (183597) 1000000))⟩,
    ⟨356, true, ((mkRat (24539) 200000))⟩,
    ⟨68, true, ((mkRat (5677) 31250))⟩,
    ⟨679, true, ((mkRat (5051) 50000))⟩,
    ⟨389, true, ((mkRat (64243) 500000))⟩,
    ⟨69, true, ((mkRat (19157) 125000))⟩,
    ⟨36, true, ((mkRat (61739) 200000))⟩,
    ⟨37, true, ((mkRat (191669) 500000))⟩,
    ⟨36, false, ((mkRat (116033) 200000))⟩,
    ⟨78, true, ((mkRat (418077) 1000000))⟩,
    ⟨79, true, ((mkRat (86819) 250000))⟩,
    ⟨345, true, ((mkRat (77829) 200000))⟩,
    ⟨347, true, ((mkRat (376069) 1000000))⟩,
    ⟨348, true, ((mkRat (157243) 500000))⟩,
    ⟨358, true, ((mkRat (99823) 250000))⟩,
    ⟨458, true, ((mkRat (346479) 1000000))⟩,
    ⟨467, true, ((mkRat (14351) 50000))⟩,
    ⟨45, false, ((mkRat (63427) 125000))⟩,
    ⟨369, true, ((mkRat (47117) 500000))⟩,
    ⟨45, true, ((mkRat (98583) 500000))⟩,
    ⟨58, true, ((mkRat (8773) 62500))⟩,
    ⟨456, false, ((mkRat (74261) 200000))⟩,
    ⟨46, false, ((mkRat (567859) 1000000))⟩,
    ⟨567, true, ((mkRat (96251) 1000000))⟩,
    ⟨49, false, ((mkRat (507603) 1000000))⟩,
    ⟨46, true, ((mkRat (63051) 200000))⟩,
    ⟨456, true, ((mkRat (347) 2000))⟩,
    ⟨467, false, ((mkRat (31413) 62500))⟩,
    ⟨345, false, ((mkRat (139879) 200000))⟩,
    ⟨345, true, ((mkRat (77839) 200000))⟩,
    ⟨359, true, ((mkRat (309929) 1000000))⟩,
    ⟨579, true, ((mkRat (290271) 1000000))⟩,
    ⟨45, true, ((mkRat (98629) 500000))⟩,
    ⟨459, true, ((mkRat (160517) 1000000))⟩,
    ⟨357, true, ((mkRat (198529) 1000000))⟩,
    ⟨678, true, ((mkRat (36053) 250000))⟩,
    ⟨379, true, ((mkRat (23847) 125000))⟩,
    ⟨368, true, ((mkRat (92353) 500000))⟩,
    ⟨356, true, ((mkRat (24731) 200000))⟩,
    ⟨68, true, ((mkRat (182193) 1000000))⟩,
    ⟨679, true, ((mkRat (101403) 1000000))⟩,
    ⟨389, true, ((mkRat (129373) 1000000))⟩,
    ⟨69, true, ((mkRat (153629) 1000000))⟩,
    ⟨36, true, ((mkRat (61931) 200000))⟩,
    ⟨37, true, ((mkRat (384529) 1000000))⟩,
    ⟨36, false, ((mkRat (578527) 1000000))⟩,
    ⟨78, true, ((mkRat (83881) 200000))⟩,
    ⟨79, true, ((mkRat (5438) 15625))⟩,
    ⟨345, true, ((mkRat (78031) 200000))⟩,
    ⟨347, true, ((mkRat (47097) 125000))⟩,
    ⟨348, true, ((mkRat (315373) 1000000))⟩,
    ⟨358, true, ((mkRat (401361) 1000000))⟩,
    ⟨458, true, ((mkRat (346517) 1000000))⟩,
    ⟨467, true, ((mkRat (287403) 1000000))⟩,
    ⟨45, false, ((mkRat (253203) 500000))⟩,
    ⟨369, true, ((mkRat (23581) 250000))⟩,
    ⟨45, true, ((mkRat (197817) 1000000))⟩,
    ⟨58, true, ((mkRat (2817) 20000))⟩,
    ⟨456, false, ((mkRat (370339) 1000000))⟩,
    ⟨46, false, ((mkRat (141869) 250000))⟩,
    ⟨567, true, ((mkRat (96289) 1000000))⟩,
    ⟨49, false, ((mkRat (506847) 1000000))⟩,
    ⟨46, true, ((mkRat (157849) 500000))⟩,
    ⟨456, true, ((mkRat (17353) 100000))⟩,
    ⟨467, false, ((mkRat (502549) 1000000))⟩,
    ⟨345, false, ((mkRat (87343) 125000))⟩,
    ⟨345, true, ((mkRat (78037) 200000))⟩,
    ⟨359, true, ((mkRat (310979) 1000000))⟩,
    ⟨579, true, ((mkRat (72673) 250000))⟩,
    ⟨45, true, ((mkRat (3092) 15625))⟩,
    ⟨459, true, ((mkRat (80271) 500000))⟩,
    ⟨357, true, ((mkRat (199107) 1000000))⟩,
    ⟨678, true, ((mkRat (144713) 1000000))⟩,
    ⟨379, true, ((mkRat (191199) 1000000))⟩,
    ⟨368, true, ((mkRat (92637) 500000))⟩,
    ⟨356, true, ((mkRat (7759) 62500))⟩,
    ⟨68, true, ((mkRat (36509) 200000))⟩,
    ⟨679, true, ((mkRat (25413) 250000))⟩,
    ⟨389, true, ((mkRat (129829) 1000000))⟩,
    ⟨69, true, ((mkRat (76921) 500000))⟩,
    ⟨36, true, ((mkRat (4846) 15625))⟩,
    ⟨37, true, ((mkRat (385107) 1000000))⟩,
    ⟨36, false, ((mkRat (577607) 1000000))⟩,
    ⟨78, true, ((mkRat (210129) 500000))⟩,
    ⟨79, true, ((mkRat (174247) 500000))⟩,
    ⟨345, true, ((mkRat (195337) 500000))⟩,
    ⟨347, true, ((mkRat (377199) 1000000))⟩,
    ⟨348, true, ((mkRat (315829) 1000000))⟩,
    ⟨358, true, ((mkRat (201209) 500000))⟩,
    ⟨458, true, ((mkRat (173271) 500000))⟩,
    ⟨467, true, ((mkRat (71913) 250000))⟩,
    ⟨45, false, ((mkRat (505887) 1000000))⟩,
    ⟨369, true, ((mkRat (9437) 100000))⟩,
    ⟨45, true, ((mkRat (198203) 1000000))⟩,
    ⟨58, true, ((mkRat (141131) 1000000))⟩,
    ⟨456, false, ((mkRat (73953) 200000))⟩,
    ⟨46, false, ((mkRat (567227) 1000000))⟩,
    ⟨567, true, ((mkRat (96313) 1000000))⟩,
    ⟨49, false, ((mkRat (101277) 200000))⟩,
    ⟨46, true, ((mkRat (315957) 1000000))⟩,
    ⟨456, true, ((mkRat (173549) 1000000))⟩,
    ⟨467, false, ((mkRat (31407) 62500))⟩,
    ⟨345, false, ((mkRat (349179) 500000))⟩,
    ⟨345, true, ((mkRat (390693) 1000000))⟩,
    ⟨359, true, ((mkRat (155757) 500000))⟩,
    ⟨579, true, ((mkRat (58193) 200000))⟩,
    ⟨45, true, ((mkRat (39649) 200000))⟩,
    ⟨459, true, ((mkRat (160557) 1000000))⟩,
    ⟨357, true, ((mkRat (39881) 200000))⟩,
    ⟨678, true, ((mkRat (145019) 1000000))⟩,
    ⟨379, true, ((mkRat (95729) 500000))⟩,
    ⟨368, true, ((mkRat (185573) 1000000))⟩,
    ⟨356, true, ((mkRat (15549) 125000))⟩,
    ⟨68, true, ((mkRat (22843) 125000))⟩,
    ⟨679, true, ((mkRat (20361) 200000))⟩,
    ⟨389, true, ((mkRat (13007) 100000))⟩,
    ⟨69, true, ((mkRat (30791) 200000))⟩,
    ⟨36, true, ((mkRat (38799) 125000))⟩,
    ⟨37, true, ((mkRat (77081) 200000))⟩,
    ⟨36, false, ((mkRat (577109) 1000000))⟩,
    ⟨78, true, ((mkRat (420763) 1000000))⟩,
    ⟨79, true, ((mkRat (8719) 25000))⟩,
    ⟨345, true, ((mkRat (390941) 1000000))⟩,
    ⟨347, true, ((mkRat (188729) 500000))⟩,
    ⟨348, true, ((mkRat (31607) 100000))⟩,
    ⟨358, true, ((mkRat (80593) 200000))⟩,
    ⟨458, true, ((mkRat (346557) 1000000))⟩,
    ⟨467, true, ((mkRat (57561) 200000))⟩,
    ⟨45, false, ((mkRat (25281) 50000))⟩,
    ⟨369, true, ((mkRat (94393) 1000000))⟩,
    ⟨45, true, ((mkRat (12401) 62500))⟩,
    ⟨58, true, ((mkRat (28257) 200000))⟩,
    ⟨456, false, ((mkRat (184713) 500000))⟩,
    ⟨567, true, ((mkRat (12041) 125000))⟩,
    ⟨49, false, ((mkRat (506119) 1000000))⟩,
    ⟨46, true, ((mkRat (158049) 500000))⟩,
    ⟨456, true, ((mkRat (173561) 1000000))⟩,
    ⟨467, false, ((mkRat (502489) 1000000))⟩,
    ⟨345, false, ((mkRat (139629) 200000))⟩,
    ⟨345, true, ((mkRat (390953) 1000000))⟩,
    ⟨359, true, ((mkRat (62357) 200000))⟩,
    ⟨579, true, ((mkRat (291133) 1000000))⟩,
    ⟨459, true, ((mkRat (160567) 1000000))⟩,
    ⟨357, true, ((mkRat (99779) 500000))⟩,
    ⟨678, true, ((mkRat (145201) 1000000))⟩,
    ⟨379, true, ((mkRat (23951) 125000))⟩,
    ⟨368, true, ((mkRat (92867) 500000))⟩,
    ⟨356, true, ((mkRat (3113) 25000))⟩,
    ⟨68, true, ((mkRat (45713) 250000))⟩,
    ⟨679, true, ((mkRat (50947) 500000))⟩,
    ⟨389, true, ((mkRat (65099) 500000))⟩,
    ⟨69, true, ((mkRat (77007) 500000))⟩,
    ⟨36, true, ((mkRat (7763) 25000))⟩,
    ⟨37, true, ((mkRat (192779) 500000))⟩,
    ⟨36, false, ((mkRat (14421) 25000))⟩,
    ⟨78, true, ((mkRat (421053) 1000000))⟩,
    ⟨79, true, ((mkRat (87227) 250000))⟩,
    ⟨347, true, ((mkRat (47201) 125000))⟩,
    ⟨348, true, ((mkRat (158099) 500000))⟩,
    ⟨358, true, ((mkRat (201627) 500000))⟩,
    ⟨458, true, ((mkRat (346567) 1000000))⟩,
    ⟨467, true, ((mkRat (143947) 500000))⟩,
    ⟨369, true, ((mkRat (18881) 200000))⟩,
    ⟨45, true, ((mkRat (198531) 1000000))⟩,
    ⟨58, true, ((mkRat (17671) 125000))⟩,
    ⟨567, true, ((mkRat (96337) 1000000))⟩,
    ⟨49, false, ((mkRat (505971) 1000000))⟩,
    ⟨46, true, ((mkRat (12647) 40000))⟩,
    ⟨456, true, ((mkRat (2712) 15625))⟩,
    ⟨345, false, ((mkRat (69803) 100000))⟩,
    ⟨579, true, ((mkRat (291231) 1000000))⟩,
    ⟨45, true, ((mkRat (12409) 62500))⟩,
    ⟨379, true, ((mkRat (191691) 1000000))⟩,
    ⟨368, true, ((mkRat (9291) 50000))⟩,
    ⟨356, true, ((mkRat (31147) 250000))⟩,
    ⟨679, true, ((mkRat (50973) 500000))⟩,
    ⟨69, true, ((mkRat (30809) 200000))⟩,
    ⟨36, true, ((mkRat (77647) 250000))⟩,
    ⟨79, true, ((mkRat (348991) 1000000))⟩,
    ⟨345, true, ((mkRat (97789) 250000))⟩,
    ⟨347, true, ((mkRat (377691) 1000000))⟩,
    ⟨358, true, ((mkRat (25213) 62500))⟩,
    ⟨467, true, ((mkRat (143973) 500000))⟩,
    ⟨45, false, ((mkRat (101081) 200000))⟩,
    ⟨46, false, ((mkRat (566933) 1000000))⟩,
    ⟨49, false, ((mkRat (15809) 31250))⟩]
theorem bittt_node_rpmppmpppmStage1Records_eq : bittt_node_rpmppmpppmStage1Records = bittt_node_rpmppmpppmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmppmpppmStage1Area0_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area1_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area2_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area3_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area4_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area5_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area6_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area7_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area8_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area9_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area10_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area11_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area12_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area13_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area14_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area15_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area16_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area17_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area18_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area19_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area20_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area21_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area22_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area23_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area24_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area25_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area26_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area27_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area28_checked :
    bittt_node_rpmppmpppmStage1.area.checkSlice .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Area_checked :
    bittt_node_rpmppmpppmStage1.area.check .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmppmpppmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12)] bittt_node_rpmppmpppmStage1Records_eq (by decide +kernel) bittt_node_rpmppmpppmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmStage1Area0_checked, bittt_node_rpmppmpppmStage1Area1_checked, bittt_node_rpmppmpppmStage1Area2_checked, bittt_node_rpmppmpppmStage1Area3_checked, bittt_node_rpmppmpppmStage1Area4_checked, bittt_node_rpmppmpppmStage1Area5_checked, bittt_node_rpmppmpppmStage1Area6_checked, bittt_node_rpmppmpppmStage1Area7_checked, bittt_node_rpmppmpppmStage1Area8_checked, bittt_node_rpmppmpppmStage1Area9_checked, bittt_node_rpmppmpppmStage1Area10_checked, bittt_node_rpmppmpppmStage1Area11_checked, bittt_node_rpmppmpppmStage1Area12_checked, bittt_node_rpmppmpppmStage1Area13_checked, bittt_node_rpmppmpppmStage1Area14_checked, bittt_node_rpmppmpppmStage1Area15_checked, bittt_node_rpmppmpppmStage1Area16_checked, bittt_node_rpmppmpppmStage1Area17_checked, bittt_node_rpmppmpppmStage1Area18_checked, bittt_node_rpmppmpppmStage1Area19_checked, bittt_node_rpmppmpppmStage1Area20_checked, bittt_node_rpmppmpppmStage1Area21_checked, bittt_node_rpmppmpppmStage1Area22_checked, bittt_node_rpmppmpppmStage1Area23_checked, bittt_node_rpmppmpppmStage1Area24_checked, bittt_node_rpmppmpppmStage1Area25_checked, bittt_node_rpmppmpppmStage1Area26_checked, bittt_node_rpmppmpppmStage1Area27_checked, bittt_node_rpmppmpppmStage1Area28_checked]

theorem bittt_node_rpmppmpppmStage1Factors0_checked :
    (listSlice bittt_node_rpmppmpppmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Factors1_checked :
    (listSlice bittt_node_rpmppmpppmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Factors2_checked :
    (listSlice bittt_node_rpmppmpppmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Factors3_checked :
    (listSlice bittt_node_rpmppmpppmStage1.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Factors_checked : bittt_node_rpmppmpppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmppmpppmStage1Factors0_checked, bittt_node_rpmppmpppmStage1Factors1_checked, bittt_node_rpmppmpppmStage1Factors2_checked, bittt_node_rpmppmpppmStage1Factors3_checked]

def bittt_node_rpmppmpppmStage1CutData1 : List Cut := (bittt_node_rpmppmpppmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmppmpppmStage1CutBox1 : Box := [((mkRat (437097) 1000000), (mkRat (185459) 200000)), ((mkRat (3507) 8000), (mkRat (55833) 62500)), ((mkRat (104091) 1000000), (mkRat (19879) 50000)), ((mkRat (10029) 100000), (mkRat (213013) 1000000)), ((mkRat (899) 4000), (mkRat (567937) 1000000)), ((mkRat (23277) 200000), (mkRat (212147) 1000000)), ((mkRat (392023) 1000000), (mkRat (710861) 1000000)), ((mkRat (171031) 500000), (mkRat (128461) 200000)), ((mkRat (451247) 500000), 1), ((mkRat (261941) 500000), (mkRat (880769) 1000000)), ((mkRat (524293) 1000000), (mkRat (44013) 50000)), ((mkRat (374287) 500000), 1), ((mkRat (339603) 1000000), (mkRat (349459) 500000)), ((mkRat (729349) 1000000), (mkRat (21623) 25000))]
theorem bittt_node_rpmppmpppmStage1Cut1_checked : fastRefineBox (bittt_node_rpmppmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1CutData1 = some bittt_node_rpmppmpppmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1CutData2 : List Cut := (bittt_node_rpmppmpppmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmppmpppmStage1CutBox2 : Box := [((mkRat (437097) 1000000), (mkRat (463627) 500000)), ((mkRat (3507) 8000), (mkRat (55833) 62500)), ((mkRat (104091) 1000000), (mkRat (19879) 50000)), ((mkRat (10029) 100000), (mkRat (213013) 1000000)), ((mkRat (899) 4000), (mkRat (567937) 1000000)), ((mkRat (23277) 200000), (mkRat (212147) 1000000)), ((mkRat (392023) 1000000), (mkRat (710861) 1000000)), ((mkRat (171031) 500000), (mkRat (321147) 500000)), ((mkRat (451247) 500000), 1), ((mkRat (261941) 500000), (mkRat (880769) 1000000)), ((mkRat (262171) 500000), (mkRat (44013) 50000)), ((mkRat (374287) 500000), 1), ((mkRat (84937) 250000), (mkRat (349459) 500000)), ((mkRat (729349) 1000000), (mkRat (864901) 1000000))]
theorem bittt_node_rpmppmpppmStage1Cut2_checked : fastRefineBox (bittt_node_rpmppmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage1CutBox1 bittt_node_rpmppmpppmStage1CutData2 = some bittt_node_rpmppmpppmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1CutData3 : List Cut := (bittt_node_rpmppmpppmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmppmpppmStage1CutBox3 : Box := [((mkRat (437097) 1000000), (mkRat (463627) 500000)), ((mkRat (3507) 8000), (mkRat (55833) 62500)), ((mkRat (104091) 1000000), (mkRat (19879) 50000)), ((mkRat (10029) 100000), (mkRat (213013) 1000000)), ((mkRat (44969) 200000), (mkRat (137649) 250000)), ((mkRat (23277) 200000), (mkRat (212147) 1000000)), ((mkRat (196097) 500000), (mkRat (710861) 1000000)), ((mkRat (351411) 1000000), (mkRat (321147) 500000)), ((mkRat (451247) 500000), 1), ((mkRat (261941) 500000), (mkRat (880769) 1000000)), ((mkRat (262171) 500000), (mkRat (44013) 50000)), ((mkRat (374287) 500000), 1), ((mkRat (84937) 250000), (mkRat (349459) 500000)), ((mkRat (182341) 250000), (mkRat (864901) 1000000))]
theorem bittt_node_rpmppmpppmStage1Cut3_checked : fastRefineBox (bittt_node_rpmppmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage1CutBox2 bittt_node_rpmppmpppmStage1CutData3 = some bittt_node_rpmppmpppmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1CutData4 : List Cut := (bittt_node_rpmppmpppmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmppmpppmStage1CutBox4 : Box := [((mkRat (437097) 1000000), (mkRat (463627) 500000)), ((mkRat (3507) 8000), (mkRat (55833) 62500)), ((mkRat (104091) 1000000), (mkRat (19879) 50000)), ((mkRat (10029) 100000), (mkRat (212991) 1000000)), ((mkRat (44969) 200000), (mkRat (137649) 250000)), ((mkRat (23277) 200000), (mkRat (42427) 200000)), ((mkRat (196097) 500000), (mkRat (563) 800)), ((mkRat (351411) 1000000), (mkRat (321147) 500000)), ((mkRat (451253) 500000), 1), ((mkRat (261941) 500000), (mkRat (880769) 1000000)), ((mkRat (262171) 500000), (mkRat (44013) 50000)), ((mkRat (374287) 500000), 1), ((mkRat (84937) 250000), (mkRat (172531) 250000)), ((mkRat (182341) 250000), (mkRat (864901) 1000000))]
theorem bittt_node_rpmppmpppmStage1Cut4_checked : fastRefineBox (bittt_node_rpmppmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage1CutBox3 bittt_node_rpmppmpppmStage1CutData4 = some bittt_node_rpmppmpppmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1CutData5 : List Cut := (bittt_node_rpmppmpppmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmppmpppmStage1CutBox5 : Box := [((mkRat (3507) 8000), (mkRat (463627) 500000)), ((mkRat (3507) 8000), (mkRat (55833) 62500)), ((mkRat (20821) 200000), (mkRat (19879) 50000)), ((mkRat (10029) 100000), (mkRat (212991) 1000000)), ((mkRat (44969) 200000), (mkRat (137649) 250000)), ((mkRat (23277) 200000), (mkRat (42427) 200000)), ((mkRat (196097) 500000), (mkRat (563) 800)), ((mkRat (351411) 1000000), (mkRat (320637) 500000)), ((mkRat (451253) 500000), 1), ((mkRat (65487) 125000), (mkRat (880769) 1000000)), ((mkRat (262171) 500000), (mkRat (44013) 50000)), ((mkRat (374293) 500000), 1), ((mkRat (84937) 250000), (mkRat (172531) 250000)), ((mkRat (182341) 250000), (mkRat (864901) 1000000))]
theorem bittt_node_rpmppmpppmStage1Cut5_checked : fastRefineBox (bittt_node_rpmppmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage1CutBox4 bittt_node_rpmppmpppmStage1CutData5 = some bittt_node_rpmppmpppmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1CutData6 : List Cut := (bittt_node_rpmppmpppmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmppmpppmStage1CutBox6 : Box := [((mkRat (3507) 8000), (mkRat (462949) 500000)), ((mkRat (274) 625), (mkRat (55833) 62500)), ((mkRat (20821) 200000), (mkRat (19879) 50000)), ((mkRat (10029) 100000), (mkRat (212991) 1000000)), ((mkRat (44969) 200000), (mkRat (137649) 250000)), ((mkRat (23277) 200000), (mkRat (42427) 200000)), ((mkRat (39691) 100000), (mkRat (563) 800)), ((mkRat (351411) 1000000), (mkRat (320637) 500000)), ((mkRat (451253) 500000), 1), ((mkRat (65487) 125000), (mkRat (880769) 1000000)), ((mkRat (265227) 500000), (mkRat (44013) 50000)), ((mkRat (374293) 500000), 1), ((mkRat (339771) 1000000), (mkRat (172531) 250000)), ((mkRat (182341) 250000), (mkRat (864901) 1000000))]
theorem bittt_node_rpmppmpppmStage1Cut6_checked : fastRefineBox (bittt_node_rpmppmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage1CutBox5 bittt_node_rpmppmpppmStage1CutData6 = some bittt_node_rpmppmpppmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1CutData7 : List Cut := (bittt_node_rpmppmpppmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmppmpppmStage1CutBox7 : Box := [((mkRat (3507) 8000), (mkRat (462949) 500000)), ((mkRat (274) 625), (mkRat (55833) 62500)), ((mkRat (20821) 200000), (mkRat (19879) 50000)), ((mkRat (10029) 100000), (mkRat (212991) 1000000)), ((mkRat (224869) 1000000), (mkRat (137649) 250000)), ((mkRat (116407) 1000000), (mkRat (42427) 200000)), ((mkRat (39691) 100000), (mkRat (703519) 1000000)), ((mkRat (87977) 250000), (mkRat (320637) 500000)), ((mkRat (451253) 500000), 1), ((mkRat (65487) 125000), (mkRat (880769) 1000000)), ((mkRat (265227) 500000), (mkRat (44013) 50000)), ((mkRat (374293) 500000), 1), ((mkRat (339771) 1000000), (mkRat (138021) 200000)), ((mkRat (182341) 250000), (mkRat (864901) 1000000))]
theorem bittt_node_rpmppmpppmStage1Cut7_checked : fastRefineBox (bittt_node_rpmppmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage1CutBox6 bittt_node_rpmppmpppmStage1CutData7 = some bittt_node_rpmppmpppmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1CutData8 : List Cut := (bittt_node_rpmppmpppmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmppmpppmStage1CutBox8 : Box := [((mkRat (274) 625), (mkRat (462949) 500000)), ((mkRat (274) 625), (mkRat (55833) 62500)), ((mkRat (20821) 200000), (mkRat (19879) 50000)), ((mkRat (10029) 100000), (mkRat (42593) 200000)), ((mkRat (224869) 1000000), (mkRat (54951) 100000)), ((mkRat (116407) 1000000), (mkRat (42427) 200000)), ((mkRat (39691) 100000), (mkRat (703519) 1000000)), ((mkRat (87977) 250000), (mkRat (640649) 1000000)), ((mkRat (90253) 100000), 1), ((mkRat (65487) 125000), (mkRat (880769) 1000000)), ((mkRat (265227) 500000), (mkRat (44013) 50000)), ((mkRat (374293) 500000), 1), ((mkRat (339771) 1000000), (mkRat (138021) 200000)), ((mkRat (182341) 250000), (mkRat (864901) 1000000))]
theorem bittt_node_rpmppmpppmStage1Cut8_checked : fastRefineBox (bittt_node_rpmppmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage1CutBox7 bittt_node_rpmppmpppmStage1CutData8 = some bittt_node_rpmppmpppmStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1CutData9 : List Cut := (bittt_node_rpmppmpppmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmppmpppmStage1CutBox9 : Box := [((mkRat (274) 625), (mkRat (462949) 500000)), ((mkRat (274) 625), (mkRat (55833) 62500)), ((mkRat (20821) 200000), (mkRat (19879) 50000)), ((mkRat (100443) 1000000), (mkRat (42593) 200000)), ((mkRat (224869) 1000000), (mkRat (54951) 100000)), ((mkRat (116407) 1000000), (mkRat (42427) 200000)), ((mkRat (39691) 100000), (mkRat (703519) 1000000)), ((mkRat (87977) 250000), (mkRat (640649) 1000000)), ((mkRat (90253) 100000), 1), ((mkRat (8187) 15625), (mkRat (440371) 500000)), ((mkRat (530937) 1000000), (mkRat (44013) 50000)), ((mkRat (374611) 500000), 1), ((mkRat (339771) 1000000), (mkRat (138021) 200000)), ((mkRat (182341) 250000), (mkRat (864901) 1000000))]
theorem bittt_node_rpmppmpppmStage1Cut9_checked : fastRefineBox (bittt_node_rpmppmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage1CutBox8 bittt_node_rpmppmpppmStage1CutData9 = some bittt_node_rpmppmpppmStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1CutData10 : List Cut := (bittt_node_rpmppmpppmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmppmpppmStage1CutBox10 : Box := [((mkRat (274) 625), (mkRat (231471) 250000)), ((mkRat (274) 625), (mkRat (55833) 62500)), ((mkRat (20821) 200000), (mkRat (19879) 50000)), ((mkRat (100443) 1000000), (mkRat (42593) 200000)), ((mkRat (224879) 1000000), (mkRat (54951) 100000)), ((mkRat (116407) 1000000), (mkRat (42427) 200000)), ((mkRat (49651) 125000), (mkRat (703519) 1000000)), ((mkRat (87977) 250000), (mkRat (640649) 1000000)), ((mkRat (90253) 100000), 1), ((mkRat (8187) 15625), (mkRat (440371) 500000)), ((mkRat (530937) 1000000), (mkRat (44013) 50000)), ((mkRat (374611) 500000), 1), ((mkRat (339901) 1000000), (mkRat (138021) 200000)), ((mkRat (182341) 250000), (mkRat (86487) 100000))]
theorem bittt_node_rpmppmpppmStage1Cut10_checked : fastRefineBox (bittt_node_rpmppmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage1CutBox9 bittt_node_rpmppmpppmStage1CutData10 = some bittt_node_rpmppmpppmStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1CutData11 : List Cut := (bittt_node_rpmppmpppmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmppmpppmStage1CutBox11 : Box := [((mkRat (274) 625), (mkRat (231471) 250000)), ((mkRat (274) 625), (mkRat (55833) 62500)), ((mkRat (20821) 200000), (mkRat (19879) 50000)), ((mkRat (100443) 1000000), (mkRat (42593) 200000)), ((mkRat (224879) 1000000), (mkRat (109857) 200000)), ((mkRat (116407) 1000000), (mkRat (42427) 200000)), ((mkRat (49651) 125000), (mkRat (703369) 1000000)), ((mkRat (351939) 1000000), (mkRat (640649) 1000000)), ((mkRat (90253) 100000), 1), ((mkRat (8187) 15625), (mkRat (440371) 500000)), ((mkRat (530937) 1000000), (mkRat (44013) 50000)), ((mkRat (374611) 500000), 1), ((mkRat (339901) 1000000), (mkRat (172519) 250000)), ((mkRat (145877) 200000), (mkRat (86487) 100000))]
theorem bittt_node_rpmppmpppmStage1Cut11_checked : fastRefineBox (bittt_node_rpmppmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage1CutBox10 bittt_node_rpmppmpppmStage1CutData11 = some bittt_node_rpmppmpppmStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmppmpppmStage1CutData12 : List Cut := (bittt_node_rpmppmpppmStage1.coordinate.updates.drop 55).take 4
def bittt_node_rpmppmpppmStage1CutBox12 : Box := [((mkRat (274) 625), (mkRat (231471) 250000)), ((mkRat (274) 625), (mkRat (55833) 62500)), ((mkRat (20821) 200000), (mkRat (397477) 1000000)), ((mkRat (100443) 1000000), (mkRat (42593) 200000)), ((mkRat (224879) 1000000), (mkRat (109857) 200000)), ((mkRat (116407) 1000000), (mkRat (212013) 1000000)), ((mkRat (49651) 125000), (mkRat (703369) 1000000)), ((mkRat (351939) 1000000), (mkRat (8007) 12500)), ((mkRat (902667) 1000000), 1), ((mkRat (8187) 15625), (mkRat (440371) 500000)), ((mkRat (530937) 1000000), (mkRat (44013) 50000)), ((mkRat (374611) 500000), 1), ((mkRat (339901) 1000000), (mkRat (172519) 250000)), ((mkRat (145877) 200000), (mkRat (86487) 100000))]
theorem bittt_node_rpmppmpppmStage1Cut12_checked : fastRefineBox (bittt_node_rpmppmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage1CutBox11 bittt_node_rpmppmpppmStage1CutData12 = some bittt_node_rpmppmpppmStage1CutBox12 := by
  decide +kernel

theorem bittt_node_rpmppmpppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmppmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1.coordinate.updates = some bittt_node_rpmppmpppmStage1.coordinate.final := by
  let chunks := bittt_node_rpmppmpppmStage1CutData1 ++ (bittt_node_rpmppmpppmStage1CutData2 ++ (bittt_node_rpmppmpppmStage1CutData3 ++ (bittt_node_rpmppmpppmStage1CutData4 ++ (bittt_node_rpmppmpppmStage1CutData5 ++ (bittt_node_rpmppmpppmStage1CutData6 ++ (bittt_node_rpmppmpppmStage1CutData7 ++ (bittt_node_rpmppmpppmStage1CutData8 ++ (bittt_node_rpmppmpppmStage1CutData9 ++ (bittt_node_rpmppmpppmStage1CutData10 ++ (bittt_node_rpmppmpppmStage1CutData11 ++ (bittt_node_rpmppmpppmStage1CutData12)))))))))))
  have hUpdates : chunks = bittt_node_rpmppmpppmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmppmpppmStage1CutBox12 = bittt_node_rpmppmpppmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmppmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage1Input updates = some bittt_node_rpmppmpppmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmppmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmppmpppmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmppmpppmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmppmpppmStage1Cut11_checked (bittt_node_rpmppmpppmStage1Cut12_checked)))))))))))))

theorem bittt_node_rpmppmpppmStage1Coordinate_checked :
    bittt_node_rpmppmpppmStage1.coordinate.check .bittt bittt_node_rpmppmpppmStage1Input bittt_node_rpmppmpppmStage1Facts6 bittt_node_rpmppmpppmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmppmpppmStage1Factors_checked bittt_node_rpmppmpppmStage1Cuts_checked

theorem bittt_node_rpmppmpppmStage1_checked : bittt_node_rpmppmpppmStage1.check .bittt bittt_node_rpmppmpppmStage1Input (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmppmpppmStage1Signs_checked bittt_node_rpmppmpppmStage1Area_checked (bittt_node_rpmppmpppmStage1Records_eq ▸ bittt_node_rpmppmpppmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
