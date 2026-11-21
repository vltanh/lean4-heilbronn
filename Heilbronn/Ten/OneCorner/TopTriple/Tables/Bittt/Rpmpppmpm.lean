module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpppmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpppmpmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (21499) 250000)),
    .box (0, 3, 9) true ((mkRat (-28595917557) 226750000000)),
    .box (0, 4, 5) false ((mkRat (6413152847) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-20410765609) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 5, 7) true ((mkRat (114231157) 1250000000)),
    .box (1, 5, 8) true ((mkRat (42769540927) 500000000000)),
    .box (4, 5, 7) true ((mkRat (3945174672519) 181400000000000)),
    .support ⟨(0, 1, 5), [], 3, ((1, 3, 5), false)⟩ 2 3 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 3, ((3, 4, 5), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 5, 7), true)⟩ 0 2 true,
    .support ⟨(3, 5, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (79764347) 125000000)),
    .plucker ⟨5, 0, 6, 7, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), true),
    .plucker ⟨6, 0, 3, 5, 8⟩ ((0, 6, 8), true),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (21189) 50000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (21189) 50000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (118206629) 125000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (2458094381) 5000000000)))], #[⟨.relation (.fan (0, 2, 3) 5), [35, 17, 8], ⟨areaIndex (0, 2, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 28, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (97093) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 1, 8, 0, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (162413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 8, 5, 7, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (72903) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [20, 2, 16, 7, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [45, 5, 7, 15, 2, 17, 34], ⟨areaIndex (2, 4, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 7 8), [26, 11, 12, 22, 10, 33, 36], ⟨areaIndex (5, 6, 8), true, ((mkRat (60007) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 43], ⟨areaIndex (0, 1, 2), true, ((mkRat (348413) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [46, 5, 44], ⟨areaIndex (0, 2, 4), true, ((mkRat (30181) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [21, 7, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 50, 13], ⟨areaIndex (0, 4, 7), true, ((mkRat (340313) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [49], ⟨areaIndex (0, 1, 3), true, ((mkRat (30181) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [35, 17, 8, 5, 48, 52], ⟨areaIndex (0, 1, 5), true, ((mkRat (48029) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [35, 17, 8, 5, 49, 7], ⟨areaIndex (0, 4, 5), true, ((mkRat (305273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 7, true⟩, [35, 17, 8, 5, 36, 40], ⟨areaIndex (3, 5, 7), false, ((mkRat (557861) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 5, 53], ⟨areaIndex (0, 1, 2), true, ((mkRat (94529) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [46, 5, 54], ⟨areaIndex (0, 2, 4), true, ((mkRat (496557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 52, 8, 56, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (9949) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [57, 8, 5, 7, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (30843) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [7, 33, 19, 11, 51, 22, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (41019) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 58], ⟨areaIndex (0, 1, 2), true, ((mkRat (19249) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [46, 5, 59], ⟨areaIndex (0, 2, 4), true, ((mkRat (249857) 500000))⟩⟩,
    ⟨.relation (.contact 0), [62], ⟨areaIndex (0, 1, 3), true, ((mkRat (249857) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [35, 17, 8, 5, 61, 63], ⟨areaIndex (0, 1, 5), true, ((mkRat (204453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [35, 17, 8, 5, 62, 7], ⟨areaIndex (0, 4, 5), true, ((mkRat (7729) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 5, 6, false⟩, [38, 31, 13, 50, 11, 60, 33], ⟨areaIndex (5, 6, 9), true, ((mkRat (99989) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 5, 64], ⟨areaIndex (0, 1, 2), true, ((mkRat (390453) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [46, 5, 65], ⟨areaIndex (0, 2, 4), true, ((mkRat (125111) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [22, 25, 66], ⟨areaIndex (3, 5, 9), true, ((mkRat (285989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 63, 8, 67, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (102859) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [68, 8, 5, 7, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (309329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 70], ⟨areaIndex (0, 1, 2), true, ((mkRat (195859) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [46, 5, 71], ⟨areaIndex (0, 2, 4), true, ((mkRat (500613) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [73], ⟨areaIndex (0, 1, 3), true, ((mkRat (500613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [35, 17, 8, 5, 72, 74], ⟨areaIndex (0, 1, 5), true, ((mkRat (103109) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [35, 17, 8, 5, 73, 7], ⟨areaIndex (0, 4, 5), true, ((mkRat (38671) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 5, 75], ⟨areaIndex (0, 1, 2), true, ((mkRat (196109) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [46, 5, 76], ⟨areaIndex (0, 2, 4), true, ((mkRat (125163) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 74, 8, 77, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (103167) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [78, 8, 5, 7, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (309377) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 79], ⟨areaIndex (0, 1, 2), true, ((mkRat (196167) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [46, 5, 80], ⟨areaIndex (0, 2, 4), true, ((mkRat (500661) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [82], ⟨areaIndex (0, 1, 3), true, ((mkRat (500661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [35, 17, 8, 5, 81, 83], ⟨areaIndex (0, 1, 5), true, ((mkRat (51593) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [35, 17, 8, 5, 82, 7], ⟨areaIndex (0, 4, 5), true, ((mkRat (309379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [55, 33, 24, 22, 7, 85, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (40267) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 5, 84], ⟨areaIndex (0, 1, 2), true, ((mkRat (98093) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [46, 5, 85], ⟨areaIndex (0, 2, 4), true, ((mkRat (500663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 83, 8, 87, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (10319) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 89], ⟨areaIndex (0, 1, 2), true, ((mkRat (19619) 50000))⟩⟩,
    ⟨.relation (.contact 0), [88], ⟨areaIndex (0, 1, 3), true, ((mkRat (500663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [35, 17, 8, 5, 90, 91], ⟨areaIndex (0, 1, 5), true, ((mkRat (206383) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-279) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 10 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 91 (0, 1, 3) false, [((mkRat (-500663) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 26 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 19 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 20 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 30 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 16 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 92 (0, 1, 5) false, [((mkRat (-206383) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 41 (0, 2, 5) true, [((mkRat (108211) 500000), []), (-1, [1, 5])]⟩,
    ⟨.endpoint 23 (3, 5, 7) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 24 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 27 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 32 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 21 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 31 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 28 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 47 (5, 6, 8) true, [((mkRat (-60007) 500000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 8 (0, 3, 5) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 86 (0, 4, 6) false, [((mkRat (-40267) 100000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 29 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 69 (3, 5, 9) false, [((mkRat (-285989) 1000000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 66 (5, 6, 9) true, [((mkRat (-99989) 1000000), []), (1, [4, 7]), (-1, [4, 13]), (-1, [5, 6]), (1, [5, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [5, 6] false), [((mkRat (-93) 125), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 7, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 8]), (-1, [4, 9]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (4, 6, 7, 8) [9] false), [((mkRat (-449) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 5 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 6 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 33 (5, 6, 7) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 9]), (-1, [5, 6]), (1, [5, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 9 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.relation (.quad (0, 2, 3, 6) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.relation (.quad (3, 7, 9, 5) [6] false), [((mkRat (-449) 1000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12])]⟩,
    ⟨.endpoint 18 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 22 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.relation (.quad (3, 7, 4, 6) [9] false), [((mkRat (-449) 1000), []), (1, [2, 6]), (-1, [2, 8]), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (-1, [7]), (1, [8]), (1, [9])]⟩,
    ⟨.relation (.quad (3, 7, 8, 5) [6] false), [((mkRat (-449) 1000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    ⟨.relation (.contact 0), [(1, [0]), (-1, [1])]⟩],
    [⟨0, 1, true, ((mkRat (693303) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (279) 1000))⟩,
    ⟨1, 11, true, ((mkRat (805769) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (500663) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (845813) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (314101) 500000))⟩,
    ⟨4, 9, true, ((mkRat (586607) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (239981) 500000))⟩,
    ⟨6, 9, false, ((mkRat (54779) 62500))⟩,
    ⟨7, 0, false, ((mkRat (966537) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (26691) 125000))⟩,
    ⟨9, 5, false, ((mkRat (312161) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (654129) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (900617) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (844343) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (54779) 62500))⟩,
    ⟨14, 12, true, ((mkRat (23587) 62500))⟩,
    ⟨14, 13, true, ((mkRat (505271) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (861687) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (6581) 8000))⟩,
    ⟨17, 6, true, ((mkRat (14301) 40000))⟩,
    ⟨18, 2, true, ((mkRat (284347) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (231101) 500000))⟩,
    ⟨18, 5, false, ((mkRat (42559) 250000))⟩,
    ⟨19, 6, true, ((mkRat (428617) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (646681) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (287991) 500000))⟩,
    ⟨22, 6, true, ((mkRat (531191) 1000000))⟩,
    ⟨23, 0, true, ((mkRat (693303) 1000000))⟩,
    ⟨23, 1, false, ((mkRat (966537) 1000000))⟩,
    ⟨24, 3, false, ((mkRat (48529) 200000))⟩,
    ⟨25, 9, true, ((mkRat (303923) 500000))⟩,
    ⟨26, 11, true, ((mkRat (826169) 1000000))⟩,
    ⟨27, 4, false, ((mkRat (303579) 500000))⟩,
    ⟨27, 9, true, ((mkRat (25609) 40000))⟩,
    ⟨28, 8, true, ((mkRat (373507) 500000))⟩,
    ⟨29, 7, false, ((mkRat (629761) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (288659) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (166509) 200000))⟩,
    ⟨30, 3, true, ((mkRat (96219) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (168357) 200000))⟩,
    ⟨5, 10, true, ((mkRat (97687) 200000))⟩,
    ⟨6, 9, false, ((mkRat (875263) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (182519) 200000))⟩,
    ⟨31, 5, true, ((mkRat (96219) 1000000))⟩,
    ⟨10, 9, true, ((mkRat (143383) 200000))⟩,
    ⟨32, 7, true, ((mkRat (288659) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (108023) 125000))⟩,
    ⟨14, 12, true, ((mkRat (6292) 15625))⟩,
    ⟨15, 13, false, ((mkRat (427401) 500000))⟩,
    ⟨16, 12, false, ((mkRat (201339) 250000))⟩,
    ⟨17, 6, true, ((mkRat (300289) 500000))⟩,
    ⟨33, 6, true, ((mkRat (641951) 1000000))⟩,
    ⟨18, 2, true, ((mkRat (311647) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (470201) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (75667) 500000))⟩,
    ⟨34, 7, true, ((mkRat (146531) 500000))⟩,
    ⟨20, 7, false, ((mkRat (615977) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (119401) 200000))⟩,
    ⟨23, 1, false, ((mkRat (182519) 200000))⟩,
    ⟨24, 2, false, ((mkRat (400293) 1000000))⟩,
    ⟨24, 3, false, ((mkRat (3322) 15625))⟩,
    ⟨35, 7, true, ((mkRat (340663) 1000000))⟩,
    ⟨26, 11, true, ((mkRat (852189) 1000000))⟩,
    ⟨27, 4, false, ((mkRat (68067) 125000))⟩,
    ⟨27, 9, true, ((mkRat (752457) 1000000))⟩,
    ⟨28, 8, true, ((mkRat (77717) 100000))⟩,
    ⟨36, 12, false, ((mkRat (793033) 1000000))⟩,
    ⟨29, 7, false, ((mkRat (557933) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (696989) 1000000))⟩,
    ⟨30, 3, true, ((mkRat (101907) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (166999) 200000))⟩,
    ⟨5, 10, true, ((mkRat (253611) 500000))⟩,
    ⟨6, 9, false, ((mkRat (43657) 50000))⟩,
    ⟨6, 11, true, ((mkRat (868983) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (895331) 1000000))⟩,
    ⟨31, 5, true, ((mkRat (101907) 1000000))⟩,
    ⟨37, 7, false, ((mkRat (110977) 200000))⟩,
    ⟨11, 6, false, ((mkRat (834371) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (426451) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (212651) 250000))⟩,
    ⟨38, 7, true, ((mkRat (172719) 500000))⟩,
    ⟨33, 6, true, ((mkRat (85199) 125000))⟩,
    ⟨18, 2, true, ((mkRat (89483) 250000))⟩,
    ⟨18, 4, true, ((mkRat (48691) 100000))⟩,
    ⟨18, 5, false, ((mkRat (62487) 500000))⟩,
    ⟨21, 13, true, ((mkRat (156033) 250000))⟩,
    ⟨23, 0, true, ((mkRat (696989) 1000000))⟩,
    ⟨23, 1, false, ((mkRat (895331) 1000000))⟩,
    ⟨24, 2, false, ((mkRat (79299) 200000))⟩,
    ⟨24, 3, false, ((mkRat (155847) 1000000))⟩,
    ⟨35, 7, true, ((mkRat (364253) 1000000))⟩,
    ⟨27, 1, true, ((mkRat (390283) 500000))⟩,
    ⟨27, 4, false, ((mkRat (525631) 1000000))⟩,
    ⟨27, 8, false, ((mkRat (178387) 200000))⟩,
    ⟨27, 9, true, ((mkRat (50453) 62500))⟩,
    ⟨39, 7, false, ((mkRat (523571) 1000000))⟩,
    ⟨28, 8, true, ((mkRat (833811) 1000000))⟩,
    ⟨28, 10, true, ((mkRat (540819) 1000000))⟩,
    ⟨28, 11, true, ((mkRat (476381) 500000))⟩,
    ⟨40, 10, false, ((mkRat (11797) 15625))⟩,
    ⟨36, 12, false, ((mkRat (13531) 20000))⟩,
    ⟨29, 7, false, ((mkRat (224789) 500000))⟩,
    ⟨41, 0, true, ((mkRat (390283) 500000))⟩],
    [((mkRat (390283) 500000), (mkRat (895331) 1000000)), ((mkRat (390283) 500000), (mkRat (895331) 1000000)), ((mkRat (89483) 250000), (mkRat (79299) 200000)), ((mkRat (101907) 1000000), (mkRat (155847) 1000000)), ((mkRat (48691) 100000), (mkRat (525631) 1000000)), ((mkRat (101907) 1000000), (mkRat (62487) 500000)), ((mkRat (85199) 125000), (mkRat (834371) 1000000)), ((mkRat (364253) 1000000), (mkRat (224789) 500000)), ((mkRat (833811) 1000000), (mkRat (178387) 200000)), ((mkRat (50453) 62500), (mkRat (43657) 50000)), ((mkRat (540819) 1000000), (mkRat (11797) 15625)), ((mkRat (476381) 500000), 1), ((mkRat (426451) 1000000), (mkRat (13531) 20000)), ((mkRat (156033) 250000), (mkRat (212651) 250000))]⟩⟩

def bittt_node_rpmpppmpmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-6685814071) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-1423533231) 4000000000)),
    .box (0, 4, 5) false ((mkRat (-233716588511) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-305763308717) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-73471729603) 250000000000)),
    .box (0, 5, 7) true ((mkRat (-28158843899) 100000000000)),
    .box (0, 5, 8) true ((mkRat (-92388243907) 250000000000)),
    .box (0, 5, 9) true ((mkRat (-10967247621) 50000000000)),
    .box (0, 6, 7) true ((mkRat (-74609712693) 500000000000)),
    .box (0, 6, 8) true ((mkRat (-3874499631) 12500000000)),
    .box (0, 6, 9) true ((mkRat (-30310345561) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-34750482103) 250000000000)),
    .box (1, 3, 5) false ((mkRat (-216721233973) 500000000000)),
    .box (1, 3, 6) false ((mkRat (10822776607) 500000000000)),
    .box (1, 3, 9) true ((mkRat (14617472241) 250000000000)),
    .box (1, 5, 6) true ((mkRat (-228019243961) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-139907888433) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-27400035263) 62500000000)),
    .box (1, 5, 9) true ((mkRat (-92984455719) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-73541918253) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-280216201859) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (18094384113) 500000000000)),
    .box (1, 7, 9) false ((mkRat (12772694487) 250000000000)),
    .box (1, 8, 9) false ((mkRat (-5138476523) 250000000000)),
    .box (2, 4, 5) true ((mkRat (-85060135067) 500000000000)),
    .box (2, 4, 6) false ((mkRat (-13905066363) 250000000000)),
    .box (2, 4, 9) false ((mkRat (459023257) 62500000000)),
    .box (2, 5, 6) false ((mkRat (-80491661879) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-42244361419) 200000000000)),
    .box (2, 5, 8) false ((mkRat (-53232559723) 250000000000)),
    .box (2, 5, 9) false ((mkRat (-11485792341) 100000000000)),
    .box (2, 6, 7) false ((mkRat (5516929343) 200000000000)),
    .box (2, 7, 9) true ((mkRat (-29299654077) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-250614674833) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-66079258671) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-195807403503) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-3527437259) 62500000000)),
    .box (3, 6, 9) false ((mkRat (4236515927) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-65244940187) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-12224445399) 125000000000)),
    .box (4, 6, 7) true ((mkRat (-6059486069) 25000000000)),
    .box (5, 6, 9) true ((mkRat (-14430134881) 500000000000)),
    .box (5, 7, 9) true ((mkRat (-15638104559) 500000000000)),
    .box (6, 7, 9) true ((mkRat (-14186903733) 500000000000)),
    .box (6, 8, 9) true ((mkRat (13099565389) 200000000000)),
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .capacity ⟨(3, 5, 8), [6], 9, ((5, 8, 9), true)⟩ false ((mkRat (89400097129) 200000000000)),
    .plucker ⟨8, 0, 2, 5, 9⟩ ((2, 8, 9), true),
    .capacity ⟨(2, 4, 8), [9], 6, ((2, 6, 8), true)⟩ false ((mkRat (653101) 1000000)),
    .capacity ⟨(6, 8, 9), [], 2, ((2, 6, 9), true)⟩ true ((mkRat (238709139163) 1000000000000))],
    ⟨[(.cost (0, 2, 7) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 2, 8) true, ((mkRat (185923405823) 250000000000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 6) true .box, ((mkRat (201260560159) 500000000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (16035084779) 50000000000)))], #[⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [2, 1, 3, 0, 4], ⟨areaIndex (2, 7, 8), true, ((mkRat (33217) 100000))⟩⟩]⟩, .interval 6 5⟩

def bittt_node_rpmpppmpmStage0Input : Box := [((mkRat (21189) 50000), 1), ((mkRat (21189) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]

def bittt_node_rpmpppmpmStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpppmpmStage0SignData1 : List SignStep := (bittt_node_rpmpppmpmStage0.signs.drop 0).take 8
def bittt_node_rpmpppmpmStage0Facts1 : List SFact := bittt_node_rpmpppmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmpmStage0Facts0
theorem bittt_node_rpmpppmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts0 bittt_node_rpmpppmpmStage0SignData1 = some bittt_node_rpmpppmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0SignData2 : List SignStep := (bittt_node_rpmpppmpmStage0.signs.drop 8).take 8
def bittt_node_rpmpppmpmStage0Facts2 : List SFact := bittt_node_rpmpppmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmpmStage0Facts1
theorem bittt_node_rpmpppmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts1 bittt_node_rpmpppmpmStage0SignData2 = some bittt_node_rpmpppmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0SignData3 : List SignStep := (bittt_node_rpmpppmpmStage0.signs.drop 16).take 8
def bittt_node_rpmpppmpmStage0Facts3 : List SFact := bittt_node_rpmpppmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmpmStage0Facts2
theorem bittt_node_rpmpppmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts2 bittt_node_rpmpppmpmStage0SignData3 = some bittt_node_rpmpppmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0SignData4 : List SignStep := (bittt_node_rpmpppmpmStage0.signs.drop 24).take 8
def bittt_node_rpmpppmpmStage0Facts4 : List SFact := bittt_node_rpmpppmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmpmStage0Facts3
theorem bittt_node_rpmpppmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts3 bittt_node_rpmpppmpmStage0SignData4 = some bittt_node_rpmpppmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0SignData5 : List SignStep := (bittt_node_rpmpppmpmStage0.signs.drop 32).take 8
def bittt_node_rpmpppmpmStage0Facts5 : List SFact := bittt_node_rpmpppmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmpmStage0Facts4
theorem bittt_node_rpmpppmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts4 bittt_node_rpmpppmpmStage0SignData5 = some bittt_node_rpmpppmpmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0SignData6 : List SignStep := (bittt_node_rpmpppmpmStage0.signs.drop 40).take 1
def bittt_node_rpmpppmpmStage0Facts6 : List SFact := bittt_node_rpmpppmpmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmpmStage0Facts5
theorem bittt_node_rpmpppmpmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts5 bittt_node_rpmpppmpmStage0SignData6 = some bittt_node_rpmpppmpmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts0 bittt_node_rpmpppmpmStage0.signs = some bittt_node_rpmpppmpmStage0Facts6 := by
  let chunks := bittt_node_rpmpppmpmStage0SignData1 ++ (bittt_node_rpmpppmpmStage0SignData2 ++ (bittt_node_rpmpppmpmStage0SignData3 ++ (bittt_node_rpmpppmpmStage0SignData4 ++ (bittt_node_rpmpppmpmStage0SignData5 ++ (bittt_node_rpmpppmpmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpppmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts0 steps = some bittt_node_rpmpppmpmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpppmpmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpppmpmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpppmpmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpppmpmStage0Signs4_checked (replaySigns_compose bittt_node_rpmpppmpmStage0Signs5_checked (bittt_node_rpmpppmpmStage0Signs6_checked))))))

theorem bittt_node_rpmpppmpmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpppmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpppmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpppmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpppmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpppmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpppmpmStage0.area.seeds (40,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Seeds_checked : bittt_node_rpmpppmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppmpmStage0Seeds0_checked, bittt_node_rpmpppmpmStage0Seeds1_checked, bittt_node_rpmpppmpmStage0Seeds2_checked, bittt_node_rpmpppmpmStage0Seeds3_checked, bittt_node_rpmpppmpmStage0Seeds4_checked, bittt_node_rpmpppmpmStage0Seeds5_checked]

def bittt_node_rpmpppmpmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (21189) 50000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨24, true, ((mkRat (21189) 50000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨47, false, ((mkRat (118206629) 125000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨237, false, ((mkRat (2458094381) 5000000000))⟩,
    ⟨25, false, ((mkRat (108211) 500000))⟩,
    ⟨39, false, ((mkRat (97093) 125000))⟩,
    ⟨15, true, ((mkRat (162413) 1000000))⟩,
    ⟨45, true, ((mkRat (72903) 250000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨245, true, ((mkRat (24571) 250000))⟩,
    ⟨568, true, ((mkRat (60007) 500000))⟩,
    ⟨12, true, ((mkRat (348413) 1000000))⟩,
    ⟨24, true, ((mkRat (30181) 62500))⟩,
    ⟨49, true, ((mkRat (154313) 1000000))⟩,
    ⟨47, true, ((mkRat (340313) 1000000))⟩,
    ⟨13, true, ((mkRat (30181) 62500))⟩,
    ⟨15, true, ((mkRat (48029) 250000))⟩,
    ⟨45, true, ((mkRat (305273) 1000000))⟩,
    ⟨357, false, ((mkRat (557861) 1000000))⟩,
    ⟨12, true, ((mkRat (94529) 250000))⟩,
    ⟨24, true, ((mkRat (496557) 1000000))⟩,
    ⟨15, true, ((mkRat (9949) 50000))⟩,
    ⟨45, true, ((mkRat (30843) 100000))⟩,
    ⟨456, true, ((mkRat (41019) 250000))⟩,
    ⟨12, true, ((mkRat (19249) 50000))⟩,
    ⟨24, true, ((mkRat (249857) 500000))⟩,
    ⟨13, true, ((mkRat (249857) 500000))⟩,
    ⟨15, true, ((mkRat (204453) 1000000))⟩,
    ⟨45, true, ((mkRat (7729) 25000))⟩,
    ⟨569, true, ((mkRat (99989) 1000000))⟩,
    ⟨12, true, ((mkRat (390453) 1000000))⟩,
    ⟨24, true, ((mkRat (125111) 250000))⟩,
    ⟨359, true, ((mkRat (285989) 1000000))⟩,
    ⟨15, true, ((mkRat (102859) 500000))⟩,
    ⟨45, true, ((mkRat (309329) 1000000))⟩,
    ⟨12, true, ((mkRat (195859) 500000))⟩,
    ⟨24, true, ((mkRat (500613) 1000000))⟩,
    ⟨13, true, ((mkRat (500613) 1000000))⟩,
    ⟨15, true, ((mkRat (103109) 500000))⟩,
    ⟨45, true, ((mkRat (38671) 125000))⟩,
    ⟨12, true, ((mkRat (196109) 500000))⟩,
    ⟨24, true, ((mkRat (125163) 250000))⟩,
    ⟨15, true, ((mkRat (103167) 500000))⟩,
    ⟨45, true, ((mkRat (309377) 1000000))⟩,
    ⟨12, true, ((mkRat (196167) 500000))⟩,
    ⟨24, true, ((mkRat (500661) 1000000))⟩,
    ⟨13, true, ((mkRat (500661) 1000000))⟩,
    ⟨15, true, ((mkRat (51593) 250000))⟩,
    ⟨45, true, ((mkRat (309379) 1000000))⟩,
    ⟨46, true, ((mkRat (40267) 100000))⟩,
    ⟨12, true, ((mkRat (98093) 250000))⟩,
    ⟨24, true, ((mkRat (500663) 1000000))⟩,
    ⟨15, true, ((mkRat (10319) 50000))⟩,
    ⟨12, true, ((mkRat (19619) 50000))⟩,
    ⟨13, true, ((mkRat (500663) 1000000))⟩,
    ⟨15, true, ((mkRat (206383) 1000000))⟩]
theorem bittt_node_rpmpppmpmStage0Records_eq : bittt_node_rpmpppmpmStage0Records = bittt_node_rpmpppmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpppmpmStage0Area0_checked :
    bittt_node_rpmpppmpmStage0.area.checkSlice .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 bittt_node_rpmpppmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Area1_checked :
    bittt_node_rpmpppmpmStage0.area.checkSlice .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 bittt_node_rpmpppmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Area2_checked :
    bittt_node_rpmpppmpmStage0.area.checkSlice .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 bittt_node_rpmpppmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Area3_checked :
    bittt_node_rpmpppmpmStage0.area.checkSlice .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 bittt_node_rpmpppmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Area4_checked :
    bittt_node_rpmpppmpmStage0.area.checkSlice .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 bittt_node_rpmpppmpmStage0Records (48,4) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Area_checked :
    bittt_node_rpmpppmpmStage0.area.check .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpppmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 4)] bittt_node_rpmpppmpmStage0Records_eq (by decide +kernel) bittt_node_rpmpppmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppmpmStage0Area0_checked, bittt_node_rpmpppmpmStage0Area1_checked, bittt_node_rpmpppmpmStage0Area2_checked, bittt_node_rpmpppmpmStage0Area3_checked, bittt_node_rpmpppmpmStage0Area4_checked]

theorem bittt_node_rpmpppmpmStage0Factors0_checked :
    (listSlice bittt_node_rpmpppmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 bittt_node_rpmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Factors1_checked :
    (listSlice bittt_node_rpmpppmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 bittt_node_rpmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Factors2_checked :
    (listSlice bittt_node_rpmpppmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 bittt_node_rpmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Factors3_checked :
    (listSlice bittt_node_rpmpppmpmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 bittt_node_rpmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Factors4_checked :
    (listSlice bittt_node_rpmpppmpmStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 bittt_node_rpmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Factors5_checked :
    (listSlice bittt_node_rpmpppmpmStage0.coordinate.factors (40,2)).all (CoordinateFactor.check .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 bittt_node_rpmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Factors_checked : bittt_node_rpmpppmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 bittt_node_rpmpppmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppmpmStage0Factors0_checked, bittt_node_rpmpppmpmStage0Factors1_checked, bittt_node_rpmpppmpmStage0Factors2_checked, bittt_node_rpmpppmpmStage0Factors3_checked, bittt_node_rpmpppmpmStage0Factors4_checked, bittt_node_rpmpppmpmStage0Factors5_checked]

def bittt_node_rpmpppmpmStage0CutData1 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpppmpmStage0CutBox1 : Box := [((mkRat (500663) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (845813) 1000000)), ((mkRat (805769) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmpppmpmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0CutData1 = some bittt_node_rpmpppmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData2 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpppmpmStage0CutBox2 : Box := [((mkRat (500663) 1000000), (mkRat (966537) 1000000)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (805769) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmpppmpmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox1 bittt_node_rpmpppmpmStage0CutData2 = some bittt_node_rpmpppmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData3 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpppmpmStage0CutBox3 : Box := [((mkRat (500663) 1000000), (mkRat (966537) 1000000)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (26691) 125000), (mkRat (654129) 1000000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (44369) 125000), (mkRat (900617) 1000000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (805769) 1000000), 1), ((mkRat (156691) 500000), (mkRat (844343) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmpppmpmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox2 bittt_node_rpmpppmpmStage0CutData3 = some bittt_node_rpmpppmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData4 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpppmpmStage0CutBox4 : Box := [((mkRat (500663) 1000000), (mkRat (966537) 1000000)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (26691) 125000), (mkRat (654129) 1000000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (44369) 125000), (mkRat (900617) 1000000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (805769) 1000000), 1), ((mkRat (23587) 62500), (mkRat (6581) 8000)), ((mkRat (505271) 1000000), (mkRat (861687) 1000000))]
theorem bittt_node_rpmpppmpmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox3 bittt_node_rpmpppmpmStage0CutData4 = some bittt_node_rpmpppmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData5 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpppmpmStage0CutBox5 : Box := [((mkRat (500663) 1000000), (mkRat (966537) 1000000)), ((mkRat (693303) 1000000), 1), ((mkRat (284347) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (231101) 500000), (mkRat (654129) 1000000)), ((mkRat (93) 1000), (mkRat (42559) 250000)), ((mkRat (428617) 1000000), (mkRat (900617) 1000000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (805769) 1000000), 1), ((mkRat (23587) 62500), (mkRat (6581) 8000)), ((mkRat (505271) 1000000), (mkRat (861687) 1000000))]
theorem bittt_node_rpmpppmpmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox4 bittt_node_rpmpppmpmStage0CutData5 = some bittt_node_rpmpppmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData6 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpppmpmStage0CutBox6 : Box := [((mkRat (693303) 1000000), (mkRat (966537) 1000000)), ((mkRat (693303) 1000000), (mkRat (966537) 1000000)), ((mkRat (284347) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (231101) 500000), (mkRat (654129) 1000000)), ((mkRat (93) 1000), (mkRat (42559) 250000)), ((mkRat (531191) 1000000), (mkRat (900617) 1000000)), ((mkRat (279) 1000), (mkRat (646681) 1000000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (805769) 1000000), 1), ((mkRat (23587) 62500), (mkRat (6581) 8000)), ((mkRat (287991) 500000), (mkRat (861687) 1000000))]
theorem bittt_node_rpmpppmpmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox5 bittt_node_rpmpppmpmStage0CutData6 = some bittt_node_rpmpppmpmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData7 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpppmpmStage0CutBox7 : Box := [((mkRat (693303) 1000000), (mkRat (966537) 1000000)), ((mkRat (693303) 1000000), (mkRat (966537) 1000000)), ((mkRat (284347) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (48529) 200000)), ((mkRat (231101) 500000), (mkRat (303579) 500000)), ((mkRat (93) 1000), (mkRat (42559) 250000)), ((mkRat (531191) 1000000), (mkRat (900617) 1000000)), ((mkRat (279) 1000), (mkRat (646681) 1000000)), ((mkRat (314101) 500000), 1), ((mkRat (25609) 40000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (826169) 1000000), 1), ((mkRat (23587) 62500), (mkRat (6581) 8000)), ((mkRat (287991) 500000), (mkRat (861687) 1000000))]
theorem bittt_node_rpmpppmpmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox6 bittt_node_rpmpppmpmStage0CutData7 = some bittt_node_rpmpppmpmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData8 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpppmpmStage0CutBox8 : Box := [((mkRat (693303) 1000000), (mkRat (966537) 1000000)), ((mkRat (693303) 1000000), (mkRat (966537) 1000000)), ((mkRat (288659) 1000000), (mkRat (91249) 226750)), ((mkRat (96219) 1000000), (mkRat (48529) 200000)), ((mkRat (231101) 500000), (mkRat (303579) 500000)), ((mkRat (93) 1000), (mkRat (42559) 250000)), ((mkRat (531191) 1000000), (mkRat (900617) 1000000)), ((mkRat (279) 1000), (mkRat (629761) 1000000)), ((mkRat (373507) 500000), 1), ((mkRat (25609) 40000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (166509) 200000), 1), ((mkRat (23587) 62500), (mkRat (6581) 8000)), ((mkRat (287991) 500000), (mkRat (861687) 1000000))]
theorem bittt_node_rpmpppmpmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox7 bittt_node_rpmpppmpmStage0CutData8 = some bittt_node_rpmpppmpmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData9 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpppmpmStage0CutBox9 : Box := [((mkRat (693303) 1000000), (mkRat (182519) 200000)), ((mkRat (693303) 1000000), (mkRat (966537) 1000000)), ((mkRat (288659) 1000000), (mkRat (91249) 226750)), ((mkRat (96219) 1000000), (mkRat (48529) 200000)), ((mkRat (231101) 500000), (mkRat (303579) 500000)), ((mkRat (96219) 1000000), (mkRat (42559) 250000)), ((mkRat (531191) 1000000), (mkRat (900617) 1000000)), ((mkRat (279) 1000), (mkRat (629761) 1000000)), ((mkRat (373507) 500000), 1), ((mkRat (25609) 40000), (mkRat (875263) 1000000)), ((mkRat (97687) 200000), (mkRat (168357) 200000)), ((mkRat (166509) 200000), 1), ((mkRat (23587) 62500), (mkRat (6581) 8000)), ((mkRat (287991) 500000), (mkRat (861687) 1000000))]
theorem bittt_node_rpmpppmpmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox8 bittt_node_rpmpppmpmStage0CutData9 = some bittt_node_rpmpppmpmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData10 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpppmpmStage0CutBox10 : Box := [((mkRat (693303) 1000000), (mkRat (182519) 200000)), ((mkRat (693303) 1000000), (mkRat (966537) 1000000)), ((mkRat (288659) 1000000), (mkRat (91249) 226750)), ((mkRat (96219) 1000000), (mkRat (48529) 200000)), ((mkRat (231101) 500000), (mkRat (303579) 500000)), ((mkRat (96219) 1000000), (mkRat (42559) 250000)), ((mkRat (531191) 1000000), (mkRat (108023) 125000)), ((mkRat (288659) 1000000), (mkRat (629761) 1000000)), ((mkRat (373507) 500000), 1), ((mkRat (143383) 200000), (mkRat (875263) 1000000)), ((mkRat (97687) 200000), (mkRat (168357) 200000)), ((mkRat (166509) 200000), 1), ((mkRat (6292) 15625), (mkRat (6581) 8000)), ((mkRat (287991) 500000), (mkRat (427401) 500000))]
theorem bittt_node_rpmpppmpmStage0Cut10_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox9 bittt_node_rpmpppmpmStage0CutData10 = some bittt_node_rpmpppmpmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData11 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpppmpmStage0CutBox11 : Box := [((mkRat (693303) 1000000), (mkRat (182519) 200000)), ((mkRat (693303) 1000000), (mkRat (966537) 1000000)), ((mkRat (311647) 1000000), (mkRat (91249) 226750)), ((mkRat (96219) 1000000), (mkRat (48529) 200000)), ((mkRat (470201) 1000000), (mkRat (303579) 500000)), ((mkRat (96219) 1000000), (mkRat (42559) 250000)), ((mkRat (641951) 1000000), (mkRat (108023) 125000)), ((mkRat (288659) 1000000), (mkRat (629761) 1000000)), ((mkRat (373507) 500000), 1), ((mkRat (143383) 200000), (mkRat (875263) 1000000)), ((mkRat (97687) 200000), (mkRat (168357) 200000)), ((mkRat (166509) 200000), 1), ((mkRat (6292) 15625), (mkRat (201339) 250000)), ((mkRat (287991) 500000), (mkRat (427401) 500000))]
theorem bittt_node_rpmpppmpmStage0Cut11_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox10 bittt_node_rpmpppmpmStage0CutData11 = some bittt_node_rpmpppmpmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData12 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpppmpmStage0CutBox12 : Box := [((mkRat (693303) 1000000), (mkRat (182519) 200000)), ((mkRat (693303) 1000000), (mkRat (182519) 200000)), ((mkRat (311647) 1000000), (mkRat (91249) 226750)), ((mkRat (96219) 1000000), (mkRat (48529) 200000)), ((mkRat (470201) 1000000), (mkRat (303579) 500000)), ((mkRat (96219) 1000000), (mkRat (75667) 500000)), ((mkRat (641951) 1000000), (mkRat (108023) 125000)), ((mkRat (146531) 500000), (mkRat (615977) 1000000)), ((mkRat (373507) 500000), 1), ((mkRat (143383) 200000), (mkRat (875263) 1000000)), ((mkRat (97687) 200000), (mkRat (168357) 200000)), ((mkRat (166509) 200000), 1), ((mkRat (6292) 15625), (mkRat (201339) 250000)), ((mkRat (119401) 200000), (mkRat (427401) 500000))]
theorem bittt_node_rpmpppmpmStage0Cut12_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox11 bittt_node_rpmpppmpmStage0CutData12 = some bittt_node_rpmpppmpmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData13 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpppmpmStage0CutBox13 : Box := [((mkRat (693303) 1000000), (mkRat (182519) 200000)), ((mkRat (693303) 1000000), (mkRat (182519) 200000)), ((mkRat (311647) 1000000), (mkRat (400293) 1000000)), ((mkRat (96219) 1000000), (mkRat (3322) 15625)), ((mkRat (470201) 1000000), (mkRat (68067) 125000)), ((mkRat (96219) 1000000), (mkRat (75667) 500000)), ((mkRat (641951) 1000000), (mkRat (108023) 125000)), ((mkRat (340663) 1000000), (mkRat (615977) 1000000)), ((mkRat (373507) 500000), 1), ((mkRat (143383) 200000), (mkRat (875263) 1000000)), ((mkRat (97687) 200000), (mkRat (168357) 200000)), ((mkRat (852189) 1000000), 1), ((mkRat (6292) 15625), (mkRat (201339) 250000)), ((mkRat (119401) 200000), (mkRat (427401) 500000))]
theorem bittt_node_rpmpppmpmStage0Cut13_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox12 bittt_node_rpmpppmpmStage0CutData13 = some bittt_node_rpmpppmpmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData14 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpppmpmStage0CutBox14 : Box := [((mkRat (693303) 1000000), (mkRat (182519) 200000)), ((mkRat (696989) 1000000), (mkRat (182519) 200000)), ((mkRat (311647) 1000000), (mkRat (400293) 1000000)), ((mkRat (96219) 1000000), (mkRat (3322) 15625)), ((mkRat (470201) 1000000), (mkRat (68067) 125000)), ((mkRat (96219) 1000000), (mkRat (75667) 500000)), ((mkRat (641951) 1000000), (mkRat (108023) 125000)), ((mkRat (340663) 1000000), (mkRat (557933) 1000000)), ((mkRat (77717) 100000), 1), ((mkRat (752457) 1000000), (mkRat (875263) 1000000)), ((mkRat (97687) 200000), (mkRat (168357) 200000)), ((mkRat (852189) 1000000), 1), ((mkRat (6292) 15625), (mkRat (793033) 1000000)), ((mkRat (119401) 200000), (mkRat (427401) 500000))]
theorem bittt_node_rpmpppmpmStage0Cut14_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox13 bittt_node_rpmpppmpmStage0CutData14 = some bittt_node_rpmpppmpmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData15 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpppmpmStage0CutBox15 : Box := [((mkRat (693303) 1000000), (mkRat (182519) 200000)), ((mkRat (696989) 1000000), (mkRat (182519) 200000)), ((mkRat (311647) 1000000), (mkRat (400293) 1000000)), ((mkRat (101907) 1000000), (mkRat (3322) 15625)), ((mkRat (470201) 1000000), (mkRat (68067) 125000)), ((mkRat (96219) 1000000), (mkRat (75667) 500000)), ((mkRat (641951) 1000000), (mkRat (108023) 125000)), ((mkRat (340663) 1000000), (mkRat (557933) 1000000)), ((mkRat (77717) 100000), 1), ((mkRat (752457) 1000000), (mkRat (43657) 50000)), ((mkRat (253611) 500000), (mkRat (166999) 200000)), ((mkRat (868983) 1000000), 1), ((mkRat (6292) 15625), (mkRat (793033) 1000000)), ((mkRat (119401) 200000), (mkRat (427401) 500000))]
theorem bittt_node_rpmpppmpmStage0Cut15_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox14 bittt_node_rpmpppmpmStage0CutData15 = some bittt_node_rpmpppmpmStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData16 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpppmpmStage0CutBox16 : Box := [((mkRat (693303) 1000000), (mkRat (895331) 1000000)), ((mkRat (696989) 1000000), (mkRat (182519) 200000)), ((mkRat (311647) 1000000), (mkRat (400293) 1000000)), ((mkRat (101907) 1000000), (mkRat (3322) 15625)), ((mkRat (470201) 1000000), (mkRat (68067) 125000)), ((mkRat (101907) 1000000), (mkRat (75667) 500000)), ((mkRat (641951) 1000000), (mkRat (834371) 1000000)), ((mkRat (340663) 1000000), (mkRat (110977) 200000)), ((mkRat (77717) 100000), 1), ((mkRat (752457) 1000000), (mkRat (43657) 50000)), ((mkRat (253611) 500000), (mkRat (166999) 200000)), ((mkRat (868983) 1000000), 1), ((mkRat (426451) 1000000), (mkRat (793033) 1000000)), ((mkRat (119401) 200000), (mkRat (427401) 500000))]
theorem bittt_node_rpmpppmpmStage0Cut16_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox15 bittt_node_rpmpppmpmStage0CutData16 = some bittt_node_rpmpppmpmStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData17 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 80).take 5
def bittt_node_rpmpppmpmStage0CutBox17 : Box := [((mkRat (693303) 1000000), (mkRat (895331) 1000000)), ((mkRat (696989) 1000000), (mkRat (182519) 200000)), ((mkRat (89483) 250000), (mkRat (400293) 1000000)), ((mkRat (101907) 1000000), (mkRat (3322) 15625)), ((mkRat (48691) 100000), (mkRat (68067) 125000)), ((mkRat (101907) 1000000), (mkRat (75667) 500000)), ((mkRat (85199) 125000), (mkRat (834371) 1000000)), ((mkRat (172719) 500000), (mkRat (110977) 200000)), ((mkRat (77717) 100000), 1), ((mkRat (752457) 1000000), (mkRat (43657) 50000)), ((mkRat (253611) 500000), (mkRat (166999) 200000)), ((mkRat (868983) 1000000), 1), ((mkRat (426451) 1000000), (mkRat (793033) 1000000)), ((mkRat (119401) 200000), (mkRat (212651) 250000))]
theorem bittt_node_rpmpppmpmStage0Cut17_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox16 bittt_node_rpmpppmpmStage0CutData17 = some bittt_node_rpmpppmpmStage0CutBox17 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData18 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 85).take 5
def bittt_node_rpmpppmpmStage0CutBox18 : Box := [((mkRat (696989) 1000000), (mkRat (895331) 1000000)), ((mkRat (696989) 1000000), (mkRat (895331) 1000000)), ((mkRat (89483) 250000), (mkRat (79299) 200000)), ((mkRat (101907) 1000000), (mkRat (3322) 15625)), ((mkRat (48691) 100000), (mkRat (68067) 125000)), ((mkRat (101907) 1000000), (mkRat (62487) 500000)), ((mkRat (85199) 125000), (mkRat (834371) 1000000)), ((mkRat (172719) 500000), (mkRat (110977) 200000)), ((mkRat (77717) 100000), 1), ((mkRat (752457) 1000000), (mkRat (43657) 50000)), ((mkRat (253611) 500000), (mkRat (166999) 200000)), ((mkRat (868983) 1000000), 1), ((mkRat (426451) 1000000), (mkRat (793033) 1000000)), ((mkRat (156033) 250000), (mkRat (212651) 250000))]
theorem bittt_node_rpmpppmpmStage0Cut18_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox17 bittt_node_rpmpppmpmStage0CutData18 = some bittt_node_rpmpppmpmStage0CutBox18 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData19 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 90).take 5
def bittt_node_rpmpppmpmStage0CutBox19 : Box := [((mkRat (696989) 1000000), (mkRat (895331) 1000000)), ((mkRat (390283) 500000), (mkRat (895331) 1000000)), ((mkRat (89483) 250000), (mkRat (79299) 200000)), ((mkRat (101907) 1000000), (mkRat (155847) 1000000)), ((mkRat (48691) 100000), (mkRat (525631) 1000000)), ((mkRat (101907) 1000000), (mkRat (62487) 500000)), ((mkRat (85199) 125000), (mkRat (834371) 1000000)), ((mkRat (364253) 1000000), (mkRat (110977) 200000)), ((mkRat (77717) 100000), (mkRat (178387) 200000)), ((mkRat (752457) 1000000), (mkRat (43657) 50000)), ((mkRat (253611) 500000), (mkRat (166999) 200000)), ((mkRat (868983) 1000000), 1), ((mkRat (426451) 1000000), (mkRat (793033) 1000000)), ((mkRat (156033) 250000), (mkRat (212651) 250000))]
theorem bittt_node_rpmpppmpmStage0Cut19_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox18 bittt_node_rpmpppmpmStage0CutData19 = some bittt_node_rpmpppmpmStage0CutBox19 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData20 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 95).take 5
def bittt_node_rpmpppmpmStage0CutBox20 : Box := [((mkRat (696989) 1000000), (mkRat (895331) 1000000)), ((mkRat (390283) 500000), (mkRat (895331) 1000000)), ((mkRat (89483) 250000), (mkRat (79299) 200000)), ((mkRat (101907) 1000000), (mkRat (155847) 1000000)), ((mkRat (48691) 100000), (mkRat (525631) 1000000)), ((mkRat (101907) 1000000), (mkRat (62487) 500000)), ((mkRat (85199) 125000), (mkRat (834371) 1000000)), ((mkRat (364253) 1000000), (mkRat (523571) 1000000)), ((mkRat (833811) 1000000), (mkRat (178387) 200000)), ((mkRat (50453) 62500), (mkRat (43657) 50000)), ((mkRat (540819) 1000000), (mkRat (166999) 200000)), ((mkRat (476381) 500000), 1), ((mkRat (426451) 1000000), (mkRat (793033) 1000000)), ((mkRat (156033) 250000), (mkRat (212651) 250000))]
theorem bittt_node_rpmpppmpmStage0Cut20_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox19 bittt_node_rpmpppmpmStage0CutData20 = some bittt_node_rpmpppmpmStage0CutBox20 := by
  decide +kernel

def bittt_node_rpmpppmpmStage0CutData21 : List Cut := (bittt_node_rpmpppmpmStage0.coordinate.updates.drop 100).take 4
def bittt_node_rpmpppmpmStage0CutBox21 : Box := [((mkRat (390283) 500000), (mkRat (895331) 1000000)), ((mkRat (390283) 500000), (mkRat (895331) 1000000)), ((mkRat (89483) 250000), (mkRat (79299) 200000)), ((mkRat (101907) 1000000), (mkRat (155847) 1000000)), ((mkRat (48691) 100000), (mkRat (525631) 1000000)), ((mkRat (101907) 1000000), (mkRat (62487) 500000)), ((mkRat (85199) 125000), (mkRat (834371) 1000000)), ((mkRat (364253) 1000000), (mkRat (224789) 500000)), ((mkRat (833811) 1000000), (mkRat (178387) 200000)), ((mkRat (50453) 62500), (mkRat (43657) 50000)), ((mkRat (540819) 1000000), (mkRat (11797) 15625)), ((mkRat (476381) 500000), 1), ((mkRat (426451) 1000000), (mkRat (13531) 20000)), ((mkRat (156033) 250000), (mkRat (212651) 250000))]
theorem bittt_node_rpmpppmpmStage0Cut21_checked : fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0CutBox20 bittt_node_rpmpppmpmStage0CutData21 = some bittt_node_rpmpppmpmStage0CutBox21 := by
  decide +kernel

theorem bittt_node_rpmpppmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0.coordinate.updates = some bittt_node_rpmpppmpmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpppmpmStage0CutData1 ++ (bittt_node_rpmpppmpmStage0CutData2 ++ (bittt_node_rpmpppmpmStage0CutData3 ++ (bittt_node_rpmpppmpmStage0CutData4 ++ (bittt_node_rpmpppmpmStage0CutData5 ++ (bittt_node_rpmpppmpmStage0CutData6 ++ (bittt_node_rpmpppmpmStage0CutData7 ++ (bittt_node_rpmpppmpmStage0CutData8 ++ (bittt_node_rpmpppmpmStage0CutData9 ++ (bittt_node_rpmpppmpmStage0CutData10 ++ (bittt_node_rpmpppmpmStage0CutData11 ++ (bittt_node_rpmpppmpmStage0CutData12 ++ (bittt_node_rpmpppmpmStage0CutData13 ++ (bittt_node_rpmpppmpmStage0CutData14 ++ (bittt_node_rpmpppmpmStage0CutData15 ++ (bittt_node_rpmpppmpmStage0CutData16 ++ (bittt_node_rpmpppmpmStage0CutData17 ++ (bittt_node_rpmpppmpmStage0CutData18 ++ (bittt_node_rpmpppmpmStage0CutData19 ++ (bittt_node_rpmpppmpmStage0CutData20 ++ (bittt_node_rpmpppmpmStage0CutData21))))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpppmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpppmpmStage0CutBox21 = bittt_node_rpmpppmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0Input updates = some bittt_node_rpmpppmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut16_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut17_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut18_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut19_checked (fastRefineBox_compose bittt_node_rpmpppmpmStage0Cut20_checked (bittt_node_rpmpppmpmStage0Cut21_checked))))))))))))))))))))))

theorem bittt_node_rpmpppmpmStage0Coordinate_checked :
    bittt_node_rpmpppmpmStage0.coordinate.check .bittt bittt_node_rpmpppmpmStage0Input bittt_node_rpmpppmpmStage0Facts6 bittt_node_rpmpppmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpppmpmStage0Factors_checked bittt_node_rpmpppmpmStage0Cuts_checked

theorem bittt_node_rpmpppmpmStage0_checked : bittt_node_rpmpppmpmStage0.check .bittt bittt_node_rpmpppmpmStage0Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpppmpmStage0Signs_checked bittt_node_rpmpppmpmStage0Area_checked (bittt_node_rpmpppmpmStage0Records_eq ▸ bittt_node_rpmpppmpmStage0Coordinate_checked)

def bittt_node_rpmpppmpmEndInput : Box := [((mkRat (390283) 500000), (mkRat (895331) 1000000)), ((mkRat (390283) 500000), (mkRat (895331) 1000000)), ((mkRat (89483) 250000), (mkRat (79299) 200000)), ((mkRat (101907) 1000000), (mkRat (155847) 1000000)), ((mkRat (48691) 100000), (mkRat (525631) 1000000)), ((mkRat (101907) 1000000), (mkRat (62487) 500000)), ((mkRat (85199) 125000), (mkRat (834371) 1000000)), ((mkRat (364253) 1000000), (mkRat (224789) 500000)), ((mkRat (833811) 1000000), (mkRat (178387) 200000)), ((mkRat (50453) 62500), (mkRat (43657) 50000)), ((mkRat (540819) 1000000), (mkRat (11797) 15625)), ((mkRat (476381) 500000), 1), ((mkRat (426451) 1000000), (mkRat (13531) 20000)), ((mkRat (156033) 250000), (mkRat (212651) 250000))]

def bittt_node_rpmpppmpmEndFacts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpppmpmEndSignData1 : List SignStep := (bittt_node_rpmpppmpmEnd.signs.drop 0).take 8
def bittt_node_rpmpppmpmEndFacts1 : List SFact := bittt_node_rpmpppmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmpmEndFacts0
theorem bittt_node_rpmpppmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpppmpmEndInput bittt_node_rpmpppmpmEndFacts0 bittt_node_rpmpppmpmEndSignData1 = some bittt_node_rpmpppmpmEndFacts1 := by
  decide +kernel

def bittt_node_rpmpppmpmEndSignData2 : List SignStep := (bittt_node_rpmpppmpmEnd.signs.drop 8).take 8
def bittt_node_rpmpppmpmEndFacts2 : List SFact := bittt_node_rpmpppmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmpmEndFacts1
theorem bittt_node_rpmpppmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpppmpmEndInput bittt_node_rpmpppmpmEndFacts1 bittt_node_rpmpppmpmEndSignData2 = some bittt_node_rpmpppmpmEndFacts2 := by
  decide +kernel

def bittt_node_rpmpppmpmEndSignData3 : List SignStep := (bittt_node_rpmpppmpmEnd.signs.drop 16).take 8
def bittt_node_rpmpppmpmEndFacts3 : List SFact := bittt_node_rpmpppmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmpmEndFacts2
theorem bittt_node_rpmpppmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpppmpmEndInput bittt_node_rpmpppmpmEndFacts2 bittt_node_rpmpppmpmEndSignData3 = some bittt_node_rpmpppmpmEndFacts3 := by
  decide +kernel

def bittt_node_rpmpppmpmEndSignData4 : List SignStep := (bittt_node_rpmpppmpmEnd.signs.drop 24).take 8
def bittt_node_rpmpppmpmEndFacts4 : List SFact := bittt_node_rpmpppmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmpmEndFacts3
theorem bittt_node_rpmpppmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpppmpmEndInput bittt_node_rpmpppmpmEndFacts3 bittt_node_rpmpppmpmEndSignData4 = some bittt_node_rpmpppmpmEndFacts4 := by
  decide +kernel

def bittt_node_rpmpppmpmEndSignData5 : List SignStep := (bittt_node_rpmpppmpmEnd.signs.drop 32).take 8
def bittt_node_rpmpppmpmEndFacts5 : List SFact := bittt_node_rpmpppmpmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmpmEndFacts4
theorem bittt_node_rpmpppmpmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpppmpmEndInput bittt_node_rpmpppmpmEndFacts4 bittt_node_rpmpppmpmEndSignData5 = some bittt_node_rpmpppmpmEndFacts5 := by
  decide +kernel

def bittt_node_rpmpppmpmEndSignData6 : List SignStep := (bittt_node_rpmpppmpmEnd.signs.drop 40).take 8
def bittt_node_rpmpppmpmEndFacts6 : List SFact := bittt_node_rpmpppmpmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmpmEndFacts5
theorem bittt_node_rpmpppmpmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpppmpmEndInput bittt_node_rpmpppmpmEndFacts5 bittt_node_rpmpppmpmEndSignData6 = some bittt_node_rpmpppmpmEndFacts6 := by
  decide +kernel

def bittt_node_rpmpppmpmEndSignData7 : List SignStep := (bittt_node_rpmpppmpmEnd.signs.drop 48).take 2
def bittt_node_rpmpppmpmEndFacts7 : List SFact := bittt_node_rpmpppmpmEndSignData7.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmpmEndFacts6
theorem bittt_node_rpmpppmpmEndSigns7_checked :
    replaySigns .bittt bittt_node_rpmpppmpmEndInput bittt_node_rpmpppmpmEndFacts6 bittt_node_rpmpppmpmEndSignData7 = some bittt_node_rpmpppmpmEndFacts7 := by
  decide +kernel

theorem bittt_node_rpmpppmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpppmpmEndInput bittt_node_rpmpppmpmEndFacts0 bittt_node_rpmpppmpmEnd.signs = some bittt_node_rpmpppmpmEndFacts7 := by
  let chunks := bittt_node_rpmpppmpmEndSignData1 ++ (bittt_node_rpmpppmpmEndSignData2 ++ (bittt_node_rpmpppmpmEndSignData3 ++ (bittt_node_rpmpppmpmEndSignData4 ++ (bittt_node_rpmpppmpmEndSignData5 ++ (bittt_node_rpmpppmpmEndSignData6 ++ (bittt_node_rpmpppmpmEndSignData7))))))
  have hSteps : chunks = bittt_node_rpmpppmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpppmpmEndInput bittt_node_rpmpppmpmEndFacts0 steps = some bittt_node_rpmpppmpmEndFacts7)
    hSteps (replaySigns_compose bittt_node_rpmpppmpmEndSigns1_checked (replaySigns_compose bittt_node_rpmpppmpmEndSigns2_checked (replaySigns_compose bittt_node_rpmpppmpmEndSigns3_checked (replaySigns_compose bittt_node_rpmpppmpmEndSigns4_checked (replaySigns_compose bittt_node_rpmpppmpmEndSigns5_checked (replaySigns_compose bittt_node_rpmpppmpmEndSigns6_checked (bittt_node_rpmpppmpmEndSigns7_checked)))))))

theorem bittt_node_rpmpppmpmEndSeeds0_checked :
    (listSlice bittt_node_rpmpppmpmEnd.area.seeds (0,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmpmEndInput bittt_node_rpmpppmpmEndFacts7 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmEndSeeds_checked : bittt_node_rpmpppmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmpmEndInput bittt_node_rpmpppmpmEndFacts7 v kind) = true := by
  apply list_all_of_slices [(0, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppmpmEndSeeds0_checked]

def bittt_node_rpmpppmpmEndRecords : Array Endpoint := #[⟨27, true, ((mkRat (347) 500))⟩,
    ⟨28, true, ((mkRat (185923405823) 250000000000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨26, false, ((mkRat (201260560159) 500000000000))⟩,
    ⟨278, false, ((mkRat (16035084779) 50000000000))⟩,
    ⟨278, true, ((mkRat (33217) 100000))⟩]
theorem bittt_node_rpmpppmpmEndRecords_eq : bittt_node_rpmpppmpmEndRecords = bittt_node_rpmpppmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpppmpmEndArea0_checked :
    bittt_node_rpmpppmpmEnd.area.checkSlice .bittt bittt_node_rpmpppmpmEndInput bittt_node_rpmpppmpmEndFacts7 bittt_node_rpmpppmpmEndRecords (0,1) = true := by
  decide +kernel

theorem bittt_node_rpmpppmpmEndArea_checked :
    bittt_node_rpmpppmpmEnd.area.check .bittt bittt_node_rpmpppmpmEndInput bittt_node_rpmpppmpmEndFacts7 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpppmpmEndRecords [(0, 1)] bittt_node_rpmpppmpmEndRecords_eq (by decide +kernel) bittt_node_rpmpppmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppmpmEndArea0_checked]

theorem bittt_node_rpmpppmpmEnd_checked : bittt_node_rpmpppmpmEnd.check .bittt bittt_node_rpmpppmpmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpppmpmEndSigns_checked bittt_node_rpmpppmpmEndArea_checked
  rw [← bittt_node_rpmpppmpmEndRecords_eq]
  decide +kernel

def bittt_node_rpmpppmpm : Branch :=
  .refine bittt_node_rpmpppmpmStage0 (.area bittt_node_rpmpppmpmEnd)

theorem bittt_node_rpmpppmpm_checked : bittt_node_rpmpppmpm.check .bittt [((mkRat (21189) 50000), 1), ((mkRat (21189) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))] (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  change bittt_node_rpmpppmpmStage0.check .bittt bittt_node_rpmpppmpmStage0Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) && (bittt_node_rpmpppmpmEnd.check .bittt bittt_node_rpmpppmpmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmpppmpmStage0_checked, bittt_node_rpmpppmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
