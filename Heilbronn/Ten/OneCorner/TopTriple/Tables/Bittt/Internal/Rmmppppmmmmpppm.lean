module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmpppm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (1555023483) 28343750000)),
    .box (0, 3, 9) true ((mkRat (-18018097549) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-735786673) 11337500000)),
    .box (0, 4, 9) false ((mkRat (2996057097) 226750000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 6) false .box, ((mkRat (907) 1000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (813882097) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (8167843) 10000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (87875997379) 100000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (676632695223) 907000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (99301384719) 125000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [45, 23, 6], ⟨areaIndex (0, 3, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [47, 34, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (97093) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 10, 5, 6, 48], ⟨areaIndex (0, 3, 5), true, ((mkRat (174441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [7, 10, 6, 14, 48], ⟨areaIndex (0, 5, 7), true, ((mkRat (55393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [22, 4, 25, 2, 46], ⟨areaIndex (2, 3, 4), true, ((mkRat (63821) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [24, 54, 28, 4, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (6311) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [26, 0, 19, 4, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (127189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [23, 10, 29, 6, 52], ⟨areaIndex (4, 5, 8), true, ((mkRat (73051) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [16, 54, 18, 2, 17, 4, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (102811) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [23, 12, 28, 7, 24, 55, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (123841) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [2, 18, 56, 1, 4, 17, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (98459) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [26, 1, 8, 62, 5, 18, 45], ⟨areaIndex (1, 5, 8), true, ((mkRat (29747) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [62, 38, 29, 20, 63, 27, 49], ⟨areaIndex (4, 5, 9), true, ((mkRat (96459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [62, 54, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (3659) 10000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [60, 3, 6], ⟨areaIndex (0, 2, 4), true, ((mkRat (288811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [45, 54, 6], ⟨areaIndex (3, 4, 5), false, ((mkRat (72391) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [61, 6, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (309841) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [64, 6, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (282459) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 28, 61], ⟨areaIndex (3, 4, 5), true, ((mkRat (309841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [43, 21, 9, 1, 69, 20, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (56213) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [45, 24, 68, 57, 41, 42], ⟨areaIndex (0, 1, 6), false, ((mkRat (166021) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [53, 32, 13, 57, 14, 33, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (115269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [48, 59, 10, 6, 12, 35, 73], ⟨areaIndex (5, 6, 7), true, ((mkRat (116713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [67, 61, 28, 24, 4, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (65037) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [67, 61, 28, 24, 26, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (1) 8))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [51, 39, 34, 30, 58, 18, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (48501) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [71, 6, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (149213) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [28, 31, 74], ⟨areaIndex (3, 5, 7), true, ((mkRat (302713) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [70, 12, 28, 7, 24, 55, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (25473) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [80, 6, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (62673) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 28, 80], ⟨areaIndex (3, 4, 5), true, ((mkRat (62673) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [72, 21, 9, 1, 78, 77, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (116463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [45, 24, 81, 75, 41, 42], ⟨areaIndex (0, 1, 6), false, ((mkRat (413891) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [83, 6, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (302463) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [82, 12, 28, 7, 24, 55, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (127767) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 28, 86], ⟨areaIndex (3, 4, 5), true, ((mkRat (313767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [84, 21, 9, 1, 85, 77, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (58491) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [88, 6, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (151491) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [87, 12, 28, 7, 24, 55, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (127813) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 28, 90], ⟨areaIndex (3, 4, 5), true, ((mkRat (313813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [84, 21, 9, 1, 89, 77, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (1463) 12500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [92, 6, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (947) 3125))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [91, 12, 28, 7, 24, 55, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (127819) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [94, 6, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (313819) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 28, 94], ⟨areaIndex (3, 4, 5), true, ((mkRat (313819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [84, 21, 9, 1, 93, 77, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (117047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [45, 96, 6, 54, 45], ⟨areaIndex (0, 3, 5), false, ((mkRat (146133) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [97, 6, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (303047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [96, 10, 29, 6, 98], ⟨areaIndex (4, 5, 8), true, ((mkRat (32069) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [100, 6, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (69269) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [84, 21, 9, 1, 99, 77, 36], ⟨areaIndex (4, 5, 9), true, ((mkRat (14631) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [102, 6, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (37881) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 66 (0, 2, 4) true, [((mkRat (-288811) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 5 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 65 (0, 1, 3) false, [((mkRat (-3659) 10000), []), (1, [0])]⟩,
    ⟨.endpoint 101 (0, 4, 8) false, [((mkRat (-69269) 200000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 79 (3, 5, 7) false, [((mkRat (-302713) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 10 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 95 (0, 4, 6) false, [((mkRat (-313819) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 103 (0, 4, 9) false, [((mkRat (-37881) 125000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 29 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 35 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 76 (3, 6, 8) false, [((mkRat (-1) 8), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 30 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 7 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 22 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 19 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 34 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 28 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 6 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 98 (0, 3, 5) true, [((mkRat (146133) 250000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 8, 4, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 33 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 37 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 38 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩],
    [⟨0, 1, true, ((mkRat (288811) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (91407) 125000))⟩,
    ⟨2, 0, true, ((mkRat (3659) 10000))⟩,
    ⟨3, 10, true, ((mkRat (414351) 1000000))⟩,
    ⟨4, 4, false, ((mkRat (154103) 250000))⟩,
    ⟨4, 9, true, ((mkRat (433519) 1000000))⟩,
    ⟨5, 5, true, ((mkRat (197457) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (166589) 500000))⟩,
    ⟨7, 12, true, ((mkRat (342419) 1000000))⟩,
    ⟨8, 2, false, ((mkRat (261549) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (221269) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (887521) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (165297) 250000))⟩,
    ⟨10, 6, false, ((mkRat (436531) 500000))⟩,
    ⟨11, 13, true, ((mkRat (84787) 200000))⟩,
    ⟨12, 1, true, ((mkRat (355573) 1000000))⟩,
    ⟨13, 8, true, ((mkRat (734317) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (107221) 250000))⟩,
    ⟨14, 1, false, ((mkRat (962117) 1000000))⟩,
    ⟨15, 0, false, ((mkRat (180099) 200000))⟩,
    ⟨16, 0, true, ((mkRat (210151) 500000))⟩,
    ⟨17, 5, false, ((mkRat (8749) 12500))⟩,
    ⟨18, 12, false, ((mkRat (427233) 500000))⟩,
    ⟨19, 7, true, ((mkRat (21253) 100000))⟩,
    ⟨20, 4, true, ((mkRat (111363) 1000000))⟩,
    ⟨5, 5, true, ((mkRat (27183) 125000))⟩,
    ⟨21, 5, false, ((mkRat (128481) 200000))⟩,
    ⟨6, 6, true, ((mkRat (20849) 62500))⟩,
    ⟨7, 12, true, ((mkRat (342473) 1000000))⟩,
    ⟨8, 2, false, ((mkRat (55461) 250000))⟩,
    ⟨8, 4, false, ((mkRat (218669) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (890477) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (41321) 62500))⟩,
    ⟨10, 6, false, ((mkRat (846653) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (427347) 1000000))⟩,
    ⟨22, 1, false, ((mkRat (180099) 200000))⟩,
    ⟨23, 10, true, ((mkRat (55621) 125000))⟩,
    ⟨12, 1, true, ((mkRat (419213) 1000000))⟩,
    ⟨12, 2, true, ((mkRat (25819) 250000))⟩,
    ⟨24, 3, true, ((mkRat (25819) 250000))⟩,
    ⟨25, 10, false, ((mkRat (880599) 1000000))⟩,
    ⟨26, 9, false, ((mkRat (880359) 1000000))⟩,
    ⟨15, 0, false, ((mkRat (224421) 250000))⟩,
    ⟨16, 0, true, ((mkRat (4253) 10000))⟩,
    ⟨4, 9, true, ((mkRat (110981) 250000))⟩,
    ⟨27, 13, false, ((mkRat (880359) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (853139) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (45527) 200000))⟩,
    ⟨20, 4, true, ((mkRat (57729) 500000))⟩,
    ⟨5, 5, true, ((mkRat (222363) 1000000))⟩,
    ⟨21, 5, false, ((mkRat (633043) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (21083) 62500))⟩,
    ⟨7, 12, true, ((mkRat (173591) 500000))⟩,
    ⟨8, 2, false, ((mkRat (214329) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (26277) 125000))⟩,
    ⟨8, 11, true, ((mkRat (903937) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (657641) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (422023) 500000))⟩,
    ⟨11, 13, true, ((mkRat (87693) 200000))⟩,
    ⟨22, 1, false, ((mkRat (224421) 250000))⟩,
    ⟨28, 3, false, ((mkRat (197787) 500000))⟩,
    ⟨23, 10, true, ((mkRat (89929) 200000))⟩,
    ⟨29, 10, false, ((mkRat (440161) 500000))⟩,
    ⟨30, 9, false, ((mkRat (220079) 250000))⟩],
    [((mkRat (4253) 10000), (mkRat (224421) 250000)), ((mkRat (419213) 1000000), (mkRat (224421) 250000)), ((mkRat (25819) 250000), (mkRat (214329) 1000000)), ((mkRat (25819) 250000), (mkRat (197787) 500000)), ((mkRat (57729) 500000), (mkRat (26277) 125000)), ((mkRat (222363) 1000000), (mkRat (633043) 1000000)), ((mkRat (21083) 62500), (mkRat (422023) 500000)), ((mkRat (45527) 200000), (mkRat (657641) 1000000)), ((mkRat (734317) 1000000), 1), ((mkRat (110981) 250000), (mkRat (220079) 250000)), ((mkRat (89929) 200000), (mkRat (440161) 500000)), ((mkRat (903937) 1000000), 1), ((mkRat (173591) 500000), (mkRat (853139) 1000000)), ((mkRat (87693) 200000), (mkRat (880359) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmpppmStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-22163451867) 125000000000)),
    .box (0, 3, 6) true ((mkRat (-23365732433) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-255612571269) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-38591159533) 500000000000)),
    .box (0, 4, 9) false ((mkRat (532565533) 500000000000)),
    .box (1, 6, 8) true ((mkRat (21538615933) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-8995293709) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-8142312749) 50000000000)),
    .box (2, 5, 8) false ((mkRat (-39137414401) 200000000000)),
    .box (2, 5, 9) false ((mkRat (23530390483) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-58290871077) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-157100010601) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-146488501923) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (7727496613) 500000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (4295778223) 6250000000)),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (457608510077) 500000000000))),
    (.floor (0, 3, 5) true, ((mkRat (22163451867) 125000000000))),
    (.floor (0, 3, 8) true, ((mkRat (357629233031) 500000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (4257006487) 31250000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (8644508549) 50000000000))),
    (.floor (1, 3, 8) true, ((mkRat (12540806359) 40000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (3854297809) 25000000000))),
    (.floor (2, 3, 5) true, ((mkRat (23437559469) 250000000000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (224421) 250000))),
    (.cap (0, 2, 4) true .box, ((mkRat (224421) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (61833379239) 62500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (201119669377) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (196741750597) 250000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (53636550733) 62500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (389468973211) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [45, 4, 6], ⟨areaIndex (3, 4, 5), false, ((mkRat (719027) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [45, 23, 6], ⟨areaIndex (0, 3, 5), false, ((mkRat (123467) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [49, 34, 41], ⟨areaIndex (3, 5, 9), false, ((mkRat (296469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 9, 5, 6, 47], ⟨areaIndex (0, 3, 5), true, ((mkRat (192681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [7, 9, 6, 12, 47], ⟨areaIndex (0, 5, 7), true, ((mkRat (14373) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [24, 53, 27, 3, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (143297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [23, 9, 28, 6, 51], ⟨areaIndex (4, 5, 8), true, ((mkRat (7329) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [14, 6, 22, 0, 15, 3, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (118641) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [57, 8, 28, 0, 17, 6, 45], ⟨areaIndex (1, 5, 8), true, ((mkRat (128167) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [23, 11, 27, 7, 24, 54, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (62887) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [2, 18, 21, 1, 3, 15, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (120423) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [60, 38, 28, 20, 58, 26, 48], ⟨areaIndex (4, 5, 9), true, ((mkRat (51073) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [53, 42, 9, 33, 5, 40, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (23901) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [45, 53, 6], ⟨areaIndex (3, 4, 5), false, ((mkRat (351827) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [61, 6, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (144073) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [62, 13, 42], ⟨areaIndex (0, 7, 8), true, ((mkRat (61101) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 27, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (155887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 60, 53, 1, 64, 20, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (59589) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [45, 66, 6, 53, 45], ⟨areaIndex (0, 3, 5), false, ((mkRat (584561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [46, 30, 11, 55, 10, 29, 40], ⟨areaIndex (5, 6, 9), true, ((mkRat (57251) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [47, 56, 9, 6, 7, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (29529) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [63, 59, 27, 24, 3, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (146427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [63, 59, 27, 24, 25, 28], ⟨areaIndex (3, 6, 8), true, ((mkRat (64299) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [49, 41, 34, 29, 16, 18, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (51269) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [52, 69, 31, 27, 32, 39, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (122173) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [67, 6, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (152589) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [27, 31, 69], ⟨areaIndex (3, 5, 9), true, ((mkRat (150251) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [66, 9, 28, 6, 68], ⟨areaIndex (4, 5, 8), true, ((mkRat (40003) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [66, 11, 27, 7, 24, 70, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (32481) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 27, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (78981) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 60, 53, 1, 75, 73, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (12351) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [46, 30, 11, 71, 9, 28, 39], ⟨areaIndex (5, 6, 8), true, ((mkRat (49083) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [46, 30, 11, 71, 10, 76, 40], ⟨areaIndex (5, 6, 9), true, ((mkRat (116987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [47, 77, 9, 6, 11, 35, 74], ⟨areaIndex (5, 6, 7), true, ((mkRat (29607) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [80, 6, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (30951) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [27, 30, 83], ⟨areaIndex (3, 5, 7), true, ((mkRat (76107) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [27, 31, 82], ⟨areaIndex (3, 5, 9), true, ((mkRat (302987) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [79, 11, 27, 7, 24, 70, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (32601) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 27, 87], ⟨areaIndex (3, 4, 5), true, ((mkRat (79101) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 60, 53, 1, 84, 73, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (124091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [46, 30, 11, 71, 10, 86, 40], ⟨areaIndex (5, 6, 9), true, ((mkRat (4691) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [89, 6, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (310091) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [27, 31, 90], ⟨areaIndex (3, 5, 9), true, ((mkRat (12131) 40000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [88, 11, 27, 7, 24, 70, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (6523) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 27, 93], ⟨areaIndex (3, 4, 5), true, ((mkRat (15823) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 60, 53, 1, 91, 73, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (124169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [45, 94, 6, 53, 45], ⟨areaIndex (0, 3, 5), false, ((mkRat (4639) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [46, 30, 11, 71, 10, 92, 40], ⟨areaIndex (5, 6, 9), true, ((mkRat (29327) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [95, 6, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (310169) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [27, 31, 97], ⟨areaIndex (3, 5, 9), true, ((mkRat (75827) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [94, 9, 28, 6, 96], ⟨areaIndex (4, 5, 8), true, ((mkRat (20257) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [94, 11, 27, 7, 24, 70, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (65233) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [100, 6, 9], ⟨areaIndex (0, 4, 8), true, ((mkRat (43507) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 27, 101], ⟨areaIndex (3, 4, 5), true, ((mkRat (158233) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 60, 53, 1, 98, 73, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (6209) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [46, 30, 11, 71, 10, 99, 40], ⟨areaIndex (5, 6, 9), true, ((mkRat (1833) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [49, 81, 72, 27, 3, 6, 102], ⟨areaIndex (0, 4, 6), true, ((mkRat (82673) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [104, 6, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (15509) 50000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [27, 31, 105], ⟨areaIndex (3, 5, 9), true, ((mkRat (18957) 62500))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [103, 11, 27, 7, 24, 70, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (130467) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 27, 109], ⟨areaIndex (3, 4, 5), true, ((mkRat (316467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 60, 53, 1, 107, 73, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (124181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [45, 110, 6, 53, 45], ⟨areaIndex (0, 3, 5), false, ((mkRat (144967) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [111, 6, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (310181) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 7 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 36 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 19 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 85 (3, 5, 7) false, [((mkRat (-76107) 250000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 38 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 34 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 6 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 9 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 112 (0, 3, 5) true, [((mkRat (144967) 250000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 106 (0, 4, 6) false, [((mkRat (-82673) 250000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 113 (0, 4, 9) false, [((mkRat (-310181) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 28 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 35 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 108 (3, 5, 9) false, [((mkRat (-18957) 62500), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 72 (3, 6, 8) false, [((mkRat (-64299) 500000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 8, 4, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 37 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩],
    [⟨0, 1, true, ((mkRat (54239) 125000))⟩,
    ⟨0, 2, true, ((mkRat (103599) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (369923) 500000))⟩,
    ⟨2, 3, true, ((mkRat (103599) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (440133) 500000))⟩,
    ⟨4, 9, false, ((mkRat (440129) 500000))⟩,
    ⟨5, 0, false, ((mkRat (55817) 62500))⟩,
    ⟨6, 0, true, ((mkRat (221201) 500000))⟩,
    ⟨7, 9, true, ((mkRat (447763) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (440129) 500000))⟩,
    ⟨9, 12, false, ((mkRat (212881) 250000))⟩,
    ⟨10, 7, true, ((mkRat (229677) 1000000))⟩,
    ⟨11, 4, true, ((mkRat (29009) 250000))⟩,
    ⟨12, 5, true, ((mkRat (112403) 500000))⟩,
    ⟨13, 5, false, ((mkRat (156231) 250000))⟩,
    ⟨14, 6, true, ((mkRat (177243) 500000))⟩,
    ⟨15, 12, true, ((mkRat (71121) 200000))⟩,
    ⟨16, 2, false, ((mkRat (213349) 1000000))⟩,
    ⟨16, 4, false, ((mkRat (52401) 250000))⟩,
    ⟨16, 11, true, ((mkRat (226279) 250000))⟩,
    ⟨17, 7, false, ((mkRat (327621) 500000))⟩,
    ⟨18, 13, true, ((mkRat (116771) 250000))⟩,
    ⟨19, 6, false, ((mkRat (8397) 10000))⟩,
    ⟨20, 1, false, ((mkRat (55817) 62500))⟩,
    ⟨21, 3, false, ((mkRat (98839) 250000))⟩,
    ⟨22, 10, true, ((mkRat (450247) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (87181) 200000))⟩,
    ⟨0, 2, true, ((mkRat (52067) 500000))⟩,
    ⟨1, 8, true, ((mkRat (740387) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (52067) 500000))⟩,
    ⟨3, 10, false, ((mkRat (440087) 500000))⟩,
    ⟨4, 9, false, ((mkRat (880161) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (892893) 1000000))⟩,
    ⟨6, 0, true, ((mkRat (443693) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (448523) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (880161) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (211911) 250000))⟩,
    ⟨10, 7, true, ((mkRat (28903) 125000))⟩,
    ⟨11, 4, true, ((mkRat (116409) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (28171) 125000))⟩,
    ⟨13, 5, false, ((mkRat (624587) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (35477) 100000))⟩,
    ⟨15, 12, true, ((mkRat (17941) 50000))⟩,
    ⟨16, 2, false, ((mkRat (1703) 8000))⟩,
    ⟨16, 4, false, ((mkRat (41823) 200000))⟩,
    ⟨16, 11, true, ((mkRat (453003) 500000))⟩,
    ⟨17, 7, false, ((mkRat (655043) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (46831) 100000))⟩,
    ⟨19, 6, false, ((mkRat (26233) 31250))⟩,
    ⟨20, 1, false, ((mkRat (892893) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (78999) 200000))⟩,
    ⟨22, 10, true, ((mkRat (90073) 200000))⟩,
    ⟨23, 10, false, ((mkRat (880159) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (109219) 250000))⟩,
    ⟨0, 2, true, ((mkRat (20831) 200000))⟩,
    ⟨1, 8, true, ((mkRat (370353) 500000))⟩,
    ⟨2, 3, true, ((mkRat (20831) 200000))⟩,
    ⟨5, 0, false, ((mkRat (223193) 250000))⟩,
    ⟨6, 0, true, ((mkRat (444731) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (448689) 1000000))⟩,
    ⟨24, 13, false, ((mkRat (879247) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (847473) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (231431) 1000000))⟩,
    ⟨11, 4, true, ((mkRat (116473) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (56389) 250000))⟩,
    ⟨13, 5, false, ((mkRat (9756) 15625))⟩,
    ⟨14, 6, true, ((mkRat (88699) 250000))⟩,
    ⟨15, 12, true, ((mkRat (358957) 1000000))⟩,
    ⟨16, 2, false, ((mkRat (212779) 1000000))⟩,
    ⟨16, 4, false, ((mkRat (209073) 1000000))⟩,
    ⟨16, 11, true, ((mkRat (906109) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (468409) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (33577) 40000))⟩,
    ⟨20, 1, false, ((mkRat (223193) 250000))⟩,
    ⟨21, 3, false, ((mkRat (394981) 1000000))⟩,
    ⟨22, 10, true, ((mkRat (450389) 1000000))⟩],
    [((mkRat (444731) 1000000), (mkRat (223193) 250000)), ((mkRat (109219) 250000), (mkRat (223193) 250000)), ((mkRat (20831) 200000), (mkRat (212779) 1000000)), ((mkRat (20831) 200000), (mkRat (394981) 1000000)), ((mkRat (116473) 1000000), (mkRat (209073) 1000000)), ((mkRat (56389) 250000), (mkRat (9756) 15625)), ((mkRat (88699) 250000), (mkRat (33577) 40000)), ((mkRat (231431) 1000000), (mkRat (655043) 1000000)), ((mkRat (370353) 500000), 1), ((mkRat (448689) 1000000), (mkRat (880161) 1000000)), ((mkRat (450389) 1000000), (mkRat (880159) 1000000)), ((mkRat (906109) 1000000), 1), ((mkRat (358957) 1000000), (mkRat (847473) 1000000)), ((mkRat (468409) 1000000), (mkRat (879247) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmpppmStage0Input : Box := [((mkRat (66527) 200000), 1), ((mkRat (57083) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (4441) 40000), (mkRat (77267) 125000)), ((mkRat (6059) 31250), (mkRat (31839) 40000)), ((mkRat (82771) 250000), (mkRat (907) 1000)), ((mkRat (208169) 1000000), (mkRat (33073) 50000)), ((mkRat (734171) 1000000), 1), ((mkRat (107997) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (7029) 10000), 1), ((mkRat (42723) 125000), (mkRat (854549) 1000000)), ((mkRat (423351) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmmmpppmStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))

def bittt_node_rmmppppmmmmpppmStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmStage0Facts0
theorem bittt_node_rmmppppmmmmpppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts0 bittt_node_rmmppppmmmmpppmStage0SignData1 = some bittt_node_rmmppppmmmmpppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmStage0Facts1
theorem bittt_node_rmmppppmmmmpppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts1 bittt_node_rmmppppmmmmpppmStage0SignData2 = some bittt_node_rmmppppmmmmpppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmStage0Facts2
theorem bittt_node_rmmppppmmmmpppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts2 bittt_node_rmmppppmmmmpppmStage0SignData3 = some bittt_node_rmmppppmmmmpppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmStage0Facts3
theorem bittt_node_rmmppppmmmmpppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts3 bittt_node_rmmppppmmmmpppmStage0SignData4 = some bittt_node_rmmppppmmmmpppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmStage0.signs.drop 32).take 3
def bittt_node_rmmppppmmmmpppmStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmStage0Facts4
theorem bittt_node_rmmppppmmmmpppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts4 bittt_node_rmmppppmmmmpppmStage0SignData5 = some bittt_node_rmmppppmmmmpppmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts0 bittt_node_rmmppppmmmmpppmStage0.signs = some bittt_node_rmmppppmmmmpppmStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmStage0Signs4_checked (bittt_node_rmmppppmmmmpppmStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage0.area.seeds (48,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Seeds_checked : bittt_node_rmmppppmmmmpppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmStage0Seeds0_checked, bittt_node_rmmppppmmmmpppmStage0Seeds1_checked, bittt_node_rmmppppmmmmpppmStage0Seeds2_checked, bittt_node_rmmppppmmmmpppmStage0Seeds3_checked, bittt_node_rmmppppmmmmpppmStage0Seeds4_checked, bittt_node_rmmppppmmmmpppmStage0Seeds5_checked, bittt_node_rmmppppmmmmpppmStage0Seeds6_checked]

def bittt_node_rmmppppmmmmpppmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨16, false, ((mkRat (907) 1000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (813882097) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (8167843) 10000000))⟩,
    ⟨138, false, ((mkRat (87875997379) 100000000000))⟩,
    ⟨345, false, ((mkRat (676632695223) 907000000000))⟩,
    ⟨358, false, ((mkRat (99301384719) 125000000000))⟩,
    ⟨35, false, ((mkRat (619351) 1000000))⟩,
    ⟨39, false, ((mkRat (97093) 125000))⟩,
    ⟨35, true, ((mkRat (174441) 1000000))⟩,
    ⟨57, true, ((mkRat (55393) 500000))⟩,
    ⟨234, true, ((mkRat (63821) 500000))⟩,
    ⟨36, true, ((mkRat (6311) 50000))⟩,
    ⟨134, true, ((mkRat (127189) 1000000))⟩,
    ⟨458, true, ((mkRat (73051) 500000))⟩,
    ⟨245, true, ((mkRat (102811) 1000000))⟩,
    ⟨456, true, ((mkRat (123841) 1000000))⟩,
    ⟨135, true, ((mkRat (98459) 1000000))⟩,
    ⟨158, true, ((mkRat (29747) 250000))⟩,
    ⟨459, true, ((mkRat (96459) 1000000))⟩,
    ⟨13, true, ((mkRat (3659) 10000))⟩,
    ⟨24, true, ((mkRat (288811) 1000000))⟩,
    ⟨345, false, ((mkRat (72391) 100000))⟩,
    ⟨46, true, ((mkRat (309841) 1000000))⟩,
    ⟨49, true, ((mkRat (282459) 1000000))⟩,
    ⟨345, true, ((mkRat (309841) 1000000))⟩,
    ⟨459, true, ((mkRat (56213) 500000))⟩,
    ⟨16, false, ((mkRat (166021) 200000))⟩,
    ⟨678, true, ((mkRat (115269) 1000000))⟩,
    ⟨567, true, ((mkRat (116713) 1000000))⟩,
    ⟨36, true, ((mkRat (65037) 500000))⟩,
    ⟨368, true, ((mkRat (1) 8))⟩,
    ⟨149, true, ((mkRat (48501) 500000))⟩,
    ⟨49, true, ((mkRat (149213) 500000))⟩,
    ⟨357, true, ((mkRat (302713) 1000000))⟩,
    ⟨456, true, ((mkRat (25473) 200000))⟩,
    ⟨46, true, ((mkRat (62673) 200000))⟩,
    ⟨345, true, ((mkRat (62673) 200000))⟩,
    ⟨459, true, ((mkRat (116463) 1000000))⟩,
    ⟨16, false, ((mkRat (413891) 500000))⟩,
    ⟨49, true, ((mkRat (302463) 1000000))⟩,
    ⟨456, true, ((mkRat (127767) 1000000))⟩,
    ⟨345, true, ((mkRat (313767) 1000000))⟩,
    ⟨459, true, ((mkRat (58491) 500000))⟩,
    ⟨49, true, ((mkRat (151491) 500000))⟩,
    ⟨456, true, ((mkRat (127813) 1000000))⟩,
    ⟨345, true, ((mkRat (313813) 1000000))⟩,
    ⟨459, true, ((mkRat (1463) 12500))⟩,
    ⟨49, true, ((mkRat (947) 3125))⟩,
    ⟨456, true, ((mkRat (127819) 1000000))⟩,
    ⟨46, true, ((mkRat (313819) 1000000))⟩,
    ⟨345, true, ((mkRat (313819) 1000000))⟩,
    ⟨459, true, ((mkRat (117047) 1000000))⟩,
    ⟨35, false, ((mkRat (146133) 250000))⟩,
    ⟨49, true, ((mkRat (303047) 1000000))⟩,
    ⟨458, true, ((mkRat (32069) 200000))⟩,
    ⟨48, true, ((mkRat (69269) 200000))⟩,
    ⟨459, true, ((mkRat (14631) 125000))⟩,
    ⟨49, true, ((mkRat (37881) 125000))⟩]
theorem bittt_node_rmmppppmmmmpppmStage0Records_eq : bittt_node_rmmppppmmmmpppmStage0Records = bittt_node_rmmppppmmmmpppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmStage0Area0_checked :
    bittt_node_rmmppppmmmmpppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 bittt_node_rmmppppmmmmpppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Area1_checked :
    bittt_node_rmmppppmmmmpppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 bittt_node_rmmppppmmmmpppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Area2_checked :
    bittt_node_rmmppppmmmmpppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 bittt_node_rmmppppmmmmpppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Area3_checked :
    bittt_node_rmmppppmmmmpppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 bittt_node_rmmppppmmmmpppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Area4_checked :
    bittt_node_rmmppppmmmmpppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 bittt_node_rmmppppmmmmpppmStage0Records (48,4) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Area_checked :
    bittt_node_rmmppppmmmmpppmStage0.area.check .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 4)] bittt_node_rmmppppmmmmpppmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmStage0Area0_checked, bittt_node_rmmppppmmmmpppmStage0Area1_checked, bittt_node_rmmppppmmmmpppmStage0Area2_checked, bittt_node_rmmppppmmmmpppmStage0Area3_checked, bittt_node_rmmppppmmmmpppmStage0Area4_checked]

theorem bittt_node_rmmppppmmmmpppmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 bittt_node_rmmppppmmmmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 bittt_node_rmmppppmmmmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 bittt_node_rmmppppmmmmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 bittt_node_rmmppppmmmmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Factors_checked : bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 bittt_node_rmmppppmmmmpppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmStage0Factors0_checked, bittt_node_rmmppppmmmmpppmStage0Factors1_checked, bittt_node_rmmppppmmmmpppmStage0Factors2_checked, bittt_node_rmmppppmmmmpppmStage0Factors3_checked]

def bittt_node_rmmppppmmmmpppmStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmStage0CutBox1 : Box := [((mkRat (3659) 10000), 1), ((mkRat (288811) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (4441) 40000), (mkRat (154103) 250000)), ((mkRat (6059) 31250), (mkRat (31839) 40000)), ((mkRat (82771) 250000), (mkRat (907) 1000)), ((mkRat (208169) 1000000), (mkRat (33073) 50000)), ((mkRat (734171) 1000000), 1), ((mkRat (107997) 250000), (mkRat (11027) 12500)), ((mkRat (414351) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (42723) 125000), (mkRat (854549) 1000000)), ((mkRat (423351) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0CutData1 = some bittt_node_rmmppppmmmmpppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmStage0CutBox2 : Box := [((mkRat (3659) 10000), 1), ((mkRat (288811) 1000000), 1), ((mkRat (93) 1000), (mkRat (261549) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (4441) 40000), (mkRat (154103) 250000)), ((mkRat (197457) 1000000), (mkRat (31839) 40000)), ((mkRat (166589) 500000), (mkRat (907) 1000)), ((mkRat (208169) 1000000), (mkRat (33073) 50000)), ((mkRat (734171) 1000000), 1), ((mkRat (433519) 1000000), (mkRat (11027) 12500)), ((mkRat (414351) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (342419) 1000000), (mkRat (854549) 1000000)), ((mkRat (423351) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0CutBox1 bittt_node_rmmppppmmmmpppmStage0CutData2 = some bittt_node_rmmppppmmmmpppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmStage0CutBox3 : Box := [((mkRat (3659) 10000), 1), ((mkRat (288811) 1000000), 1), ((mkRat (93) 1000), (mkRat (261549) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (4441) 40000), (mkRat (221269) 1000000)), ((mkRat (197457) 1000000), (mkRat (31839) 40000)), ((mkRat (166589) 500000), (mkRat (436531) 500000)), ((mkRat (208169) 1000000), (mkRat (165297) 250000)), ((mkRat (734171) 1000000), 1), ((mkRat (433519) 1000000), (mkRat (11027) 12500)), ((mkRat (414351) 1000000), (mkRat (441077) 500000)), ((mkRat (887521) 1000000), 1), ((mkRat (342419) 1000000), (mkRat (854549) 1000000)), ((mkRat (84787) 200000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0CutBox2 bittt_node_rmmppppmmmmpppmStage0CutData3 = some bittt_node_rmmppppmmmmpppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmStage0CutBox4 : Box := [((mkRat (3659) 10000), (mkRat (180099) 200000)), ((mkRat (355573) 1000000), (mkRat (962117) 1000000)), ((mkRat (93) 1000), (mkRat (261549) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (4441) 40000), (mkRat (221269) 1000000)), ((mkRat (197457) 1000000), (mkRat (31839) 40000)), ((mkRat (166589) 500000), (mkRat (436531) 500000)), ((mkRat (208169) 1000000), (mkRat (165297) 250000)), ((mkRat (734317) 1000000), 1), ((mkRat (433519) 1000000), (mkRat (11027) 12500)), ((mkRat (107221) 250000), (mkRat (441077) 500000)), ((mkRat (887521) 1000000), 1), ((mkRat (342419) 1000000), (mkRat (854549) 1000000)), ((mkRat (84787) 200000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0CutBox3 bittt_node_rmmppppmmmmpppmStage0CutData4 = some bittt_node_rmmppppmmmmpppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmStage0CutBox5 : Box := [((mkRat (210151) 500000), (mkRat (180099) 200000)), ((mkRat (355573) 1000000), (mkRat (962117) 1000000)), ((mkRat (93) 1000), (mkRat (261549) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (111363) 1000000), (mkRat (221269) 1000000)), ((mkRat (197457) 1000000), (mkRat (8749) 12500)), ((mkRat (166589) 500000), (mkRat (436531) 500000)), ((mkRat (21253) 100000), (mkRat (165297) 250000)), ((mkRat (734317) 1000000), 1), ((mkRat (433519) 1000000), (mkRat (11027) 12500)), ((mkRat (107221) 250000), (mkRat (441077) 500000)), ((mkRat (887521) 1000000), 1), ((mkRat (342419) 1000000), (mkRat (427233) 500000)), ((mkRat (84787) 200000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0CutBox4 bittt_node_rmmppppmmmmpppmStage0CutData5 = some bittt_node_rmmppppmmmmpppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmStage0CutBox6 : Box := [((mkRat (210151) 500000), (mkRat (180099) 200000)), ((mkRat (355573) 1000000), (mkRat (962117) 1000000)), ((mkRat (93) 1000), (mkRat (55461) 250000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (111363) 1000000), (mkRat (221269) 1000000)), ((mkRat (27183) 125000), (mkRat (128481) 200000)), ((mkRat (20849) 62500), (mkRat (436531) 500000)), ((mkRat (21253) 100000), (mkRat (165297) 250000)), ((mkRat (734317) 1000000), 1), ((mkRat (433519) 1000000), (mkRat (11027) 12500)), ((mkRat (107221) 250000), (mkRat (441077) 500000)), ((mkRat (887521) 1000000), 1), ((mkRat (342473) 1000000), (mkRat (427233) 500000)), ((mkRat (84787) 200000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0CutBox5 bittt_node_rmmppppmmmmpppmStage0CutData6 = some bittt_node_rmmppppmmmmpppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppmStage0CutBox7 : Box := [((mkRat (210151) 500000), (mkRat (180099) 200000)), ((mkRat (355573) 1000000), (mkRat (962117) 1000000)), ((mkRat (93) 1000), (mkRat (55461) 250000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (111363) 1000000), (mkRat (218669) 1000000)), ((mkRat (27183) 125000), (mkRat (128481) 200000)), ((mkRat (20849) 62500), (mkRat (846653) 1000000)), ((mkRat (21253) 100000), (mkRat (41321) 62500)), ((mkRat (734317) 1000000), 1), ((mkRat (433519) 1000000), (mkRat (11027) 12500)), ((mkRat (107221) 250000), (mkRat (441077) 500000)), ((mkRat (890477) 1000000), 1), ((mkRat (342473) 1000000), (mkRat (427233) 500000)), ((mkRat (427347) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0CutBox6 bittt_node_rmmppppmmmmpppmStage0CutData7 = some bittt_node_rmmppppmmmmpppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmpppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmpppmStage0CutBox8 : Box := [((mkRat (210151) 500000), (mkRat (180099) 200000)), ((mkRat (419213) 1000000), (mkRat (180099) 200000)), ((mkRat (25819) 250000), (mkRat (55461) 250000)), ((mkRat (25819) 250000), (mkRat (91249) 226750)), ((mkRat (111363) 1000000), (mkRat (218669) 1000000)), ((mkRat (27183) 125000), (mkRat (128481) 200000)), ((mkRat (20849) 62500), (mkRat (846653) 1000000)), ((mkRat (21253) 100000), (mkRat (41321) 62500)), ((mkRat (734317) 1000000), 1), ((mkRat (433519) 1000000), (mkRat (11027) 12500)), ((mkRat (55621) 125000), (mkRat (441077) 500000)), ((mkRat (890477) 1000000), 1), ((mkRat (342473) 1000000), (mkRat (427233) 500000)), ((mkRat (427347) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0CutBox7 bittt_node_rmmppppmmmmpppmStage0CutData8 = some bittt_node_rmmppppmmmmpppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0CutData9 : List Cut := (bittt_node_rmmppppmmmmpppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmpppmStage0CutBox9 : Box := [((mkRat (4253) 10000), (mkRat (224421) 250000)), ((mkRat (419213) 1000000), (mkRat (180099) 200000)), ((mkRat (25819) 250000), (mkRat (55461) 250000)), ((mkRat (25819) 250000), (mkRat (91249) 226750)), ((mkRat (111363) 1000000), (mkRat (218669) 1000000)), ((mkRat (27183) 125000), (mkRat (128481) 200000)), ((mkRat (20849) 62500), (mkRat (846653) 1000000)), ((mkRat (21253) 100000), (mkRat (41321) 62500)), ((mkRat (734317) 1000000), 1), ((mkRat (110981) 250000), (mkRat (880359) 1000000)), ((mkRat (55621) 125000), (mkRat (880599) 1000000)), ((mkRat (890477) 1000000), 1), ((mkRat (342473) 1000000), (mkRat (427233) 500000)), ((mkRat (427347) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0CutBox8 bittt_node_rmmppppmmmmpppmStage0CutData9 = some bittt_node_rmmppppmmmmpppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0CutData10 : List Cut := (bittt_node_rmmppppmmmmpppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmpppmStage0CutBox10 : Box := [((mkRat (4253) 10000), (mkRat (224421) 250000)), ((mkRat (419213) 1000000), (mkRat (180099) 200000)), ((mkRat (25819) 250000), (mkRat (55461) 250000)), ((mkRat (25819) 250000), (mkRat (91249) 226750)), ((mkRat (57729) 500000), (mkRat (218669) 1000000)), ((mkRat (222363) 1000000), (mkRat (128481) 200000)), ((mkRat (20849) 62500), (mkRat (846653) 1000000)), ((mkRat (45527) 200000), (mkRat (41321) 62500)), ((mkRat (734317) 1000000), 1), ((mkRat (110981) 250000), (mkRat (880359) 1000000)), ((mkRat (55621) 125000), (mkRat (880599) 1000000)), ((mkRat (890477) 1000000), 1), ((mkRat (342473) 1000000), (mkRat (853139) 1000000)), ((mkRat (427347) 1000000), (mkRat (880359) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0CutBox9 bittt_node_rmmppppmmmmpppmStage0CutData10 = some bittt_node_rmmppppmmmmpppmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0CutData11 : List Cut := (bittt_node_rmmppppmmmmpppmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmpppmStage0CutBox11 : Box := [((mkRat (4253) 10000), (mkRat (224421) 250000)), ((mkRat (419213) 1000000), (mkRat (180099) 200000)), ((mkRat (25819) 250000), (mkRat (214329) 1000000)), ((mkRat (25819) 250000), (mkRat (91249) 226750)), ((mkRat (57729) 500000), (mkRat (26277) 125000)), ((mkRat (222363) 1000000), (mkRat (633043) 1000000)), ((mkRat (21083) 62500), (mkRat (846653) 1000000)), ((mkRat (45527) 200000), (mkRat (41321) 62500)), ((mkRat (734317) 1000000), 1), ((mkRat (110981) 250000), (mkRat (880359) 1000000)), ((mkRat (55621) 125000), (mkRat (880599) 1000000)), ((mkRat (890477) 1000000), 1), ((mkRat (173591) 500000), (mkRat (853139) 1000000)), ((mkRat (427347) 1000000), (mkRat (880359) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0CutBox10 bittt_node_rmmppppmmmmpppmStage0CutData11 = some bittt_node_rmmppppmmmmpppmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0CutData12 : List Cut := (bittt_node_rmmppppmmmmpppmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmpppmStage0CutBox12 : Box := [((mkRat (4253) 10000), (mkRat (224421) 250000)), ((mkRat (419213) 1000000), (mkRat (224421) 250000)), ((mkRat (25819) 250000), (mkRat (214329) 1000000)), ((mkRat (25819) 250000), (mkRat (91249) 226750)), ((mkRat (57729) 500000), (mkRat (26277) 125000)), ((mkRat (222363) 1000000), (mkRat (633043) 1000000)), ((mkRat (21083) 62500), (mkRat (422023) 500000)), ((mkRat (45527) 200000), (mkRat (657641) 1000000)), ((mkRat (734317) 1000000), 1), ((mkRat (110981) 250000), (mkRat (880359) 1000000)), ((mkRat (55621) 125000), (mkRat (880599) 1000000)), ((mkRat (903937) 1000000), 1), ((mkRat (173591) 500000), (mkRat (853139) 1000000)), ((mkRat (87693) 200000), (mkRat (880359) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0CutBox11 bittt_node_rmmppppmmmmpppmStage0CutData12 = some bittt_node_rmmppppmmmmpppmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage0CutData13 : List Cut := (bittt_node_rmmppppmmmmpppmStage0.coordinate.updates.drop 60).take 4
def bittt_node_rmmppppmmmmpppmStage0CutBox13 : Box := [((mkRat (4253) 10000), (mkRat (224421) 250000)), ((mkRat (419213) 1000000), (mkRat (224421) 250000)), ((mkRat (25819) 250000), (mkRat (214329) 1000000)), ((mkRat (25819) 250000), (mkRat (197787) 500000)), ((mkRat (57729) 500000), (mkRat (26277) 125000)), ((mkRat (222363) 1000000), (mkRat (633043) 1000000)), ((mkRat (21083) 62500), (mkRat (422023) 500000)), ((mkRat (45527) 200000), (mkRat (657641) 1000000)), ((mkRat (734317) 1000000), 1), ((mkRat (110981) 250000), (mkRat (220079) 250000)), ((mkRat (89929) 200000), (mkRat (440161) 500000)), ((mkRat (903937) 1000000), 1), ((mkRat (173591) 500000), (mkRat (853139) 1000000)), ((mkRat (87693) 200000), (mkRat (880359) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0CutBox12 bittt_node_rmmppppmmmmpppmStage0CutData13 = some bittt_node_rmmppppmmmmpppmStage0CutBox13 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmStage0CutData1 ++ (bittt_node_rmmppppmmmmpppmStage0CutData2 ++ (bittt_node_rmmppppmmmmpppmStage0CutData3 ++ (bittt_node_rmmppppmmmmpppmStage0CutData4 ++ (bittt_node_rmmppppmmmmpppmStage0CutData5 ++ (bittt_node_rmmppppmmmmpppmStage0CutData6 ++ (bittt_node_rmmppppmmmmpppmStage0CutData7 ++ (bittt_node_rmmppppmmmmpppmStage0CutData8 ++ (bittt_node_rmmppppmmmmpppmStage0CutData9 ++ (bittt_node_rmmppppmmmmpppmStage0CutData10 ++ (bittt_node_rmmppppmmmmpppmStage0CutData11 ++ (bittt_node_rmmppppmmmmpppmStage0CutData12 ++ (bittt_node_rmmppppmmmmpppmStage0CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmStage0CutBox13 = bittt_node_rmmppppmmmmpppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0Input updates = some bittt_node_rmmppppmmmmpppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage0Cut12_checked (bittt_node_rmmppppmmmmpppmStage0Cut13_checked))))))))))))))

theorem bittt_node_rmmppppmmmmpppmStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmStage0Input bittt_node_rmmppppmmmmpppmStage0Facts5 bittt_node_rmmppppmmmmpppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmStage0Factors_checked bittt_node_rmmppppmmmmpppmStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmStage0_checked : bittt_node_rmmppppmmmmpppmStage0.check .bittt bittt_node_rmmppppmmmmpppmStage0Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmStage0Signs_checked bittt_node_rmmppppmmmmpppmStage0Area_checked (bittt_node_rmmppppmmmmpppmStage0Records_eq ▸ bittt_node_rmmppppmmmmpppmStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmStage1Input : Box := [((mkRat (4253) 10000), (mkRat (224421) 250000)), ((mkRat (419213) 1000000), (mkRat (224421) 250000)), ((mkRat (25819) 250000), (mkRat (214329) 1000000)), ((mkRat (25819) 250000), (mkRat (197787) 500000)), ((mkRat (57729) 500000), (mkRat (26277) 125000)), ((mkRat (222363) 1000000), (mkRat (633043) 1000000)), ((mkRat (21083) 62500), (mkRat (422023) 500000)), ((mkRat (45527) 200000), (mkRat (657641) 1000000)), ((mkRat (734317) 1000000), 1), ((mkRat (110981) 250000), (mkRat (220079) 250000)), ((mkRat (89929) 200000), (mkRat (440161) 500000)), ((mkRat (903937) 1000000), 1), ((mkRat (173591) 500000), (mkRat (853139) 1000000)), ((mkRat (87693) 200000), (mkRat (880359) 1000000))]

def bittt_node_rmmppppmmmmpppmStage1Facts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))

def bittt_node_rmmppppmmmmpppmStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmStage1Facts0
theorem bittt_node_rmmppppmmmmpppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts0 bittt_node_rmmppppmmmmpppmStage1SignData1 = some bittt_node_rmmppppmmmmpppmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmStage1Facts1
theorem bittt_node_rmmppppmmmmpppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts1 bittt_node_rmmppppmmmmpppmStage1SignData2 = some bittt_node_rmmppppmmmmpppmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmStage1Facts2
theorem bittt_node_rmmppppmmmmpppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts2 bittt_node_rmmppppmmmmpppmStage1SignData3 = some bittt_node_rmmppppmmmmpppmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmStage1Facts3
theorem bittt_node_rmmppppmmmmpppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts3 bittt_node_rmmppppmmmmpppmStage1SignData4 = some bittt_node_rmmppppmmmmpppmStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmStage1Facts4
theorem bittt_node_rmmppppmmmmpppmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts4 bittt_node_rmmppppmmmmpppmStage1SignData5 = some bittt_node_rmmppppmmmmpppmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts0 bittt_node_rmmppppmmmmpppmStage1.signs = some bittt_node_rmmppppmmmmpppmStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmStage1SignData1 ++ (bittt_node_rmmppppmmmmpppmStage1SignData2 ++ (bittt_node_rmmppppmmmmpppmStage1SignData3 ++ (bittt_node_rmmppppmmmmpppmStage1SignData4 ++ (bittt_node_rmmppppmmmmpppmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts0 steps = some bittt_node_rmmppppmmmmpppmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmStage1Signs4_checked (bittt_node_rmmppppmmmmpppmStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage1.area.seeds (48,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Seeds_checked : bittt_node_rmmppppmmmmpppmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmStage1Seeds0_checked, bittt_node_rmmppppmmmmpppmStage1Seeds1_checked, bittt_node_rmmppppmmmmpppmStage1Seeds2_checked, bittt_node_rmmppppmmmmpppmStage1Seeds3_checked, bittt_node_rmmppppmmmmpppmStage1Seeds4_checked, bittt_node_rmmppppmmmmpppmStage1Seeds5_checked, bittt_node_rmmppppmmmmpppmStage1Seeds6_checked]

def bittt_node_rmmppppmmmmpppmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (457608510077) 500000000000))⟩,
    ⟨35, true, ((mkRat (22163451867) 125000000000))⟩,
    ⟨38, true, ((mkRat (357629233031) 500000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (4257006487) 31250000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (8644508549) 50000000000))⟩,
    ⟨138, true, ((mkRat (12540806359) 40000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (3854297809) 25000000000))⟩,
    ⟨235, true, ((mkRat (23437559469) 250000000000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (224421) 250000))⟩,
    ⟨24, false, ((mkRat (224421) 250000))⟩,
    ⟨34, false, ((mkRat (61833379239) 62500000000))⟩,
    ⟨37, false, ((mkRat (201119669377) 250000000000))⟩,
    ⟨48, false, ((mkRat (196741750597) 250000000000))⟩,
    ⟨138, false, ((mkRat (53636550733) 62500000000))⟩,
    ⟨358, false, ((mkRat (389468973211) 500000000000))⟩,
    ⟨345, false, ((mkRat (719027) 1000000))⟩,
    ⟨35, false, ((mkRat (123467) 200000))⟩,
    ⟨359, false, ((mkRat (296469) 500000))⟩,
    ⟨35, true, ((mkRat (192681) 1000000))⟩,
    ⟨57, true, ((mkRat (14373) 125000))⟩,
    ⟨36, true, ((mkRat (143297) 1000000))⟩,
    ⟨458, true, ((mkRat (7329) 50000))⟩,
    ⟨135, true, ((mkRat (118641) 1000000))⟩,
    ⟨158, true, ((mkRat (128167) 1000000))⟩,
    ⟨456, true, ((mkRat (62887) 500000))⟩,
    ⟨135, true, ((mkRat (120423) 1000000))⟩,
    ⟨459, true, ((mkRat (51073) 500000))⟩,
    ⟨79, true, ((mkRat (23901) 200000))⟩,
    ⟨345, false, ((mkRat (351827) 500000))⟩,
    ⟨49, true, ((mkRat (144073) 500000))⟩,
    ⟨78, true, ((mkRat (61101) 200000))⟩,
    ⟨345, true, ((mkRat (155887) 500000))⟩,
    ⟨459, true, ((mkRat (59589) 500000))⟩,
    ⟨35, false, ((mkRat (584561) 1000000))⟩,
    ⟨569, true, ((mkRat (57251) 500000))⟩,
    ⟨57, true, ((mkRat (29529) 250000))⟩,
    ⟨36, true, ((mkRat (146427) 1000000))⟩,
    ⟨368, true, ((mkRat (64299) 500000))⟩,
    ⟨149, true, ((mkRat (51269) 500000))⟩,
    ⟨678, true, ((mkRat (122173) 1000000))⟩,
    ⟨49, true, ((mkRat (152589) 500000))⟩,
    ⟨359, true, ((mkRat (150251) 500000))⟩,
    ⟨458, true, ((mkRat (40003) 250000))⟩,
    ⟨456, true, ((mkRat (32481) 250000))⟩,
    ⟨345, true, ((mkRat (78981) 250000))⟩,
    ⟨459, true, ((mkRat (12351) 100000))⟩,
    ⟨568, true, ((mkRat (49083) 250000))⟩,
    ⟨569, true, ((mkRat (116987) 1000000))⟩,
    ⟨567, true, ((mkRat (29607) 250000))⟩,
    ⟨49, true, ((mkRat (30951) 100000))⟩,
    ⟨357, true, ((mkRat (76107) 250000))⟩,
    ⟨359, true, ((mkRat (302987) 1000000))⟩,
    ⟨456, true, ((mkRat (32601) 250000))⟩,
    ⟨345, true, ((mkRat (79101) 250000))⟩,
    ⟨459, true, ((mkRat (124091) 1000000))⟩,
    ⟨569, true, ((mkRat (4691) 40000))⟩,
    ⟨49, true, ((mkRat (310091) 1000000))⟩,
    ⟨359, true, ((mkRat (12131) 40000))⟩,
    ⟨456, true, ((mkRat (6523) 50000))⟩,
    ⟨345, true, ((mkRat (15823) 50000))⟩,
    ⟨459, true, ((mkRat (124169) 1000000))⟩,
    ⟨35, false, ((mkRat (4639) 8000))⟩,
    ⟨569, true, ((mkRat (29327) 250000))⟩,
    ⟨49, true, ((mkRat (310169) 1000000))⟩,
    ⟨359, true, ((mkRat (75827) 250000))⟩,
    ⟨458, true, ((mkRat (20257) 125000))⟩,
    ⟨456, true, ((mkRat (65233) 500000))⟩,
    ⟨48, true, ((mkRat (43507) 125000))⟩,
    ⟨345, true, ((mkRat (158233) 500000))⟩,
    ⟨459, true, ((mkRat (6209) 50000))⟩,
    ⟨569, true, ((mkRat (1833) 15625))⟩,
    ⟨46, true, ((mkRat (82673) 250000))⟩,
    ⟨49, true, ((mkRat (15509) 50000))⟩,
    ⟨359, true, ((mkRat (18957) 62500))⟩,
    ⟨456, true, ((mkRat (130467) 1000000))⟩,
    ⟨345, true, ((mkRat (316467) 1000000))⟩,
    ⟨459, true, ((mkRat (124181) 1000000))⟩,
    ⟨35, false, ((mkRat (144967) 250000))⟩,
    ⟨49, true, ((mkRat (310181) 1000000))⟩]
theorem bittt_node_rmmppppmmmmpppmStage1Records_eq : bittt_node_rmmppppmmmmpppmStage1Records = bittt_node_rmmppppmmmmpppmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmStage1Area0_checked :
    bittt_node_rmmppppmmmmpppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 bittt_node_rmmppppmmmmpppmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Area1_checked :
    bittt_node_rmmppppmmmmpppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 bittt_node_rmmppppmmmmpppmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Area2_checked :
    bittt_node_rmmppppmmmmpppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 bittt_node_rmmppppmmmmpppmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Area3_checked :
    bittt_node_rmmppppmmmmpppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 bittt_node_rmmppppmmmmpppmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Area4_checked :
    bittt_node_rmmppppmmmmpppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 bittt_node_rmmppppmmmmpppmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Area5_checked :
    bittt_node_rmmppppmmmmpppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 bittt_node_rmmppppmmmmpppmStage1Records (60,4) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Area_checked :
    bittt_node_rmmppppmmmmpppmStage1.area.check .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 4)] bittt_node_rmmppppmmmmpppmStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmStage1Area0_checked, bittt_node_rmmppppmmmmpppmStage1Area1_checked, bittt_node_rmmppppmmmmpppmStage1Area2_checked, bittt_node_rmmppppmmmmpppmStage1Area3_checked, bittt_node_rmmppppmmmmpppmStage1Area4_checked, bittt_node_rmmppppmmmmpppmStage1Area5_checked]

theorem bittt_node_rmmppppmmmmpppmStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 bittt_node_rmmppppmmmmpppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 bittt_node_rmmppppmmmmpppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 bittt_node_rmmppppmmmmpppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmStage1.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 bittt_node_rmmppppmmmmpppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Factors_checked : bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 bittt_node_rmmppppmmmmpppmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmStage1Factors0_checked, bittt_node_rmmppppmmmmpppmStage1Factors1_checked, bittt_node_rmmppppmmmmpppmStage1Factors2_checked, bittt_node_rmmppppmmmmpppmStage1Factors3_checked]

def bittt_node_rmmppppmmmmpppmStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmStage1CutBox1 : Box := [((mkRat (4253) 10000), (mkRat (224421) 250000)), ((mkRat (54239) 125000), (mkRat (224421) 250000)), ((mkRat (103599) 1000000), (mkRat (214329) 1000000)), ((mkRat (103599) 1000000), (mkRat (197787) 500000)), ((mkRat (57729) 500000), (mkRat (26277) 125000)), ((mkRat (222363) 1000000), (mkRat (633043) 1000000)), ((mkRat (21083) 62500), (mkRat (422023) 500000)), ((mkRat (45527) 200000), (mkRat (657641) 1000000)), ((mkRat (369923) 500000), 1), ((mkRat (110981) 250000), (mkRat (220079) 250000)), ((mkRat (89929) 200000), (mkRat (440133) 500000)), ((mkRat (903937) 1000000), 1), ((mkRat (173591) 500000), (mkRat (853139) 1000000)), ((mkRat (87693) 200000), (mkRat (880359) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1CutData1 = some bittt_node_rmmppppmmmmpppmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmStage1CutBox2 : Box := [((mkRat (221201) 500000), (mkRat (55817) 62500)), ((mkRat (54239) 125000), (mkRat (224421) 250000)), ((mkRat (103599) 1000000), (mkRat (214329) 1000000)), ((mkRat (103599) 1000000), (mkRat (197787) 500000)), ((mkRat (57729) 500000), (mkRat (26277) 125000)), ((mkRat (222363) 1000000), (mkRat (633043) 1000000)), ((mkRat (21083) 62500), (mkRat (422023) 500000)), ((mkRat (45527) 200000), (mkRat (657641) 1000000)), ((mkRat (369923) 500000), 1), ((mkRat (447763) 1000000), (mkRat (440129) 500000)), ((mkRat (89929) 200000), (mkRat (440133) 500000)), ((mkRat (903937) 1000000), 1), ((mkRat (173591) 500000), (mkRat (853139) 1000000)), ((mkRat (87693) 200000), (mkRat (440129) 500000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1CutBox1 bittt_node_rmmppppmmmmpppmStage1CutData2 = some bittt_node_rmmppppmmmmpppmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmStage1CutBox3 : Box := [((mkRat (221201) 500000), (mkRat (55817) 62500)), ((mkRat (54239) 125000), (mkRat (224421) 250000)), ((mkRat (103599) 1000000), (mkRat (214329) 1000000)), ((mkRat (103599) 1000000), (mkRat (197787) 500000)), ((mkRat (29009) 250000), (mkRat (26277) 125000)), ((mkRat (112403) 500000), (mkRat (156231) 250000)), ((mkRat (21083) 62500), (mkRat (422023) 500000)), ((mkRat (229677) 1000000), (mkRat (657641) 1000000)), ((mkRat (369923) 500000), 1), ((mkRat (447763) 1000000), (mkRat (440129) 500000)), ((mkRat (89929) 200000), (mkRat (440133) 500000)), ((mkRat (903937) 1000000), 1), ((mkRat (173591) 500000), (mkRat (212881) 250000)), ((mkRat (87693) 200000), (mkRat (440129) 500000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1CutBox2 bittt_node_rmmppppmmmmpppmStage1CutData3 = some bittt_node_rmmppppmmmmpppmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmStage1CutBox4 : Box := [((mkRat (221201) 500000), (mkRat (55817) 62500)), ((mkRat (54239) 125000), (mkRat (224421) 250000)), ((mkRat (103599) 1000000), (mkRat (213349) 1000000)), ((mkRat (103599) 1000000), (mkRat (197787) 500000)), ((mkRat (29009) 250000), (mkRat (52401) 250000)), ((mkRat (112403) 500000), (mkRat (156231) 250000)), ((mkRat (177243) 500000), (mkRat (422023) 500000)), ((mkRat (229677) 1000000), (mkRat (657641) 1000000)), ((mkRat (369923) 500000), 1), ((mkRat (447763) 1000000), (mkRat (440129) 500000)), ((mkRat (89929) 200000), (mkRat (440133) 500000)), ((mkRat (226279) 250000), 1), ((mkRat (71121) 200000), (mkRat (212881) 250000)), ((mkRat (87693) 200000), (mkRat (440129) 500000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1CutBox3 bittt_node_rmmppppmmmmpppmStage1CutData4 = some bittt_node_rmmppppmmmmpppmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmStage1CutBox5 : Box := [((mkRat (221201) 500000), (mkRat (55817) 62500)), ((mkRat (54239) 125000), (mkRat (55817) 62500)), ((mkRat (103599) 1000000), (mkRat (213349) 1000000)), ((mkRat (103599) 1000000), (mkRat (98839) 250000)), ((mkRat (29009) 250000), (mkRat (52401) 250000)), ((mkRat (112403) 500000), (mkRat (156231) 250000)), ((mkRat (177243) 500000), (mkRat (8397) 10000)), ((mkRat (229677) 1000000), (mkRat (327621) 500000)), ((mkRat (369923) 500000), 1), ((mkRat (447763) 1000000), (mkRat (440129) 500000)), ((mkRat (89929) 200000), (mkRat (440133) 500000)), ((mkRat (226279) 250000), 1), ((mkRat (71121) 200000), (mkRat (212881) 250000)), ((mkRat (116771) 250000), (mkRat (440129) 500000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1CutBox4 bittt_node_rmmppppmmmmpppmStage1CutData5 = some bittt_node_rmmppppmmmmpppmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmStage1CutBox6 : Box := [((mkRat (221201) 500000), (mkRat (55817) 62500)), ((mkRat (87181) 200000), (mkRat (55817) 62500)), ((mkRat (52067) 500000), (mkRat (213349) 1000000)), ((mkRat (52067) 500000), (mkRat (98839) 250000)), ((mkRat (29009) 250000), (mkRat (52401) 250000)), ((mkRat (112403) 500000), (mkRat (156231) 250000)), ((mkRat (177243) 500000), (mkRat (8397) 10000)), ((mkRat (229677) 1000000), (mkRat (327621) 500000)), ((mkRat (740387) 1000000), 1), ((mkRat (447763) 1000000), (mkRat (440129) 500000)), ((mkRat (450247) 1000000), (mkRat (440133) 500000)), ((mkRat (226279) 250000), 1), ((mkRat (71121) 200000), (mkRat (212881) 250000)), ((mkRat (116771) 250000), (mkRat (440129) 500000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1CutBox5 bittt_node_rmmppppmmmmpppmStage1CutData6 = some bittt_node_rmmppppmmmmpppmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppmStage1CutBox7 : Box := [((mkRat (443693) 1000000), (mkRat (892893) 1000000)), ((mkRat (87181) 200000), (mkRat (55817) 62500)), ((mkRat (52067) 500000), (mkRat (213349) 1000000)), ((mkRat (52067) 500000), (mkRat (98839) 250000)), ((mkRat (29009) 250000), (mkRat (52401) 250000)), ((mkRat (112403) 500000), (mkRat (156231) 250000)), ((mkRat (177243) 500000), (mkRat (8397) 10000)), ((mkRat (229677) 1000000), (mkRat (327621) 500000)), ((mkRat (740387) 1000000), 1), ((mkRat (448523) 1000000), (mkRat (880161) 1000000)), ((mkRat (450247) 1000000), (mkRat (440087) 500000)), ((mkRat (226279) 250000), 1), ((mkRat (71121) 200000), (mkRat (212881) 250000)), ((mkRat (116771) 250000), (mkRat (440129) 500000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1CutBox6 bittt_node_rmmppppmmmmpppmStage1CutData7 = some bittt_node_rmmppppmmmmpppmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1CutData8 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmpppmStage1CutBox8 : Box := [((mkRat (443693) 1000000), (mkRat (892893) 1000000)), ((mkRat (87181) 200000), (mkRat (55817) 62500)), ((mkRat (52067) 500000), (mkRat (213349) 1000000)), ((mkRat (52067) 500000), (mkRat (98839) 250000)), ((mkRat (116409) 1000000), (mkRat (52401) 250000)), ((mkRat (28171) 125000), (mkRat (156231) 250000)), ((mkRat (177243) 500000), (mkRat (8397) 10000)), ((mkRat (28903) 125000), (mkRat (327621) 500000)), ((mkRat (740387) 1000000), 1), ((mkRat (448523) 1000000), (mkRat (880161) 1000000)), ((mkRat (450247) 1000000), (mkRat (440087) 500000)), ((mkRat (226279) 250000), 1), ((mkRat (71121) 200000), (mkRat (211911) 250000)), ((mkRat (116771) 250000), (mkRat (880161) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1CutBox7 bittt_node_rmmppppmmmmpppmStage1CutData8 = some bittt_node_rmmppppmmmmpppmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1CutData9 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmpppmStage1CutBox9 : Box := [((mkRat (443693) 1000000), (mkRat (892893) 1000000)), ((mkRat (87181) 200000), (mkRat (55817) 62500)), ((mkRat (52067) 500000), (mkRat (1703) 8000)), ((mkRat (52067) 500000), (mkRat (98839) 250000)), ((mkRat (116409) 1000000), (mkRat (41823) 200000)), ((mkRat (28171) 125000), (mkRat (624587) 1000000)), ((mkRat (35477) 100000), (mkRat (8397) 10000)), ((mkRat (28903) 125000), (mkRat (327621) 500000)), ((mkRat (740387) 1000000), 1), ((mkRat (448523) 1000000), (mkRat (880161) 1000000)), ((mkRat (450247) 1000000), (mkRat (440087) 500000)), ((mkRat (226279) 250000), 1), ((mkRat (17941) 50000), (mkRat (211911) 250000)), ((mkRat (116771) 250000), (mkRat (880161) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1CutBox8 bittt_node_rmmppppmmmmpppmStage1CutData9 = some bittt_node_rmmppppmmmmpppmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1CutData10 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmpppmStage1CutBox10 : Box := [((mkRat (443693) 1000000), (mkRat (892893) 1000000)), ((mkRat (87181) 200000), (mkRat (892893) 1000000)), ((mkRat (52067) 500000), (mkRat (1703) 8000)), ((mkRat (52067) 500000), (mkRat (98839) 250000)), ((mkRat (116409) 1000000), (mkRat (41823) 200000)), ((mkRat (28171) 125000), (mkRat (624587) 1000000)), ((mkRat (35477) 100000), (mkRat (26233) 31250)), ((mkRat (28903) 125000), (mkRat (655043) 1000000)), ((mkRat (740387) 1000000), 1), ((mkRat (448523) 1000000), (mkRat (880161) 1000000)), ((mkRat (450247) 1000000), (mkRat (440087) 500000)), ((mkRat (453003) 500000), 1), ((mkRat (17941) 50000), (mkRat (211911) 250000)), ((mkRat (46831) 100000), (mkRat (880161) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1CutBox9 bittt_node_rmmppppmmmmpppmStage1CutData10 = some bittt_node_rmmppppmmmmpppmStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1CutData11 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmpppmStage1CutBox11 : Box := [((mkRat (443693) 1000000), (mkRat (892893) 1000000)), ((mkRat (109219) 250000), (mkRat (892893) 1000000)), ((mkRat (20831) 200000), (mkRat (1703) 8000)), ((mkRat (52067) 500000), (mkRat (78999) 200000)), ((mkRat (116409) 1000000), (mkRat (41823) 200000)), ((mkRat (28171) 125000), (mkRat (624587) 1000000)), ((mkRat (35477) 100000), (mkRat (26233) 31250)), ((mkRat (28903) 125000), (mkRat (655043) 1000000)), ((mkRat (740387) 1000000), 1), ((mkRat (448523) 1000000), (mkRat (880161) 1000000)), ((mkRat (90073) 200000), (mkRat (880159) 1000000)), ((mkRat (453003) 500000), 1), ((mkRat (17941) 50000), (mkRat (211911) 250000)), ((mkRat (46831) 100000), (mkRat (880161) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1CutBox10 bittt_node_rmmppppmmmmpppmStage1CutData11 = some bittt_node_rmmppppmmmmpppmStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1CutData12 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmpppmStage1CutBox12 : Box := [((mkRat (444731) 1000000), (mkRat (223193) 250000)), ((mkRat (109219) 250000), (mkRat (892893) 1000000)), ((mkRat (20831) 200000), (mkRat (1703) 8000)), ((mkRat (20831) 200000), (mkRat (78999) 200000)), ((mkRat (116409) 1000000), (mkRat (41823) 200000)), ((mkRat (28171) 125000), (mkRat (624587) 1000000)), ((mkRat (35477) 100000), (mkRat (26233) 31250)), ((mkRat (28903) 125000), (mkRat (655043) 1000000)), ((mkRat (370353) 500000), 1), ((mkRat (448689) 1000000), (mkRat (880161) 1000000)), ((mkRat (90073) 200000), (mkRat (880159) 1000000)), ((mkRat (453003) 500000), 1), ((mkRat (17941) 50000), (mkRat (211911) 250000)), ((mkRat (46831) 100000), (mkRat (880161) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1CutBox11 bittt_node_rmmppppmmmmpppmStage1CutData12 = some bittt_node_rmmppppmmmmpppmStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1CutData13 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmmpppmStage1CutBox13 : Box := [((mkRat (444731) 1000000), (mkRat (223193) 250000)), ((mkRat (109219) 250000), (mkRat (892893) 1000000)), ((mkRat (20831) 200000), (mkRat (1703) 8000)), ((mkRat (20831) 200000), (mkRat (78999) 200000)), ((mkRat (116473) 1000000), (mkRat (41823) 200000)), ((mkRat (56389) 250000), (mkRat (624587) 1000000)), ((mkRat (35477) 100000), (mkRat (26233) 31250)), ((mkRat (231431) 1000000), (mkRat (655043) 1000000)), ((mkRat (370353) 500000), 1), ((mkRat (448689) 1000000), (mkRat (880161) 1000000)), ((mkRat (90073) 200000), (mkRat (880159) 1000000)), ((mkRat (453003) 500000), 1), ((mkRat (17941) 50000), (mkRat (847473) 1000000)), ((mkRat (46831) 100000), (mkRat (879247) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1CutBox12 bittt_node_rmmppppmmmmpppmStage1CutData13 = some bittt_node_rmmppppmmmmpppmStage1CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1CutData14 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmmmmpppmStage1CutBox14 : Box := [((mkRat (444731) 1000000), (mkRat (223193) 250000)), ((mkRat (109219) 250000), (mkRat (892893) 1000000)), ((mkRat (20831) 200000), (mkRat (212779) 1000000)), ((mkRat (20831) 200000), (mkRat (78999) 200000)), ((mkRat (116473) 1000000), (mkRat (209073) 1000000)), ((mkRat (56389) 250000), (mkRat (9756) 15625)), ((mkRat (88699) 250000), (mkRat (26233) 31250)), ((mkRat (231431) 1000000), (mkRat (655043) 1000000)), ((mkRat (370353) 500000), 1), ((mkRat (448689) 1000000), (mkRat (880161) 1000000)), ((mkRat (90073) 200000), (mkRat (880159) 1000000)), ((mkRat (453003) 500000), 1), ((mkRat (358957) 1000000), (mkRat (847473) 1000000)), ((mkRat (46831) 100000), (mkRat (879247) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut14_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1CutBox13 bittt_node_rmmppppmmmmpppmStage1CutData14 = some bittt_node_rmmppppmmmmpppmStage1CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1CutData15 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmmmmpppmStage1CutBox15 : Box := [((mkRat (444731) 1000000), (mkRat (223193) 250000)), ((mkRat (109219) 250000), (mkRat (223193) 250000)), ((mkRat (20831) 200000), (mkRat (212779) 1000000)), ((mkRat (20831) 200000), (mkRat (394981) 1000000)), ((mkRat (116473) 1000000), (mkRat (209073) 1000000)), ((mkRat (56389) 250000), (mkRat (9756) 15625)), ((mkRat (88699) 250000), (mkRat (33577) 40000)), ((mkRat (231431) 1000000), (mkRat (655043) 1000000)), ((mkRat (370353) 500000), 1), ((mkRat (448689) 1000000), (mkRat (880161) 1000000)), ((mkRat (90073) 200000), (mkRat (880159) 1000000)), ((mkRat (906109) 1000000), 1), ((mkRat (358957) 1000000), (mkRat (847473) 1000000)), ((mkRat (468409) 1000000), (mkRat (879247) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut15_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1CutBox14 bittt_node_rmmppppmmmmpppmStage1CutData15 = some bittt_node_rmmppppmmmmpppmStage1CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmStage1CutData16 : List Cut := (bittt_node_rmmppppmmmmpppmStage1.coordinate.updates.drop 75).take 1
def bittt_node_rmmppppmmmmpppmStage1CutBox16 : Box := [((mkRat (444731) 1000000), (mkRat (223193) 250000)), ((mkRat (109219) 250000), (mkRat (223193) 250000)), ((mkRat (20831) 200000), (mkRat (212779) 1000000)), ((mkRat (20831) 200000), (mkRat (394981) 1000000)), ((mkRat (116473) 1000000), (mkRat (209073) 1000000)), ((mkRat (56389) 250000), (mkRat (9756) 15625)), ((mkRat (88699) 250000), (mkRat (33577) 40000)), ((mkRat (231431) 1000000), (mkRat (655043) 1000000)), ((mkRat (370353) 500000), 1), ((mkRat (448689) 1000000), (mkRat (880161) 1000000)), ((mkRat (450389) 1000000), (mkRat (880159) 1000000)), ((mkRat (906109) 1000000), 1), ((mkRat (358957) 1000000), (mkRat (847473) 1000000)), ((mkRat (468409) 1000000), (mkRat (879247) 1000000))]
theorem bittt_node_rmmppppmmmmpppmStage1Cut16_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1CutBox15 bittt_node_rmmppppmmmmpppmStage1CutData16 = some bittt_node_rmmppppmmmmpppmStage1CutBox16 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppmStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmStage1CutData1 ++ (bittt_node_rmmppppmmmmpppmStage1CutData2 ++ (bittt_node_rmmppppmmmmpppmStage1CutData3 ++ (bittt_node_rmmppppmmmmpppmStage1CutData4 ++ (bittt_node_rmmppppmmmmpppmStage1CutData5 ++ (bittt_node_rmmppppmmmmpppmStage1CutData6 ++ (bittt_node_rmmppppmmmmpppmStage1CutData7 ++ (bittt_node_rmmppppmmmmpppmStage1CutData8 ++ (bittt_node_rmmppppmmmmpppmStage1CutData9 ++ (bittt_node_rmmppppmmmmpppmStage1CutData10 ++ (bittt_node_rmmppppmmmmpppmStage1CutData11 ++ (bittt_node_rmmppppmmmmpppmStage1CutData12 ++ (bittt_node_rmmppppmmmmpppmStage1CutData13 ++ (bittt_node_rmmppppmmmmpppmStage1CutData14 ++ (bittt_node_rmmppppmmmmpppmStage1CutData15 ++ (bittt_node_rmmppppmmmmpppmStage1CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmStage1CutBox16 = bittt_node_rmmppppmmmmpppmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1Input updates = some bittt_node_rmmppppmmmmpppmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage1Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage1Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage1Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmStage1Cut15_checked (bittt_node_rmmppppmmmmpppmStage1Cut16_checked)))))))))))))))))

theorem bittt_node_rmmppppmmmmpppmStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppmStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppmStage1Input bittt_node_rmmppppmmmmpppmStage1Facts5 bittt_node_rmmppppmmmmpppmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmStage1Factors_checked bittt_node_rmmppppmmmmpppmStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppmStage1_checked : bittt_node_rmmppppmmmmpppmStage1.check .bittt bittt_node_rmmppppmmmmpppmStage1Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmStage1Signs_checked bittt_node_rmmppppmmmmpppmStage1Area_checked (bittt_node_rmmppppmmmmpppmStage1Records_eq ▸ bittt_node_rmmppppmmmmpppmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
