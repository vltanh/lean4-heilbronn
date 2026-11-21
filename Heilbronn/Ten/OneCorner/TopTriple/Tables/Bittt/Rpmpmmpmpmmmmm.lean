module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpmpmmmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmpmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-5590947583) 28343750000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 5) false ((mkRat (1410851449) 226750000000)),
    .box (0, 4, 6) false ((mkRat (3473944661) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-98652214101) 226750000000)),
    .box (0, 8, 9) false ((mkRat (45820343223) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-1461) 40000)),
    .box (1, 5, 7) true ((mkRat (-877698683) 20000000000)),
    .box (1, 5, 8) true ((mkRat (-131384863253) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (55638248843) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (2775986393) 500000000000)),
    .box (1, 8, 9) false ((mkRat (62999920911) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (20313659119) 226750000000)),
    .box (2, 5, 7) false ((mkRat (1741273767) 25000000000)),
    .box (2, 5, 9) false ((mkRat (46355859487) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (135278961) 6250000000)),
    .box (2, 6, 9) false ((mkRat (1873320943) 25000000000)),
    .box (3, 4, 5) true ((mkRat (-20932653) 500000000)),
    .box (3, 5, 8) false ((mkRat (-101590392882589) 907000000000000)),
    .box (3, 6, 8) false ((mkRat (4307926107) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-567520213) 6250000000)),
    .box (4, 5, 9) true ((mkRat (-4390177527) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (5254494031) 62500000000)),
    .box (5, 8, 9) false ((mkRat (77343098257) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (4113425951) 100000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(4, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(6, 8, 9), [], 0, ((0, 6, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 6, 9), [5], 7, ((6, 7, 9), false)⟩ false ((mkRat (587829097163) 1000000000000)),
    .capacity ⟨(3, 5, 7), [9], 6, ((5, 6, 7), false)⟩ false ((mkRat (15750666879) 25000000000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (78671) 100000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (15863928479) 100000000000))),
    (.floor (0, 1, 6) false, ((mkRat (18989684651) 100000000000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (44463983819) 100000000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (185479) 500000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 1, 9) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 6) true .box, ((mkRat (376053) 500000))),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (947437423) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (119273897) 125000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (203181631) 250000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (90200748081) 125000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (88242410021) 113375000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (45364468667) 50000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (41262452567) 50000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (83999331521) 113375000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (610978517) 1000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (394577) 500000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (15750666879) 25000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (79681273957) 125000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [29, 9, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (344639) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [63, 31, 3], ⟨areaIndex (0, 3, 6), false, ((mkRat (44819) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [72, 52, 28], ⟨areaIndex (0, 3, 9), false, ((mkRat (287719) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [75, 54, 25], ⟨areaIndex (0, 4, 6), false, ((mkRat (48101) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [7, 17, 8, 13, 71], ⟨areaIndex (0, 2, 8), true, ((mkRat (35733) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [11, 25, 14, 15, 75], ⟨areaIndex (0, 3, 6), true, ((mkRat (35531) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [12, 21, 13, 20, 76], ⟨areaIndex (0, 3, 5), true, ((mkRat (125399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [33, 1, 36, 0, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (112351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [46, 0, 93, 13, 71], ⟨areaIndex (1, 3, 8), true, ((mkRat (150029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [47, 13, 52, 11, 83], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [46, 1, 36, 11, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (7989) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [55, 4, 35, 26, 73], ⟨areaIndex (1, 7, 8), true, ((mkRat (94833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [47, 6, 37, 95, 75], ⟨areaIndex (1, 3, 9), true, ((mkRat (48683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [47, 28, 52, 18, 88], ⟨areaIndex (4, 8, 9), true, ((mkRat (39313) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [96, 23, 34, 12, 31, 16, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (126151) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [39, 24, 100, 90, 42, 13, 74], ⟨areaIndex (2, 3, 6), true, ((mkRat (155711) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [44, 24, 53, 13, 100, 21, 74], ⟨areaIndex (3, 5, 6), true, ((mkRat (5031) 40000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [96, 25, 34, 95, 31, 18, 66], ⟨areaIndex (3, 4, 6), true, ((mkRat (134577) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [8, 31, 42, 0, 10, 96, 77], ⟨areaIndex (0, 4, 6), true, ((mkRat (184147) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [8, 31, 42, 0, 10, 96, 89], ⟨areaIndex (1, 2, 3), true, ((mkRat (18623) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 9), [104, 98, 25, 96, 18, 31, 63], ⟨areaIndex (4, 6, 9), true, ((mkRat (59067) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 8), [20, 94, 26, 30, 21, 32, 63], ⟨areaIndex (5, 7, 8), true, ((mkRat (131693) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [45, 3, 16, 31, 12, 34, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (144721) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [46, 3, 17, 31, 13, 34, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (144721) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [47, 3, 18, 31, 95, 34, 71], ⟨areaIndex (1, 6, 9), true, ((mkRat (101593) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [48, 9, 24, 40, 13, 43, 87], ⟨areaIndex (2, 5, 8), true, ((mkRat (138247) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [0, 42, 96, 10, 1, 101, 71], ⟨areaIndex (1, 2, 6), true, ((mkRat (124383) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [10, 46, 24, 39, 90, 103, 71], ⟨areaIndex (2, 6, 8), true, ((mkRat (143499) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [16, 52, 27, 46, 18, 50, 72], ⟨areaIndex (4, 7, 9), true, ((mkRat (163631) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [5, 114, 28, 35, 6, 55, 73], ⟨areaIndex (1, 8, 9), true, ((mkRat (85541) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [31, 17, 91, 36, 3, 46, 63], ⟨areaIndex (4, 6, 8), true, ((mkRat (105363) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 53, 96, 19, 1, 102, 71], ⟨areaIndex (1, 5, 6), true, ((mkRat (12199) 125000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 7 8), [97, 22, 26, 38, 5, 59, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (128011) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 2 3), [86, 49, 105, 25, 7, 110, 63], ⟨areaIndex (2, 6, 9), true, ((mkRat (15579) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [97, 25, 26, 110, 5, 60, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (48077) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [111, 9, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (324247) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [103, 71, 104], ⟨areaIndex (0, 3, 6), false, ((mkRat (672627) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [102, 92, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (172087) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [51, 95, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (192531) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [116, 104, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (38251) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [106, 75, 104], ⟨areaIndex (0, 6, 9), false, ((mkRat (550729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [20, 21, 107], ⟨areaIndex (0, 7, 8), true, ((mkRat (317693) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [21, 22, 118], ⟨areaIndex (0, 8, 9), true, ((mkRat (314011) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [117, 108, 56], ⟨areaIndex (1, 5, 7), true, ((mkRat (335313) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [117, 109, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (335313) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [101, 42, 103], ⟨areaIndex (2, 3, 4), true, ((mkRat (47911) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [42, 119, 106], ⟨areaIndex (2, 4, 9), true, ((mkRat (167883) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [47, 51, 114], ⟨areaIndex (3, 4, 7), true, ((mkRat (349631) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [47, 52, 99], ⟨areaIndex (3, 4, 8), true, ((mkRat (85813) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [52, 49, 120], ⟨areaIndex (3, 6, 8), true, ((mkRat (141077) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [53, 116, 57], ⟨areaIndex (4, 5, 8), true, ((mkRat (291363) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [53, 106, 58], ⟨areaIndex (4, 5, 9), true, ((mkRat (152067) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 2, 3, 9, 6) true)) ⟨areaIndex (0, 2, 6), areaIndex (0, 6, 9), areaIndex (0, 2, 9), (mkRat (1023) 1000)⟩, [10, 126], ⟨areaIndex (0, 2, 9), true, ((mkRat (128801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [62, 29, 9, 2, 104, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (25369) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [63, 31, 123, 3, 16, 35, 133], ⟨areaIndex (4, 6, 7), true, ((mkRat (98813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [63, 31, 123, 3, 125, 36, 134], ⟨areaIndex (4, 6, 8), true, ((mkRat (83723) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [63, 31, 123, 3, 18, 37, 47], ⟨areaIndex (4, 6, 9), true, ((mkRat (148893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 3, false⟩, [64, 129, 20, 2, 0, 124], ⟨areaIndex (0, 3, 5), true, ((mkRat (134249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [69, 43, 19, 9, 95, 41, 49], ⟨areaIndex (3, 5, 9), true, ((mkRat (53057) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [122, 102, 19, 143, 11, 104], ⟨areaIndex (0, 4, 5), true, ((mkRat (76313) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [122, 102, 19, 143, 1, 96, 34], ⟨areaIndex (1, 4, 5), true, ((mkRat (48907) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [72, 52, 128, 95, 67, 70], ⟨areaIndex (0, 2, 9), false, ((mkRat (87973) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [72, 52, 128, 95, 72], ⟨areaIndex (0, 3, 9), false, ((mkRat (540427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [72, 52, 128, 95, 1, 96, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (104541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 2, 4, false⟩, [72, 52, 128, 95, 8, 80, 82], ⟨areaIndex (2, 4, 9), false, ((mkRat (131857) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [75, 137, 22, 145, 127, 55, 61], ⟨areaIndex (5, 7, 8), true, ((mkRat (21639) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 8, 9, true⟩, [75, 137, 22, 145, 128, 99], ⟨areaIndex (5, 8, 9), true, ((mkRat (64551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 9, true⟩, [75, 142, 25, 104, 75], ⟨areaIndex (0, 6, 9), false, ((mkRat (51997) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [75, 142, 25, 104, 7, 131, 41], ⟨areaIndex (2, 3, 6), true, ((mkRat (93973) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 9, false⟩, [75, 142, 25, 104, 138, 132], ⟨areaIndex (2, 6, 9), true, ((mkRat (132303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [75, 142, 25, 104, 127, 55, 61], ⟨areaIndex (6, 7, 8), true, ((mkRat (6611) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 6), 5, 0, 4, true⟩, [153, 58, 22, 19, 104, 18], ⟨areaIndex (0, 4, 5), true, ((mkRat (78531) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [76, 151, 21, 20, 71, 133, 134], ⟨areaIndex (3, 4, 5), false, ((mkRat (161631) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [76, 151, 21, 20, 72, 50], ⟨areaIndex (3, 5, 8), false, ((mkRat (345621) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [76, 151, 21, 20, 73, 55], ⟨areaIndex (4, 5, 7), false, ((mkRat (139251) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [79, 52, 115, 98, 63, 65], ⟨areaIndex (0, 1, 9), false, ((mkRat (873403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 2, false⟩, [79, 52, 115, 98, 86, 7, 121], ⟨areaIndex (0, 2, 9), true, ((mkRat (148641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [79, 52, 115, 98, 1, 71, 74], ⟨areaIndex (0, 4, 9), false, ((mkRat (424039) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [82, 141, 113, 42, 29, 146, 130], ⟨areaIndex (1, 5, 6), true, ((mkRat (122431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 1, true⟩, [150, 142, 155, 42, 86, 1, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (14663) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, true⟩, [150, 142, 155, 42, 68, 147], ⟨areaIndex (0, 2, 6), false, ((mkRat (91547) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 9, true⟩, [150, 142, 155, 42, 162, 163], ⟨areaIndex (0, 6, 9), false, ((mkRat (125837) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [158, 139, 102, 103, 83, 159], ⟨areaIndex (3, 6, 8), false, ((mkRat (149579) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [83, 99, 52, 47, 7, 8, 121], ⟨areaIndex (0, 2, 9), true, ((mkRat (159161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [83, 99, 52, 47, 71, 74], ⟨areaIndex (0, 4, 9), false, ((mkRat (167867) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [84, 59, 51, 144, 134, 136, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (159221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [84, 59, 51, 144, 135, 57, 156], ⟨areaIndex (6, 8, 9), true, ((mkRat (127527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [168, 172, 52, 49, 72, 24], ⟨areaIndex (0, 8, 9), false, ((mkRat (12769) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [160, 56, 140, 139, 83, 159, 50], ⟨areaIndex (3, 6, 8), false, ((mkRat (59093) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [85, 57, 141, 139, 114, 59, 61], ⟨areaIndex (6, 7, 9), true, ((mkRat (12913) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 6, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 6) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 6, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 6, 8) false .box), ((mkRat (5532191991) 7812500000))⟩, ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 6) true .box), ((mkRat (119100616683991) 226750000000000))⟩⟩) ⟨areaIndex (3, 6, 8), areaIndex (2, 3, 8), areaIndex (2, 6, 8), (mkRat (20164) 15625)⟩, [135, 81], ⟨areaIndex (2, 6, 8), true, ((mkRat (148569) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [141, 104, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (444593) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [170, 142, 25], ⟨areaIndex (0, 4, 6), false, ((mkRat (205721) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [20, 21, 151], ⟨areaIndex (0, 7, 8), true, ((mkRat (44889) 125000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [21, 22, 152], ⟨areaIndex (0, 8, 9), true, ((mkRat (157551) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [154, 112, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (405329) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [154, 42, 103], ⟨areaIndex (2, 3, 4), true, ((mkRat (415523) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [42, 176, 141], ⟨areaIndex (2, 4, 8), true, ((mkRat (81803) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [103, 102, 139], ⟨areaIndex (3, 4, 5), true, ((mkRat (90457) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [47, 52, 171], ⟨areaIndex (3, 4, 8), true, ((mkRat (345221) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [139, 141, 57], ⟨areaIndex (4, 5, 8), true, ((mkRat (180961) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [139, 142, 58], ⟨areaIndex (4, 5, 9), true, ((mkRat (343369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 9⟩), [6, 19, 165, 22, 167], ⟨areaIndex (0, 1, 5), true, ((mkRat (42893) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [7, 16, 8, 124, 71], ⟨areaIndex (0, 2, 7), true, ((mkRat (209193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [11, 20, 124, 157, 73], ⟨areaIndex (0, 3, 5), true, ((mkRat (145063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [177, 22, 18, 21, 173], ⟨areaIndex (0, 4, 5), true, ((mkRat (165853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [42, 1, 34, 8, 178], ⟨areaIndex (1, 2, 4), true, ((mkRat (10487) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [185, 1, 36, 11, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (67701) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 9⟩), [42, 25, 142, 10, 178], ⟨areaIndex (2, 6, 9), true, ((mkRat (41007) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [139, 23, 140, 19, 178], ⟨areaIndex (5, 6, 7), true, ((mkRat (113481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [139, 25, 142, 19, 178], ⟨areaIndex (5, 6, 9), true, ((mkRat (51233) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [47, 6, 149, 95, 170], ⟨areaIndex (1, 3, 9), true, ((mkRat (10169) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [47, 180, 52, 18, 148], ⟨areaIndex (4, 8, 9), true, ((mkRat (43413) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [192, 190, 146, 7, 29, 11, 63], ⟨areaIndex (2, 4, 5), true, ((mkRat (12781) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 8), [199, 13, 186, 7, 183, 190, 71], ⟨areaIndex (2, 5, 8), true, ((mkRat (82691) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [193, 23, 34, 124, 31, 16, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (138129) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [182, 23, 201, 189, 42, 124, 73], ⟨areaIndex (2, 3, 6), true, ((mkRat (189309) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [184, 24, 139, 13, 201, 21, 74], ⟨areaIndex (3, 5, 6), true, ((mkRat (143861) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [193, 25, 34, 95, 31, 18, 161], ⟨areaIndex (3, 4, 6), true, ((mkRat (69173) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [8, 31, 42, 0, 10, 193, 77], ⟨areaIndex (0, 4, 6), true, ((mkRat (186863) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [185, 165, 177, 31, 13, 34, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (188511) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 4 9), [1, 194, 149, 10, 6, 42, 170], ⟨areaIndex (1, 2, 6), true, ((mkRat (129821) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [10, 185, 24, 182, 121, 204, 71], ⟨areaIndex (2, 6, 8), true, ((mkRat (181387) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [20, 185, 179, 184, 21, 133, 71], ⟨areaIndex (5, 7, 8), true, ((mkRat (39251) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [16, 52, 27, 185, 18, 50, 72], ⟨areaIndex (4, 7, 9), true, ((mkRat (42533) 250000))⟩⟩,
    ⟨.relation (.six 5 9 0 4 7 8), [55, 22, 179, 187, 177, 59, 73], ⟨areaIndex (5, 8, 9), true, ((mkRat (22703) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [7, 142, 182, 25, 8, 49, 71], ⟨areaIndex (2, 6, 9), true, ((mkRat (16571) 100000))⟩⟩,
    ⟨.relation (.six 6 9 0 4 7 8), [55, 25, 179, 142, 177, 175, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (65681) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 198, 193, 180, 1, 52, 71], ⟨areaIndex (1, 8, 9), true, ((mkRat (189567) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [181, 67, 63], ⟨areaIndex (0, 1, 2), false, ((mkRat (997093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [29, 9, 188], ⟨areaIndex (0, 1, 2), true, ((mkRat (89393) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [206, 165, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (516119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [182, 67, 71], ⟨areaIndex (0, 2, 4), false, ((mkRat (3913) 4000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [200, 9, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (175691) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [204, 71, 205], ⟨areaIndex (0, 3, 6), false, ((mkRat (333071) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [203, 190, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (95481) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [73, 191, 20], ⟨areaIndex (4, 5, 7), false, ((mkRat (695339) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [141, 205, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (447309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [20, 19, 195], ⟨areaIndex (0, 6, 7), true, ((mkRat (299481) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [22, 19, 196], ⟨areaIndex (0, 6, 9), true, ((mkRat (144233) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [20, 21, 209], ⟨areaIndex (0, 7, 8), true, ((mkRat (76451) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [21, 22, 211], ⟨areaIndex (0, 8, 9), true, ((mkRat (45953) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [52, 197, 214], ⟨areaIndex (1, 3, 8), true, ((mkRat (384257) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [164, 206, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (201971) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [202, 42, 204], ⟨areaIndex (2, 3, 4), true, ((mkRat (84131) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [42, 212, 142], ⟨areaIndex (2, 4, 9), true, ((mkRat (407603) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [47, 51, 210], ⟨areaIndex (3, 4, 7), true, ((mkRat (89033) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [47, 52, 198], ⟨areaIndex (3, 4, 8), true, ((mkRat (89913) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [52, 49, 213], ⟨areaIndex (3, 6, 8), true, ((mkRat (158681) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [139, 142, 196], ⟨areaIndex (4, 5, 9), true, ((mkRat (70567) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [215, 29, 9, 188, 205, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (50877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [63, 31, 221, 165, 16, 35, 232], ⟨areaIndex (4, 6, 7), true, ((mkRat (337) 1600))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [63, 31, 221, 165, 223, 36, 233], ⟨areaIndex (4, 6, 8), true, ((mkRat (188509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [63, 31, 221, 165, 18, 149, 47], ⟨areaIndex (4, 6, 9), true, ((mkRat (1533) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [166, 43, 19, 9, 95, 41, 49], ⟨areaIndex (3, 5, 9), true, ((mkRat (26617) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [220, 203, 19, 190, 1, 193, 34], ⟨areaIndex (1, 4, 5), true, ((mkRat (98919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [72, 52, 227, 95, 67, 70], ⟨areaIndex (0, 2, 9), false, ((mkRat (669969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [72, 52, 227, 95, 72], ⟨areaIndex (0, 3, 9), false, ((mkRat (243407) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [72, 52, 227, 95, 1, 193, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (27363) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [72, 52, 227, 95, 217, 228], ⟨areaIndex (1, 8, 9), true, ((mkRat (199761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 2, 4, false⟩, [72, 52, 227, 95, 8, 80, 82], ⟨areaIndex (2, 4, 9), false, ((mkRat (328277) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [72, 52, 227, 95, 223, 233], ⟨areaIndex (4, 8, 9), true, ((mkRat (183459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [170, 235, 22, 191, 226, 55, 61], ⟨areaIndex (5, 7, 8), true, ((mkRat (42919) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [170, 239, 225, 205, 170], ⟨areaIndex (0, 4, 6), false, ((mkRat (397569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [170, 239, 225, 205, 7, 230, 41], ⟨areaIndex (2, 3, 6), true, ((mkRat (205609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 9, false⟩, [170, 239, 225, 205, 169, 231], ⟨areaIndex (2, 6, 9), true, ((mkRat (42289) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [170, 239, 225, 205, 226, 55, 61], ⟨areaIndex (6, 7, 8), true, ((mkRat (14583) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [173, 211, 22, 21, 223, 18], ⟨areaIndex (0, 4, 5), true, ((mkRat (166249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [79, 52, 245, 197, 63, 65], ⟨areaIndex (0, 1, 9), false, ((mkRat (436393) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [82, 238, 208, 42, 29, 241, 229], ⟨areaIndex (1, 5, 6), true, ((mkRat (32751) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 1, true⟩, [246, 239, 251, 42, 216, 1, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (119953) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, true⟩, [246, 239, 251, 42, 218, 242], ⟨areaIndex (0, 2, 6), false, ((mkRat (70617) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 9, true⟩, [246, 239, 251, 42, 169, 170], ⟨areaIndex (0, 6, 9), false, ((mkRat (60913) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [84, 59, 51, 240, 234, 57, 252], ⟨areaIndex (6, 8, 9), true, ((mkRat (67523) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [174, 259, 52, 49, 7, 10, 219], ⟨areaIndex (0, 2, 9), true, ((mkRat (20367) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [174, 259, 52, 49, 72, 24], ⟨areaIndex (0, 8, 9), false, ((mkRat (158647) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [222, 195, 237, 236, 83, 159, 50], ⟨areaIndex (3, 6, 8), false, ((mkRat (18437) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [237, 205, 224], ⟨areaIndex (0, 4, 7), true, ((mkRat (696969) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [238, 205, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (117093) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [20, 21, 248], ⟨areaIndex (0, 7, 8), true, ((mkRat (80119) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [250, 207, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (42843) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [203, 31, 255], ⟨areaIndex (1, 3, 5), true, ((mkRat (73573) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [250, 42, 204], ⟨areaIndex (2, 3, 4), true, ((mkRat (87391) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [42, 208, 238], ⟨areaIndex (2, 4, 8), true, ((mkRat (28931) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [204, 203, 236], ⟨areaIndex (3, 4, 5), true, ((mkRat (383961) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [47, 52, 247], ⟨areaIndex (3, 4, 8), true, ((mkRat (369459) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [236, 238, 57], ⟨areaIndex (4, 5, 8), true, ((mkRat (383263) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [236, 239, 196], ⟨areaIndex (4, 5, 9), true, ((mkRat (4469) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 9⟩), [6, 19, 256, 22, 258], ⟨areaIndex (0, 1, 5), true, ((mkRat (22279) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [7, 263, 8, 124, 71], ⟨areaIndex (0, 2, 7), true, ((mkRat (209471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [11, 20, 124, 253, 73], ⟨areaIndex (0, 3, 5), true, ((mkRat (14877) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [264, 22, 18, 21, 261], ⟨areaIndex (0, 4, 5), true, ((mkRat (170347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [42, 1, 34, 8, 249], ⟨areaIndex (1, 2, 4), true, ((mkRat (108529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [271, 1, 36, 11, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (5527) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 9⟩), [42, 225, 239, 10, 249], ⟨areaIndex (2, 6, 9), true, ((mkRat (175059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [236, 224, 237, 19, 249], ⟨areaIndex (5, 6, 7), true, ((mkRat (125919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [236, 225, 239, 19, 249], ⟨areaIndex (5, 6, 9), true, ((mkRat (10969) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [47, 6, 244, 95, 170], ⟨areaIndex (1, 3, 9), true, ((mkRat (51427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [47, 227, 52, 18, 243], ⟨areaIndex (4, 8, 9), true, ((mkRat (20281) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [278, 276, 241, 7, 29, 11, 63], ⟨areaIndex (2, 4, 5), true, ((mkRat (25821) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 8), [285, 13, 272, 7, 269, 276, 71], ⟨areaIndex (2, 5, 8), true, ((mkRat (44431) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [279, 224, 34, 124, 31, 263, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (142009) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [268, 224, 287, 275, 42, 124, 73], ⟨areaIndex (2, 3, 6), true, ((mkRat (102923) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [272, 27, 284, 20, 273, 265, 73], ⟨areaIndex (5, 8, 9), true, ((mkRat (207217) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [238, 27, 284, 224, 239, 265, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (73193) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [267, 24, 255, 13, 31, 21, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (4739) 31250))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [278, 22, 241, 260, 29, 18, 254], ⟨areaIndex (2, 4, 5), true, ((mkRat (5199) 50000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [8, 31, 42, 0, 10, 279, 77], ⟨areaIndex (0, 4, 6), true, ((mkRat (187857) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [271, 256, 264, 31, 13, 34, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (49613) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 4 9), [1, 280, 244, 10, 6, 42, 170], ⟨areaIndex (1, 2, 6), true, ((mkRat (5307) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [10, 271, 24, 268, 219, 287, 71], ⟨areaIndex (2, 6, 8), true, ((mkRat (24413) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 9), [10, 47, 225, 268, 260, 287, 71], ⟨areaIndex (2, 6, 9), true, ((mkRat (176659) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [20, 271, 265, 270, 21, 232, 71], ⟨areaIndex (5, 7, 8), true, ((mkRat (223223) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [263, 52, 27, 271, 18, 50, 72], ⟨areaIndex (4, 7, 9), true, ((mkRat (86401) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 284, 279, 227, 1, 52, 71], ⟨areaIndex (1, 8, 9), true, ((mkRat (55227) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [266, 67, 63], ⟨areaIndex (0, 1, 2), false, ((mkRat (121749) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [29, 9, 274], ⟨areaIndex (0, 1, 2), true, ((mkRat (45529) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [294, 256, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (265679) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [268, 67, 71], ⟨areaIndex (0, 2, 4), false, ((mkRat (478409) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [286, 9, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (90931) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [287, 71, 293], ⟨areaIndex (0, 3, 6), false, ((mkRat (132297) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [291, 276, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (196709) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [73, 277, 20], ⟨areaIndex (4, 5, 7), false, ((mkRat (138169) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [237, 293, 224], ⟨areaIndex (0, 4, 7), true, ((mkRat (697963) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [238, 293, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (234683) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [20, 19, 281], ⟨areaIndex (0, 6, 7), true, ((mkRat (311919) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [22, 19, 282], ⟨areaIndex (0, 6, 9), true, ((mkRat (29569) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [20, 21, 298], ⟨areaIndex (0, 7, 8), true, ((mkRat (409223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [21, 22, 289], ⟨areaIndex (0, 8, 9), true, ((mkRat (393217) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [52, 283, 300], ⟨areaIndex (1, 3, 8), true, ((mkRat (208381) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [255, 294, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (52807) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [288, 42, 287], ⟨areaIndex (2, 3, 4), true, ((mkRat (88171) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [42, 297, 239], ⟨areaIndex (2, 4, 9), true, ((mkRat (422959) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [47, 51, 299], ⟨areaIndex (3, 4, 7), true, ((mkRat (179401) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [47, 52, 284], ⟨areaIndex (3, 4, 8), true, ((mkRat (38881) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [52, 49, 290], ⟨areaIndex (3, 6, 8), true, ((mkRat (166193) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [236, 239, 282], ⟨areaIndex (4, 5, 9), true, ((mkRat (45593) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [301, 29, 9, 274, 293, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (102057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [63, 31, 307, 256, 309, 35, 319], ⟨areaIndex (4, 6, 7), true, ((mkRat (213029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [63, 31, 307, 256, 310, 36, 320], ⟨areaIndex (4, 6, 8), true, ((mkRat (24871) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [63, 31, 307, 256, 18, 244, 47], ⟨areaIndex (4, 6, 9), true, ((mkRat (31073) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [257, 43, 19, 9, 95, 41, 49], ⟨areaIndex (3, 5, 9), true, ((mkRat (106967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [306, 291, 19, 276, 1, 279, 34], ⟨areaIndex (1, 4, 5), true, ((mkRat (99351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [72, 52, 314, 95, 67, 70], ⟨areaIndex (0, 2, 9), false, ((mkRat (653827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [72, 52, 314, 95, 72], ⟨areaIndex (0, 3, 9), false, ((mkRat (461221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [72, 52, 314, 95, 1, 279, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (111749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [72, 52, 314, 95, 303, 315], ⟨areaIndex (1, 8, 9), true, ((mkRat (225127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 2, 4, false⟩, [72, 52, 314, 95, 8, 80, 82], ⟨areaIndex (2, 4, 9), false, ((mkRat (655251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [72, 52, 314, 95, 310, 320], ⟨areaIndex (4, 8, 9), true, ((mkRat (207441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [72, 52, 314, 95, 24, 321], ⟨areaIndex (6, 8, 9), true, ((mkRat (147079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [170, 322, 22, 277, 313, 55, 61], ⟨areaIndex (5, 7, 8), true, ((mkRat (115209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [170, 326, 312, 293, 170], ⟨areaIndex (0, 4, 6), false, ((mkRat (9707) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [170, 326, 312, 293, 7, 317, 41], ⟨areaIndex (2, 3, 6), true, ((mkRat (107773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 9, false⟩, [170, 326, 312, 293, 260, 318], ⟨areaIndex (2, 6, 9), true, ((mkRat (44791) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [261, 289, 22, 21, 310, 18], ⟨areaIndex (0, 4, 5), true, ((mkRat (170493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [79, 52, 332, 283, 63, 65], ⟨areaIndex (0, 1, 9), false, ((mkRat (43631) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [82, 325, 296, 42, 29, 328, 316], ⟨areaIndex (1, 5, 6), true, ((mkRat (133397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 1, true⟩, [333, 326, 339, 42, 302, 1, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (242611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, true⟩, [333, 326, 339, 42, 304, 329], ⟨areaIndex (0, 2, 6), false, ((mkRat (343473) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 9, true⟩, [333, 326, 339, 42, 260, 170], ⟨areaIndex (0, 6, 9), false, ((mkRat (241281) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 2, 4, false⟩, [159, 289, 52, 327, 80, 292, 82], ⟨areaIndex (2, 4, 9), false, ((mkRat (327263) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [262, 335, 52, 49, 7, 10, 305], ⟨areaIndex (0, 2, 9), true, ((mkRat (82497) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [262, 335, 52, 49, 72, 24], ⟨areaIndex (0, 8, 9), false, ((mkRat (317043) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [308, 281, 324, 323, 83, 159, 50], ⟨areaIndex (3, 6, 8), false, ((mkRat (23549) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [324, 293, 311], ⟨areaIndex (0, 4, 7), true, ((mkRat (142561) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [325, 293, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (19193) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [20, 21, 336], ⟨areaIndex (0, 7, 8), true, ((mkRat (208209) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [338, 295, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (441221) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [291, 31, 342], ⟨areaIndex (1, 3, 5), true, ((mkRat (75609) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [338, 42, 287], ⟨areaIndex (2, 3, 4), true, ((mkRat (90111) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [42, 296, 325], ⟨areaIndex (2, 4, 8), true, ((mkRat (60909) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [42, 339, 326], ⟨areaIndex (2, 4, 9), true, ((mkRat (427529) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [287, 291, 323], ⟨areaIndex (3, 4, 5), true, ((mkRat (197857) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [47, 52, 334], ⟨areaIndex (3, 4, 8), true, ((mkRat (393441) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [323, 325, 57], ⟨areaIndex (4, 5, 8), true, ((mkRat (15761) 40000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [323, 326, 282], ⟨areaIndex (4, 5, 9), true, ((mkRat (45889) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 9⟩), [6, 19, 343, 22, 345], ⟨areaIndex (0, 1, 5), true, ((mkRat (22563) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [7, 350, 8, 124, 71], ⟨areaIndex (0, 2, 7), true, ((mkRat (210957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [11, 20, 124, 340, 73], ⟨areaIndex (0, 3, 5), true, ((mkRat (150483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [351, 22, 18, 21, 348], ⟨areaIndex (0, 4, 5), true, ((mkRat (86081) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [42, 1, 34, 8, 337], ⟨areaIndex (1, 2, 4), true, ((mkRat (55563) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [359, 1, 36, 11, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (140919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [323, 311, 324, 19, 337], ⟨areaIndex (5, 6, 7), true, ((mkRat (13301) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [323, 312, 326, 19, 337], ⟨areaIndex (5, 6, 9), true, ((mkRat (28733) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [47, 6, 331, 95, 170], ⟨areaIndex (1, 3, 9), true, ((mkRat (103399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [47, 314, 52, 18, 330], ⟨areaIndex (4, 8, 9), true, ((mkRat (8769) 40000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 8), [292, 13, 360, 7, 356, 364, 71], ⟨areaIndex (2, 5, 8), true, ((mkRat (183721) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [367, 311, 34, 124, 31, 350, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (18257) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [355, 311, 373, 363, 42, 124, 73], ⟨areaIndex (2, 3, 6), true, ((mkRat (13569) 62500))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [42, 27, 326, 363, 357, 311, 73], ⟨areaIndex (2, 6, 9), true, ((mkRat (183169) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [360, 27, 371, 20, 361, 352, 73], ⟨areaIndex (5, 8, 9), true, ((mkRat (219981) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [325, 27, 371, 311, 326, 352, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (79429) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [354, 24, 342, 13, 31, 21, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (38651) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [366, 22, 328, 347, 29, 18, 341], ⟨areaIndex (2, 4, 5), true, ((mkRat (104591) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [8, 31, 42, 0, 10, 367, 77], ⟨areaIndex (0, 4, 6), true, ((mkRat (188841) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [359, 343, 351, 31, 13, 34, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (51601) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 4 9), [1, 375, 331, 10, 6, 42, 170], ⟨areaIndex (1, 2, 6), true, ((mkRat (67169) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [10, 359, 24, 355, 305, 373, 71], ⟨areaIndex (2, 6, 8), true, ((mkRat (103291) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 9), [10, 47, 312, 355, 347, 373, 71], ⟨areaIndex (2, 6, 9), true, ((mkRat (46217) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [20, 359, 352, 358, 21, 319, 71], ⟨areaIndex (5, 7, 8), true, ((mkRat (236789) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [350, 52, 27, 359, 18, 50, 72], ⟨areaIndex (4, 7, 9), true, ((mkRat (176711) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 371, 367, 314, 1, 52, 71], ⟨areaIndex (1, 8, 9), true, ((mkRat (23859) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [353, 67, 63], ⟨areaIndex (0, 1, 2), false, ((mkRat (961201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [29, 9, 362], ⟨areaIndex (0, 1, 2), true, ((mkRat (45813) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [381, 343, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (108403) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [372, 9, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (369721) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [373, 71, 380], ⟨areaIndex (0, 3, 6), false, ((mkRat (328227) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [378, 364, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (398087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [73, 365, 20], ⟨areaIndex (4, 5, 7), false, ((mkRat (68903) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [324, 380, 311], ⟨areaIndex (0, 4, 7), true, ((mkRat (713789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [325, 380, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (480809) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [20, 19, 368], ⟨areaIndex (0, 6, 7), true, ((mkRat (31901) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [22, 19, 369], ⟨areaIndex (0, 6, 9), true, ((mkRat (75233) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [20, 21, 385], ⟨areaIndex (0, 7, 8), true, ((mkRat (422789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [21, 22, 376], ⟨areaIndex (0, 8, 9), true, ((mkRat (405981) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [52, 370, 387], ⟨areaIndex (1, 3, 8), true, ((mkRat (434989) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [342, 381, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (432801) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [374, 42, 373], ⟨areaIndex (2, 3, 4), true, ((mkRat (2851) 6250))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [42, 384, 326], ⟨areaIndex (2, 4, 9), true, ((mkRat (433233) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [47, 51, 386], ⟨areaIndex (3, 4, 7), true, ((mkRat (362711) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [47, 52, 371], ⟨areaIndex (3, 4, 8), true, ((mkRat (16209) 40000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [323, 326, 369], ⟨areaIndex (4, 5, 9), true, ((mkRat (186177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [388, 29, 9, 362, 380, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (1598) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [63, 31, 393, 343, 395, 35, 405], ⟨areaIndex (4, 6, 7), true, ((mkRat (27021) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [63, 31, 393, 343, 396, 36, 406], ⟨areaIndex (4, 6, 8), true, ((mkRat (40963) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [63, 31, 393, 343, 18, 331, 47], ⟨areaIndex (4, 6, 9), true, ((mkRat (39089) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [344, 43, 19, 9, 95, 41, 49], ⟨areaIndex (3, 5, 9), true, ((mkRat (53679) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [392, 378, 19, 364, 1, 367, 34], ⟨areaIndex (1, 4, 5), true, ((mkRat (24947) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [72, 52, 400, 95, 72], ⟨areaIndex (0, 3, 9), false, ((mkRat (448457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [72, 52, 400, 95, 1, 367, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (113533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [72, 52, 400, 95, 390, 401], ⟨areaIndex (1, 8, 9), true, ((mkRat (119799) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [72, 52, 400, 95, 396, 406], ⟨areaIndex (4, 8, 9), true, ((mkRat (55209) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [170, 407, 22, 365, 399, 55, 61], ⟨areaIndex (5, 7, 8), true, ((mkRat (29913) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [170, 411, 398, 380, 170], ⟨areaIndex (0, 4, 6), false, ((mkRat (382047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [170, 411, 398, 380, 7, 403, 41], ⟨areaIndex (2, 3, 6), true, ((mkRat (111603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 9, false⟩, [170, 411, 398, 380, 347, 404], ⟨areaIndex (2, 6, 9), true, ((mkRat (37213) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [348, 376, 22, 21, 396, 18], ⟨areaIndex (0, 4, 5), true, ((mkRat (86153) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [79, 52, 416, 370, 63, 65], ⟨areaIndex (0, 1, 9), false, ((mkRat (436271) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 3, true⟩, [80, 373, 42, 420, 7, 71], ⟨areaIndex (0, 3, 6), false, ((mkRat (20411) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [82, 410, 383, 42, 29, 413, 402], ⟨areaIndex (1, 5, 6), true, ((mkRat (134821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 1, true⟩, [346, 411, 421, 42, 389, 1, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (24373) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 2, 4, false⟩, [159, 376, 52, 412, 80, 379, 82], ⟨areaIndex (2, 4, 9), false, ((mkRat (653553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [349, 377, 52, 49, 7, 10, 391], ⟨areaIndex (0, 2, 9), true, ((mkRat (33219) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [349, 377, 52, 49, 72, 24], ⟨areaIndex (0, 8, 9), false, ((mkRat (79177) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [394, 368, 409, 408, 83, 159, 50], ⟨areaIndex (3, 6, 8), false, ((mkRat (588027) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [381, 426, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (271567) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [52, 95, 400], ⟨areaIndex (0, 3, 8), true, ((mkRat (698043) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [409, 380, 397], ⟨areaIndex (0, 4, 7), true, ((mkRat (724019) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [410, 380, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (7604) 15625))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [20, 21, 418], ⟨areaIndex (0, 7, 8), true, ((mkRat (53163) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [420, 382, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (28159) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [378, 31, 425], ⟨areaIndex (1, 3, 5), true, ((mkRat (15297) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [420, 42, 373], ⟨areaIndex (2, 3, 4), true, ((mkRat (231131) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [42, 383, 410], ⟨areaIndex (2, 4, 8), true, ((mkRat (504397) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [373, 378, 408], ⟨areaIndex (3, 4, 5), true, ((mkRat (100733) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [47, 52, 417], ⟨areaIndex (3, 4, 8), true, ((mkRat (101709) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [408, 410, 57], ⟨areaIndex (4, 5, 8), true, ((mkRat (400087) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [408, 411, 369], ⟨areaIndex (4, 5, 9), true, ((mkRat (9339) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [431, 22, 6, 21, 429], ⟨areaIndex (0, 1, 5), true, ((mkRat (181639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [7, 433, 8, 124, 71], ⟨areaIndex (0, 2, 7), true, ((mkRat (212009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [11, 20, 124, 422, 73], ⟨areaIndex (0, 3, 5), true, ((mkRat (75607) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [434, 22, 18, 21, 429], ⟨areaIndex (0, 4, 5), true, ((mkRat (173347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [47, 432, 52, 11, 83], ⟨areaIndex (0, 3, 9), true, ((mkRat (199587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [42, 1, 34, 8, 419], ⟨areaIndex (1, 2, 4), true, ((mkRat (112939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [441, 1, 36, 11, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (35613) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [55, 1, 36, 433, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (93491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [408, 397, 409, 19, 419], ⟨areaIndex (5, 6, 7), true, ((mkRat (69009) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [408, 398, 411, 19, 419], ⟨areaIndex (5, 6, 9), true, ((mkRat (59309) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [47, 6, 415, 448, 170], ⟨areaIndex (1, 3, 9), true, ((mkRat (103893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [47, 400, 52, 18, 414], ⟨areaIndex (4, 8, 9), true, ((mkRat (228111) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 8), [379, 432, 442, 7, 439, 446, 71], ⟨areaIndex (2, 5, 8), true, ((mkRat (47029) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [450, 397, 34, 124, 31, 433, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (37147) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [438, 397, 457, 445, 42, 124, 73], ⟨areaIndex (2, 3, 6), true, ((mkRat (22509) 100000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [442, 27, 455, 20, 443, 435, 73], ⟨areaIndex (5, 8, 9), true, ((mkRat (227731) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [410, 27, 455, 397, 411, 435, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (41479) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [437, 24, 425, 432, 31, 21, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (39201) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [449, 22, 413, 428, 29, 18, 423], ⟨areaIndex (2, 4, 5), true, ((mkRat (105003) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 6), [449, 398, 42, 6, 34, 428, 170], ⟨areaIndex (1, 2, 6), true, ((mkRat (8487) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [8, 31, 42, 0, 10, 450, 77], ⟨areaIndex (0, 4, 6), true, ((mkRat (18939) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [441, 426, 434, 31, 432, 34, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (211161) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [10, 441, 24, 438, 391, 457, 71], ⟨areaIndex (2, 6, 8), true, ((mkRat (106639) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 9), [10, 47, 398, 438, 428, 457, 71], ⟨areaIndex (2, 6, 9), true, ((mkRat (191391) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [20, 441, 435, 440, 21, 405, 71], ⟨areaIndex (5, 7, 8), true, ((mkRat (49011) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [433, 52, 27, 441, 18, 50, 72], ⟨areaIndex (4, 7, 9), true, ((mkRat (89563) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 455, 450, 400, 1, 52, 71], ⟨areaIndex (1, 8, 9), true, ((mkRat (62021) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [436, 67, 63], ⟨areaIndex (0, 1, 2), false, ((mkRat (475939) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [29, 9, 444], ⟨areaIndex (0, 1, 2), true, ((mkRat (367639) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [465, 426, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (547891) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [456, 9, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (93529) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [461, 446, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (200509) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [52, 448, 400], ⟨areaIndex (0, 3, 8), true, ((mkRat (87321) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [73, 447, 20], ⟨areaIndex (4, 5, 7), false, ((mkRat (137569) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [409, 464, 397], ⟨areaIndex (0, 4, 7), true, ((mkRat (90571) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [410, 464, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (97441) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [20, 19, 452], ⟨areaIndex (0, 6, 7), true, ((mkRat (162009) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [22, 19, 453], ⟨areaIndex (0, 6, 9), true, ((mkRat (152309) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [20, 21, 468], ⟨areaIndex (0, 7, 8), true, ((mkRat (86211) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [21, 22, 459], ⟨areaIndex (0, 8, 9), true, ((mkRat (413731) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [466, 463, 465], ⟨areaIndex (1, 2, 8), true, ((mkRat (560231) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [52, 454, 470], ⟨areaIndex (1, 3, 8), true, ((mkRat (444977) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [425, 465, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (219491) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [458, 42, 457], ⟨areaIndex (2, 3, 4), true, ((mkRat (233339) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [457, 461, 408], ⟨areaIndex (3, 4, 5), true, ((mkRat (25479) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [47, 51, 469], ⟨areaIndex (3, 4, 7), true, ((mkRat (182563) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [47, 52, 455], ⟨areaIndex (3, 4, 8), true, ((mkRat (414111) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [52, 412, 459], ⟨areaIndex (3, 5, 8), true, ((mkRat (428089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [471, 29, 9, 444, 464, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (102417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [63, 31, 475, 426, 478, 451, 489], ⟨areaIndex (4, 6, 7), true, ((mkRat (109193) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [63, 31, 475, 426, 479, 36, 490], ⟨areaIndex (4, 6, 8), true, ((mkRat (8317) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [63, 31, 475, 426, 18, 415, 47], ⟨areaIndex (4, 6, 9), true, ((mkRat (157127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [424, 461, 19, 446, 1, 450, 34], ⟨areaIndex (1, 4, 5), true, ((mkRat (100041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [72, 52, 483, 448, 72], ⟨areaIndex (0, 3, 9), false, ((mkRat (440707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 2, true⟩, [72, 52, 483, 448, 472, 77, 78], ⟨areaIndex (1, 2, 9), false, ((mkRat (362913) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [72, 52, 483, 448, 1, 450, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (57297) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [72, 52, 483, 448, 473, 485], ⟨areaIndex (1, 8, 9), true, ((mkRat (49619) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [72, 52, 483, 448, 479, 490], ⟨areaIndex (4, 8, 9), true, ((mkRat (228659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [170, 495, 481, 464, 170], ⟨areaIndex (0, 4, 6), false, ((mkRat (37759) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [170, 495, 481, 464, 7, 487, 41], ⟨areaIndex (2, 3, 6), true, ((mkRat (114309) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [429, 459, 22, 21, 473, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (91169) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [429, 459, 22, 21, 479, 18], ⟨areaIndex (0, 4, 5), true, ((mkRat (173427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [79, 52, 500, 454, 63, 65], ⟨areaIndex (0, 1, 9), false, ((mkRat (872471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 3, true⟩, [80, 457, 42, 503, 7, 71], ⟨areaIndex (0, 3, 6), false, ((mkRat (324723) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [82, 494, 466, 42, 29, 496, 486], ⟨areaIndex (1, 5, 6), true, ((mkRat (33919) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 1, true⟩, [427, 495, 467, 42, 472, 1, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (4891) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [83, 501, 52, 47, 11, 476], ⟨areaIndex (0, 3, 9), true, ((mkRat (39931) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [83, 501, 52, 47, 488, 491], ⟨areaIndex (3, 5, 9), true, ((mkRat (10859) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 2, 4, false⟩, [159, 459, 52, 511, 80, 462, 82], ⟨areaIndex (2, 4, 9), false, ((mkRat (163239) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [430, 460, 52, 49, 7, 10, 474], ⟨areaIndex (0, 2, 9), true, ((mkRat (166877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [430, 460, 52, 49, 72, 24], ⟨areaIndex (0, 8, 9), false, ((mkRat (158261) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [477, 452, 493, 492, 83, 159, 50], ⟨areaIndex (3, 6, 8), false, ((mkRat (587557) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [29, 9, 504], ⟨areaIndex (0, 1, 2), true, ((mkRat (184169) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [465, 509, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (548711) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [462, 9, 505], ⟨areaIndex (0, 2, 4), true, ((mkRat (37143) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [51, 510, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (77131) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [52, 510, 483], ⟨areaIndex (0, 3, 8), true, ((mkRat (353193) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [493, 464, 480], ⟨areaIndex (0, 4, 7), true, ((mkRat (365897) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [494, 464, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (98063) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [503, 463, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (45741) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [461, 31, 508], ⟨areaIndex (1, 3, 5), true, ((mkRat (9637) 25000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [508, 465, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (439837) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [503, 42, 457], ⟨areaIndex (2, 3, 4), true, ((mkRat (235103) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [457, 461, 492], ⟨areaIndex (3, 4, 5), true, ((mkRat (407809) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [47, 52, 501], ⟨areaIndex (3, 4, 8), true, ((mkRat (414659) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [52, 511, 459], ⟨areaIndex (3, 5, 8), true, ((mkRat (429321) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [492, 494, 57], ⟨areaIndex (4, 5, 8), true, ((mkRat (201671) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [492, 495, 453], ⟨areaIndex (4, 5, 9), true, ((mkRat (189081) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [517, 22, 6, 21, 514], ⟨areaIndex (0, 1, 5), true, ((mkRat (36513) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [7, 521, 518, 519, 71], ⟨areaIndex (0, 2, 7), true, ((mkRat (26643) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [11, 20, 519, 505, 73], ⟨areaIndex (0, 3, 5), true, ((mkRat (75887) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [522, 22, 18, 21, 514], ⟨areaIndex (0, 4, 5), true, ((mkRat (86993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [47, 520, 52, 11, 83], ⟨areaIndex (0, 3, 9), true, ((mkRat (200671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [47, 529, 527, 52, 83], ⟨areaIndex (3, 5, 9), true, ((mkRat (108769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [42, 1, 34, 518, 502], ⟨areaIndex (1, 2, 4), true, ((mkRat (28597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [528, 1, 36, 11, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (143347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [55, 1, 36, 521, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (4719) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [492, 480, 493, 19, 502], ⟨areaIndex (5, 6, 7), true, ((mkRat (70837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [492, 481, 495, 19, 502], ⟨areaIndex (5, 6, 9), true, ((mkRat (30331) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [47, 6, 499, 536, 170], ⟨areaIndex (1, 3, 9), true, ((mkRat (52147) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [47, 483, 52, 18, 497], ⟨areaIndex (4, 8, 9), true, ((mkRat (116879) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [29, 520, 525, 7, 484, 534, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (191627) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [539, 480, 34, 519, 31, 521, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (150369) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [526, 480, 546, 533, 42, 519, 73], ⟨areaIndex (2, 3, 6), true, ((mkRat (115423) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [530, 27, 544, 20, 531, 482, 73], ⟨areaIndex (5, 8, 9), true, ((mkRat (232929) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [494, 27, 544, 480, 495, 482, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (273) 1600))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [524, 24, 508, 520, 31, 21, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (31817) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [538, 22, 496, 513, 29, 18, 506], ⟨areaIndex (2, 4, 5), true, ((mkRat (105303) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 6), [538, 481, 42, 6, 34, 513, 170], ⟨areaIndex (1, 2, 6), true, ((mkRat (136901) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [528, 509, 522, 31, 520, 34, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (214553) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [10, 528, 24, 526, 474, 546, 71], ⟨areaIndex (2, 6, 8), true, ((mkRat (54389) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 9), [10, 47, 481, 526, 513, 546, 71], ⟨areaIndex (2, 6, 9), true, ((mkRat (3062) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [20, 528, 482, 527, 21, 489, 71], ⟨areaIndex (5, 7, 8), true, ((mkRat (125237) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [521, 52, 27, 528, 18, 50, 72], ⟨areaIndex (4, 7, 9), true, ((mkRat (180657) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 1 2 9), [516, 495, 513, 34, 6, 42, 498], ⟨areaIndex (0, 4, 6), true, ((mkRat (190041) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 544, 539, 483, 1, 52, 71], ⟨areaIndex (1, 8, 9), true, ((mkRat (254053) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [523, 67, 63], ⟨areaIndex (0, 1, 2), false, ((mkRat (236253) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [29, 9, 532], ⟨areaIndex (0, 1, 2), true, ((mkRat (73713) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [553, 509, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (552103) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [545, 9, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (377627) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [550, 534, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (403859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [52, 536, 483], ⟨areaIndex (0, 3, 8), true, ((mkRat (353701) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [73, 535, 20], ⟨areaIndex (4, 5, 7), false, ((mkRat (343603) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [493, 558, 480], ⟨areaIndex (0, 4, 7), true, ((mkRat (146489) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [494, 558, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (245483) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [20, 19, 541], ⟨areaIndex (0, 6, 7), true, ((mkRat (163837) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [22, 19, 542], ⟨areaIndex (0, 6, 9), true, ((mkRat (76831) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [20, 21, 556], ⟨areaIndex (0, 7, 8), true, ((mkRat (218237) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [21, 22, 548], ⟨areaIndex (0, 8, 9), true, ((mkRat (418929) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [554, 552, 553], ⟨areaIndex (1, 2, 8), true, ((mkRat (56901) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [52, 543, 559], ⟨areaIndex (1, 3, 8), true, ((mkRat (451347) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [508, 553, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (443229) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [547, 42, 546], ⟨areaIndex (2, 3, 4), true, ((mkRat (94843) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [546, 550, 492], ⟨areaIndex (3, 4, 5), true, ((mkRat (411871) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [47, 51, 557], ⟨areaIndex (3, 4, 7), true, ((mkRat (366657) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [47, 52, 544], ⟨areaIndex (3, 4, 8), true, ((mkRat (209879) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [52, 537, 548], ⟨areaIndex (3, 5, 8), true, ((mkRat (217349) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [560, 29, 9, 532, 558, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (102549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [63, 31, 564, 509, 567, 540, 578], ⟨areaIndex (4, 6, 7), true, ((mkRat (44061) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [63, 31, 564, 509, 18, 499, 47], ⟨areaIndex (4, 6, 9), true, ((mkRat (157613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [507, 550, 19, 534, 1, 539, 34], ⟨areaIndex (1, 4, 5), true, ((mkRat (100209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [72, 52, 572, 536, 72], ⟨areaIndex (0, 3, 9), false, ((mkRat (435509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 2, true⟩, [72, 52, 572, 536, 561, 77, 78], ⟨areaIndex (1, 2, 9), false, ((mkRat (181257) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [72, 52, 572, 536, 1, 539, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (115261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [72, 52, 572, 536, 568, 579], ⟨areaIndex (4, 8, 9), true, ((mkRat (233797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [170, 583, 570, 558, 170], ⟨areaIndex (0, 4, 6), false, ((mkRat (187199) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [170, 583, 570, 558, 7, 576, 41], ⟨areaIndex (2, 3, 6), true, ((mkRat (116291) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [514, 548, 22, 21, 562, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (22883) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [514, 548, 22, 21, 568, 18], ⟨areaIndex (0, 4, 5), true, ((mkRat (87041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [514, 548, 22, 21, 63, 574, 543], ⟨areaIndex (1, 3, 5), false, ((mkRat (624553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [593, 550, 508, 31, 36, 579, 530], ⟨areaIndex (4, 6, 8), true, ((mkRat (42039) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [79, 52, 559, 543, 63, 65], ⟨areaIndex (0, 1, 9), false, ((mkRat (436207) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 3, true⟩, [80, 546, 42, 590, 7, 71], ⟨areaIndex (0, 3, 6), false, ((mkRat (646839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [82, 594, 554, 42, 29, 584, 575], ⟨areaIndex (1, 5, 6), true, ((mkRat (136261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 1, true⟩, [512, 583, 555, 42, 561, 1, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (61279) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [83, 588, 52, 47, 11, 565], ⟨areaIndex (0, 3, 9), true, ((mkRat (200803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [83, 588, 52, 47, 577, 580], ⟨areaIndex (3, 5, 9), true, ((mkRat (21999) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 2, 4, false⟩, [159, 548, 52, 600, 80, 551, 82], ⟨areaIndex (2, 4, 9), false, ((mkRat (652553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [515, 549, 52, 49, 7, 10, 563], ⟨areaIndex (0, 2, 9), true, ((mkRat (41873) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [515, 549, 52, 49, 72, 24], ⟨areaIndex (0, 8, 9), false, ((mkRat (79099) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [566, 541, 582, 581, 83, 159, 50], ⟨areaIndex (3, 6, 8), false, ((mkRat (293607) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [29, 9, 591], ⟨areaIndex (0, 1, 2), true, ((mkRat (46133) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [553, 598, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (552669) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [551, 9, 592], ⟨areaIndex (0, 2, 4), true, ((mkRat (74477) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [51, 599, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (386803) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [52, 599, 572], ⟨areaIndex (0, 3, 8), true, ((mkRat (178183) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [582, 558, 569], ⟨areaIndex (0, 4, 7), true, ((mkRat (36901) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [594, 558, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (123309) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [590, 552, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (462483) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [550, 31, 597], ⟨areaIndex (1, 3, 5), true, ((mkRat (194173) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [597, 553, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (221907) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [590, 42, 546], ⟨areaIndex (2, 3, 4), true, ((mkRat (475951) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [546, 550, 581], ⟨areaIndex (3, 4, 5), true, ((mkRat (412003) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [47, 52, 588], ⟨areaIndex (3, 4, 8), true, ((mkRat (419797) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [52, 600, 548], ⟨areaIndex (3, 5, 8), true, ((mkRat (108981) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [581, 594, 57], ⟨areaIndex (4, 5, 8), true, ((mkRat (25359) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [581, 583, 542], ⟨areaIndex (4, 5, 9), true, ((mkRat (190743) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [606, 22, 6, 21, 603], ⟨areaIndex (0, 1, 5), true, ((mkRat (9161) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [7, 610, 607, 608, 71], ⟨areaIndex (0, 2, 7), true, ((mkRat (21453) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [11, 20, 608, 592, 73], ⟨areaIndex (0, 3, 5), true, ((mkRat (152249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [611, 22, 18, 21, 603], ⟨areaIndex (0, 4, 5), true, ((mkRat (34897) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [47, 609, 52, 11, 83], ⟨areaIndex (0, 3, 9), true, ((mkRat (25187) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [47, 618, 616, 52, 83], ⟨areaIndex (3, 5, 9), true, ((mkRat (27543) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [42, 1, 34, 607, 589], ⟨areaIndex (1, 2, 4), true, ((mkRat (115601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [617, 1, 36, 11, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (28787) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [55, 1, 36, 610, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (95093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [581, 569, 582, 19, 589], ⟨areaIndex (5, 6, 7), true, ((mkRat (72237) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [581, 570, 583, 19, 589], ⟨areaIndex (5, 6, 9), true, ((mkRat (1927) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [47, 6, 587, 625, 170], ⟨areaIndex (1, 3, 9), true, ((mkRat (52283) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [47, 572, 52, 18, 585], ⟨areaIndex (4, 8, 9), true, ((mkRat (118829) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [29, 609, 614, 7, 573, 623, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (194189) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [628, 569, 34, 608, 31, 610, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (37943) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [615, 569, 635, 622, 42, 608, 73], ⟨areaIndex (2, 3, 6), true, ((mkRat (117633) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [619, 27, 633, 20, 620, 571, 73], ⟨areaIndex (5, 8, 9), true, ((mkRat (237211) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [594, 27, 633, 569, 583, 571, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (43549) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [613, 24, 597, 609, 31, 21, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (40209) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [627, 22, 584, 602, 29, 18, 595], ⟨areaIndex (2, 4, 5), true, ((mkRat (52771) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 6), [627, 570, 42, 6, 34, 602, 170], ⟨areaIndex (1, 2, 6), true, ((mkRat (68891) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [617, 598, 611, 31, 609, 34, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (21693) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [10, 617, 24, 615, 563, 635, 71], ⟨areaIndex (2, 6, 8), true, ((mkRat (3447) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 9), [10, 47, 570, 615, 602, 635, 71], ⟨areaIndex (2, 6, 9), true, ((mkRat (199363) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [20, 617, 571, 616, 21, 578, 71], ⟨areaIndex (5, 7, 8), true, ((mkRat (10207) 40000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [610, 52, 27, 617, 18, 50, 72], ⟨areaIndex (4, 7, 9), true, ((mkRat (181773) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 1 2 9), [605, 583, 602, 34, 6, 42, 586], ⟨areaIndex (0, 4, 6), true, ((mkRat (95367) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 633, 628, 572, 1, 52, 71], ⟨areaIndex (1, 8, 9), true, ((mkRat (64537) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [612, 67, 63], ⟨areaIndex (0, 1, 2), false, ((mkRat (939939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [29, 9, 621], ⟨areaIndex (0, 1, 2), true, ((mkRat (18461) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [642, 598, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (277523) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [634, 9, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (380189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [639, 623, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (81217) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [52, 625, 572], ⟨areaIndex (0, 3, 8), true, ((mkRat (28537) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [73, 624, 20], ⟨areaIndex (4, 5, 7), false, ((mkRat (686707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [582, 647, 569], ⟨areaIndex (0, 4, 7), true, ((mkRat (738713) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [594, 647, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (493929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [20, 19, 630], ⟨areaIndex (0, 6, 7), true, ((mkRat (165237) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [22, 19, 631], ⟨areaIndex (0, 6, 9), true, ((mkRat (19333) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [20, 21, 645], ⟨areaIndex (0, 7, 8), true, ((mkRat (17647) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [21, 22, 637], ⟨areaIndex (0, 8, 9), true, ((mkRat (423211) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [643, 641, 642], ⟨areaIndex (1, 2, 8), true, ((mkRat (14383) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [52, 632, 648], ⟨areaIndex (1, 3, 8), true, ((mkRat (227857) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [597, 642, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (446191) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [636, 42, 635], ⟨areaIndex (2, 3, 4), true, ((mkRat (240019) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [635, 639, 581], ⟨areaIndex (3, 4, 5), true, ((mkRat (415157) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [47, 51, 646], ⟨areaIndex (3, 4, 7), true, ((mkRat (367773) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [47, 52, 633], ⟨areaIndex (3, 4, 8), true, ((mkRat (211829) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [52, 626, 637], ⟨areaIndex (3, 5, 8), true, ((mkRat (440383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [649, 29, 9, 621, 647, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (10267) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [63, 31, 653, 598, 656, 629, 667], ⟨areaIndex (4, 6, 7), true, ((mkRat (221787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [63, 31, 653, 598, 18, 587, 47], ⟨areaIndex (4, 6, 9), true, ((mkRat (39483) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [596, 639, 19, 623, 1, 628, 34], ⟨areaIndex (1, 4, 5), true, ((mkRat (100323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [72, 52, 661, 625, 72], ⟨areaIndex (0, 3, 9), false, ((mkRat (431227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 2, true⟩, [72, 52, 661, 625, 650, 77, 78], ⟨areaIndex (1, 2, 9), false, ((mkRat (36219) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [72, 52, 661, 625, 1, 628, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (14469) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [72, 52, 661, 625, 657, 668], ⟨areaIndex (4, 8, 9), true, ((mkRat (237727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [170, 672, 659, 647, 170], ⟨areaIndex (0, 4, 6), false, ((mkRat (14883) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [170, 672, 659, 647, 7, 665, 41], ⟨areaIndex (2, 3, 6), true, ((mkRat (117819) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [603, 637, 22, 21, 651, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (183569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [603, 637, 22, 21, 657, 18], ⟨areaIndex (0, 4, 5), true, ((mkRat (174587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [603, 637, 22, 21, 63, 663, 632], ⟨areaIndex (1, 3, 5), false, ((mkRat (311861) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [603, 637, 22, 21, 71, 668, 47], ⟨areaIndex (3, 4, 5), false, ((mkRat (312013) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [682, 639, 597, 31, 36, 668, 619], ⟨areaIndex (4, 6, 8), true, ((mkRat (52967) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [79, 52, 648, 632, 63, 65], ⟨areaIndex (0, 1, 9), false, ((mkRat (6979) 8000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 3, true⟩, [80, 635, 42, 679, 7, 71], ⟨areaIndex (0, 3, 6), false, ((mkRat (322393) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [82, 684, 643, 42, 29, 673, 664], ⟨areaIndex (1, 5, 6), true, ((mkRat (136669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 1, true⟩, [601, 672, 644, 42, 650, 1, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (3836) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [83, 677, 52, 47, 11, 654], ⟨areaIndex (0, 3, 9), true, ((mkRat (100793) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [83, 677, 52, 47, 666, 669], ⟨areaIndex (3, 5, 9), true, ((mkRat (111161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 2, 4, false⟩, [159, 637, 52, 690, 80, 640, 82], ⟨areaIndex (2, 4, 9), false, ((mkRat (326111) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [604, 638, 52, 49, 7, 10, 652], ⟨areaIndex (0, 2, 9), true, ((mkRat (167941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [604, 638, 52, 49, 72, 24], ⟨areaIndex (0, 8, 9), false, ((mkRat (19769) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [655, 630, 671, 670, 83, 159, 50], ⟨areaIndex (3, 6, 8), false, ((mkRat (23477) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [29, 9, 680], ⟨areaIndex (0, 1, 2), true, ((mkRat (369569) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [642, 688, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (277717) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [640, 9, 681], ⟨areaIndex (0, 2, 4), true, ((mkRat (373129) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [51, 689, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (193793) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [52, 689, 661], ⟨areaIndex (0, 3, 8), true, ((mkRat (717797) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [671, 647, 658], ⟨areaIndex (0, 4, 7), true, ((mkRat (148599) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [684, 647, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (247801) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [679, 641, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (23321) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [639, 31, 687], ⟨areaIndex (1, 3, 5), true, ((mkRat (78101) 200000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [687, 642, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (446599) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [679, 42, 635], ⟨areaIndex (2, 3, 4), true, ((mkRat (48041) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [635, 639, 670], ⟨areaIndex (3, 4, 5), true, ((mkRat (207639) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [47, 52, 677], ⟨areaIndex (3, 4, 8), true, ((mkRat (423727) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [52, 690, 637], ⟨areaIndex (3, 5, 8), true, ((mkRat (110343) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [670, 684, 57], ⟨areaIndex (4, 5, 8), true, ((mkRat (203769) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [670, 672, 631], ⟨areaIndex (4, 5, 9), true, ((mkRat (38393) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [696, 22, 6, 21, 693], ⟨areaIndex (0, 1, 5), true, ((mkRat (183679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [7, 700, 697, 698, 71], ⟨areaIndex (0, 2, 7), true, ((mkRat (107791) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [11, 20, 698, 681, 73], ⟨areaIndex (0, 3, 5), true, ((mkRat (152597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [701, 22, 18, 21, 693], ⟨areaIndex (0, 4, 5), true, ((mkRat (174883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [47, 699, 52, 11, 83], ⟨areaIndex (0, 3, 9), true, ((mkRat (101077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [47, 708, 706, 52, 83], ⟨areaIndex (3, 5, 9), true, ((mkRat (22261) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [42, 1, 34, 697, 678], ⟨areaIndex (1, 2, 4), true, ((mkRat (29127) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [707, 1, 36, 11, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (28877) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [55, 1, 36, 700, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (47831) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [670, 658, 671, 19, 678], ⟨areaIndex (5, 6, 7), true, ((mkRat (73313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [670, 659, 672, 19, 678], ⟨areaIndex (5, 6, 9), true, ((mkRat (12483) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [47, 6, 676, 715, 170], ⟨areaIndex (1, 3, 9), true, ((mkRat (4191) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [47, 661, 52, 18, 674], ⟨areaIndex (4, 8, 9), true, ((mkRat (240941) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [29, 699, 704, 7, 662, 713, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (2451) 12500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [718, 658, 34, 698, 31, 700, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (152859) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [705, 658, 725, 712, 42, 698, 73], ⟨areaIndex (2, 3, 6), true, ((mkRat (29837) 125000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [709, 27, 723, 20, 710, 660, 73], ⟨areaIndex (5, 8, 9), true, ((mkRat (48143) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [684, 27, 723, 658, 672, 660, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (177117) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [703, 24, 687, 699, 31, 21, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (81089) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [717, 22, 673, 692, 29, 18, 685], ⟨areaIndex (2, 4, 5), true, ((mkRat (105717) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 6), [717, 659, 42, 6, 34, 692, 170], ⟨areaIndex (1, 2, 6), true, ((mkRat (69221) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [667, 688, 700, 31, 698, 34, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (98569) 500000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [709, 31, 708, 34, 707, 687, 683], ⟨areaIndex (1, 6, 8), true, ((mkRat (54829) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [10, 707, 24, 705, 652, 725, 71], ⟨areaIndex (2, 6, 8), true, ((mkRat (222941) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 9), [10, 47, 659, 705, 692, 725, 71], ⟨areaIndex (2, 6, 9), true, ((mkRat (201969) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [19, 707, 24, 706, 21, 725, 71], ⟨areaIndex (5, 6, 8), true, ((mkRat (11631) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [20, 707, 660, 706, 21, 667, 71], ⟨areaIndex (5, 7, 8), true, ((mkRat (12953) 50000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [700, 52, 27, 707, 18, 50, 72], ⟨areaIndex (4, 7, 9), true, ((mkRat (182647) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 1 2 9), [695, 672, 692, 34, 6, 42, 675], ⟨areaIndex (0, 4, 6), true, ((mkRat (38247) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 723, 718, 661, 1, 52, 71], ⟨areaIndex (1, 8, 9), true, ((mkRat (261567) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [702, 67, 63], ⟨areaIndex (0, 1, 2), false, ((mkRat (468001) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [29, 9, 711], ⟨areaIndex (0, 1, 2), true, ((mkRat (369679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [733, 688, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (27891) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [724, 9, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (1194) 3125))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [729, 713, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (16311) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [52, 715, 661], ⟨areaIndex (0, 3, 8), true, ((mkRat (143673) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [73, 714, 20], ⟨areaIndex (4, 5, 7), false, ((mkRat (686309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [671, 739, 658], ⟨areaIndex (0, 4, 7), true, ((mkRat (92937) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [684, 739, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (496103) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [20, 19, 720], ⟨areaIndex (0, 6, 7), true, ((mkRat (166313) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [22, 19, 721], ⟨areaIndex (0, 6, 9), true, ((mkRat (31083) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [20, 21, 737], ⟨areaIndex (0, 7, 8), true, ((mkRat (22253) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [21, 22, 727], ⟨areaIndex (0, 8, 9), true, ((mkRat (85343) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [726, 731, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (235069) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [734, 731, 733], ⟨areaIndex (1, 2, 8), true, ((mkRat (580699) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [52, 722, 740], ⟨areaIndex (1, 3, 8), true, ((mkRat (229671) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [687, 733, 736], ⟨areaIndex (1, 5, 8), true, ((mkRat (449033) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [726, 42, 725], ⟨areaIndex (2, 3, 4), true, ((mkRat (96911) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [725, 729, 670], ⟨areaIndex (3, 4, 5), true, ((mkRat (417707) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [47, 51, 738], ⟨areaIndex (3, 4, 7), true, ((mkRat (368647) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [47, 52, 723], ⟨areaIndex (3, 4, 8), true, ((mkRat (426941) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [52, 716, 727], ⟨areaIndex (3, 5, 8), true, ((mkRat (22251) 50000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [670, 684, 736], ⟨areaIndex (4, 5, 8), true, ((mkRat (203793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [741, 29, 9, 711, 739, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (2569) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [63, 31, 745, 688, 748, 719, 760], ⟨areaIndex (4, 6, 7), true, ((mkRat (222929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [63, 31, 745, 688, 18, 676, 47], ⟨areaIndex (4, 6, 9), true, ((mkRat (15817) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [686, 729, 19, 713, 1, 718, 34], ⟨areaIndex (1, 4, 5), true, ((mkRat (100411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [72, 52, 753, 715, 72], ⟨areaIndex (0, 3, 9), false, ((mkRat (427723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 2, true⟩, [72, 52, 753, 715, 742, 77, 78], ⟨areaIndex (1, 2, 9), false, ((mkRat (361929) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [72, 52, 753, 715, 1, 718, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (116143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [72, 52, 753, 715, 743, 756], ⟨areaIndex (1, 8, 9), true, ((mkRat (261637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [72, 52, 753, 715, 749, 761], ⟨areaIndex (4, 8, 9), true, ((mkRat (120493) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [170, 766, 751, 739, 170], ⟨areaIndex (0, 4, 6), false, ((mkRat (74067) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [693, 727, 22, 21, 743, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (18403) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [693, 727, 22, 21, 749, 18], ⟨areaIndex (0, 4, 5), true, ((mkRat (174957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [693, 727, 22, 21, 63, 756, 722], ⟨areaIndex (1, 3, 5), false, ((mkRat (77881) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [693, 727, 22, 21, 71, 761, 47], ⟨areaIndex (3, 4, 5), false, ((mkRat (623437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [776, 729, 687, 31, 36, 761, 763], ⟨areaIndex (4, 6, 8), true, ((mkRat (26651) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [79, 52, 771, 722, 63, 65], ⟨areaIndex (0, 1, 9), false, ((mkRat (174469) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 3, true⟩, [80, 725, 42, 726, 7, 71], ⟨areaIndex (0, 3, 6), false, ((mkRat (128639) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [82, 778, 734, 42, 29, 767, 757], ⟨areaIndex (1, 5, 6), true, ((mkRat (137051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 1, true⟩, [691, 766, 735, 42, 742, 1, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (245793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [83, 772, 52, 47, 11, 746], ⟨areaIndex (0, 3, 9), true, ((mkRat (50557) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [83, 772, 52, 47, 759, 762], ⟨areaIndex (3, 5, 9), true, ((mkRat (22419) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 2, 4, false⟩, [159, 727, 52, 784, 80, 730, 82], ⟨areaIndex (2, 4, 9), false, ((mkRat (325977) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [694, 728, 52, 49, 7, 10, 744], ⟨areaIndex (0, 2, 9), true, ((mkRat (168277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [694, 728, 52, 49, 72, 24], ⟨areaIndex (0, 8, 9), false, ((mkRat (632453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [747, 720, 765, 764, 83, 159, 50], ⟨areaIndex (3, 6, 8), false, ((mkRat (586703) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [29, 9, 774], ⟨areaIndex (0, 1, 2), true, ((mkRat (37003) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [732, 782, 750], ⟨areaIndex (0, 1, 7), true, ((mkRat (775557) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [733, 782, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (558109) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [730, 9, 775], ⟨areaIndex (0, 2, 4), true, ((mkRat (186837) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [51, 783, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (97057) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [52, 783, 753], ⟨areaIndex (0, 3, 8), true, ((mkRat (721943) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [765, 739, 750], ⟨areaIndex (0, 4, 7), true, ((mkRat (74679) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [729, 31, 781], ⟨areaIndex (1, 3, 5), true, ((mkRat (392229) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [781, 733, 736], ⟨areaIndex (1, 5, 8), true, ((mkRat (89883) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [725, 729, 764], ⟨areaIndex (3, 4, 5), true, ((mkRat (417797) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [47, 52, 772], ⟨areaIndex (3, 4, 8), true, ((mkRat (213493) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [52, 784, 727], ⟨areaIndex (3, 5, 8), true, ((mkRat (44581) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [764, 778, 736], ⟨areaIndex (4, 5, 8), true, ((mkRat (51127) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [764, 766, 721], ⟨areaIndex (4, 5, 9), true, ((mkRat (2411) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [791, 22, 6, 21, 787], ⟨areaIndex (0, 1, 5), true, ((mkRat (92059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 6, 7⟩), [7, 750, 10, 793, 780], ⟨areaIndex (0, 2, 7), true, ((mkRat (216497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [11, 20, 793, 775, 73], ⟨areaIndex (0, 3, 5), true, ((mkRat (30573) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [47, 794, 52, 11, 83], ⟨areaIndex (0, 3, 9), true, ((mkRat (50673) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [47, 800, 798, 52, 83], ⟨areaIndex (3, 5, 9), true, ((mkRat (112209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [42, 1, 34, 792, 773], ⟨areaIndex (1, 2, 4), true, ((mkRat (117193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [799, 1, 36, 11, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (72379) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [55, 1, 36, 795, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (3003) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [764, 750, 765, 19, 773], ⟨areaIndex (5, 6, 7), true, ((mkRat (148279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [764, 751, 766, 19, 773], ⟨areaIndex (5, 6, 9), true, ((mkRat (7873) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [47, 753, 52, 18, 768], ⟨areaIndex (4, 8, 9), true, ((mkRat (243677) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [29, 794, 797, 7, 755, 805, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (24713) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [809, 750, 34, 793, 31, 795, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (76853) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [758, 750, 815, 804, 42, 793, 73], ⟨areaIndex (2, 3, 6), true, ((mkRat (120813) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [801, 27, 813, 20, 802, 752, 73], ⟨areaIndex (5, 8, 9), true, ((mkRat (243543) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [778, 27, 813, 750, 766, 752, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (179499) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [796, 24, 781, 794, 31, 21, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (32663) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [808, 22, 767, 786, 29, 18, 779], ⟨areaIndex (2, 4, 5), true, ((mkRat (2117) 20000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 6), [808, 751, 42, 6, 34, 786, 170], ⟨areaIndex (1, 2, 6), true, ((mkRat (138941) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [760, 782, 795, 31, 793, 34, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (98939) 500000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [801, 31, 800, 34, 799, 781, 777], ⟨areaIndex (1, 6, 8), true, ((mkRat (221381) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [10, 799, 24, 758, 744, 815, 71], ⟨areaIndex (2, 6, 8), true, ((mkRat (44973) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 9), [10, 47, 751, 758, 786, 815, 71], ⟨areaIndex (2, 6, 9), true, ((mkRat (6381) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [19, 799, 24, 798, 21, 815, 71], ⟨areaIndex (5, 6, 8), true, ((mkRat (93669) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [20, 799, 752, 798, 21, 760, 71], ⟨areaIndex (5, 7, 8), true, ((mkRat (131103) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [795, 52, 27, 799, 18, 50, 72], ⟨areaIndex (4, 7, 9), true, ((mkRat (183339) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 51, 810, 806, 790, 47, 73], ⟨areaIndex (1, 3, 9), true, ((mkRat (52533) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 1 2 9), [789, 766, 786, 34, 6, 42, 769], ⟨areaIndex (0, 4, 6), true, ((mkRat (95819) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 813, 809, 753, 1, 52, 71], ⟨areaIndex (1, 8, 9), true, ((mkRat (264409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [754, 67, 63], ⟨areaIndex (0, 1, 2), false, ((mkRat (233071) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [29, 9, 803], ⟨areaIndex (0, 1, 2), true, ((mkRat (185059) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [823, 782, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (280087) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [814, 9, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (47963) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [819, 805, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (20459) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [52, 806, 753], ⟨areaIndex (0, 3, 8), true, ((mkRat (722407) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [765, 830, 750], ⟨areaIndex (0, 4, 7), true, ((mkRat (747193) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [778, 830, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (248923) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [20, 19, 811], ⟨areaIndex (0, 6, 7), true, ((mkRat (334279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [22, 19, 812], ⟨areaIndex (0, 6, 9), true, ((mkRat (9749) 31250))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [20, 21, 827], ⟨areaIndex (0, 7, 8), true, ((mkRat (224103) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [21, 22, 817], ⟨areaIndex (0, 8, 9), true, ((mkRat (429543) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [816, 821, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (473567) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [824, 821, 823], ⟨areaIndex (1, 2, 8), true, ((mkRat (585187) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [52, 829, 831], ⟨areaIndex (1, 3, 8), true, ((mkRat (18499) 40000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [781, 823, 826], ⟨areaIndex (1, 5, 8), true, ((mkRat (452101) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [816, 42, 815], ⟨areaIndex (2, 3, 4), true, ((mkRat (122083) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [815, 819, 764], ⟨areaIndex (3, 4, 5), true, ((mkRat (419781) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [47, 51, 828], ⟨areaIndex (3, 4, 7), true, ((mkRat (369339) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [47, 52, 813], ⟨areaIndex (3, 4, 8), true, ((mkRat (429677) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [52, 807, 817], ⟨areaIndex (3, 5, 8), true, ((mkRat (28047) 62500))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [764, 778, 826], ⟨areaIndex (4, 5, 8), true, ((mkRat (409637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [832, 29, 9, 803, 830, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (102839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [63, 31, 836, 782, 838, 810, 850], ⟨areaIndex (4, 6, 7), true, ((mkRat (223809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [63, 31, 836, 782, 18, 770, 47], ⟨areaIndex (4, 6, 9), true, ((mkRat (79181) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [780, 819, 19, 805, 1, 809, 34], ⟨areaIndex (1, 4, 5), true, ((mkRat (100483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [72, 52, 843, 806, 72], ⟨areaIndex (0, 3, 9), false, ((mkRat (84979) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 2, true⟩, [72, 52, 843, 806, 833, 77, 78], ⟨areaIndex (1, 2, 9), false, ((mkRat (72343) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [72, 52, 843, 806, 1, 809, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (23293) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [72, 52, 843, 806, 834, 846], ⟨areaIndex (1, 8, 9), true, ((mkRat (13233) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [170, 856, 841, 830, 170], ⟨areaIndex (0, 4, 6), false, ((mkRat (73801) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [787, 817, 22, 21, 834, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (184421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [787, 817, 22, 21, 839, 18], ⟨areaIndex (0, 4, 5), true, ((mkRat (21907) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [787, 817, 22, 21, 63, 846, 829], ⟨areaIndex (1, 3, 5), false, ((mkRat (622453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [865, 819, 781, 31, 36, 851, 853], ⟨areaIndex (4, 6, 8), true, ((mkRat (214437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [79, 52, 861, 829, 63, 65], ⟨areaIndex (0, 1, 9), false, ((mkRat (54519) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 3, true⟩, [80, 815, 42, 816, 7, 71], ⟨areaIndex (0, 3, 6), false, ((mkRat (128391) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [82, 866, 824, 42, 29, 857, 847], ⟨areaIndex (1, 5, 6), true, ((mkRat (137451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 1, true⟩, [785, 856, 825, 42, 833, 1, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (61511) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [83, 813, 52, 47, 11, 837], ⟨areaIndex (0, 3, 9), true, ((mkRat (202753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [83, 813, 52, 47, 31, 34, 823], ⟨areaIndex (1, 6, 9), true, ((mkRat (1371) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [83, 813, 52, 47, 849, 852], ⟨areaIndex (3, 5, 9), true, ((mkRat (112849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 2, 4, false⟩, [159, 817, 52, 873, 80, 820, 82], ⟨areaIndex (2, 4, 9), false, ((mkRat (325869) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [788, 818, 52, 49, 7, 10, 835], ⟨areaIndex (0, 2, 9), true, ((mkRat (168563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [788, 818, 52, 49, 72, 24], ⟨areaIndex (0, 8, 9), false, ((mkRat (316167) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [29, 9, 863], ⟨areaIndex (0, 1, 2), true, ((mkRat (370421) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [822, 870, 840], ⟨areaIndex (0, 1, 7), true, ((mkRat (778201) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [823, 870, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (22417) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [51, 871, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (388753) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [52, 871, 843], ⟨areaIndex (0, 3, 8), true, ((mkRat (45331) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [855, 830, 840], ⟨areaIndex (0, 4, 7), true, ((mkRat (374863) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [819, 31, 869], ⟨areaIndex (1, 3, 5), true, ((mkRat (196883) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [869, 823, 826], ⟨areaIndex (1, 5, 8), true, ((mkRat (452501) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [815, 819, 854], ⟨areaIndex (3, 4, 5), true, ((mkRat (20993) 50000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [52, 873, 817], ⟨areaIndex (3, 5, 8), true, ((mkRat (28087) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [854, 866, 826], ⟨areaIndex (4, 5, 8), true, ((mkRat (82189) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [854, 856, 812], ⟨areaIndex (4, 5, 9), true, ((mkRat (387169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [879, 22, 6, 21, 876], ⟨areaIndex (0, 1, 5), true, ((mkRat (184493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 6, 7⟩), [7, 840, 10, 880, 868], ⟨areaIndex (0, 2, 7), true, ((mkRat (108691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [11, 20, 880, 864, 73], ⟨areaIndex (0, 3, 5), true, ((mkRat (153083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [47, 881, 52, 11, 83], ⟨areaIndex (0, 3, 9), true, ((mkRat (25391) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [47, 886, 885, 52, 83], ⟨areaIndex (3, 5, 9), true, ((mkRat (112943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [851, 1, 36, 11, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (72533) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [55, 1, 36, 882, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (6027) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [854, 840, 855, 19, 862], ⟨areaIndex (5, 6, 7), true, ((mkRat (149567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [854, 841, 856, 19, 862], ⟨areaIndex (5, 6, 9), true, ((mkRat (25371) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [47, 843, 52, 18, 858], ⟨areaIndex (4, 8, 9), true, ((mkRat (122959) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [29, 881, 884, 7, 845, 891, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (199117) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [894, 840, 34, 880, 31, 882, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (154371) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [848, 840, 900, 890, 42, 880, 73], ⟨areaIndex (2, 3, 6), true, ((mkRat (122067) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [887, 27, 898, 20, 888, 842, 73], ⟨areaIndex (5, 8, 9), true, ((mkRat (245883) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [866, 27, 898, 840, 856, 842, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (90719) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [883, 24, 869, 881, 31, 21, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (164327) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [850, 870, 882, 31, 880, 34, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (49617) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 7), [10, 850, 840, 848, 890, 900, 71], ⟨areaIndex (2, 6, 7), true, ((mkRat (151229) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [10, 851, 24, 848, 835, 900, 71], ⟨areaIndex (2, 6, 8), true, ((mkRat (113243) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 9), [10, 47, 841, 848, 875, 900, 71], ⟨areaIndex (2, 6, 9), true, ((mkRat (103047) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [19, 851, 24, 885, 21, 900, 71], ⟨areaIndex (5, 6, 8), true, ((mkRat (94177) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [20, 851, 842, 885, 21, 850, 71], ⟨areaIndex (5, 7, 8), true, ((mkRat (132391) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [882, 52, 27, 851, 18, 50, 72], ⟨areaIndex (4, 7, 9), true, ((mkRat (45973) 250000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 51, 895, 892, 878, 47, 73], ⟨areaIndex (1, 3, 9), true, ((mkRat (105439) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 1 2 9), [877, 856, 875, 34, 6, 42, 859], ⟨areaIndex (0, 4, 6), true, ((mkRat (47993) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 898, 894, 843, 1, 52, 71], ⟨areaIndex (1, 8, 9), true, ((mkRat (133367) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [844, 67, 63], ⟨areaIndex (0, 1, 2), false, ((mkRat (185771) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [29, 9, 889], ⟨areaIndex (0, 1, 2), true, ((mkRat (370493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [905, 870, 840], ⟨areaIndex (0, 1, 7), true, ((mkRat (778791) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [848, 67, 71], ⟨areaIndex (0, 2, 4), false, ((mkRat (905441) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [899, 9, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (385117) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [904, 891, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (41041) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [52, 892, 843], ⟨areaIndex (0, 3, 8), true, ((mkRat (725671) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [855, 913, 840], ⟨areaIndex (0, 4, 7), true, ((mkRat (37503) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [866, 913, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (499409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [20, 19, 896], ⟨areaIndex (0, 6, 7), true, ((mkRat (335567) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [22, 19, 897], ⟨areaIndex (0, 6, 9), true, ((mkRat (62571) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [20, 21, 910], ⟨areaIndex (0, 7, 8), true, ((mkRat (225391) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [904, 31, 869], ⟨areaIndex (1, 3, 5), true, ((mkRat (197389) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [52, 912, 914], ⟨areaIndex (1, 3, 8), true, ((mkRat (465173) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [869, 905, 896], ⟨areaIndex (1, 5, 7), true, ((mkRat (242743) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [869, 872, 897], ⟨areaIndex (1, 5, 9), true, ((mkRat (186993) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [901, 42, 900], ⟨areaIndex (2, 3, 4), true, ((mkRat (98301) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [42, 906, 855], ⟨areaIndex (2, 4, 7), true, ((mkRat (619267) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [42, 907, 866], ⟨areaIndex (2, 4, 8), true, ((mkRat (533923) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [47, 51, 911], ⟨areaIndex (3, 4, 7), true, ((mkRat (92473) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [47, 52, 898], ⟨areaIndex (3, 4, 8), true, ((mkRat (215959) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [52, 893, 902], ⟨areaIndex (3, 5, 8), true, ((mkRat (225913) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [52, 49, 903], ⟨areaIndex (3, 6, 8), true, ((mkRat (183719) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [854, 855, 896], ⟨areaIndex (4, 5, 7), true, ((mkRat (95243) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [854, 866, 909], ⟨areaIndex (4, 5, 8), true, ((mkRat (411453) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [854, 856, 897], ⟨areaIndex (4, 5, 9), true, ((mkRat (48507) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [915, 29, 9, 889, 913, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (102909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [63, 31, 920, 870, 18, 860, 47], ⟨areaIndex (4, 6, 9), true, ((mkRat (158523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 1, false⟩, [867, 930, 22, 889, 867], ⟨areaIndex (0, 1, 5), false, ((mkRat (202659) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 1, false⟩, [867, 872, 925, 870, 867], ⟨areaIndex (0, 1, 6), false, ((mkRat (449769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [876, 902, 22, 21, 63, 928, 912], ⟨areaIndex (1, 3, 5), false, ((mkRat (62193) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [945, 904, 869, 31, 36, 935, 939], ⟨areaIndex (4, 6, 8), true, ((mkRat (215523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 1, true⟩, [874, 942, 908, 42, 916, 1, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (123127) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 919 (0, 2, 8) true, [((mkRat (-385117) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 918 (0, 2, 4) true, [((mkRat (905441) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 921 (0, 3, 8) true, [((mkRat (-725671) 1000000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 922 (0, 4, 7) false, [((mkRat (-37503) 50000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 923 (0, 4, 8) false, [((mkRat (-499409) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 931 (2, 3, 4) true, [((mkRat (101699) 200000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 932 (2, 4, 7) false, [((mkRat (-619267) 1000000), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 933 (2, 4, 8) false, [((mkRat (-533923) 1000000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 934 (3, 4, 7) false, [((mkRat (-342473) 250000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 36 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 943 (0, 1, 5) false, [((mkRat (202659) 500000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 939 (4, 5, 8) true, [((mkRat (-411453) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 946 (4, 6, 8) true, [((mkRat (-215523) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 947 (0, 1, 6) false, [((mkRat (-123127) 500000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 944 (0, 1, 6) false, [((mkRat (449769) 1000000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 898 (4, 8, 9) false, [((mkRat (-122959) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 941 (4, 5, 6) true, [((mkRat (-102909) 1000000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 20 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 21 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 42 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 920 (0, 3, 6) true, [((mkRat (-41041) 100000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 929 (1, 5, 7) true, [((mkRat (-242743) 500000), []), (-1, [0, 4]), (1, [0, 8]), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 936 (3, 5, 8) false, [((mkRat (-225913) 500000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 937 (3, 6, 8) false, [((mkRat (-183719) 500000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 938 (4, 5, 7) true, [((mkRat (-95243) 200000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 927 (1, 3, 5) false, [((mkRat (-197389) 500000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 924 (0, 6, 7) false, [((mkRat (-335567) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 7 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 926 (0, 7, 8) true, [((mkRat (-225391) 500000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 917 (0, 1, 7) false, [((mkRat (-778791) 1000000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 50 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 29 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 51 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 47 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 6 (0, 1, 9) false, [((mkRat (-347) 500), []), (1, [0, 12])]⟩,
    ⟨.endpoint 31 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 18 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 940 (4, 5, 9) true, [((mkRat (-48507) 125000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (385117) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (905441) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (778233) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (198967) 250000))⟩,
    ⟨4, 10, true, ((mkRat (71473) 125000))⟩,
    ⟨5, 1, false, ((mkRat (394149) 500000))⟩,
    ⟨6, 3, false, ((mkRat (95037) 250000))⟩,
    ⟨7, 3, false, ((mkRat (348231) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (626923) 1000000))⟩,
    ⟨8, 9, true, ((mkRat (500819) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (970457) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (515207) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (59827) 125000))⟩,
    ⟨12, 7, false, ((mkRat (363447) 500000))⟩,
    ⟨13, 6, true, ((mkRat (203) 800))⟩,
    ⟨14, 6, false, ((mkRat (571709) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (344189) 500000))⟩,
    ⟨16, 6, true, ((mkRat (128567) 500000))⟩,
    ⟨17, 5, true, ((mkRat (193989) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (26827) 125000))⟩,
    ⟨19, 6, true, ((mkRat (132889) 500000))⟩,
    ⟨20, 7, true, ((mkRat (435127) 1000000))⟩,
    ⟨21, 5, false, ((mkRat (233011) 500000))⟩,
    ⟨22, 4, false, ((mkRat (19549) 40000))⟩,
    ⟨23, 6, false, ((mkRat (110087) 200000))⟩,
    ⟨24, 5, false, ((mkRat (114789) 250000))⟩,
    ⟨25, 5, false, ((mkRat (45377) 100000))⟩,
    ⟨26, 7, true, ((mkRat (468673) 1000000))⟩,
    ⟨27, 2, true, ((mkRat (4719) 40000))⟩,
    ⟨2, 11, true, ((mkRat (49977) 62500))⟩,
    ⟨28, 9, false, ((mkRat (438027) 500000))⟩,
    ⟨3, 8, true, ((mkRat (199159) 250000))⟩,
    ⟨29, 8, true, ((mkRat (802499) 1000000))⟩,
    ⟨30, 3, true, ((mkRat (95831) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (786391) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (314877) 500000))⟩,
    ⟨31, 10, false, ((mkRat (438661) 500000))⟩,
    ⟨8, 9, true, ((mkRat (527071) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (956103) 1000000))⟩,
    ⟨32, 1, true, ((mkRat (391273) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (90527) 125000))⟩,
    ⟨33, 12, false, ((mkRat (438661) 500000))⟩,
    ⟨15, 13, false, ((mkRat (685323) 1000000))⟩,
    ⟨34, 13, true, ((mkRat (68101) 200000))⟩,
    ⟨35, 0, true, ((mkRat (791043) 1000000))⟩,
    ⟨35, 12, true, ((mkRat (725863) 1000000))⟩,
    ⟨17, 5, true, ((mkRat (206117) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (222803) 1000000))⟩,
    ⟨36, 7, false, ((mkRat (715947) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (17047) 62500))⟩,
    ⟨37, 12, true, ((mkRat (72663) 100000))⟩,
    ⟨21, 5, false, ((mkRat (226391) 500000))⟩,
    ⟨22, 4, false, ((mkRat (475481) 1000000))⟩,
    ⟨23, 6, false, ((mkRat (267319) 500000))⟩,
    ⟨38, 5, false, ((mkRat (90463) 200000))⟩,
    ⟨25, 5, false, ((mkRat (109491) 250000))⟩,
    ⟨26, 7, true, ((mkRat (239663) 500000))⟩,
    ⟨39, 2, false, ((mkRat (400551) 1000000))⟩,
    ⟨27, 2, true, ((mkRat (118261) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (400073) 500000))⟩,
    ⟨28, 9, false, ((mkRat (218029) 250000))⟩,
    ⟨29, 8, true, ((mkRat (814547) 1000000))⟩,
    ⟨30, 3, true, ((mkRat (97269) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (195819) 250000))⟩,
    ⟨7, 3, false, ((mkRat (343399) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (78899) 125000))⟩,
    ⟨31, 10, false, ((mkRat (175327) 200000))⟩,
    ⟨8, 9, true, ((mkRat (66001) 125000))⟩,
    ⟨9, 0, false, ((mkRat (477149) 500000))⟩,
    ⟨32, 1, true, ((mkRat (102121) 250000))⟩,
    ⟨33, 12, false, ((mkRat (175327) 200000))⟩,
    ⟨15, 13, false, ((mkRat (136893) 200000))⟩,
    ⟨34, 13, true, ((mkRat (170889) 500000))⟩,
    ⟨35, 0, true, ((mkRat (791663) 1000000))⟩,
    ⟨35, 12, true, ((mkRat (181809) 250000))⟩,
    ⟨17, 5, true, ((mkRat (210641) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (112977) 500000))⟩,
    ⟨36, 7, false, ((mkRat (710263) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (280439) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (9493) 20000))⟩,
    ⟨23, 6, false, ((mkRat (133191) 250000))⟩,
    ⟨25, 5, false, ((mkRat (434399) 1000000))⟩,
    ⟨26, 7, true, ((mkRat (483641) 1000000))⟩,
    ⟨39, 2, false, ((mkRat (99899) 250000))⟩],
    [((mkRat (791663) 1000000), (mkRat (477149) 500000)), ((mkRat (102121) 250000), (mkRat (195819) 250000)), ((mkRat (118261) 1000000), (mkRat (99899) 250000)), ((mkRat (97269) 1000000), (mkRat (343399) 1000000)), ((mkRat (112977) 500000), (mkRat (9493) 20000)), ((mkRat (210641) 1000000), (mkRat (434399) 1000000)), ((mkRat (280439) 1000000), (mkRat (133191) 250000)), ((mkRat (483641) 1000000), (mkRat (710263) 1000000)), ((mkRat (814547) 1000000), 1), ((mkRat (66001) 125000), (mkRat (218029) 250000)), ((mkRat (78899) 125000), (mkRat (175327) 200000)), ((mkRat (400073) 500000), 1), ((mkRat (181809) 250000), (mkRat (175327) 200000)), ((mkRat (170889) 500000), (mkRat (136893) 200000))]⟩⟩

def bittt_node_rpmpmmpmpmmmmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-16921914791) 62500000000)),
    .box (0, 3, 9) true ((mkRat (426091973) 50000000000)),
    .box (0, 4, 5) false ((mkRat (-76781817799) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-36535396063) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-98438280693) 200000000000)),
    .box (0, 6, 7) false ((mkRat (70683682997) 1000000000000)),
    .box (0, 6, 9) false ((mkRat (1617145623) 125000000000)),
    .box (0, 8, 9) false ((mkRat (18130998819) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-26778455601) 125000000000)),
    .box (1, 3, 5) false ((mkRat (-376337407) 10000000000)),
    .box (1, 5, 6) true ((mkRat (77597389389) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-82932236829) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-22741894647) 100000000000)),
    .box (1, 5, 9) true ((mkRat (-23138663527) 500000000000)),
    .box (1, 6, 7) true ((mkRat (3708088331) 50000000000)),
    .box (1, 6, 8) true ((mkRat (-53757992837) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-1099418513) 31250000000)),
    .box (2, 4, 9) false ((mkRat (-47150140653) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-27829089127) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (4813641043) 250000000000)),
    .box (2, 5, 9) false ((mkRat (-10926964421) 500000000000)),
    .box (2, 6, 7) false ((mkRat (-88002138903) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (4142320043) 250000000000)),
    .box (2, 6, 9) false ((mkRat (-5727043977) 125000000000)),
    .box (3, 4, 5) true ((mkRat (-44458502693) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-49398329419) 250000000000)),
    .box (3, 5, 9) false ((mkRat (169521241) 3125000000)),
    .box (3, 6, 8) false ((mkRat (-2267965777) 31250000000)),
    .box (4, 5, 7) true ((mkRat (-51133089489) 250000000000)),
    .box (4, 5, 9) true ((mkRat (-21581897717) 200000000000)),
    .box (4, 6, 7) true ((mkRat (-1135909923) 500000000000)),
    .box (5, 8, 9) false ((mkRat (4156943071) 100000000000)),
    .box (6, 8, 9) false ((mkRat (234568417) 31250000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [9], 6, ((5, 6, 7), false)⟩ false ((mkRat (58351844733) 100000000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (791663) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (89439710751) 500000000000))),
    (.floor (0, 1, 6) false, ((mkRat (222013180057) 1000000000000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (62461419037) 125000000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (102121) 250000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 7) true, ((mkRat (6740088121) 31250000000))),
    (.floor (0, 2, 8) true, ((mkRat (40855854833) 125000000000))),
    (.floor (0, 2, 9) true, ((mkRat (17451355569) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (215694783299) 250000000000))),
    (.cost (0, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (11149214793) 100000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (438332087881) 1000000000000))),
    (.floor (1, 2, 8) true, ((mkRat (30100106329) 62500000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 5, 9) true [6], ((mkRat (279) 1000))),
    (.floor (2, 3, 6) true, ((mkRat (33610602929) 250000000000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (93434840031) 125000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (477149) 500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (477149) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (83657102723) 100000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (83657102723) 100000000000))),
    (.cap (0, 2, 6) true .box, ((mkRat (139082990397) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988496870791) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (115669325361) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (118580148731) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (399402799363) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (421695297859) 500000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (10417587101) 15625000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (90963888529) 125000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (35793813457) 50000000000))),
    (.cap (2, 3, 6) true .box, ((mkRat (460252147) 976562500))),
    (.cap (2, 3, 8) true .box, ((mkRat (141294582303) 250000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (43146579047) 50000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (389683) 500000))),
    (.cap (3, 4, 8) false .box, ((mkRat (343598698737) 500000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (58351844733) 100000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (307599783197) 500000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [30, 9, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (364879) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [70, 55, 28], ⟨areaIndex (0, 3, 9), false, ((mkRat (110671) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [42, 31, 34], ⟨areaIndex (1, 2, 3), true, ((mkRat (160221) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [42, 44, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (160221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [15, 3, 0, 23, 65], ⟨areaIndex (0, 3, 6), true, ((mkRat (296359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [15, 21, 16, 20, 74], ⟨areaIndex (0, 3, 5), true, ((mkRat (135721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [50, 16, 55, 14, 81], ⟨areaIndex (0, 3, 9), true, ((mkRat (105341) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [49, 1, 38, 14, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (13293) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [57, 4, 37, 26, 71], ⟨areaIndex (1, 7, 8), true, ((mkRat (23847) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [50, 6, 39, 90, 73], ⟨areaIndex (1, 3, 9), true, ((mkRat (49879) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [50, 28, 55, 18, 85], ⟨areaIndex (4, 8, 9), true, ((mkRat (163527) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [30, 16, 40, 7, 33, 89, 64], ⟨areaIndex (2, 5, 8), true, ((mkRat (40829) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [29, 23, 44, 4, 36, 11, 71], ⟨areaIndex (1, 2, 6), true, ((mkRat (121971) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [91, 23, 36, 15, 34, 17, 65], ⟨areaIndex (3, 4, 6), true, ((mkRat (66843) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [86, 24, 34, 12, 96, 16, 66], ⟨areaIndex (2, 3, 6), true, ((mkRat (86571) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [87, 24, 97, 12, 44, 16, 77], ⟨areaIndex (0, 4, 8), true, ((mkRat (36611) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [46, 24, 56, 16, 97, 21, 72], ⟨areaIndex (3, 5, 6), true, ((mkRat (32211) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 6), [29, 25, 44, 6, 36, 13, 73], ⟨areaIndex (1, 2, 6), true, ((mkRat (32201) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [91, 25, 36, 90, 34, 18, 67], ⟨areaIndex (3, 4, 6), true, ((mkRat (18113) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 7), [19, 32, 23, 30, 20, 101, 63], ⟨areaIndex (5, 6, 7), true, ((mkRat (52637) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 7 8), [20, 33, 26, 30, 21, 32, 63], ⟨areaIndex (5, 7, 8), true, ((mkRat (149169) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [8, 34, 44, 0, 10, 91, 75], ⟨areaIndex (0, 4, 6), true, ((mkRat (10217) 50000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [105, 35, 23, 91, 17, 34, 64], ⟨areaIndex (4, 6, 7), true, ((mkRat (166237) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 9), [105, 93, 25, 91, 18, 34, 64], ⟨areaIndex (4, 6, 9), true, ((mkRat (127857) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [48, 3, 17, 34, 15, 36, 69], ⟨areaIndex (1, 6, 7), true, ((mkRat (38551) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [49, 3, 99, 34, 16, 36, 69], ⟨areaIndex (1, 6, 8), true, ((mkRat (155511) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [50, 3, 18, 34, 90, 36, 69], ⟨areaIndex (1, 6, 9), true, ((mkRat (53001) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [17, 55, 27, 49, 18, 53, 70], ⟨areaIndex (4, 7, 9), true, ((mkRat (10471) 62500))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [34, 99, 88, 38, 3, 49, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (30583) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 56, 91, 19, 1, 100, 69], ⟨areaIndex (1, 5, 6), true, ((mkRat (99109) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 7 8), [92, 22, 26, 41, 5, 60, 65], ⟨areaIndex (5, 8, 9), true, ((mkRat (139561) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [7, 112, 87, 24, 8, 51, 69], ⟨areaIndex (2, 6, 8), true, ((mkRat (3139) 20000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [92, 25, 26, 110, 5, 61, 65], ⟨areaIndex (6, 8, 9), true, ((mkRat (4303) 40000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [7, 107, 87, 25, 8, 52, 69], ⟨areaIndex (2, 6, 9), true, ((mkRat (140903) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [110, 67, 3], ⟨areaIndex (0, 6, 9), false, ((mkRat (127139) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [95, 9, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (87329) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [102, 69, 105], ⟨areaIndex (0, 3, 6), false, ((mkRat (639253) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [100, 89, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (71513) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [54, 90, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (198341) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [112, 105, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (52459) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [20, 19, 103], ⟨areaIndex (0, 6, 7), true, ((mkRat (145637) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [20, 21, 104], ⟨areaIndex (0, 7, 8), true, ((mkRat (335169) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [21, 22, 114], ⟨areaIndex (0, 8, 9), true, ((mkRat (325561) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [113, 108, 103], ⟨areaIndex (1, 5, 7), true, ((mkRat (358587) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [113, 109, 58], ⟨areaIndex (1, 5, 8), true, ((mkRat (17381) 50000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [98, 44, 102], ⟨areaIndex (2, 3, 4), true, ((mkRat (205523) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [44, 117, 107], ⟨areaIndex (2, 4, 9), true, ((mkRat (2261) 6250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 54, 111], ⟨areaIndex (3, 4, 7), true, ((mkRat (5524) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 55, 94], ⟨areaIndex (3, 4, 8), true, ((mkRat (349527) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [55, 52, 116], ⟨areaIndex (3, 6, 8), true, ((mkRat (11743) 40000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [56, 106, 103], ⟨areaIndex (4, 5, 7), true, ((mkRat (364511) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [56, 112, 58], ⟨areaIndex (4, 5, 8), true, ((mkRat (77083) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [56, 107, 59], ⟨areaIndex (4, 5, 9), true, ((mkRat (313857) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 2, 3, 9, 6) true)) ⟨areaIndex (0, 2, 6), areaIndex (0, 6, 9), areaIndex (0, 2, 9), (mkRat (1023) 1000)⟩, [10, 118], ⟨areaIndex (0, 2, 9), true, ((mkRat (70151) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [63, 30, 9, 2, 105, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (26713) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [64, 34, 121, 3, 17, 37, 131], ⟨areaIndex (4, 6, 7), true, ((mkRat (106091) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [64, 34, 121, 3, 123, 38, 132], ⟨areaIndex (4, 6, 8), true, ((mkRat (36903) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [64, 34, 121, 3, 18, 39, 50], ⟨areaIndex (4, 6, 9), true, ((mkRat (151569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 3, false⟩, [65, 127, 20, 2, 0, 122], ⟨areaIndex (0, 3, 5), true, ((mkRat (151507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [68, 45, 19, 9, 90, 43, 52], ⟨areaIndex (3, 5, 9), true, ((mkRat (3521) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [120, 100, 19, 142, 14, 105], ⟨areaIndex (0, 4, 5), true, ((mkRat (43487) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [120, 100, 19, 142, 1, 91, 36], ⟨areaIndex (1, 4, 5), true, ((mkRat (98809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [70, 55, 126, 90, 70], ⟨areaIndex (0, 3, 9), false, ((mkRat (253397) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [70, 55, 126, 90, 1, 91, 38], ⟨areaIndex (1, 4, 9), true, ((mkRat (13381) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 2, 4, false⟩, [70, 55, 126, 90, 8, 76, 80], ⟨areaIndex (2, 4, 9), false, ((mkRat (39853) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [70, 55, 126, 90, 123, 132], ⟨areaIndex (4, 8, 9), true, ((mkRat (165149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [71, 134, 20, 144, 14, 122], ⟨areaIndex (0, 3, 5), true, ((mkRat (3933) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [73, 136, 22, 144, 125, 57, 62], ⟨areaIndex (5, 7, 8), true, ((mkRat (2289) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [73, 141, 25, 105, 7, 129, 43], ⟨areaIndex (2, 3, 6), true, ((mkRat (49553) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 9, false⟩, [73, 141, 25, 105, 137, 130], ⟨areaIndex (2, 6, 9), true, ((mkRat (144887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [74, 151, 21, 20, 70, 53], ⟨areaIndex (3, 5, 8), false, ((mkRat (81779) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [74, 151, 21, 20, 71, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (335511) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [80, 140, 115, 44, 30, 145, 128], ⟨areaIndex (1, 5, 6), true, ((mkRat (124553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 1, true⟩, [148, 141, 153, 44, 84, 1, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (1533) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [81, 149, 55, 50, 7, 8, 119], ⟨areaIndex (0, 2, 9), true, ((mkRat (170383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [81, 149, 55, 50, 69, 72], ⟨areaIndex (0, 4, 9), false, ((mkRat (16581) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [82, 60, 54, 143, 132, 135, 57], ⟨areaIndex (4, 8, 9), true, ((mkRat (168203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [155, 103, 139, 138, 81, 154, 53], ⟨areaIndex (3, 6, 8), false, ((mkRat (552537) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 6, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 6) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 6, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 6, 8) false .box), ((mkRat (569146443417) 1000000000000))⟩, ⟨.seed (.floor (2, 3, 8) true), ((mkRat (6805247937) 50000000000))⟩, ⟨.seed (.cap (2, 3, 6) true .box), ((mkRat (460252147) 976562500))⟩⟩) ⟨areaIndex (3, 6, 8), areaIndex (2, 3, 8), areaIndex (2, 6, 8), (mkRat (20164) 15625)⟩, [133, 78], ⟨areaIndex (2, 6, 8), true, ((mkRat (82501) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [64, 34, 157], ⟨areaIndex (0, 3, 6), false, ((mkRat (308009) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [139, 105, 124], ⟨areaIndex (0, 4, 7), true, ((mkRat (176949) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [140, 105, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (96371) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [159, 141, 25], ⟨areaIndex (0, 4, 6), false, ((mkRat (398481) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [159, 141, 105], ⟨areaIndex (0, 6, 9), false, ((mkRat (473141) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [20, 21, 151], ⟨areaIndex (0, 7, 8), true, ((mkRat (2307) 6250))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [152, 44, 102], ⟨areaIndex (2, 3, 4), true, ((mkRat (109029) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [44, 162, 140], ⟨areaIndex (2, 4, 8), true, ((mkRat (442517) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [102, 100, 138], ⟨areaIndex (3, 4, 5), true, ((mkRat (1903) 5000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 55, 160], ⟨areaIndex (3, 4, 8), true, ((mkRat (354203) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [138, 140, 58], ⟨areaIndex (4, 5, 8), true, ((mkRat (384367) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [138, 141, 59], ⟨areaIndex (4, 5, 9), true, ((mkRat (351421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 9⟩), [6, 19, 157, 22, 167], ⟨areaIndex (0, 1, 5), true, ((mkRat (184623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [7, 164, 8, 122, 69], ⟨areaIndex (0, 2, 7), true, ((mkRat (115257) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [14, 19, 150, 105, 163], ⟨areaIndex (0, 4, 5), true, ((mkRat (91219) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [14, 20, 122, 177, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (16087) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [44, 1, 36, 8, 166], ⟨areaIndex (1, 2, 4), true, ((mkRat (117039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [172, 1, 38, 14, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (28337) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [57, 1, 38, 164, 72], ⟨areaIndex (1, 4, 7), true, ((mkRat (93231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [138, 124, 139, 19, 166], ⟨areaIndex (5, 6, 7), true, ((mkRat (15953) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [138, 25, 141, 19, 166], ⟨areaIndex (5, 6, 9), true, ((mkRat (110187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [50, 126, 55, 18, 146], ⟨areaIndex (4, 8, 9), true, ((mkRat (23387) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [179, 178, 145, 7, 30, 14, 64], ⟨areaIndex (2, 4, 5), true, ((mkRat (709) 6250))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 8), [185, 16, 173, 7, 170, 178, 69], ⟨areaIndex (2, 5, 8), true, ((mkRat (187821) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [180, 124, 36, 122, 34, 164, 65], ⟨areaIndex (3, 4, 6), true, ((mkRat (150881) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [169, 124, 187, 176, 44, 122, 71], ⟨areaIndex (2, 3, 6), true, ((mkRat (104729) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [171, 24, 138, 16, 187, 21, 72], ⟨areaIndex (3, 5, 6), true, ((mkRat (154709) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [8, 34, 44, 0, 10, 180, 75], ⟨areaIndex (0, 4, 6), true, ((mkRat (207697) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [172, 157, 165, 34, 16, 36, 69], ⟨areaIndex (1, 6, 8), true, ((mkRat (49629) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [10, 172, 24, 169, 119, 187, 69], ⟨areaIndex (2, 6, 8), true, ((mkRat (194321) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [20, 172, 168, 171, 21, 131, 69], ⟨areaIndex (5, 7, 8), true, ((mkRat (208707) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [164, 55, 27, 172, 18, 53, 70], ⟨areaIndex (4, 7, 9), true, ((mkRat (176481) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 4 7 8), [57, 22, 168, 174, 165, 60, 71], ⟨areaIndex (5, 8, 9), true, ((mkRat (38619) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [7, 141, 169, 25, 8, 52, 69], ⟨areaIndex (2, 6, 9), true, ((mkRat (175783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [30, 9, 175], ⟨areaIndex (0, 1, 2), true, ((mkRat (370623) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [186, 9, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (373821) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [189, 178, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (408579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [139, 190, 124], ⟨areaIndex (0, 4, 7), true, ((mkRat (711153) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [140, 190, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (121303) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [20, 19, 182], ⟨areaIndex (0, 6, 7), true, ((mkRat (39203) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [22, 19, 183], ⟨areaIndex (0, 6, 9), true, ((mkRat (296187) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [20, 21, 193], ⟨areaIndex (0, 7, 8), true, ((mkRat (394707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [21, 22, 195], ⟨areaIndex (0, 8, 9), true, ((mkRat (75819) 200000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [156, 191, 58], ⟨areaIndex (1, 5, 8), true, ((mkRat (416069) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [188, 44, 187], ⟨areaIndex (2, 3, 4), true, ((mkRat (453339) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [44, 196, 141], ⟨areaIndex (2, 4, 9), true, ((mkRat (6568) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 54, 194], ⟨areaIndex (3, 4, 7), true, ((mkRat (362481) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 55, 184], ⟨areaIndex (3, 4, 8), true, ((mkRat (46637) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [138, 139, 182], ⟨areaIndex (4, 5, 7), true, ((mkRat (223329) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [138, 141, 183], ⟨areaIndex (4, 5, 9), true, ((mkRat (11519) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [63, 30, 9, 175, 190, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (10727) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [64, 34, 199, 157, 200, 181, 209], ⟨areaIndex (4, 6, 7), true, ((mkRat (111327) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [64, 34, 199, 157, 201, 38, 210], ⟨areaIndex (4, 6, 8), true, ((mkRat (101607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [64, 34, 199, 157, 18, 147, 50], ⟨areaIndex (4, 6, 9), true, ((mkRat (9849) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [163, 189, 19, 178, 14, 190], ⟨areaIndex (0, 4, 5), true, ((mkRat (46123) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [163, 189, 19, 178, 1, 180, 36], ⟨areaIndex (1, 4, 5), true, ((mkRat (100349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [70, 55, 205, 90, 70], ⟨areaIndex (0, 3, 9), false, ((mkRat (22663) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [70, 55, 205, 90, 1, 180, 38], ⟨areaIndex (1, 4, 9), true, ((mkRat (22589) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 2, 4, false⟩, [70, 55, 205, 90, 8, 76, 80], ⟨areaIndex (2, 4, 9), false, ((mkRat (25359) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [70, 55, 205, 90, 201, 210], ⟨areaIndex (4, 8, 9), true, ((mkRat (201613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [71, 211, 20, 217, 14, 122], ⟨areaIndex (0, 3, 5), true, ((mkRat (161729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [159, 212, 22, 217, 204, 57, 62], ⟨areaIndex (5, 7, 8), true, ((mkRat (227143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [159, 216, 203, 190, 159], ⟨areaIndex (0, 4, 6), false, ((mkRat (375279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, true⟩, [159, 216, 203, 190, 71, 27], ⟨areaIndex (0, 6, 7), false, ((mkRat (50737) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [159, 216, 203, 190, 7, 207, 43], ⟨areaIndex (2, 3, 6), true, ((mkRat (110867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 9, false⟩, [159, 216, 203, 190, 158, 208], ⟨areaIndex (2, 6, 9), true, ((mkRat (182561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 8, 9, true⟩, [159, 216, 203, 190, 205, 222], ⟨areaIndex (6, 8, 9), true, ((mkRat (28817) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 0, 2, false⟩, [226, 182, 20, 19, 10, 176], ⟨areaIndex (0, 2, 5), true, ((mkRat (5837) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 5, false⟩, [80, 215, 192, 44, 30, 218, 206], ⟨areaIndex (1, 5, 6), true, ((mkRat (133383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 1, true⟩, [221, 216, 228, 44, 197, 1, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (25017) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 7, true⟩, [221, 216, 228, 44, 176, 71, 27], ⟨areaIndex (0, 6, 7), false, ((mkRat (502743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [81, 222, 55, 50, 7, 8, 198], ⟨areaIndex (0, 2, 9), true, ((mkRat (173699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [161, 229, 55, 52, 70, 24], ⟨areaIndex (0, 8, 9), false, ((mkRat (598201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [155, 182, 214, 213, 81, 154, 53], ⟨areaIndex (3, 6, 8), false, ((mkRat (551537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [83, 58, 215, 213, 194, 60, 62], ⟨areaIndex (6, 7, 9), true, ((mkRat (105619) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [64, 34, 232], ⟨areaIndex (0, 3, 6), false, ((mkRat (76391) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [191, 232, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (270843) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [45, 230, 19], ⟨areaIndex (0, 2, 6), true, ((mkRat (8731) 31250))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [186, 230, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (374213) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [214, 190, 202], ⟨areaIndex (0, 4, 7), true, ((mkRat (29759) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [20, 21, 224], ⟨areaIndex (0, 7, 8), true, ((mkRat (413143) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [189, 34, 231], ⟨areaIndex (1, 3, 5), true, ((mkRat (95273) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [227, 44, 187], ⟨areaIndex (2, 3, 4), true, ((mkRat (93123) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [44, 192, 215], ⟨areaIndex (2, 4, 8), true, ((mkRat (98107) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [187, 189, 213], ⟨areaIndex (3, 4, 5), true, ((mkRat (20643) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 55, 222], ⟨areaIndex (3, 4, 8), true, ((mkRat (387613) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [54, 52, 237], ⟨areaIndex (3, 6, 7), true, ((mkRat (291619) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [213, 215, 58], ⟨areaIndex (4, 5, 8), true, ((mkRat (100871) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [213, 216, 183], ⟨areaIndex (4, 5, 9), true, ((mkRat (375041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [239, 22, 6, 21, 235], ⟨areaIndex (0, 1, 5), true, ((mkRat (192107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [7, 242, 8, 122, 69], ⟨areaIndex (0, 2, 7), true, ((mkRat (116959) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 7⟩), [253, 19, 240, 20, 233], ⟨areaIndex (0, 2, 5), true, ((mkRat (47477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [14, 19, 223, 190, 238], ⟨areaIndex (0, 4, 5), true, ((mkRat (9313) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [14, 20, 122, 255, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (40617) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [44, 1, 36, 8, 225], ⟨areaIndex (1, 2, 4), true, ((mkRat (4971) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [248, 1, 38, 14, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (5823) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [57, 1, 38, 242, 72], ⟨areaIndex (1, 4, 7), true, ((mkRat (97443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [213, 202, 214, 19, 225], ⟨areaIndex (5, 6, 7), true, ((mkRat (144823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [213, 203, 216, 19, 225], ⟨areaIndex (5, 6, 9), true, ((mkRat (61857) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [50, 6, 220, 90, 159], ⟨areaIndex (1, 3, 9), true, ((mkRat (13319) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [50, 205, 55, 18, 219], ⟨areaIndex (4, 8, 9), true, ((mkRat (220177) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [257, 256, 218, 7, 30, 14, 64], ⟨areaIndex (2, 4, 5), true, ((mkRat (57509) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 8), [264, 16, 250, 7, 246, 256, 69], ⟨areaIndex (2, 5, 8), true, ((mkRat (39867) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [258, 202, 36, 122, 34, 242, 65], ⟨areaIndex (3, 4, 6), true, ((mkRat (159003) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [245, 202, 266, 253, 44, 122, 71], ⟨areaIndex (2, 3, 6), true, ((mkRat (232029) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [250, 27, 263, 20, 251, 243, 71], ⟨areaIndex (5, 8, 9), true, ((mkRat (112237) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [244, 24, 231, 16, 34, 21, 66], ⟨areaIndex (3, 5, 6), true, ((mkRat (32671) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [8, 34, 44, 0, 240, 258, 75], ⟨areaIndex (0, 4, 6), true, ((mkRat (209267) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [209, 232, 242, 34, 122, 36, 69], ⟨areaIndex (1, 6, 7), true, ((mkRat (49763) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [240, 248, 24, 245, 241, 266, 69], ⟨areaIndex (2, 6, 8), true, ((mkRat (42711) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 9), [240, 50, 203, 245, 234, 266, 69], ⟨areaIndex (2, 6, 9), true, ((mkRat (193739) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [20, 248, 243, 247, 21, 209, 69], ⟨areaIndex (5, 7, 8), true, ((mkRat (389) 1600))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [242, 55, 27, 248, 18, 53, 70], ⟨areaIndex (4, 7, 9), true, ((mkRat (7339) 40000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [7, 214, 245, 202, 8, 249, 69], ⟨areaIndex (2, 6, 7), true, ((mkRat (289183) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 263, 258, 205, 1, 55, 69], ⟨areaIndex (1, 8, 9), true, ((mkRat (15057) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [30, 254, 252], ⟨areaIndex (0, 1, 2), true, ((mkRat (380061) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [45, 254, 19], ⟨areaIndex (0, 2, 6), true, ((mkRat (140477) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [265, 254, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (387289) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [269, 256, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (418823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [214, 270, 202], ⟨areaIndex (0, 4, 7), true, ((mkRat (149109) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [215, 270, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (505481) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [20, 19, 260], ⟨areaIndex (0, 6, 7), true, ((mkRat (330823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [22, 19, 261], ⟨areaIndex (0, 6, 9), true, ((mkRat (154857) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [20, 21, 274], ⟨areaIndex (0, 7, 8), true, ((mkRat (3433) 8000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [21, 22, 268], ⟨areaIndex (0, 8, 9), true, ((mkRat (205237) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [55, 262, 277], ⟨areaIndex (1, 3, 8), true, ((mkRat (27529) 62500))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [231, 271, 260], ⟨areaIndex (1, 5, 7), true, ((mkRat (238629) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [267, 44, 266], ⟨areaIndex (2, 3, 4), true, ((mkRat (7563) 15625))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [44, 273, 216], ⟨areaIndex (2, 4, 9), true, ((mkRat (444323) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [266, 269, 213], ⟨areaIndex (3, 4, 5), true, ((mkRat (107407) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 54, 275], ⟨areaIndex (3, 4, 7), true, ((mkRat (14779) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 55, 263], ⟨areaIndex (3, 4, 8), true, ((mkRat (406177) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [55, 143, 268], ⟨areaIndex (3, 5, 8), true, ((mkRat (215073) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [213, 214, 260], ⟨areaIndex (4, 5, 7), true, ((mkRat (474747) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [213, 216, 261], ⟨areaIndex (4, 5, 9), true, ((mkRat (48571) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [63, 30, 254, 252, 270, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (21493) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [64, 34, 281, 232, 282, 259, 293], ⟨areaIndex (4, 6, 7), true, ((mkRat (57979) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [64, 34, 281, 232, 18, 220, 50], ⟨areaIndex (4, 6, 9), true, ((mkRat (160323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [238, 269, 19, 256, 14, 270], ⟨areaIndex (0, 4, 5), true, ((mkRat (186929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [238, 269, 19, 256, 1, 258, 36], ⟨areaIndex (1, 4, 5), true, ((mkRat (101) 1000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [70, 55, 287, 90, 70], ⟨areaIndex (0, 3, 9), false, ((mkRat (421881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [70, 55, 287, 90, 1, 258, 38], ⟨areaIndex (1, 4, 9), true, ((mkRat (116321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 2, 4, false⟩, [70, 55, 287, 90, 8, 76, 80], ⟨areaIndex (2, 4, 9), false, ((mkRat (315911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [70, 55, 287, 90, 283, 294], ⟨areaIndex (4, 8, 9), true, ((mkRat (3609) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [71, 296, 20, 301, 14, 122], ⟨areaIndex (0, 3, 5), true, ((mkRat (40687) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 7, false⟩, [71, 296, 20, 301, 71], ⟨areaIndex (4, 5, 7), false, ((mkRat (668713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [159, 297, 22, 301, 286, 57, 62], ⟨areaIndex (5, 7, 8), true, ((mkRat (125269) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [159, 300, 285, 270, 159], ⟨areaIndex (0, 4, 6), false, ((mkRat (359013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, true⟩, [159, 300, 285, 270, 71, 27], ⟨areaIndex (0, 6, 7), false, ((mkRat (502263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [159, 300, 285, 270, 7, 290, 43], ⟨areaIndex (2, 3, 6), true, ((mkRat (5977) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 9, false⟩, [159, 300, 285, 270, 234, 291], ⟨areaIndex (2, 6, 9), true, ((mkRat (199579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 8, 9, true⟩, [159, 300, 285, 270, 287, 306], ⟨areaIndex (6, 8, 9), true, ((mkRat (33133) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 0, 2, false⟩, [311, 260, 20, 19, 279, 253], ⟨areaIndex (0, 2, 5), true, ((mkRat (47667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [235, 268, 22, 21, 64, 288, 262], ⟨areaIndex (1, 3, 5), false, ((mkRat (286267) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [235, 268, 22, 21, 69, 294, 50], ⟨areaIndex (3, 4, 5), false, ((mkRat (603537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [316, 269, 231, 34, 38, 294, 250], ⟨areaIndex (4, 6, 8), true, ((mkRat (108197) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [79, 299, 276, 44, 30, 302, 289], ⟨areaIndex (1, 5, 6), true, ((mkRat (137093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 1, true⟩, [305, 300, 313, 44, 278, 1, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (7947) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 7, true⟩, [305, 300, 313, 44, 253, 71, 27], ⟨areaIndex (0, 6, 7), false, ((mkRat (30953) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [81, 306, 55, 50, 7, 8, 280], ⟨areaIndex (0, 2, 9), true, ((mkRat (175521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [81, 306, 55, 50, 292, 295], ⟨areaIndex (3, 5, 9), true, ((mkRat (23271) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [236, 314, 55, 52, 70, 24], ⟨areaIndex (0, 8, 9), false, ((mkRat (597607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [308, 260, 299, 298, 81, 154, 53], ⟨areaIndex (3, 6, 8), false, ((mkRat (34399) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [64, 34, 320], ⟨areaIndex (0, 3, 6), false, ((mkRat (303497) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [271, 320, 284], ⟨areaIndex (0, 1, 7), true, ((mkRat (784179) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [45, 315, 19], ⟨areaIndex (0, 2, 6), true, ((mkRat (140667) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [55, 90, 287], ⟨areaIndex (0, 3, 8), true, ((mkRat (178539) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [299, 270, 284], ⟨areaIndex (0, 4, 7), true, ((mkRat (386003) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [20, 21, 309], ⟨areaIndex (0, 7, 8), true, ((mkRat (218269) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [269, 34, 319], ⟨areaIndex (1, 3, 5), true, ((mkRat (49181) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [312, 44, 266], ⟨areaIndex (2, 3, 4), true, ((mkRat (491083) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [44, 272, 318], ⟨areaIndex (2, 4, 8), true, ((mkRat (522949) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [266, 269, 298], ⟨areaIndex (3, 4, 5), true, ((mkRat (429823) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 55, 306], ⟨areaIndex (3, 4, 8), true, ((mkRat (26061) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [54, 323, 60], ⟨areaIndex (3, 5, 7), true, ((mkRat (60471) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [55, 323, 268], ⟨areaIndex (3, 5, 8), true, ((mkRat (433829) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [298, 299, 260], ⟨areaIndex (4, 5, 7), true, ((mkRat (121051) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [298, 318, 58], ⟨areaIndex (4, 5, 8), true, ((mkRat (416859) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [298, 300, 261], ⟨areaIndex (4, 5, 9), true, ((mkRat (195751) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [327, 19, 320, 20, 321], ⟨areaIndex (0, 1, 5), true, ((mkRat (195011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [7, 330, 8, 122, 69], ⟨areaIndex (0, 2, 7), true, ((mkRat (47311) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 7⟩), [343, 19, 328, 20, 321], ⟨areaIndex (0, 2, 5), true, ((mkRat (97251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [14, 19, 307, 270, 326], ⟨areaIndex (0, 4, 5), true, ((mkRat (94149) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [14, 20, 122, 345, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (4083) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [50, 329, 55, 14, 81], ⟨areaIndex (0, 3, 9), true, ((mkRat (21341) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [50, 338, 335, 55, 81], ⟨areaIndex (3, 5, 9), true, ((mkRat (1461) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [44, 1, 36, 8, 310], ⟨areaIndex (1, 2, 4), true, ((mkRat (64953) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [336, 1, 38, 14, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (148993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [57, 1, 38, 330, 72], ⟨areaIndex (1, 4, 7), true, ((mkRat (100707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [298, 284, 299, 19, 310], ⟨areaIndex (5, 6, 7), true, ((mkRat (159103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [298, 285, 300, 19, 310], ⟨areaIndex (5, 6, 9), true, ((mkRat (67119) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [50, 287, 55, 18, 303], ⟨areaIndex (4, 8, 9), true, ((mkRat (243471) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [349, 346, 302, 7, 30, 14, 64], ⟨areaIndex (2, 4, 5), true, ((mkRat (29039) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 8), [355, 329, 340, 7, 334, 346, 69], ⟨areaIndex (2, 5, 8), true, ((mkRat (209539) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [350, 284, 36, 122, 34, 330, 65], ⟨areaIndex (3, 4, 6), true, ((mkRat (165543) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 8), [350, 331, 336, 327, 38, 122, 71], ⟨areaIndex (1, 3, 8), true, ((mkRat (452137) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [333, 284, 357, 343, 44, 122, 71], ⟨areaIndex (2, 3, 6), true, ((mkRat (10057) 40000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [340, 27, 354, 20, 341, 331, 71], ⟨areaIndex (5, 8, 9), true, ((mkRat (244893) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [332, 24, 319, 329, 34, 21, 66], ⟨areaIndex (3, 5, 6), true, ((mkRat (171109) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [8, 34, 44, 0, 328, 350, 75], ⟨areaIndex (0, 4, 6), true, ((mkRat (210977) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 7), [339, 34, 337, 36, 293, 319, 317], ⟨areaIndex (1, 6, 7), true, ((mkRat (25641) 125000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [340, 34, 338, 36, 336, 319, 317], ⟨areaIndex (1, 6, 8), true, ((mkRat (225799) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 7), [328, 293, 284, 333, 343, 357, 69], ⟨areaIndex (2, 6, 7), true, ((mkRat (309123) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 9), [328, 50, 285, 333, 322, 357, 69], ⟨areaIndex (2, 6, 9), true, ((mkRat (3277) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [19, 336, 24, 335, 21, 357, 69], ⟨areaIndex (5, 6, 8), true, ((mkRat (95243) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [20, 336, 331, 335, 21, 293, 69], ⟨areaIndex (5, 7, 8), true, ((mkRat (4122) 15625))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [327, 55, 27, 358, 6, 53, 70], ⟨areaIndex (1, 7, 9), true, ((mkRat (97) 500))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [330, 55, 27, 336, 18, 53, 70], ⟨areaIndex (4, 7, 9), true, ((mkRat (189243) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 54, 351, 347, 327, 50, 71], ⟨areaIndex (1, 3, 9), true, ((mkRat (108649) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 354, 350, 287, 1, 55, 69], ⟨areaIndex (1, 8, 9), true, ((mkRat (265609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [30, 344, 342], ⟨areaIndex (0, 1, 2), true, ((mkRat (192631) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [363, 65, 320], ⟨areaIndex (0, 6, 7), false, ((mkRat (247433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [364, 320, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (573103) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [45, 344, 19], ⟨areaIndex (0, 2, 6), true, ((mkRat (283251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [356, 344, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (39979) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [361, 346, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (427429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [54, 347, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (39941) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [55, 347, 287], ⟨areaIndex (0, 3, 8), true, ((mkRat (179221) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [299, 362, 284], ⟨areaIndex (0, 4, 7), true, ((mkRat (193429) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [318, 362, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (520371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [20, 19, 352], ⟨areaIndex (0, 6, 7), true, ((mkRat (345103) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [22, 19, 353], ⟨areaIndex (0, 6, 9), true, ((mkRat (160119) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [20, 21, 368], ⟨areaIndex (0, 7, 8), true, ((mkRat (28113) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [21, 22, 360], ⟨areaIndex (0, 8, 9), true, ((mkRat (430893) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [54, 371, 369], ⟨areaIndex (1, 3, 7), true, ((mkRat (395649) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [55, 371, 372], ⟨areaIndex (1, 3, 8), true, ((mkRat (233629) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [319, 363, 352], ⟨areaIndex (1, 5, 7), true, ((mkRat (125331) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [359, 44, 357], ⟨areaIndex (2, 3, 4), true, ((mkRat (31873) 62500))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [44, 366, 300], ⟨areaIndex (2, 4, 9), true, ((mkRat (463051) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [357, 361, 298], ⟨areaIndex (3, 4, 5), true, ((mkRat (444117) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 54, 370], ⟨areaIndex (3, 4, 7), true, ((mkRat (375243) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 55, 354], ⟨areaIndex (3, 4, 8), true, ((mkRat (429471) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [55, 348, 360], ⟨areaIndex (3, 5, 8), true, ((mkRat (454773) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [298, 299, 352], ⟨areaIndex (4, 5, 7), true, ((mkRat (124621) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [298, 318, 367], ⟨areaIndex (4, 5, 8), true, ((mkRat (209551) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [298, 300, 353], ⟨areaIndex (4, 5, 9), true, ((mkRat (201013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [63, 30, 344, 342, 362, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (53839) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [64, 34, 378, 320, 381, 351, 393], ⟨areaIndex (4, 6, 7), true, ((mkRat (239453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [64, 34, 378, 320, 18, 304, 50], ⟨areaIndex (4, 6, 9), true, ((mkRat (32403) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [326, 361, 19, 346, 14, 362], ⟨areaIndex (0, 4, 5), true, ((mkRat (47239) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [326, 361, 19, 346, 1, 350, 36], ⟨areaIndex (1, 4, 5), true, ((mkRat (50789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [70, 55, 386, 347, 70], ⟨areaIndex (0, 3, 9), false, ((mkRat (200731) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [70, 55, 386, 347, 1, 350, 38], ⟨areaIndex (1, 4, 9), true, ((mkRat (119073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 2, 4, false⟩, [70, 55, 386, 347, 8, 76, 80], ⟨areaIndex (2, 4, 9), false, ((mkRat (630421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [70, 55, 386, 347, 382, 394], ⟨areaIndex (4, 8, 9), true, ((mkRat (126141) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [71, 396, 20, 402, 14, 379], ⟨areaIndex (0, 3, 5), true, ((mkRat (164139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [71, 396, 20, 402, 65, 351], ⟨areaIndex (1, 5, 7), false, ((mkRat (165197) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 4, 7, false⟩, [71, 400, 383, 362, 71], ⟨areaIndex (4, 6, 7), false, ((mkRat (196281) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [159, 398, 22, 402, 385, 57, 62], ⟨areaIndex (5, 7, 8), true, ((mkRat (33253) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [159, 401, 384, 362, 159], ⟨areaIndex (0, 4, 6), false, ((mkRat (346797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [159, 401, 384, 362, 7, 390, 43], ⟨areaIndex (2, 3, 6), true, ((mkRat (127031) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 9, false⟩, [159, 401, 384, 362, 322, 391], ⟨areaIndex (2, 6, 9), true, ((mkRat (213163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 8, 9, true⟩, [159, 401, 384, 362, 386, 407], ⟨areaIndex (6, 8, 9), true, ((mkRat (36331) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 0, 2, false⟩, [374, 352, 20, 19, 376, 343], ⟨areaIndex (0, 2, 5), true, ((mkRat (48843) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 4, 7, false⟩, [374, 352, 20, 19, 71, 410], ⟨areaIndex (4, 5, 7), false, ((mkRat (33293) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [324, 360, 22, 21, 375, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (197187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [324, 360, 22, 21, 64, 388, 371], ⟨areaIndex (1, 3, 5), false, ((mkRat (283829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [324, 360, 22, 21, 69, 394, 50], ⟨areaIndex (3, 4, 5), false, ((mkRat (599529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [419, 361, 319, 34, 38, 394, 397], ⟨areaIndex (4, 6, 8), true, ((mkRat (45537) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 1, 3, false⟩, [409, 352, 363, 319, 419, 387], ⟨areaIndex (1, 3, 6), false, ((mkRat (231123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [79, 400, 365, 44, 30, 403, 389], ⟨areaIndex (1, 5, 6), true, ((mkRat (70039) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 1, true⟩, [406, 401, 414, 44, 373, 1, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (256769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 7, true⟩, [406, 401, 414, 44, 343, 71, 27], ⟨areaIndex (0, 6, 7), false, ((mkRat (490389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [81, 407, 55, 50, 7, 8, 377], ⟨areaIndex (0, 2, 9), true, ((mkRat (177213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [81, 407, 55, 50, 14, 380], ⟨areaIndex (0, 3, 9), true, ((mkRat (213779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [81, 407, 55, 50, 392, 395], ⟨areaIndex (3, 5, 9), true, ((mkRat (7603) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 2, 4, false⟩, [154, 360, 55, 428, 76, 355, 80], ⟨areaIndex (2, 4, 9), false, ((mkRat (628301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [325, 415, 55, 52, 70, 24], ⟨areaIndex (0, 8, 9), false, ((mkRat (596921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 4, true⟩, [417, 352, 400, 399, 420, 393], ⟨areaIndex (3, 4, 6), false, ((mkRat (298643) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [30, 416, 418], ⟨areaIndex (0, 1, 2), true, ((mkRat (387873) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [64, 34, 424], ⟨areaIndex (0, 3, 6), false, ((mkRat (604529) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [363, 424, 383], ⟨areaIndex (0, 1, 7), true, ((mkRat (807) 1000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [45, 416, 19], ⟨areaIndex (0, 2, 6), true, ((mkRat (141843) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [54, 427, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (399779) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [55, 427, 386], ⟨areaIndex (0, 3, 8), true, ((mkRat (92209) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [400, 362, 383], ⟨areaIndex (0, 4, 7), true, ((mkRat (795533) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [421, 362, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (265831) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [20, 21, 411], ⟨areaIndex (0, 7, 8), true, ((mkRat (56503) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [361, 34, 423], ⟨areaIndex (1, 3, 5), true, ((mkRat (404187) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [413, 44, 357], ⟨areaIndex (2, 3, 4), true, ((mkRat (102521) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [357, 361, 399], ⟨areaIndex (3, 4, 5), true, ((mkRat (44433) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 55, 407], ⟨areaIndex (3, 4, 8), true, ((mkRat (219141) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [54, 428, 60], ⟨areaIndex (3, 5, 7), true, ((mkRat (4807) 15625))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [55, 428, 360], ⟨areaIndex (3, 5, 8), true, ((mkRat (459541) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [399, 400, 352], ⟨areaIndex (4, 5, 7), true, ((mkRat (253117) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [399, 421, 367], ⟨areaIndex (4, 5, 8), true, ((mkRat (215303) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [399, 401, 353], ⟨areaIndex (4, 5, 9), true, ((mkRat (403931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 434, 436, 432, 64], ⟨areaIndex (0, 2, 7), true, ((mkRat (120567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [434, 19, 424, 20, 425], ⟨areaIndex (0, 1, 5), true, ((mkRat (100869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 7⟩), [450, 19, 435, 20, 425], ⟨areaIndex (0, 2, 5), true, ((mkRat (99529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [14, 19, 408, 362, 433], ⟨areaIndex (0, 4, 5), true, ((mkRat (47503) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [14, 20, 436, 453, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (164657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [439, 22, 18, 21, 430], ⟨areaIndex (0, 4, 5), true, ((mkRat (190957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [50, 437, 55, 14, 81], ⟨areaIndex (0, 3, 9), true, ((mkRat (13537) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [50, 446, 443, 55, 81], ⟨areaIndex (3, 5, 9), true, ((mkRat (61161) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [44, 1, 36, 8, 412], ⟨areaIndex (1, 2, 4), true, ((mkRat (67241) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [444, 1, 38, 14, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (75737) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [57, 1, 38, 438, 72], ⟨areaIndex (1, 4, 7), true, ((mkRat (51723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [399, 383, 400, 19, 412], ⟨areaIndex (5, 6, 7), true, ((mkRat (34273) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [399, 384, 401, 19, 412], ⟨areaIndex (5, 6, 9), true, ((mkRat (71439) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [57, 434, 460, 440, 71], ⟨areaIndex (1, 7, 8), true, ((mkRat (25681) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [50, 386, 55, 18, 404], ⟨areaIndex (4, 8, 9), true, ((mkRat (52117) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [458, 454, 403, 7, 30, 14, 64], ⟨areaIndex (2, 4, 5), true, ((mkRat (1831) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [459, 383, 36, 436, 34, 438, 65], ⟨areaIndex (3, 4, 6), true, ((mkRat (34253) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 8), [459, 440, 444, 434, 38, 436, 71], ⟨areaIndex (1, 3, 8), true, ((mkRat (484211) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [442, 383, 466, 450, 44, 436, 71], ⟨areaIndex (2, 3, 6), true, ((mkRat (67301) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [448, 27, 464, 20, 449, 440, 71], ⟨areaIndex (5, 8, 9), true, ((mkRat (32529) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [441, 24, 423, 437, 34, 21, 66], ⟨areaIndex (3, 5, 6), true, ((mkRat (178789) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [8, 34, 44, 0, 435, 459, 75], ⟨areaIndex (0, 4, 6), true, ((mkRat (8497) 40000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 7), [447, 34, 445, 36, 393, 423, 420], ⟨areaIndex (1, 6, 7), true, ((mkRat (8557) 40000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [448, 34, 446, 36, 444, 423, 420], ⟨areaIndex (1, 6, 8), true, ((mkRat (60121) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 7), [435, 393, 383, 442, 450, 466, 69], ⟨areaIndex (2, 6, 7), true, ((mkRat (82107) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 9), [435, 50, 384, 442, 426, 466, 69], ⟨areaIndex (2, 6, 9), true, ((mkRat (223459) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [19, 444, 24, 443, 21, 466, 69], ⟨areaIndex (5, 6, 8), true, ((mkRat (99151) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [20, 444, 440, 443, 21, 393, 69], ⟨areaIndex (5, 7, 8), true, ((mkRat (279723) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [434, 55, 27, 467, 6, 53, 70], ⟨areaIndex (1, 7, 9), true, ((mkRat (199517) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [438, 55, 27, 444, 18, 53, 70], ⟨areaIndex (4, 7, 9), true, ((mkRat (193749) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 54, 460, 456, 434, 50, 71], ⟨areaIndex (1, 3, 9), true, ((mkRat (2237) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [30, 452, 451], ⟨areaIndex (0, 1, 2), true, ((mkRat (394267) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [472, 65, 424], ⟨areaIndex (0, 6, 7), false, ((mkRat (120901) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [472, 424, 383], ⟨areaIndex (0, 1, 7), true, ((mkRat (815797) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [45, 452, 19], ⟨areaIndex (0, 2, 6), true, ((mkRat (285529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [470, 454, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (218223) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [54, 456, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (12581) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [55, 456, 386], ⟨areaIndex (0, 3, 8), true, ((mkRat (148097) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [400, 471, 383], ⟨areaIndex (0, 4, 7), true, ((mkRat (796981) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [421, 471, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (53311) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [401, 471, 384], ⟨areaIndex (0, 4, 9), true, ((mkRat (347339) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [20, 19, 461], ⟨areaIndex (0, 6, 7), true, ((mkRat (71473) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [22, 19, 462], ⟨areaIndex (0, 6, 9), true, ((mkRat (164439) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [20, 21, 477], ⟨areaIndex (0, 7, 8), true, ((mkRat (465723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [21, 22, 469], ⟨areaIndex (0, 8, 9), true, ((mkRat (55779) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [54, 480, 478], ⟨areaIndex (1, 3, 7), true, ((mkRat (404367) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [423, 472, 461], ⟨areaIndex (1, 5, 7), true, ((mkRat (65671) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [468, 44, 466], ⟨areaIndex (2, 3, 4), true, ((mkRat (533469) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [44, 475, 401], ⟨areaIndex (2, 4, 9), true, ((mkRat (239237) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [466, 470, 399], ⟨areaIndex (3, 4, 5), true, ((mkRat (114433) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 54, 479], ⟨areaIndex (3, 4, 7), true, ((mkRat (379749) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 55, 464], ⟨areaIndex (3, 4, 8), true, ((mkRat (89317) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [54, 457, 60], ⟨areaIndex (3, 5, 7), true, ((mkRat (154161) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [55, 457, 469], ⟨areaIndex (3, 5, 8), true, ((mkRat (237777) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [399, 400, 461], ⟨areaIndex (4, 5, 7), true, ((mkRat (16203) 31250))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [399, 421, 476], ⟨areaIndex (4, 5, 8), true, ((mkRat (217257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [63, 30, 452, 451, 471, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (53929) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [64, 34, 485, 424, 488, 460, 500], ⟨areaIndex (4, 6, 7), true, ((mkRat (245377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [64, 34, 485, 424, 490, 405, 50], ⟨areaIndex (4, 6, 9), true, ((mkRat (4089) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 1, false⟩, [65, 496, 20, 451, 65], ⟨areaIndex (0, 1, 5), false, ((mkRat (33593) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 1, 7, false⟩, [65, 472, 491, 424, 65], ⟨areaIndex (1, 6, 7), false, ((mkRat (85041) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [433, 470, 19, 454, 1, 459, 36], ⟨areaIndex (1, 4, 5), true, ((mkRat (20399) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [70, 55, 494, 456, 70], ⟨areaIndex (0, 3, 9), false, ((mkRat (386123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [70, 55, 494, 456, 489, 501], ⟨areaIndex (4, 8, 9), true, ((mkRat (134467) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [71, 504, 20, 455, 14, 486], ⟨areaIndex (0, 3, 5), true, ((mkRat (82811) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 4, 7, false⟩, [71, 507, 491, 471, 71], ⟨areaIndex (4, 6, 7), false, ((mkRat (94713) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [159, 508, 492, 471, 159], ⟨areaIndex (0, 4, 6), false, ((mkRat (84153) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 9, false⟩, [159, 508, 492, 471, 426, 498], ⟨areaIndex (2, 6, 9), true, ((mkRat (3512) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 0, 1, true⟩, [482, 461, 20, 19, 424, 483], ⟨areaIndex (0, 1, 5), true, ((mkRat (10313) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 0, 2, false⟩, [482, 461, 20, 19, 484, 450], ⟨areaIndex (0, 2, 5), true, ((mkRat (633) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 0, 4, true⟩, [482, 461, 20, 19, 471, 488], ⟨areaIndex (0, 4, 5), true, ((mkRat (97057) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 1, 3, false⟩, [482, 461, 20, 19, 64, 422, 495], ⟨areaIndex (1, 3, 5), false, ((mkRat (138487) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 1, 7, false⟩, [482, 461, 20, 19, 65, 510], ⟨areaIndex (1, 5, 7), false, ((mkRat (652679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 3, 4, true⟩, [482, 461, 20, 19, 69, 431, 500], ⟨areaIndex (3, 4, 5), false, ((mkRat (74089) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 4, 7, false⟩, [482, 461, 20, 19, 71, 515], ⟨areaIndex (4, 5, 7), false, ((mkRat (328319) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [521, 470, 423, 34, 38, 501, 505], ⟨areaIndex (4, 6, 8), true, ((mkRat (239747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [79, 507, 474, 44, 30, 511, 496], ⟨areaIndex (1, 5, 6), true, ((mkRat (7151) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 1, true⟩, [429, 508, 517, 44, 481, 1, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (52077) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [523, 506, 470, 466, 14, 520], ⟨areaIndex (0, 4, 6), true, ((mkRat (53273) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 5, 7, true⟩, [523, 506, 470, 466, 502, 524], ⟨areaIndex (5, 6, 7), false, ((mkRat (58261) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [81, 513, 55, 50, 14, 487], ⟨areaIndex (0, 3, 9), true, ((mkRat (216973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [81, 513, 55, 50, 34, 36, 473], ⟨areaIndex (1, 6, 9), true, ((mkRat (112959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [81, 513, 55, 50, 499, 503], ⟨areaIndex (3, 5, 9), true, ((mkRat (126303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 4, true⟩, [524, 461, 507, 506, 523, 500], ⟨areaIndex (3, 4, 6), false, ((mkRat (34787) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [83, 476, 525, 506, 479, 60, 62], ⟨areaIndex (6, 7, 9), true, ((mkRat (109237) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [30, 519, 518], ⟨areaIndex (0, 1, 2), true, ((mkRat (20027) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [472, 527, 491], ⟨areaIndex (0, 1, 7), true, ((mkRat (33267) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [65, 472, 527], ⟨areaIndex (0, 6, 7), false, ((mkRat (119997) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [531, 527, 492], ⟨areaIndex (0, 1, 9), true, ((mkRat (351111) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [465, 519, 520], ⟨areaIndex (0, 2, 4), true, ((mkRat (206289) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [45, 519, 19], ⟨areaIndex (0, 2, 6), true, ((mkRat (3591) 12500))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [470, 514, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (437411) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [54, 530, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (402973) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [55, 530, 494], ⟨areaIndex (0, 3, 8), true, ((mkRat (151241) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [507, 528, 491], ⟨areaIndex (0, 4, 7), true, ((mkRat (407917) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [508, 528, 492], ⟨areaIndex (0, 4, 9), true, ((mkRat (70553) 100000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 6), [526, 472, 461], ⟨areaIndex (1, 5, 7), true, ((mkRat (52831) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [466, 470, 506], ⟨areaIndex (3, 4, 5), true, ((mkRat (57239) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 55, 513], ⟨areaIndex (3, 4, 8), true, ((mkRat (227467) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [54, 532, 60], ⟨areaIndex (3, 5, 7), true, ((mkRat (312303) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [55, 532, 469], ⟨areaIndex (3, 5, 8), true, ((mkRat (95907) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [54, 52, 534], ⟨areaIndex (3, 6, 7), true, ((mkRat (295237) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [506, 507, 461], ⟨areaIndex (4, 5, 7), true, ((mkRat (2623) 5000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [506, 525, 476], ⟨areaIndex (4, 5, 8), true, ((mkRat (111689) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [506, 508, 462], ⟨areaIndex (4, 5, 9), true, ((mkRat (51787) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 536, 542, 535, 64], ⟨areaIndex (0, 2, 7), true, ((mkRat (125093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 7⟩), [555, 19, 540, 20, 537], ⟨areaIndex (0, 2, 5), true, ((mkRat (13017) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [14, 20, 542, 520, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (522) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [38, 536, 463, 1, 66], ⟨areaIndex (1, 4, 7), true, ((mkRat (10673) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [50, 543, 55, 14, 81], ⟨areaIndex (0, 3, 9), true, ((mkRat (2191) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [50, 550, 547, 55, 81], ⟨areaIndex (3, 5, 9), true, ((mkRat (63433) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [44, 1, 36, 539, 516], ⟨areaIndex (1, 2, 4), true, ((mkRat (69841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [548, 1, 38, 14, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (153413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 6, 7⟩), [546, 19, 526, 20, 529], ⟨areaIndex (0, 1, 5), true, ((mkRat (53581) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 6, 7⟩), [546, 19, 526, 20, 509], ⟨areaIndex (5, 6, 7), true, ((mkRat (185853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 7⟩), [552, 19, 506, 20, 529], ⟨areaIndex (0, 4, 5), true, ((mkRat (100957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [50, 494, 55, 545, 512], ⟨areaIndex (4, 8, 9), true, ((mkRat (8669) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [561, 20, 511, 555, 30, 544, 65], ⟨areaIndex (2, 4, 5), true, ((mkRat (59929) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [562, 491, 36, 542, 34, 544, 65], ⟨areaIndex (3, 4, 6), true, ((mkRat (176227) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 8), [562, 493, 548, 536, 38, 542, 71], ⟨areaIndex (1, 3, 8), true, ((mkRat (256831) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [553, 27, 566, 20, 554, 493, 71], ⟨areaIndex (5, 8, 9), true, ((mkRat (137193) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [14, 526, 565, 34, 557, 36, 523], ⟨areaIndex (0, 1, 6), true, ((mkRat (266077) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 7), [552, 34, 549, 36, 500, 526, 523], ⟨areaIndex (1, 6, 7), true, ((mkRat (222947) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 4 5 6), [565, 572, 506, 536, 19, 558, 522], ⟨areaIndex (0, 4, 6), true, ((mkRat (221617) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 3 5 6 7), [564, 497, 551, 567, 549, 44, 79], ⟨areaIndex (3, 5, 6), true, ((mkRat (4739) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 7), [540, 500, 491, 497, 555, 568, 69], ⟨areaIndex (2, 6, 7), true, ((mkRat (86957) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [536, 55, 27, 569, 538, 53, 70], ⟨areaIndex (1, 7, 9), true, ((mkRat (205783) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [544, 55, 27, 548, 545, 53, 70], ⟨areaIndex (4, 7, 9), true, ((mkRat (198621) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 54, 558, 559, 536, 50, 71], ⟨areaIndex (1, 3, 9), true, ((mkRat (115301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [34, 541, 571], ⟨areaIndex (0, 1, 3), true, ((mkRat (99561) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [572, 65, 571], ⟨areaIndex (0, 6, 7), false, ((mkRat (232637) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [572, 571, 491], ⟨areaIndex (0, 1, 7), true, ((mkRat (846389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [568, 69, 573], ⟨areaIndex (0, 3, 6), false, ((mkRat (590653) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [574, 557, 19], ⟨areaIndex (0, 3, 6), true, ((mkRat (281) 625))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [54, 559, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (4051) 10000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [507, 573, 491], ⟨areaIndex (0, 4, 7), true, ((mkRat (824359) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [525, 573, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (138591) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [20, 19, 564], ⟨areaIndex (0, 6, 7), true, ((mkRat (371853) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [21, 22, 570], ⟨areaIndex (0, 8, 9), true, ((mkRat (230193) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [574, 34, 526], ⟨areaIndex (1, 3, 5), true, ((mkRat (21279) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [54, 578, 576], ⟨areaIndex (1, 3, 7), true, ((mkRat (103521) 250000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [526, 572, 564], ⟨areaIndex (1, 5, 7), true, ((mkRat (27591) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [568, 574, 506], ⟨areaIndex (3, 4, 5), true, ((mkRat (94729) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 54, 577], ⟨areaIndex (3, 4, 7), true, ((mkRat (384621) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 55, 566], ⟨areaIndex (3, 4, 8), true, ((mkRat (28963) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [54, 560, 60], ⟨areaIndex (3, 5, 7), true, ((mkRat (156433) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [55, 560, 570], ⟨areaIndex (3, 5, 8), true, ((mkRat (123563) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [506, 507, 564], ⟨areaIndex (4, 5, 7), true, ((mkRat (33693) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [63, 30, 556, 563, 573, 36, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (54501) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [64, 34, 583, 571, 585, 558, 593], ⟨areaIndex (4, 6, 7), true, ((mkRat (254147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 1, false⟩, [65, 591, 20, 563, 65], ⟨areaIndex (0, 1, 5), false, ((mkRat (154739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 3, false⟩, [65, 591, 20, 563, 579, 584], ⟨areaIndex (0, 3, 5), true, ((mkRat (168601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [582, 574, 19, 601, 1, 562, 36], ⟨areaIndex (1, 4, 5), true, ((mkRat (6407) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [70, 55, 588, 559, 586, 594], ⟨areaIndex (4, 8, 9), true, ((mkRat (286271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 3, false⟩, [71, 599, 587, 573, 64, 562, 590], ⟨areaIndex (1, 3, 6), false, ((mkRat (100209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 7, false⟩, [71, 599, 587, 573, 65, 558], ⟨areaIndex (1, 6, 7), false, ((mkRat (315453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 4, 7, false⟩, [71, 599, 587, 573, 71], ⟨areaIndex (4, 6, 7), false, ((mkRat (88793) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 0, 1, true⟩, [580, 564, 20, 19, 571, 581], ⟨areaIndex (0, 1, 5), true, ((mkRat (111181) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 1, 3, false⟩, [580, 564, 20, 19, 64, 604, 590], ⟨areaIndex (1, 3, 5), false, ((mkRat (33131) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 1, 7, false⟩, [580, 564, 20, 19, 65, 605], ⟨areaIndex (1, 5, 7), false, ((mkRat (317929) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 3, 4, true⟩, [580, 564, 20, 19, 69, 533, 593], ⟨areaIndex (3, 4, 5), false, ((mkRat (572079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 4, 7, false⟩, [580, 564, 20, 19, 71, 606], ⟨areaIndex (4, 5, 7), false, ((mkRat (640401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [608, 574, 526, 34, 558, 593, 597], ⟨areaIndex (4, 6, 7), true, ((mkRat (257557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 3, 5, true⟩, [609, 564, 572, 526, 589, 595], ⟨areaIndex (3, 5, 6), true, ((mkRat (97381) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [79, 612, 575, 44, 30, 602, 591], ⟨areaIndex (1, 5, 6), true, ((mkRat (73141) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 5, 7, true⟩, [610, 598, 613, 568, 595, 611], ⟨areaIndex (5, 6, 7), false, ((mkRat (32687) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [81, 603, 55, 50, 592, 596], ⟨areaIndex (3, 5, 9), true, ((mkRat (130987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 1, true⟩, [611, 564, 612, 598, 1, 607, 581], ⟨areaIndex (0, 1, 6), true, ((mkRat (13663) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [572, 617, 587], ⟨areaIndex (0, 1, 7), true, ((mkRat (43403) 50000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 6), [614, 572, 564], ⟨areaIndex (1, 5, 7), true, ((mkRat (277541) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [54, 616, 60], ⟨areaIndex (3, 5, 7), true, ((mkRat (316987) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [598, 612, 564], ⟨areaIndex (4, 5, 7), true, ((mkRat (138103) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 6, 7⟩), [619, 19, 614, 20, 615], ⟨areaIndex (0, 1, 5), true, ((mkRat (249437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 6, 7⟩), [619, 19, 614, 20, 600], ⟨areaIndex (5, 6, 7), true, ((mkRat (52691) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 7⟩), [621, 19, 598, 20, 615], ⟨areaIndex (0, 4, 5), true, ((mkRat (235229) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 7), [621, 34, 620, 36, 593, 614, 610], ⟨areaIndex (1, 6, 7), true, ((mkRat (119841) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 6 7), [625, 624, 587, 602, 618, 598, 611], ⟨areaIndex (0, 1, 6), true, ((mkRat (147657) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [625, 65, 626], ⟨areaIndex (0, 6, 7), false, ((mkRat (209651) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [614, 625, 623], ⟨areaIndex (1, 5, 7), true, ((mkRat (74591) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 6, false⟩, [65, 628, 20, 622, 626, 627], ⟨areaIndex (0, 5, 6), false, ((mkRat (21867) 250000))⟩⟩]⟩, .interval 19 629⟩

def bittt_node_rpmpmmpmpmmmmmStage0Input : Box := [((mkRat (78671) 100000), 1), ((mkRat (185479) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (201649) 1000000), (mkRat (530291) 1000000)), ((mkRat (48059) 250000), (mkRat (516551) 1000000)), ((mkRat (241381) 1000000), (mkRat (71833) 125000)), ((mkRat (13391) 31250), (mkRat (376053) 500000)), ((mkRat (23119) 31250), 1), ((mkRat (61571) 125000), (mkRat (11027) 12500)), ((mkRat (565189) 1000000), (mkRat (441077) 500000)), ((mkRat (186633) 250000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (715851) 1000000))]

def bittt_node_rpmpmmpmpmmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpmpmmmmmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmmmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmmmStage0Facts1 : List SFact := bittt_node_rpmpmmpmpmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmmStage0Facts0
theorem bittt_node_rpmpmmpmpmmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts0 bittt_node_rpmpmmpmpmmmmmStage0SignData1 = some bittt_node_rpmpmmpmpmmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmmmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmmmStage0Facts2 : List SFact := bittt_node_rpmpmmpmpmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmmStage0Facts1
theorem bittt_node_rpmpmmpmpmmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts1 bittt_node_rpmpmmpmpmmmmmStage0SignData2 = some bittt_node_rpmpmmpmpmmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmmmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmmmStage0Facts3 : List SFact := bittt_node_rpmpmmpmpmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmmStage0Facts2
theorem bittt_node_rpmpmmpmpmmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts2 bittt_node_rpmpmmpmpmmmmmStage0SignData3 = some bittt_node_rpmpmmpmpmmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmmmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmmmStage0Facts4 : List SFact := bittt_node_rpmpmmpmpmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmmStage0Facts3
theorem bittt_node_rpmpmmpmpmmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts3 bittt_node_rpmpmmpmpmmmmmStage0SignData4 = some bittt_node_rpmpmmpmpmmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmmmStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmmmStage0Facts5 : List SFact := bittt_node_rpmpmmpmpmmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmmStage0Facts4
theorem bittt_node_rpmpmmpmpmmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts4 bittt_node_rpmpmmpmpmmmmmStage0SignData5 = some bittt_node_rpmpmmpmpmmmmmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0SignData6 : List SignStep := (bittt_node_rpmpmmpmpmmmmmStage0.signs.drop 40).take 3
def bittt_node_rpmpmmpmpmmmmmStage0Facts6 : List SFact := bittt_node_rpmpmmpmpmmmmmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmmStage0Facts5
theorem bittt_node_rpmpmmpmpmmmmmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts5 bittt_node_rpmpmmpmpmmmmmStage0SignData6 = some bittt_node_rpmpmmpmpmmmmmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts0 bittt_node_rpmpmmpmpmmmmmStage0.signs = some bittt_node_rpmpmmpmpmmmmmStage0Facts6 := by
  let chunks := bittt_node_rpmpmmpmpmmmmmStage0SignData1 ++ (bittt_node_rpmpmmpmpmmmmmStage0SignData2 ++ (bittt_node_rpmpmmpmpmmmmmStage0SignData3 ++ (bittt_node_rpmpmmpmpmmmmmStage0SignData4 ++ (bittt_node_rpmpmmpmpmmmmmStage0SignData5 ++ (bittt_node_rpmpmmpmpmmmmmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts0 steps = some bittt_node_rpmpmmpmpmmmmmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmmStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmmStage0Signs5_checked (bittt_node_rpmpmmpmpmmmmmStage0Signs6_checked))))))

theorem bittt_node_rpmpmmpmpmmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Seeds8_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Seeds9_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Seeds10_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.area.seeds (80,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Seeds_checked : bittt_node_rpmpmmpmpmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmmStage0Seeds0_checked, bittt_node_rpmpmmpmpmmmmmStage0Seeds1_checked, bittt_node_rpmpmmpmpmmmmmStage0Seeds2_checked, bittt_node_rpmpmmpmpmmmmmStage0Seeds3_checked, bittt_node_rpmpmmpmpmmmmmStage0Seeds4_checked, bittt_node_rpmpmmpmpmmmmmStage0Seeds5_checked, bittt_node_rpmpmmpmpmmmmmStage0Seeds6_checked, bittt_node_rpmpmmpmpmmmmmStage0Seeds7_checked, bittt_node_rpmpmmpmpmmmmmStage0Seeds8_checked, bittt_node_rpmpmmpmpmmmmmStage0Seeds9_checked, bittt_node_rpmpmmpmpmmmmmStage0Seeds10_checked]

def bittt_node_rpmpmmpmpmmmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (78671) 100000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (15863928479) 100000000000))⟩,
    ⟨16, true, ((mkRat (18989684651) 100000000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (44463983819) 100000000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (185479) 500000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (279) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨17, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨19, false, ((mkRat (441077) 500000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨26, false, ((mkRat (376053) 500000))⟩,
    ⟨28, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨38, false, ((mkRat (947437423) 1000000000))⟩,
    ⟨47, false, ((mkRat (119273897) 125000000))⟩,
    ⟨48, false, ((mkRat (203181631) 250000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨78, false, ((mkRat (90200748081) 125000000000))⟩,
    ⟨123, false, ((mkRat (88242410021) 113375000000))⟩,
    ⟨128, false, ((mkRat (45364468667) 50000000000))⟩,
    ⟨138, false, ((mkRat (41262452567) 50000000000))⟩,
    ⟨234, false, ((mkRat (83999331521) 113375000000))⟩,
    ⟨238, false, ((mkRat (610978517) 1000000000))⟩,
    ⟨248, false, ((mkRat (394577) 500000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨357, false, ((mkRat (15750666879) 25000000000))⟩,
    ⟨458, false, ((mkRat (79681273957) 125000000000))⟩,
    ⟨12, true, ((mkRat (344639) 1000000))⟩,
    ⟨36, false, ((mkRat (44819) 62500))⟩,
    ⟨39, false, ((mkRat (287719) 500000))⟩,
    ⟨46, false, ((mkRat (48101) 100000))⟩,
    ⟨28, true, ((mkRat (35733) 125000))⟩,
    ⟨36, true, ((mkRat (35531) 125000))⟩,
    ⟨35, true, ((mkRat (125399) 1000000))⟩,
    ⟨134, true, ((mkRat (112351) 1000000))⟩,
    ⟨138, true, ((mkRat (150029) 500000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨134, true, ((mkRat (7989) 62500))⟩,
    ⟨178, true, ((mkRat (94833) 1000000))⟩,
    ⟨139, true, ((mkRat (48683) 500000))⟩,
    ⟨489, true, ((mkRat (39313) 250000))⟩,
    ⟨346, true, ((mkRat (126151) 1000000))⟩,
    ⟨236, true, ((mkRat (155711) 1000000))⟩,
    ⟨356, true, ((mkRat (5031) 40000))⟩,
    ⟨346, true, ((mkRat (134577) 1000000))⟩,
    ⟨46, true, ((mkRat (184147) 1000000))⟩,
    ⟨123, true, ((mkRat (18623) 62500))⟩,
    ⟨469, true, ((mkRat (59067) 500000))⟩,
    ⟨578, true, ((mkRat (131693) 1000000))⟩,
    ⟨167, true, ((mkRat (144721) 1000000))⟩,
    ⟨168, true, ((mkRat (144721) 1000000))⟩,
    ⟨169, true, ((mkRat (101593) 1000000))⟩,
    ⟨258, true, ((mkRat (138247) 1000000))⟩,
    ⟨126, true, ((mkRat (124383) 1000000))⟩,
    ⟨268, true, ((mkRat (143499) 1000000))⟩,
    ⟨479, true, ((mkRat (163631) 1000000))⟩,
    ⟨189, true, ((mkRat (85541) 500000))⟩,
    ⟨468, true, ((mkRat (105363) 1000000))⟩,
    ⟨156, true, ((mkRat (12199) 125000))⟩,
    ⟨589, true, ((mkRat (128011) 1000000))⟩,
    ⟨269, true, ((mkRat (15579) 125000))⟩,
    ⟨689, true, ((mkRat (48077) 500000))⟩,
    ⟨28, true, ((mkRat (324247) 1000000))⟩,
    ⟨36, false, ((mkRat (672627) 1000000))⟩,
    ⟨36, true, ((mkRat (172087) 500000))⟩,
    ⟨37, true, ((mkRat (192531) 500000))⟩,
    ⟨48, true, ((mkRat (38251) 100000))⟩,
    ⟨69, false, ((mkRat (550729) 1000000))⟩,
    ⟨78, true, ((mkRat (317693) 1000000))⟩,
    ⟨89, true, ((mkRat (314011) 1000000))⟩,
    ⟨157, true, ((mkRat (335313) 1000000))⟩,
    ⟨158, true, ((mkRat (335313) 1000000))⟩,
    ⟨234, true, ((mkRat (47911) 125000))⟩,
    ⟨249, true, ((mkRat (167883) 500000))⟩,
    ⟨347, true, ((mkRat (349631) 1000000))⟩,
    ⟨348, true, ((mkRat (85813) 250000))⟩,
    ⟨368, true, ((mkRat (141077) 500000))⟩,
    ⟨458, true, ((mkRat (291363) 1000000))⟩,
    ⟨459, true, ((mkRat (152067) 500000))⟩,
    ⟨29, true, ((mkRat (128801) 1000000))⟩,
    ⟨456, true, ((mkRat (25369) 250000))⟩,
    ⟨467, true, ((mkRat (98813) 500000))⟩,
    ⟨468, true, ((mkRat (83723) 500000))⟩,
    ⟨469, true, ((mkRat (148893) 1000000))⟩,
    ⟨35, true, ((mkRat (134249) 1000000))⟩,
    ⟨359, true, ((mkRat (53057) 500000))⟩,
    ⟨45, true, ((mkRat (76313) 500000))⟩,
    ⟨145, true, ((mkRat (48907) 500000))⟩,
    ⟨29, false, ((mkRat (87973) 125000))⟩,
    ⟨39, false, ((mkRat (540427) 1000000))⟩,
    ⟨149, true, ((mkRat (104541) 1000000))⟩,
    ⟨249, false, ((mkRat (131857) 200000))⟩,
    ⟨578, true, ((mkRat (21639) 125000))⟩,
    ⟨589, true, ((mkRat (64551) 500000))⟩,
    ⟨69, false, ((mkRat (51997) 100000))⟩,
    ⟨236, true, ((mkRat (93973) 500000))⟩,
    ⟨269, true, ((mkRat (132303) 1000000))⟩,
    ⟨678, true, ((mkRat (6611) 50000))⟩,
    ⟨45, true, ((mkRat (78531) 500000))⟩,
    ⟨345, false, ((mkRat (161631) 250000))⟩,
    ⟨358, false, ((mkRat (345621) 500000))⟩,
    ⟨457, false, ((mkRat (139251) 200000))⟩,
    ⟨19, false, ((mkRat (873403) 1000000))⟩,
    ⟨29, true, ((mkRat (148641) 1000000))⟩,
    ⟨49, false, ((mkRat (424039) 500000))⟩,
    ⟨156, true, ((mkRat (122431) 1000000))⟩,
    ⟨16, true, ((mkRat (14663) 62500))⟩,
    ⟨26, false, ((mkRat (91547) 125000))⟩,
    ⟨69, false, ((mkRat (125837) 250000))⟩,
    ⟨368, false, ((mkRat (149579) 250000))⟩,
    ⟨29, true, ((mkRat (159161) 1000000))⟩,
    ⟨49, false, ((mkRat (167867) 200000))⟩,
    ⟨489, true, ((mkRat (159221) 1000000))⟩,
    ⟨689, true, ((mkRat (127527) 1000000))⟩,
    ⟨89, false, ((mkRat (12769) 20000))⟩,
    ⟨368, false, ((mkRat (59093) 100000))⟩,
    ⟨679, true, ((mkRat (12913) 125000))⟩,
    ⟨268, true, ((mkRat (148569) 1000000))⟩,
    ⟨48, true, ((mkRat (444593) 1000000))⟩,
    ⟨46, false, ((mkRat (205721) 500000))⟩,
    ⟨78, true, ((mkRat (44889) 125000))⟩,
    ⟨89, true, ((mkRat (157551) 500000))⟩,
    ⟨123, true, ((mkRat (405329) 1000000))⟩,
    ⟨234, true, ((mkRat (415523) 1000000))⟩,
    ⟨248, true, ((mkRat (81803) 200000))⟩,
    ⟨345, true, ((mkRat (90457) 250000))⟩,
    ⟨348, true, ((mkRat (345221) 1000000))⟩,
    ⟨458, true, ((mkRat (180961) 500000))⟩,
    ⟨459, true, ((mkRat (343369) 1000000))⟩,
    ⟨15, true, ((mkRat (42893) 250000))⟩,
    ⟨27, true, ((mkRat (209193) 1000000))⟩,
    ⟨35, true, ((mkRat (145063) 1000000))⟩,
    ⟨45, true, ((mkRat (165853) 1000000))⟩,
    ⟨124, true, ((mkRat (10487) 100000))⟩,
    ⟨134, true, ((mkRat (67701) 500000))⟩,
    ⟨269, true, ((mkRat (41007) 250000))⟩,
    ⟨567, true, ((mkRat (113481) 1000000))⟩,
    ⟨569, true, ((mkRat (51233) 500000))⟩,
    ⟨139, true, ((mkRat (10169) 100000))⟩,
    ⟨489, true, ((mkRat (43413) 250000))⟩,
    ⟨245, true, ((mkRat (12781) 125000))⟩,
    ⟨258, true, ((mkRat (82691) 500000))⟩,
    ⟨346, true, ((mkRat (138129) 1000000))⟩,
    ⟨236, true, ((mkRat (189309) 1000000))⟩,
    ⟨356, true, ((mkRat (143861) 1000000))⟩,
    ⟨346, true, ((mkRat (69173) 500000))⟩,
    ⟨46, true, ((mkRat (186863) 1000000))⟩,
    ⟨168, true, ((mkRat (188511) 1000000))⟩,
    ⟨126, true, ((mkRat (129821) 1000000))⟩,
    ⟨268, true, ((mkRat (181387) 1000000))⟩,
    ⟨578, true, ((mkRat (39251) 200000))⟩,
    ⟨479, true, ((mkRat (42533) 250000))⟩,
    ⟨589, true, ((mkRat (22703) 125000))⟩,
    ⟨269, true, ((mkRat (16571) 100000))⟩,
    ⟨689, true, ((mkRat (65681) 500000))⟩,
    ⟨189, true, ((mkRat (189567) 1000000))⟩,
    ⟨12, false, ((mkRat (997093) 1000000))⟩,
    ⟨12, true, ((mkRat (89393) 250000))⟩,
    ⟨18, true, ((mkRat (516119) 1000000))⟩,
    ⟨24, false, ((mkRat (3913) 4000))⟩,
    ⟨28, true, ((mkRat (175691) 500000))⟩,
    ⟨36, false, ((mkRat (333071) 500000))⟩,
    ⟨36, true, ((mkRat (95481) 250000))⟩,
    ⟨457, false, ((mkRat (695339) 1000000))⟩,
    ⟨48, true, ((mkRat (447309) 1000000))⟩,
    ⟨67, true, ((mkRat (299481) 1000000))⟩,
    ⟨69, true, ((mkRat (144233) 500000))⟩,
    ⟨78, true, ((mkRat (76451) 200000))⟩,
    ⟨89, true, ((mkRat (45953) 125000))⟩,
    ⟨138, true, ((mkRat (384257) 1000000))⟩,
    ⟨158, true, ((mkRat (201971) 500000))⟩,
    ⟨234, true, ((mkRat (84131) 200000))⟩,
    ⟨249, true, ((mkRat (407603) 1000000))⟩,
    ⟨347, true, ((mkRat (89033) 250000))⟩,
    ⟨348, true, ((mkRat (89913) 250000))⟩,
    ⟨368, true, ((mkRat (158681) 500000))⟩,
    ⟨459, true, ((mkRat (70567) 200000))⟩,
    ⟨456, true, ((mkRat (50877) 500000))⟩,
    ⟨467, true, ((mkRat (337) 1600))⟩,
    ⟨468, true, ((mkRat (188509) 1000000))⟩,
    ⟨469, true, ((mkRat (1533) 10000))⟩,
    ⟨359, true, ((mkRat (26617) 250000))⟩,
    ⟨145, true, ((mkRat (98919) 1000000))⟩,
    ⟨29, false, ((mkRat (669969) 1000000))⟩,
    ⟨39, false, ((mkRat (243407) 500000))⟩,
    ⟨149, true, ((mkRat (27363) 250000))⟩,
    ⟨189, true, ((mkRat (199761) 1000000))⟩,
    ⟨249, false, ((mkRat (328277) 500000))⟩,
    ⟨489, true, ((mkRat (183459) 1000000))⟩,
    ⟨578, true, ((mkRat (42919) 200000))⟩,
    ⟨46, false, ((mkRat (397569) 1000000))⟩,
    ⟨236, true, ((mkRat (205609) 1000000))⟩,
    ⟨269, true, ((mkRat (42289) 250000))⟩,
    ⟨678, true, ((mkRat (14583) 100000))⟩,
    ⟨45, true, ((mkRat (166249) 1000000))⟩,
    ⟨19, false, ((mkRat (436393) 500000))⟩,
    ⟨156, true, ((mkRat (32751) 250000))⟩,
    ⟨16, true, ((mkRat (119953) 500000))⟩,
    ⟨26, false, ((mkRat (70617) 100000))⟩,
    ⟨69, false, ((mkRat (60913) 125000))⟩,
    ⟨689, true, ((mkRat (67523) 500000))⟩,
    ⟨29, true, ((mkRat (20367) 125000))⟩,
    ⟨89, false, ((mkRat (158647) 250000))⟩,
    ⟨368, false, ((mkRat (18437) 31250))⟩,
    ⟨47, true, ((mkRat (696969) 1000000))⟩,
    ⟨48, true, ((mkRat (117093) 250000))⟩,
    ⟨78, true, ((mkRat (80119) 200000))⟩,
    ⟨123, true, ((mkRat (42843) 100000))⟩,
    ⟨135, true, ((mkRat (73573) 200000))⟩,
    ⟨234, true, ((mkRat (87391) 200000))⟩,
    ⟨248, true, ((mkRat (28931) 62500))⟩,
    ⟨345, true, ((mkRat (383961) 1000000))⟩,
    ⟨348, true, ((mkRat (369459) 1000000))⟩,
    ⟨458, true, ((mkRat (383263) 1000000))⟩,
    ⟨459, true, ((mkRat (4469) 12500))⟩,
    ⟨15, true, ((mkRat (22279) 125000))⟩,
    ⟨27, true, ((mkRat (209471) 1000000))⟩,
    ⟨35, true, ((mkRat (14877) 100000))⟩,
    ⟨45, true, ((mkRat (170347) 1000000))⟩,
    ⟨124, true, ((mkRat (108529) 1000000))⟩,
    ⟨134, true, ((mkRat (5527) 40000))⟩,
    ⟨269, true, ((mkRat (175059) 1000000))⟩,
    ⟨567, true, ((mkRat (125919) 1000000))⟩,
    ⟨569, true, ((mkRat (10969) 100000))⟩,
    ⟨139, true, ((mkRat (51427) 500000))⟩,
    ⟨489, true, ((mkRat (20281) 100000))⟩,
    ⟨245, true, ((mkRat (25821) 250000))⟩,
    ⟨258, true, ((mkRat (44431) 250000))⟩,
    ⟨346, true, ((mkRat (142009) 1000000))⟩,
    ⟨236, true, ((mkRat (102923) 500000))⟩,
    ⟨589, true, ((mkRat (207217) 1000000))⟩,
    ⟨689, true, ((mkRat (73193) 500000))⟩,
    ⟨356, true, ((mkRat (4739) 31250))⟩,
    ⟨245, true, ((mkRat (5199) 50000))⟩,
    ⟨46, true, ((mkRat (187857) 1000000))⟩,
    ⟨168, true, ((mkRat (49613) 250000))⟩,
    ⟨126, true, ((mkRat (5307) 40000))⟩,
    ⟨268, true, ((mkRat (24413) 125000))⟩,
    ⟨269, true, ((mkRat (176659) 1000000))⟩,
    ⟨578, true, ((mkRat (223223) 1000000))⟩,
    ⟨479, true, ((mkRat (86401) 500000))⟩,
    ⟨189, true, ((mkRat (55227) 250000))⟩,
    ⟨12, false, ((mkRat (121749) 125000))⟩,
    ⟨12, true, ((mkRat (45529) 125000))⟩,
    ⟨18, true, ((mkRat (265679) 500000))⟩,
    ⟨24, false, ((mkRat (478409) 500000))⟩,
    ⟨28, true, ((mkRat (90931) 250000))⟩,
    ⟨36, false, ((mkRat (132297) 200000))⟩,
    ⟨36, true, ((mkRat (196709) 500000))⟩,
    ⟨457, false, ((mkRat (138169) 200000))⟩,
    ⟨47, true, ((mkRat (697963) 1000000))⟩,
    ⟨48, true, ((mkRat (234683) 500000))⟩,
    ⟨67, true, ((mkRat (311919) 1000000))⟩,
    ⟨69, true, ((mkRat (29569) 100000))⟩,
    ⟨78, true, ((mkRat (409223) 1000000))⟩,
    ⟨89, true, ((mkRat (393217) 1000000))⟩,
    ⟨138, true, ((mkRat (208381) 500000))⟩,
    ⟨158, true, ((mkRat (52807) 125000))⟩,
    ⟨234, true, ((mkRat (88171) 200000))⟩,
    ⟨249, true, ((mkRat (422959) 1000000))⟩,
    ⟨347, true, ((mkRat (179401) 500000))⟩,
    ⟨348, true, ((mkRat (38881) 100000))⟩,
    ⟨368, true, ((mkRat (166193) 500000))⟩,
    ⟨459, true, ((mkRat (45593) 125000))⟩,
    ⟨456, true, ((mkRat (102057) 1000000))⟩,
    ⟨467, true, ((mkRat (213029) 1000000))⟩,
    ⟨468, true, ((mkRat (24871) 125000))⟩,
    ⟨469, true, ((mkRat (31073) 200000))⟩,
    ⟨359, true, ((mkRat (106967) 1000000))⟩,
    ⟨145, true, ((mkRat (99351) 1000000))⟩,
    ⟨29, false, ((mkRat (653827) 1000000))⟩,
    ⟨39, false, ((mkRat (461221) 1000000))⟩,
    ⟨149, true, ((mkRat (111749) 1000000))⟩,
    ⟨189, true, ((mkRat (225127) 1000000))⟩,
    ⟨249, false, ((mkRat (655251) 1000000))⟩,
    ⟨489, true, ((mkRat (207441) 1000000))⟩,
    ⟨689, true, ((mkRat (147079) 1000000))⟩,
    ⟨578, true, ((mkRat (115209) 500000))⟩,
    ⟨46, false, ((mkRat (9707) 25000))⟩,
    ⟨236, true, ((mkRat (107773) 500000))⟩,
    ⟨269, true, ((mkRat (44791) 250000))⟩,
    ⟨45, true, ((mkRat (170493) 1000000))⟩,
    ⟨19, false, ((mkRat (43631) 50000))⟩,
    ⟨156, true, ((mkRat (133397) 1000000))⟩,
    ⟨16, true, ((mkRat (242611) 1000000))⟩,
    ⟨26, false, ((mkRat (343473) 500000))⟩,
    ⟨69, false, ((mkRat (241281) 500000))⟩,
    ⟨249, false, ((mkRat (327263) 500000))⟩,
    ⟨29, true, ((mkRat (82497) 500000))⟩,
    ⟨89, false, ((mkRat (317043) 500000))⟩,
    ⟨368, false, ((mkRat (23549) 40000))⟩,
    ⟨47, true, ((mkRat (142561) 200000))⟩,
    ⟨48, true, ((mkRat (19193) 40000))⟩,
    ⟨78, true, ((mkRat (208209) 500000))⟩,
    ⟨123, true, ((mkRat (441221) 1000000))⟩,
    ⟨135, true, ((mkRat (75609) 200000))⟩,
    ⟨234, true, ((mkRat (90111) 200000))⟩,
    ⟨248, true, ((mkRat (60909) 125000))⟩,
    ⟨249, true, ((mkRat (427529) 1000000))⟩,
    ⟨345, true, ((mkRat (197857) 500000))⟩,
    ⟨348, true, ((mkRat (393441) 1000000))⟩,
    ⟨458, true, ((mkRat (15761) 40000))⟩,
    ⟨459, true, ((mkRat (45889) 125000))⟩,
    ⟨15, true, ((mkRat (22563) 125000))⟩,
    ⟨27, true, ((mkRat (210957) 1000000))⟩,
    ⟨35, true, ((mkRat (150483) 1000000))⟩,
    ⟨45, true, ((mkRat (86081) 500000))⟩,
    ⟨124, true, ((mkRat (55563) 500000))⟩,
    ⟨134, true, ((mkRat (140919) 1000000))⟩,
    ⟨567, true, ((mkRat (13301) 100000))⟩,
    ⟨569, true, ((mkRat (28733) 250000))⟩,
    ⟨139, true, ((mkRat (103399) 1000000))⟩,
    ⟨489, true, ((mkRat (8769) 40000))⟩,
    ⟨258, true, ((mkRat (183721) 1000000))⟩,
    ⟨346, true, ((mkRat (18257) 125000))⟩,
    ⟨236, true, ((mkRat (13569) 62500))⟩,
    ⟨269, true, ((mkRat (183169) 1000000))⟩,
    ⟨589, true, ((mkRat (219981) 1000000))⟩,
    ⟨689, true, ((mkRat (79429) 500000))⟩,
    ⟨356, true, ((mkRat (38651) 250000))⟩,
    ⟨245, true, ((mkRat (104591) 1000000))⟩,
    ⟨46, true, ((mkRat (188841) 1000000))⟩,
    ⟨168, true, ((mkRat (51601) 250000))⟩,
    ⟨126, true, ((mkRat (67169) 500000))⟩,
    ⟨268, true, ((mkRat (103291) 500000))⟩,
    ⟨269, true, ((mkRat (46217) 250000))⟩,
    ⟨578, true, ((mkRat (236789) 1000000))⟩,
    ⟨479, true, ((mkRat (176711) 1000000))⟩,
    ⟨189, true, ((mkRat (23859) 100000))⟩,
    ⟨12, false, ((mkRat (961201) 1000000))⟩,
    ⟨12, true, ((mkRat (45813) 125000))⟩,
    ⟨18, true, ((mkRat (108403) 200000))⟩,
    ⟨28, true, ((mkRat (369721) 1000000))⟩,
    ⟨36, false, ((mkRat (328227) 500000))⟩,
    ⟨36, true, ((mkRat (398087) 1000000))⟩,
    ⟨457, false, ((mkRat (68903) 100000))⟩,
    ⟨47, true, ((mkRat (713789) 1000000))⟩,
    ⟨48, true, ((mkRat (480809) 1000000))⟩,
    ⟨67, true, ((mkRat (31901) 100000))⟩,
    ⟨69, true, ((mkRat (75233) 250000))⟩,
    ⟨78, true, ((mkRat (422789) 1000000))⟩,
    ⟨89, true, ((mkRat (405981) 1000000))⟩,
    ⟨138, true, ((mkRat (434989) 1000000))⟩,
    ⟨158, true, ((mkRat (432801) 1000000))⟩,
    ⟨234, true, ((mkRat (2851) 6250))⟩,
    ⟨249, true, ((mkRat (433233) 1000000))⟩,
    ⟨347, true, ((mkRat (362711) 1000000))⟩,
    ⟨348, true, ((mkRat (16209) 40000))⟩,
    ⟨459, true, ((mkRat (186177) 500000))⟩,
    ⟨456, true, ((mkRat (1598) 15625))⟩,
    ⟨467, true, ((mkRat (27021) 125000))⟩,
    ⟨468, true, ((mkRat (40963) 200000))⟩,
    ⟨469, true, ((mkRat (39089) 250000))⟩,
    ⟨359, true, ((mkRat (53679) 500000))⟩,
    ⟨145, true, ((mkRat (24947) 250000))⟩,
    ⟨39, false, ((mkRat (448457) 1000000))⟩,
    ⟨149, true, ((mkRat (113533) 1000000))⟩,
    ⟨189, true, ((mkRat (119799) 500000))⟩,
    ⟨489, true, ((mkRat (55209) 250000))⟩,
    ⟨578, true, ((mkRat (29913) 125000))⟩,
    ⟨46, false, ((mkRat (382047) 1000000))⟩,
    ⟨236, true, ((mkRat (111603) 500000))⟩,
    ⟨269, true, ((mkRat (37213) 200000))⟩,
    ⟨45, true, ((mkRat (86153) 500000))⟩,
    ⟨19, false, ((mkRat (436271) 500000))⟩,
    ⟨36, false, ((mkRat (20411) 31250))⟩,
    ⟨156, true, ((mkRat (134821) 1000000))⟩,
    ⟨16, true, ((mkRat (24373) 100000))⟩,
    ⟨249, false, ((mkRat (653553) 1000000))⟩,
    ⟨29, true, ((mkRat (33219) 200000))⟩,
    ⟨89, false, ((mkRat (79177) 125000))⟩,
    ⟨368, false, ((mkRat (588027) 1000000))⟩,
    ⟨18, true, ((mkRat (271567) 500000))⟩,
    ⟨38, true, ((mkRat (698043) 1000000))⟩,
    ⟨47, true, ((mkRat (724019) 1000000))⟩,
    ⟨48, true, ((mkRat (7604) 15625))⟩,
    ⟨78, true, ((mkRat (53163) 125000))⟩,
    ⟨123, true, ((mkRat (28159) 62500))⟩,
    ⟨135, true, ((mkRat (15297) 40000))⟩,
    ⟨234, true, ((mkRat (231131) 500000))⟩,
    ⟨248, true, ((mkRat (504397) 1000000))⟩,
    ⟨345, true, ((mkRat (100733) 250000))⟩,
    ⟨348, true, ((mkRat (101709) 250000))⟩,
    ⟨458, true, ((mkRat (400087) 1000000))⟩,
    ⟨459, true, ((mkRat (9339) 25000))⟩,
    ⟨15, true, ((mkRat (181639) 1000000))⟩,
    ⟨27, true, ((mkRat (212009) 1000000))⟩,
    ⟨35, true, ((mkRat (75607) 500000))⟩,
    ⟨45, true, ((mkRat (173347) 1000000))⟩,
    ⟨39, true, ((mkRat (199587) 1000000))⟩,
    ⟨124, true, ((mkRat (112939) 1000000))⟩,
    ⟨134, true, ((mkRat (35613) 250000))⟩,
    ⟨147, true, ((mkRat (93491) 1000000))⟩,
    ⟨567, true, ((mkRat (69009) 500000))⟩,
    ⟨569, true, ((mkRat (59309) 500000))⟩,
    ⟨139, true, ((mkRat (103893) 1000000))⟩,
    ⟨489, true, ((mkRat (228111) 1000000))⟩,
    ⟨258, true, ((mkRat (47029) 250000))⟩,
    ⟨346, true, ((mkRat (37147) 250000))⟩,
    ⟨236, true, ((mkRat (22509) 100000))⟩,
    ⟨589, true, ((mkRat (227731) 1000000))⟩,
    ⟨689, true, ((mkRat (41479) 250000))⟩,
    ⟨356, true, ((mkRat (39201) 250000))⟩,
    ⟨245, true, ((mkRat (105003) 1000000))⟩,
    ⟨126, true, ((mkRat (8487) 62500))⟩,
    ⟨46, true, ((mkRat (18939) 100000))⟩,
    ⟨168, true, ((mkRat (211161) 1000000))⟩,
    ⟨268, true, ((mkRat (106639) 500000))⟩,
    ⟨269, true, ((mkRat (191391) 1000000))⟩,
    ⟨578, true, ((mkRat (49011) 200000))⟩,
    ⟨479, true, ((mkRat (89563) 500000))⟩,
    ⟨189, true, ((mkRat (62021) 250000))⟩,
    ⟨12, false, ((mkRat (475939) 500000))⟩,
    ⟨12, true, ((mkRat (367639) 1000000))⟩,
    ⟨18, true, ((mkRat (547891) 1000000))⟩,
    ⟨28, true, ((mkRat (93529) 250000))⟩,
    ⟨36, true, ((mkRat (200509) 500000))⟩,
    ⟨38, true, ((mkRat (87321) 125000))⟩,
    ⟨457, false, ((mkRat (137569) 200000))⟩,
    ⟨47, true, ((mkRat (90571) 125000))⟩,
    ⟨48, true, ((mkRat (97441) 200000))⟩,
    ⟨67, true, ((mkRat (162009) 500000))⟩,
    ⟨69, true, ((mkRat (152309) 500000))⟩,
    ⟨78, true, ((mkRat (86211) 200000))⟩,
    ⟨89, true, ((mkRat (413731) 1000000))⟩,
    ⟨128, true, ((mkRat (560231) 1000000))⟩,
    ⟨138, true, ((mkRat (444977) 1000000))⟩,
    ⟨158, true, ((mkRat (219491) 500000))⟩,
    ⟨234, true, ((mkRat (233339) 500000))⟩,
    ⟨345, true, ((mkRat (25479) 62500))⟩,
    ⟨347, true, ((mkRat (182563) 500000))⟩,
    ⟨348, true, ((mkRat (414111) 1000000))⟩,
    ⟨358, true, ((mkRat (428089) 1000000))⟩,
    ⟨456, true, ((mkRat (102417) 1000000))⟩,
    ⟨467, true, ((mkRat (109193) 500000))⟩,
    ⟨468, true, ((mkRat (8317) 40000))⟩,
    ⟨469, true, ((mkRat (157127) 1000000))⟩,
    ⟨145, true, ((mkRat (100041) 1000000))⟩,
    ⟨39, false, ((mkRat (440707) 1000000))⟩,
    ⟨129, false, ((mkRat (362913) 500000))⟩,
    ⟨149, true, ((mkRat (57297) 500000))⟩,
    ⟨189, true, ((mkRat (49619) 200000))⟩,
    ⟨489, true, ((mkRat (228659) 1000000))⟩,
    ⟨46, false, ((mkRat (37759) 100000))⟩,
    ⟨236, true, ((mkRat (114309) 500000))⟩,
    ⟨15, true, ((mkRat (91169) 500000))⟩,
    ⟨45, true, ((mkRat (173427) 1000000))⟩,
    ⟨19, false, ((mkRat (872471) 1000000))⟩,
    ⟨36, false, ((mkRat (324723) 500000))⟩,
    ⟨156, true, ((mkRat (33919) 250000))⟩,
    ⟨16, true, ((mkRat (4891) 20000))⟩,
    ⟨39, true, ((mkRat (39931) 200000))⟩,
    ⟨359, true, ((mkRat (10859) 100000))⟩,
    ⟨249, false, ((mkRat (163239) 250000))⟩,
    ⟨29, true, ((mkRat (166877) 1000000))⟩,
    ⟨89, false, ((mkRat (158261) 250000))⟩,
    ⟨368, false, ((mkRat (587557) 1000000))⟩,
    ⟨12, true, ((mkRat (184169) 500000))⟩,
    ⟨18, true, ((mkRat (548711) 1000000))⟩,
    ⟨24, true, ((mkRat (37143) 100000))⟩,
    ⟨37, true, ((mkRat (77131) 200000))⟩,
    ⟨38, true, ((mkRat (353193) 500000))⟩,
    ⟨47, true, ((mkRat (365897) 500000))⟩,
    ⟨48, true, ((mkRat (98063) 200000))⟩,
    ⟨123, true, ((mkRat (45741) 100000))⟩,
    ⟨135, true, ((mkRat (9637) 25000))⟩,
    ⟨158, true, ((mkRat (439837) 1000000))⟩,
    ⟨234, true, ((mkRat (235103) 500000))⟩,
    ⟨345, true, ((mkRat (407809) 1000000))⟩,
    ⟨348, true, ((mkRat (414659) 1000000))⟩,
    ⟨358, true, ((mkRat (429321) 1000000))⟩,
    ⟨458, true, ((mkRat (201671) 500000))⟩,
    ⟨459, true, ((mkRat (189081) 500000))⟩,
    ⟨15, true, ((mkRat (36513) 200000))⟩,
    ⟨27, true, ((mkRat (26643) 125000))⟩,
    ⟨35, true, ((mkRat (75887) 500000))⟩,
    ⟨45, true, ((mkRat (86993) 500000))⟩,
    ⟨39, true, ((mkRat (200671) 1000000))⟩,
    ⟨359, true, ((mkRat (108769) 1000000))⟩,
    ⟨124, true, ((mkRat (28597) 250000))⟩,
    ⟨134, true, ((mkRat (143347) 1000000))⟩,
    ⟨147, true, ((mkRat (4719) 50000))⟩,
    ⟨567, true, ((mkRat (70837) 500000))⟩,
    ⟨569, true, ((mkRat (30331) 250000))⟩,
    ⟨139, true, ((mkRat (52147) 500000))⟩,
    ⟨489, true, ((mkRat (116879) 500000))⟩,
    ⟨258, true, ((mkRat (191627) 1000000))⟩,
    ⟨346, true, ((mkRat (150369) 1000000))⟩,
    ⟨236, true, ((mkRat (115423) 500000))⟩,
    ⟨589, true, ((mkRat (232929) 1000000))⟩,
    ⟨689, true, ((mkRat (273) 1600))⟩,
    ⟨356, true, ((mkRat (31817) 200000))⟩,
    ⟨245, true, ((mkRat (105303) 1000000))⟩,
    ⟨126, true, ((mkRat (136901) 1000000))⟩,
    ⟨168, true, ((mkRat (214553) 1000000))⟩,
    ⟨268, true, ((mkRat (54389) 250000))⟩,
    ⟨269, true, ((mkRat (3062) 15625))⟩,
    ⟨578, true, ((mkRat (125237) 500000))⟩,
    ⟨479, true, ((mkRat (180657) 1000000))⟩,
    ⟨46, true, ((mkRat (190041) 1000000))⟩,
    ⟨189, true, ((mkRat (254053) 1000000))⟩,
    ⟨12, false, ((mkRat (236253) 250000))⟩,
    ⟨12, true, ((mkRat (73713) 200000))⟩,
    ⟨18, true, ((mkRat (552103) 1000000))⟩,
    ⟨28, true, ((mkRat (377627) 1000000))⟩,
    ⟨36, true, ((mkRat (403859) 1000000))⟩,
    ⟨38, true, ((mkRat (353701) 500000))⟩,
    ⟨457, false, ((mkRat (343603) 500000))⟩,
    ⟨47, true, ((mkRat (146489) 200000))⟩,
    ⟨48, true, ((mkRat (245483) 500000))⟩,
    ⟨67, true, ((mkRat (163837) 500000))⟩,
    ⟨69, true, ((mkRat (76831) 250000))⟩,
    ⟨78, true, ((mkRat (218237) 500000))⟩,
    ⟨89, true, ((mkRat (418929) 1000000))⟩,
    ⟨128, true, ((mkRat (56901) 100000))⟩,
    ⟨138, true, ((mkRat (451347) 1000000))⟩,
    ⟨158, true, ((mkRat (443229) 1000000))⟩,
    ⟨234, true, ((mkRat (94843) 200000))⟩,
    ⟨345, true, ((mkRat (411871) 1000000))⟩,
    ⟨347, true, ((mkRat (366657) 1000000))⟩,
    ⟨348, true, ((mkRat (209879) 500000))⟩,
    ⟨358, true, ((mkRat (217349) 500000))⟩,
    ⟨456, true, ((mkRat (102549) 1000000))⟩,
    ⟨467, true, ((mkRat (44061) 200000))⟩,
    ⟨469, true, ((mkRat (157613) 1000000))⟩,
    ⟨145, true, ((mkRat (100209) 1000000))⟩,
    ⟨39, false, ((mkRat (435509) 1000000))⟩,
    ⟨129, false, ((mkRat (181257) 250000))⟩,
    ⟨149, true, ((mkRat (115261) 1000000))⟩,
    ⟨489, true, ((mkRat (233797) 1000000))⟩,
    ⟨46, false, ((mkRat (187199) 500000))⟩,
    ⟨236, true, ((mkRat (116291) 500000))⟩,
    ⟨15, true, ((mkRat (22883) 125000))⟩,
    ⟨45, true, ((mkRat (87041) 500000))⟩,
    ⟨135, false, ((mkRat (624553) 1000000))⟩,
    ⟨468, true, ((mkRat (42039) 200000))⟩,
    ⟨19, false, ((mkRat (436207) 500000))⟩,
    ⟨36, false, ((mkRat (646839) 1000000))⟩,
    ⟨156, true, ((mkRat (136261) 1000000))⟩,
    ⟨16, true, ((mkRat (61279) 250000))⟩,
    ⟨39, true, ((mkRat (200803) 1000000))⟩,
    ⟨359, true, ((mkRat (21999) 200000))⟩,
    ⟨249, false, ((mkRat (652553) 1000000))⟩,
    ⟨29, true, ((mkRat (41873) 250000))⟩,
    ⟨89, false, ((mkRat (79099) 125000))⟩,
    ⟨368, false, ((mkRat (293607) 500000))⟩,
    ⟨12, true, ((mkRat (46133) 125000))⟩,
    ⟨18, true, ((mkRat (552669) 1000000))⟩,
    ⟨24, true, ((mkRat (74477) 200000))⟩,
    ⟨37, true, ((mkRat (386803) 1000000))⟩,
    ⟨38, true, ((mkRat (178183) 250000))⟩,
    ⟨47, true, ((mkRat (36901) 50000))⟩,
    ⟨48, true, ((mkRat (123309) 250000))⟩,
    ⟨123, true, ((mkRat (462483) 1000000))⟩,
    ⟨135, true, ((mkRat (194173) 500000))⟩,
    ⟨158, true, ((mkRat (221907) 500000))⟩,
    ⟨234, true, ((mkRat (475951) 1000000))⟩,
    ⟨345, true, ((mkRat (412003) 1000000))⟩,
    ⟨348, true, ((mkRat (419797) 1000000))⟩,
    ⟨358, true, ((mkRat (108981) 250000))⟩,
    ⟨458, true, ((mkRat (25359) 62500))⟩,
    ⟨459, true, ((mkRat (190743) 500000))⟩,
    ⟨15, true, ((mkRat (9161) 50000))⟩,
    ⟨27, true, ((mkRat (21453) 100000))⟩,
    ⟨35, true, ((mkRat (152249) 1000000))⟩,
    ⟨45, true, ((mkRat (34897) 200000))⟩,
    ⟨39, true, ((mkRat (25187) 125000))⟩,
    ⟨359, true, ((mkRat (27543) 250000))⟩,
    ⟨124, true, ((mkRat (115601) 1000000))⟩,
    ⟨134, true, ((mkRat (28787) 200000))⟩,
    ⟨147, true, ((mkRat (95093) 1000000))⟩,
    ⟨567, true, ((mkRat (72237) 500000))⟩,
    ⟨569, true, ((mkRat (1927) 15625))⟩,
    ⟨139, true, ((mkRat (52283) 500000))⟩,
    ⟨489, true, ((mkRat (118829) 500000))⟩,
    ⟨258, true, ((mkRat (194189) 1000000))⟩,
    ⟨346, true, ((mkRat (37943) 250000))⟩,
    ⟨236, true, ((mkRat (117633) 500000))⟩,
    ⟨589, true, ((mkRat (237211) 1000000))⟩,
    ⟨689, true, ((mkRat (43549) 250000))⟩,
    ⟨356, true, ((mkRat (40209) 250000))⟩,
    ⟨245, true, ((mkRat (52771) 500000))⟩,
    ⟨126, true, ((mkRat (68891) 500000))⟩,
    ⟨168, true, ((mkRat (21693) 100000))⟩,
    ⟨268, true, ((mkRat (3447) 15625))⟩,
    ⟨269, true, ((mkRat (199363) 1000000))⟩,
    ⟨578, true, ((mkRat (10207) 40000))⟩,
    ⟨479, true, ((mkRat (181773) 1000000))⟩,
    ⟨46, true, ((mkRat (95367) 500000))⟩,
    ⟨189, true, ((mkRat (64537) 250000))⟩,
    ⟨12, false, ((mkRat (939939) 1000000))⟩,
    ⟨12, true, ((mkRat (18461) 50000))⟩,
    ⟨18, true, ((mkRat (277523) 500000))⟩,
    ⟨28, true, ((mkRat (380189) 1000000))⟩,
    ⟨36, true, ((mkRat (81217) 200000))⟩,
    ⟨38, true, ((mkRat (28537) 40000))⟩,
    ⟨457, false, ((mkRat (686707) 1000000))⟩,
    ⟨47, true, ((mkRat (738713) 1000000))⟩,
    ⟨48, true, ((mkRat (493929) 1000000))⟩,
    ⟨67, true, ((mkRat (165237) 500000))⟩,
    ⟨69, true, ((mkRat (19333) 62500))⟩,
    ⟨78, true, ((mkRat (17647) 40000))⟩,
    ⟨89, true, ((mkRat (423211) 1000000))⟩,
    ⟨128, true, ((mkRat (14383) 25000))⟩,
    ⟨138, true, ((mkRat (227857) 500000))⟩,
    ⟨158, true, ((mkRat (446191) 1000000))⟩,
    ⟨234, true, ((mkRat (240019) 500000))⟩,
    ⟨345, true, ((mkRat (415157) 1000000))⟩,
    ⟨347, true, ((mkRat (367773) 1000000))⟩,
    ⟨348, true, ((mkRat (211829) 500000))⟩,
    ⟨358, true, ((mkRat (440383) 1000000))⟩,
    ⟨456, true, ((mkRat (10267) 100000))⟩,
    ⟨467, true, ((mkRat (221787) 1000000))⟩,
    ⟨469, true, ((mkRat (39483) 250000))⟩,
    ⟨145, true, ((mkRat (100323) 1000000))⟩,
    ⟨39, false, ((mkRat (431227) 1000000))⟩,
    ⟨129, false, ((mkRat (36219) 50000))⟩,
    ⟨149, true, ((mkRat (14469) 125000))⟩,
    ⟨489, true, ((mkRat (237727) 1000000))⟩,
    ⟨46, false, ((mkRat (14883) 40000))⟩,
    ⟨236, true, ((mkRat (117819) 500000))⟩,
    ⟨15, true, ((mkRat (183569) 1000000))⟩,
    ⟨45, true, ((mkRat (174587) 1000000))⟩,
    ⟨135, false, ((mkRat (311861) 500000))⟩,
    ⟨345, false, ((mkRat (312013) 500000))⟩,
    ⟨468, true, ((mkRat (52967) 250000))⟩,
    ⟨19, false, ((mkRat (6979) 8000))⟩,
    ⟨36, false, ((mkRat (322393) 500000))⟩,
    ⟨156, true, ((mkRat (136669) 1000000))⟩,
    ⟨16, true, ((mkRat (3836) 15625))⟩,
    ⟨39, true, ((mkRat (100793) 500000))⟩,
    ⟨359, true, ((mkRat (111161) 1000000))⟩,
    ⟨249, false, ((mkRat (326111) 500000))⟩,
    ⟨29, true, ((mkRat (167941) 1000000))⟩,
    ⟨89, false, ((mkRat (19769) 31250))⟩,
    ⟨368, false, ((mkRat (23477) 40000))⟩,
    ⟨12, true, ((mkRat (369569) 1000000))⟩,
    ⟨18, true, ((mkRat (277717) 500000))⟩,
    ⟨24, true, ((mkRat (373129) 1000000))⟩,
    ⟨37, true, ((mkRat (193793) 500000))⟩,
    ⟨38, true, ((mkRat (717797) 1000000))⟩,
    ⟨47, true, ((mkRat (148599) 200000))⟩,
    ⟨48, true, ((mkRat (247801) 500000))⟩,
    ⟨123, true, ((mkRat (23321) 50000))⟩,
    ⟨135, true, ((mkRat (78101) 200000))⟩,
    ⟨158, true, ((mkRat (446599) 1000000))⟩,
    ⟨234, true, ((mkRat (48041) 100000))⟩,
    ⟨345, true, ((mkRat (207639) 500000))⟩,
    ⟨348, true, ((mkRat (423727) 1000000))⟩,
    ⟨358, true, ((mkRat (110343) 250000))⟩,
    ⟨458, true, ((mkRat (203769) 500000))⟩,
    ⟨459, true, ((mkRat (38393) 100000))⟩,
    ⟨15, true, ((mkRat (183679) 1000000))⟩,
    ⟨27, true, ((mkRat (107791) 500000))⟩,
    ⟨35, true, ((mkRat (152597) 1000000))⟩,
    ⟨45, true, ((mkRat (174883) 1000000))⟩,
    ⟨39, true, ((mkRat (101077) 500000))⟩,
    ⟨359, true, ((mkRat (22261) 200000))⟩,
    ⟨124, true, ((mkRat (29127) 250000))⟩,
    ⟨134, true, ((mkRat (28877) 200000))⟩,
    ⟨147, true, ((mkRat (47831) 500000))⟩,
    ⟨567, true, ((mkRat (73313) 500000))⟩,
    ⟨569, true, ((mkRat (12483) 100000))⟩,
    ⟨139, true, ((mkRat (4191) 40000))⟩,
    ⟨489, true, ((mkRat (240941) 1000000))⟩,
    ⟨258, true, ((mkRat (2451) 12500))⟩,
    ⟨346, true, ((mkRat (152859) 1000000))⟩,
    ⟨236, true, ((mkRat (29837) 125000))⟩,
    ⟨589, true, ((mkRat (48143) 200000))⟩,
    ⟨689, true, ((mkRat (177117) 1000000))⟩,
    ⟨356, true, ((mkRat (81089) 500000))⟩,
    ⟨245, true, ((mkRat (105717) 1000000))⟩,
    ⟨126, true, ((mkRat (69221) 500000))⟩,
    ⟨167, true, ((mkRat (98569) 500000))⟩,
    ⟨168, true, ((mkRat (54829) 250000))⟩,
    ⟨268, true, ((mkRat (222941) 1000000))⟩,
    ⟨269, true, ((mkRat (201969) 1000000))⟩,
    ⟨568, true, ((mkRat (11631) 125000))⟩,
    ⟨578, true, ((mkRat (12953) 50000))⟩,
    ⟨479, true, ((mkRat (182647) 1000000))⟩,
    ⟨46, true, ((mkRat (38247) 200000))⟩,
    ⟨189, true, ((mkRat (261567) 1000000))⟩,
    ⟨12, false, ((mkRat (468001) 500000))⟩,
    ⟨12, true, ((mkRat (369679) 1000000))⟩,
    ⟨18, true, ((mkRat (27891) 50000))⟩,
    ⟨28, true, ((mkRat (1194) 3125))⟩,
    ⟨36, true, ((mkRat (16311) 40000))⟩,
    ⟨38, true, ((mkRat (143673) 200000))⟩,
    ⟨457, false, ((mkRat (686309) 1000000))⟩,
    ⟨47, true, ((mkRat (92937) 125000))⟩,
    ⟨48, true, ((mkRat (496103) 1000000))⟩,
    ⟨67, true, ((mkRat (166313) 500000))⟩,
    ⟨69, true, ((mkRat (31083) 100000))⟩,
    ⟨78, true, ((mkRat (22253) 50000))⟩,
    ⟨89, true, ((mkRat (85343) 200000))⟩,
    ⟨123, true, ((mkRat (235069) 500000))⟩,
    ⟨128, true, ((mkRat (580699) 1000000))⟩,
    ⟨138, true, ((mkRat (229671) 500000))⟩,
    ⟨158, true, ((mkRat (449033) 1000000))⟩,
    ⟨234, true, ((mkRat (96911) 200000))⟩,
    ⟨345, true, ((mkRat (417707) 1000000))⟩,
    ⟨347, true, ((mkRat (368647) 1000000))⟩,
    ⟨348, true, ((mkRat (426941) 1000000))⟩,
    ⟨358, true, ((mkRat (22251) 50000))⟩,
    ⟨458, true, ((mkRat (203793) 500000))⟩,
    ⟨456, true, ((mkRat (2569) 25000))⟩,
    ⟨467, true, ((mkRat (222929) 1000000))⟩,
    ⟨469, true, ((mkRat (15817) 100000))⟩,
    ⟨145, true, ((mkRat (100411) 1000000))⟩,
    ⟨39, false, ((mkRat (427723) 1000000))⟩,
    ⟨129, false, ((mkRat (361929) 500000))⟩,
    ⟨149, true, ((mkRat (116143) 1000000))⟩,
    ⟨189, true, ((mkRat (261637) 1000000))⟩,
    ⟨489, true, ((mkRat (120493) 500000))⟩,
    ⟨46, false, ((mkRat (74067) 200000))⟩,
    ⟨15, true, ((mkRat (18403) 100000))⟩,
    ⟨45, true, ((mkRat (174957) 1000000))⟩,
    ⟨135, false, ((mkRat (77881) 125000))⟩,
    ⟨345, false, ((mkRat (623437) 1000000))⟩,
    ⟨468, true, ((mkRat (26651) 125000))⟩,
    ⟨19, false, ((mkRat (174469) 200000))⟩,
    ⟨36, false, ((mkRat (128639) 200000))⟩,
    ⟨156, true, ((mkRat (137051) 1000000))⟩,
    ⟨16, true, ((mkRat (245793) 1000000))⟩,
    ⟨39, true, ((mkRat (50557) 250000))⟩,
    ⟨359, true, ((mkRat (22419) 200000))⟩,
    ⟨249, false, ((mkRat (325977) 500000))⟩,
    ⟨29, true, ((mkRat (168277) 1000000))⟩,
    ⟨89, false, ((mkRat (632453) 1000000))⟩,
    ⟨368, false, ((mkRat (586703) 1000000))⟩,
    ⟨12, true, ((mkRat (37003) 100000))⟩,
    ⟨17, true, ((mkRat (775557) 1000000))⟩,
    ⟨18, true, ((mkRat (558109) 1000000))⟩,
    ⟨24, true, ((mkRat (186837) 500000))⟩,
    ⟨37, true, ((mkRat (97057) 250000))⟩,
    ⟨38, true, ((mkRat (721943) 1000000))⟩,
    ⟨47, true, ((mkRat (74679) 100000))⟩,
    ⟨135, true, ((mkRat (392229) 1000000))⟩,
    ⟨158, true, ((mkRat (89883) 200000))⟩,
    ⟨345, true, ((mkRat (417797) 1000000))⟩,
    ⟨348, true, ((mkRat (213493) 500000))⟩,
    ⟨358, true, ((mkRat (44581) 100000))⟩,
    ⟨458, true, ((mkRat (51127) 125000))⟩,
    ⟨459, true, ((mkRat (2411) 6250))⟩,
    ⟨15, true, ((mkRat (92059) 500000))⟩,
    ⟨27, true, ((mkRat (216497) 1000000))⟩,
    ⟨35, true, ((mkRat (30573) 200000))⟩,
    ⟨39, true, ((mkRat (50673) 250000))⟩,
    ⟨359, true, ((mkRat (112209) 1000000))⟩,
    ⟨124, true, ((mkRat (117193) 1000000))⟩,
    ⟨134, true, ((mkRat (72379) 500000))⟩,
    ⟨147, true, ((mkRat (3003) 31250))⟩,
    ⟨567, true, ((mkRat (148279) 1000000))⟩,
    ⟨569, true, ((mkRat (7873) 62500))⟩,
    ⟨489, true, ((mkRat (243677) 1000000))⟩,
    ⟨258, true, ((mkRat (24713) 125000))⟩,
    ⟨346, true, ((mkRat (76853) 500000))⟩,
    ⟨236, true, ((mkRat (120813) 500000))⟩,
    ⟨589, true, ((mkRat (243543) 1000000))⟩,
    ⟨689, true, ((mkRat (179499) 1000000))⟩,
    ⟨356, true, ((mkRat (32663) 200000))⟩,
    ⟨245, true, ((mkRat (2117) 20000))⟩,
    ⟨126, true, ((mkRat (138941) 1000000))⟩,
    ⟨167, true, ((mkRat (98939) 500000))⟩,
    ⟨168, true, ((mkRat (221381) 1000000))⟩,
    ⟨268, true, ((mkRat (44973) 200000))⟩,
    ⟨269, true, ((mkRat (6381) 31250))⟩,
    ⟨568, true, ((mkRat (93669) 1000000))⟩,
    ⟨578, true, ((mkRat (131103) 500000))⟩,
    ⟨479, true, ((mkRat (183339) 1000000))⟩,
    ⟨139, true, ((mkRat (52533) 500000))⟩,
    ⟨46, true, ((mkRat (95819) 500000))⟩,
    ⟨189, true, ((mkRat (264409) 1000000))⟩,
    ⟨12, false, ((mkRat (233071) 250000))⟩,
    ⟨12, true, ((mkRat (185059) 500000))⟩,
    ⟨18, true, ((mkRat (280087) 500000))⟩,
    ⟨28, true, ((mkRat (47963) 125000))⟩,
    ⟨36, true, ((mkRat (20459) 50000))⟩,
    ⟨38, true, ((mkRat (722407) 1000000))⟩,
    ⟨47, true, ((mkRat (747193) 1000000))⟩,
    ⟨48, true, ((mkRat (248923) 500000))⟩,
    ⟨67, true, ((mkRat (334279) 1000000))⟩,
    ⟨69, true, ((mkRat (9749) 31250))⟩,
    ⟨78, true, ((mkRat (224103) 500000))⟩,
    ⟨89, true, ((mkRat (429543) 1000000))⟩,
    ⟨123, true, ((mkRat (473567) 1000000))⟩,
    ⟨128, true, ((mkRat (585187) 1000000))⟩,
    ⟨138, true, ((mkRat (18499) 40000))⟩,
    ⟨158, true, ((mkRat (452101) 1000000))⟩,
    ⟨234, true, ((mkRat (122083) 250000))⟩,
    ⟨345, true, ((mkRat (419781) 1000000))⟩,
    ⟨347, true, ((mkRat (369339) 1000000))⟩,
    ⟨348, true, ((mkRat (429677) 1000000))⟩,
    ⟨358, true, ((mkRat (28047) 62500))⟩,
    ⟨458, true, ((mkRat (409637) 1000000))⟩,
    ⟨456, true, ((mkRat (102839) 1000000))⟩,
    ⟨467, true, ((mkRat (223809) 1000000))⟩,
    ⟨469, true, ((mkRat (79181) 500000))⟩,
    ⟨145, true, ((mkRat (100483) 1000000))⟩,
    ⟨39, false, ((mkRat (84979) 200000))⟩,
    ⟨129, false, ((mkRat (72343) 100000))⟩,
    ⟨149, true, ((mkRat (23293) 200000))⟩,
    ⟨189, true, ((mkRat (13233) 50000))⟩,
    ⟨46, false, ((mkRat (73801) 200000))⟩,
    ⟨15, true, ((mkRat (184421) 1000000))⟩,
    ⟨45, true, ((mkRat (21907) 125000))⟩,
    ⟨135, false, ((mkRat (622453) 1000000))⟩,
    ⟨468, true, ((mkRat (214437) 1000000))⟩,
    ⟨19, false, ((mkRat (54519) 62500))⟩,
    ⟨36, false, ((mkRat (128391) 200000))⟩,
    ⟨156, true, ((mkRat (137451) 1000000))⟩,
    ⟨16, true, ((mkRat (61511) 250000))⟩,
    ⟨39, true, ((mkRat (202753) 1000000))⟩,
    ⟨169, true, ((mkRat (1371) 12500))⟩,
    ⟨359, true, ((mkRat (112849) 1000000))⟩,
    ⟨249, false, ((mkRat (325869) 500000))⟩,
    ⟨29, true, ((mkRat (168563) 1000000))⟩,
    ⟨89, false, ((mkRat (316167) 500000))⟩,
    ⟨12, true, ((mkRat (370421) 1000000))⟩,
    ⟨17, true, ((mkRat (778201) 1000000))⟩,
    ⟨18, true, ((mkRat (22417) 40000))⟩,
    ⟨37, true, ((mkRat (388753) 1000000))⟩,
    ⟨38, true, ((mkRat (45331) 62500))⟩,
    ⟨47, true, ((mkRat (374863) 500000))⟩,
    ⟨135, true, ((mkRat (196883) 500000))⟩,
    ⟨158, true, ((mkRat (452501) 1000000))⟩,
    ⟨345, true, ((mkRat (20993) 50000))⟩,
    ⟨358, true, ((mkRat (28087) 62500))⟩,
    ⟨458, true, ((mkRat (82189) 200000))⟩,
    ⟨459, true, ((mkRat (387169) 1000000))⟩,
    ⟨15, true, ((mkRat (184493) 1000000))⟩,
    ⟨27, true, ((mkRat (108691) 500000))⟩,
    ⟨35, true, ((mkRat (153083) 1000000))⟩,
    ⟨39, true, ((mkRat (25391) 125000))⟩,
    ⟨359, true, ((mkRat (112943) 1000000))⟩,
    ⟨134, true, ((mkRat (72533) 500000))⟩,
    ⟨147, true, ((mkRat (6027) 62500))⟩,
    ⟨567, true, ((mkRat (149567) 1000000))⟩,
    ⟨569, true, ((mkRat (25371) 200000))⟩,
    ⟨489, true, ((mkRat (122959) 500000))⟩,
    ⟨258, true, ((mkRat (199117) 1000000))⟩,
    ⟨346, true, ((mkRat (154371) 1000000))⟩,
    ⟨236, true, ((mkRat (122067) 500000))⟩,
    ⟨589, true, ((mkRat (245883) 1000000))⟩,
    ⟨689, true, ((mkRat (90719) 500000))⟩,
    ⟨356, true, ((mkRat (164327) 1000000))⟩,
    ⟨167, true, ((mkRat (49617) 250000))⟩,
    ⟨267, true, ((mkRat (151229) 500000))⟩,
    ⟨268, true, ((mkRat (113243) 500000))⟩,
    ⟨269, true, ((mkRat (103047) 500000))⟩,
    ⟨568, true, ((mkRat (94177) 1000000))⟩,
    ⟨578, true, ((mkRat (132391) 500000))⟩,
    ⟨479, true, ((mkRat (45973) 250000))⟩,
    ⟨139, true, ((mkRat (105439) 1000000))⟩,
    ⟨46, true, ((mkRat (47993) 250000))⟩,
    ⟨189, true, ((mkRat (133367) 500000))⟩,
    ⟨12, false, ((mkRat (185771) 200000))⟩,
    ⟨12, true, ((mkRat (370493) 1000000))⟩,
    ⟨17, true, ((mkRat (778791) 1000000))⟩,
    ⟨24, false, ((mkRat (905441) 1000000))⟩,
    ⟨28, true, ((mkRat (385117) 1000000))⟩,
    ⟨36, true, ((mkRat (41041) 100000))⟩,
    ⟨38, true, ((mkRat (725671) 1000000))⟩,
    ⟨47, true, ((mkRat (37503) 50000))⟩,
    ⟨48, true, ((mkRat (499409) 1000000))⟩,
    ⟨67, true, ((mkRat (335567) 1000000))⟩,
    ⟨69, true, ((mkRat (62571) 200000))⟩,
    ⟨78, true, ((mkRat (225391) 500000))⟩,
    ⟨135, true, ((mkRat (197389) 500000))⟩,
    ⟨138, true, ((mkRat (465173) 1000000))⟩,
    ⟨157, true, ((mkRat (242743) 500000))⟩,
    ⟨159, true, ((mkRat (186993) 500000))⟩,
    ⟨234, true, ((mkRat (98301) 200000))⟩,
    ⟨247, true, ((mkRat (619267) 1000000))⟩,
    ⟨248, true, ((mkRat (533923) 1000000))⟩,
    ⟨347, true, ((mkRat (92473) 250000))⟩,
    ⟨348, true, ((mkRat (215959) 500000))⟩,
    ⟨358, true, ((mkRat (225913) 500000))⟩,
    ⟨368, true, ((mkRat (183719) 500000))⟩,
    ⟨457, true, ((mkRat (95243) 200000))⟩,
    ⟨458, true, ((mkRat (411453) 1000000))⟩,
    ⟨459, true, ((mkRat (48507) 125000))⟩,
    ⟨456, true, ((mkRat (102909) 1000000))⟩,
    ⟨469, true, ((mkRat (158523) 1000000))⟩,
    ⟨15, false, ((mkRat (202659) 500000))⟩,
    ⟨16, false, ((mkRat (449769) 1000000))⟩,
    ⟨135, false, ((mkRat (62193) 100000))⟩,
    ⟨468, true, ((mkRat (215523) 1000000))⟩,
    ⟨16, true, ((mkRat (123127) 500000))⟩]
theorem bittt_node_rpmpmmpmpmmmmmStage0Records_eq : bittt_node_rpmpmmpmpmmmmmStage0Records = bittt_node_rpmpmmpmpmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmmmmStage0Area0_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area1_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area2_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area3_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area4_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area5_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area6_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area7_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area8_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area9_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area10_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area11_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area12_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area13_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area14_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area15_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area16_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area17_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area18_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area19_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area20_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area21_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area22_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area23_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area24_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area25_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area26_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area27_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area28_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area29_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area30_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area31_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area32_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area33_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area34_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area35_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area36_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area37_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area38_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area39_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area40_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area41_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area42_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area43_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area44_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area45_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area46_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area47_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area48_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area49_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (588,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area50_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (600,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area51_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (612,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area52_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (624,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area53_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (636,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area54_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (648,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area55_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (660,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area56_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (672,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area57_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (684,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area58_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (696,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area59_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (708,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area60_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (720,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area61_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (732,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area62_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (744,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area63_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (756,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area64_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (768,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area65_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (780,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area66_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (792,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area67_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (804,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area68_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (816,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area69_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (828,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area70_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (840,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area71_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records (852,10) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Area_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.area.check .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 12), (672, 12), (684, 12), (696, 12), (708, 12), (720, 12), (732, 12), (744, 12), (756, 12), (768, 12), (780, 12), (792, 12), (804, 12), (816, 12), (828, 12), (840, 12), (852, 10)] bittt_node_rpmpmmpmpmmmmmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmmStage0Area0_checked, bittt_node_rpmpmmpmpmmmmmStage0Area1_checked, bittt_node_rpmpmmpmpmmmmmStage0Area2_checked, bittt_node_rpmpmmpmpmmmmmStage0Area3_checked, bittt_node_rpmpmmpmpmmmmmStage0Area4_checked, bittt_node_rpmpmmpmpmmmmmStage0Area5_checked, bittt_node_rpmpmmpmpmmmmmStage0Area6_checked, bittt_node_rpmpmmpmpmmmmmStage0Area7_checked, bittt_node_rpmpmmpmpmmmmmStage0Area8_checked, bittt_node_rpmpmmpmpmmmmmStage0Area9_checked, bittt_node_rpmpmmpmpmmmmmStage0Area10_checked, bittt_node_rpmpmmpmpmmmmmStage0Area11_checked, bittt_node_rpmpmmpmpmmmmmStage0Area12_checked, bittt_node_rpmpmmpmpmmmmmStage0Area13_checked, bittt_node_rpmpmmpmpmmmmmStage0Area14_checked, bittt_node_rpmpmmpmpmmmmmStage0Area15_checked, bittt_node_rpmpmmpmpmmmmmStage0Area16_checked, bittt_node_rpmpmmpmpmmmmmStage0Area17_checked, bittt_node_rpmpmmpmpmmmmmStage0Area18_checked, bittt_node_rpmpmmpmpmmmmmStage0Area19_checked, bittt_node_rpmpmmpmpmmmmmStage0Area20_checked, bittt_node_rpmpmmpmpmmmmmStage0Area21_checked, bittt_node_rpmpmmpmpmmmmmStage0Area22_checked, bittt_node_rpmpmmpmpmmmmmStage0Area23_checked, bittt_node_rpmpmmpmpmmmmmStage0Area24_checked, bittt_node_rpmpmmpmpmmmmmStage0Area25_checked, bittt_node_rpmpmmpmpmmmmmStage0Area26_checked, bittt_node_rpmpmmpmpmmmmmStage0Area27_checked, bittt_node_rpmpmmpmpmmmmmStage0Area28_checked, bittt_node_rpmpmmpmpmmmmmStage0Area29_checked, bittt_node_rpmpmmpmpmmmmmStage0Area30_checked, bittt_node_rpmpmmpmpmmmmmStage0Area31_checked, bittt_node_rpmpmmpmpmmmmmStage0Area32_checked, bittt_node_rpmpmmpmpmmmmmStage0Area33_checked, bittt_node_rpmpmmpmpmmmmmStage0Area34_checked, bittt_node_rpmpmmpmpmmmmmStage0Area35_checked, bittt_node_rpmpmmpmpmmmmmStage0Area36_checked, bittt_node_rpmpmmpmpmmmmmStage0Area37_checked, bittt_node_rpmpmmpmpmmmmmStage0Area38_checked, bittt_node_rpmpmmpmpmmmmmStage0Area39_checked, bittt_node_rpmpmmpmpmmmmmStage0Area40_checked, bittt_node_rpmpmmpmpmmmmmStage0Area41_checked, bittt_node_rpmpmmpmpmmmmmStage0Area42_checked, bittt_node_rpmpmmpmpmmmmmStage0Area43_checked, bittt_node_rpmpmmpmpmmmmmStage0Area44_checked, bittt_node_rpmpmmpmpmmmmmStage0Area45_checked, bittt_node_rpmpmmpmpmmmmmStage0Area46_checked, bittt_node_rpmpmmpmpmmmmmStage0Area47_checked, bittt_node_rpmpmmpmpmmmmmStage0Area48_checked, bittt_node_rpmpmmpmpmmmmmStage0Area49_checked, bittt_node_rpmpmmpmpmmmmmStage0Area50_checked, bittt_node_rpmpmmpmpmmmmmStage0Area51_checked, bittt_node_rpmpmmpmpmmmmmStage0Area52_checked, bittt_node_rpmpmmpmpmmmmmStage0Area53_checked, bittt_node_rpmpmmpmpmmmmmStage0Area54_checked, bittt_node_rpmpmmpmpmmmmmStage0Area55_checked, bittt_node_rpmpmmpmpmmmmmStage0Area56_checked, bittt_node_rpmpmmpmpmmmmmStage0Area57_checked, bittt_node_rpmpmmpmpmmmmmStage0Area58_checked, bittt_node_rpmpmmpmpmmmmmStage0Area59_checked, bittt_node_rpmpmmpmpmmmmmStage0Area60_checked, bittt_node_rpmpmmpmpmmmmmStage0Area61_checked, bittt_node_rpmpmmpmpmmmmmStage0Area62_checked, bittt_node_rpmpmmpmpmmmmmStage0Area63_checked, bittt_node_rpmpmmpmpmmmmmStage0Area64_checked, bittt_node_rpmpmmpmpmmmmmStage0Area65_checked, bittt_node_rpmpmmpmpmmmmmStage0Area66_checked, bittt_node_rpmpmmpmpmmmmmStage0Area67_checked, bittt_node_rpmpmmpmpmmmmmStage0Area68_checked, bittt_node_rpmpmmpmpmmmmmStage0Area69_checked, bittt_node_rpmpmmpmpmmmmmStage0Area70_checked, bittt_node_rpmpmmpmpmmmmmStage0Area71_checked]

theorem bittt_node_rpmpmmpmpmmmmmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Factors_checked : bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmmStage0Factors0_checked, bittt_node_rpmpmmpmpmmmmmStage0Factors1_checked, bittt_node_rpmpmmpmpmmmmmStage0Factors2_checked, bittt_node_rpmpmmpmpmmmmmStage0Factors3_checked, bittt_node_rpmpmmpmpmmmmmStage0Factors4_checked]

def bittt_node_rpmpmmpmpmmmmmStage0CutData1 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox1 : Box := [((mkRat (78671) 100000), 1), ((mkRat (385117) 1000000), (mkRat (905441) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (201649) 1000000), (mkRat (530291) 1000000)), ((mkRat (48059) 250000), (mkRat (516551) 1000000)), ((mkRat (241381) 1000000), (mkRat (71833) 125000)), ((mkRat (13391) 31250), (mkRat (376053) 500000)), ((mkRat (198967) 250000), 1), ((mkRat (61571) 125000), (mkRat (11027) 12500)), ((mkRat (71473) 125000), (mkRat (441077) 500000)), ((mkRat (778233) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (715851) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0CutData1 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData2 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox2 : Box := [((mkRat (78671) 100000), 1), ((mkRat (385117) 1000000), (mkRat (394149) 500000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (348231) 1000000)), ((mkRat (201649) 1000000), (mkRat (530291) 1000000)), ((mkRat (48059) 250000), (mkRat (516551) 1000000)), ((mkRat (241381) 1000000), (mkRat (71833) 125000)), ((mkRat (13391) 31250), (mkRat (376053) 500000)), ((mkRat (198967) 250000), 1), ((mkRat (500819) 1000000), (mkRat (11027) 12500)), ((mkRat (626923) 1000000), (mkRat (441077) 500000)), ((mkRat (778233) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (715851) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox1 bittt_node_rpmpmmpmpmmmmmStage0CutData2 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData3 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox3 : Box := [((mkRat (78671) 100000), (mkRat (970457) 1000000)), ((mkRat (385117) 1000000), (mkRat (394149) 500000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (348231) 1000000)), ((mkRat (201649) 1000000), (mkRat (515207) 1000000)), ((mkRat (48059) 250000), (mkRat (59827) 125000)), ((mkRat (203) 800), (mkRat (71833) 125000)), ((mkRat (13391) 31250), (mkRat (363447) 500000)), ((mkRat (198967) 250000), 1), ((mkRat (500819) 1000000), (mkRat (11027) 12500)), ((mkRat (626923) 1000000), (mkRat (441077) 500000)), ((mkRat (778233) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (715851) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox2 bittt_node_rpmpmmpmpmmmmmStage0CutData3 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData4 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox4 : Box := [((mkRat (78671) 100000), (mkRat (970457) 1000000)), ((mkRat (385117) 1000000), (mkRat (394149) 500000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (348231) 1000000)), ((mkRat (26827) 125000), (mkRat (515207) 1000000)), ((mkRat (193989) 1000000), (mkRat (59827) 125000)), ((mkRat (128567) 500000), (mkRat (571709) 1000000)), ((mkRat (13391) 31250), (mkRat (363447) 500000)), ((mkRat (198967) 250000), 1), ((mkRat (500819) 1000000), (mkRat (11027) 12500)), ((mkRat (626923) 1000000), (mkRat (441077) 500000)), ((mkRat (778233) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (344189) 500000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox3 bittt_node_rpmpmmpmpmmmmmStage0CutData4 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData5 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox5 : Box := [((mkRat (78671) 100000), (mkRat (970457) 1000000)), ((mkRat (385117) 1000000), (mkRat (394149) 500000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (348231) 1000000)), ((mkRat (26827) 125000), (mkRat (19549) 40000)), ((mkRat (193989) 1000000), (mkRat (233011) 500000)), ((mkRat (132889) 500000), (mkRat (110087) 200000)), ((mkRat (435127) 1000000), (mkRat (363447) 500000)), ((mkRat (198967) 250000), 1), ((mkRat (500819) 1000000), (mkRat (11027) 12500)), ((mkRat (626923) 1000000), (mkRat (441077) 500000)), ((mkRat (778233) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (344189) 500000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox4 bittt_node_rpmpmmpmpmmmmmStage0CutData5 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData6 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox6 : Box := [((mkRat (78671) 100000), (mkRat (970457) 1000000)), ((mkRat (385117) 1000000), (mkRat (394149) 500000)), ((mkRat (4719) 40000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (348231) 1000000)), ((mkRat (26827) 125000), (mkRat (19549) 40000)), ((mkRat (193989) 1000000), (mkRat (45377) 100000)), ((mkRat (132889) 500000), (mkRat (110087) 200000)), ((mkRat (468673) 1000000), (mkRat (363447) 500000)), ((mkRat (198967) 250000), 1), ((mkRat (500819) 1000000), (mkRat (11027) 12500)), ((mkRat (626923) 1000000), (mkRat (441077) 500000)), ((mkRat (49977) 62500), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (344189) 500000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox5 bittt_node_rpmpmmpmpmmmmmStage0CutData6 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData7 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox7 : Box := [((mkRat (78671) 100000), (mkRat (970457) 1000000)), ((mkRat (385117) 1000000), (mkRat (786391) 1000000)), ((mkRat (4719) 40000), (mkRat (91249) 226750)), ((mkRat (95831) 1000000), (mkRat (348231) 1000000)), ((mkRat (26827) 125000), (mkRat (19549) 40000)), ((mkRat (193989) 1000000), (mkRat (45377) 100000)), ((mkRat (132889) 500000), (mkRat (110087) 200000)), ((mkRat (468673) 1000000), (mkRat (363447) 500000)), ((mkRat (802499) 1000000), 1), ((mkRat (500819) 1000000), (mkRat (438027) 500000)), ((mkRat (626923) 1000000), (mkRat (441077) 500000)), ((mkRat (49977) 62500), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (344189) 500000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox6 bittt_node_rpmpmmpmpmmmmmStage0CutData7 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData8 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox8 : Box := [((mkRat (78671) 100000), (mkRat (956103) 1000000)), ((mkRat (391273) 1000000), (mkRat (786391) 1000000)), ((mkRat (4719) 40000), (mkRat (91249) 226750)), ((mkRat (95831) 1000000), (mkRat (348231) 1000000)), ((mkRat (26827) 125000), (mkRat (19549) 40000)), ((mkRat (193989) 1000000), (mkRat (45377) 100000)), ((mkRat (132889) 500000), (mkRat (110087) 200000)), ((mkRat (468673) 1000000), (mkRat (363447) 500000)), ((mkRat (802499) 1000000), 1), ((mkRat (527071) 1000000), (mkRat (438027) 500000)), ((mkRat (314877) 500000), (mkRat (438661) 500000)), ((mkRat (49977) 62500), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (344189) 500000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox7 bittt_node_rpmpmmpmpmmmmmStage0CutData8 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData9 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox9 : Box := [((mkRat (791043) 1000000), (mkRat (956103) 1000000)), ((mkRat (391273) 1000000), (mkRat (786391) 1000000)), ((mkRat (4719) 40000), (mkRat (91249) 226750)), ((mkRat (95831) 1000000), (mkRat (348231) 1000000)), ((mkRat (26827) 125000), (mkRat (19549) 40000)), ((mkRat (193989) 1000000), (mkRat (45377) 100000)), ((mkRat (132889) 500000), (mkRat (110087) 200000)), ((mkRat (468673) 1000000), (mkRat (90527) 125000)), ((mkRat (802499) 1000000), 1), ((mkRat (527071) 1000000), (mkRat (438027) 500000)), ((mkRat (314877) 500000), (mkRat (438661) 500000)), ((mkRat (49977) 62500), 1), ((mkRat (90393) 125000), (mkRat (438661) 500000)), ((mkRat (68101) 200000), (mkRat (685323) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox8 bittt_node_rpmpmmpmpmmmmmStage0CutData9 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData10 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox10 : Box := [((mkRat (791043) 1000000), (mkRat (956103) 1000000)), ((mkRat (391273) 1000000), (mkRat (786391) 1000000)), ((mkRat (4719) 40000), (mkRat (91249) 226750)), ((mkRat (95831) 1000000), (mkRat (348231) 1000000)), ((mkRat (222803) 1000000), (mkRat (19549) 40000)), ((mkRat (206117) 1000000), (mkRat (45377) 100000)), ((mkRat (17047) 62500), (mkRat (110087) 200000)), ((mkRat (468673) 1000000), (mkRat (715947) 1000000)), ((mkRat (802499) 1000000), 1), ((mkRat (527071) 1000000), (mkRat (438027) 500000)), ((mkRat (314877) 500000), (mkRat (438661) 500000)), ((mkRat (49977) 62500), 1), ((mkRat (725863) 1000000), (mkRat (438661) 500000)), ((mkRat (68101) 200000), (mkRat (685323) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox9 bittt_node_rpmpmmpmpmmmmmStage0CutData10 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData11 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox11 : Box := [((mkRat (791043) 1000000), (mkRat (956103) 1000000)), ((mkRat (391273) 1000000), (mkRat (786391) 1000000)), ((mkRat (4719) 40000), (mkRat (91249) 226750)), ((mkRat (95831) 1000000), (mkRat (348231) 1000000)), ((mkRat (222803) 1000000), (mkRat (475481) 1000000)), ((mkRat (206117) 1000000), (mkRat (90463) 200000)), ((mkRat (17047) 62500), (mkRat (267319) 500000)), ((mkRat (468673) 1000000), (mkRat (715947) 1000000)), ((mkRat (802499) 1000000), 1), ((mkRat (527071) 1000000), (mkRat (438027) 500000)), ((mkRat (314877) 500000), (mkRat (438661) 500000)), ((mkRat (49977) 62500), 1), ((mkRat (72663) 100000), (mkRat (438661) 500000)), ((mkRat (68101) 200000), (mkRat (685323) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox10 bittt_node_rpmpmmpmpmmmmmStage0CutData11 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData12 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox12 : Box := [((mkRat (791043) 1000000), (mkRat (956103) 1000000)), ((mkRat (391273) 1000000), (mkRat (786391) 1000000)), ((mkRat (118261) 1000000), (mkRat (400551) 1000000)), ((mkRat (95831) 1000000), (mkRat (348231) 1000000)), ((mkRat (222803) 1000000), (mkRat (475481) 1000000)), ((mkRat (206117) 1000000), (mkRat (109491) 250000)), ((mkRat (17047) 62500), (mkRat (267319) 500000)), ((mkRat (239663) 500000), (mkRat (715947) 1000000)), ((mkRat (802499) 1000000), 1), ((mkRat (527071) 1000000), (mkRat (438027) 500000)), ((mkRat (314877) 500000), (mkRat (438661) 500000)), ((mkRat (400073) 500000), 1), ((mkRat (72663) 100000), (mkRat (438661) 500000)), ((mkRat (68101) 200000), (mkRat (685323) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox11 bittt_node_rpmpmmpmpmmmmmStage0CutData12 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData13 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox13 : Box := [((mkRat (791043) 1000000), (mkRat (956103) 1000000)), ((mkRat (391273) 1000000), (mkRat (195819) 250000)), ((mkRat (118261) 1000000), (mkRat (400551) 1000000)), ((mkRat (97269) 1000000), (mkRat (343399) 1000000)), ((mkRat (222803) 1000000), (mkRat (475481) 1000000)), ((mkRat (206117) 1000000), (mkRat (109491) 250000)), ((mkRat (17047) 62500), (mkRat (267319) 500000)), ((mkRat (239663) 500000), (mkRat (715947) 1000000)), ((mkRat (814547) 1000000), 1), ((mkRat (527071) 1000000), (mkRat (218029) 250000)), ((mkRat (314877) 500000), (mkRat (438661) 500000)), ((mkRat (400073) 500000), 1), ((mkRat (72663) 100000), (mkRat (438661) 500000)), ((mkRat (68101) 200000), (mkRat (685323) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox12 bittt_node_rpmpmmpmpmmmmmStage0CutData13 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData14 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox14 : Box := [((mkRat (791043) 1000000), (mkRat (477149) 500000)), ((mkRat (102121) 250000), (mkRat (195819) 250000)), ((mkRat (118261) 1000000), (mkRat (400551) 1000000)), ((mkRat (97269) 1000000), (mkRat (343399) 1000000)), ((mkRat (222803) 1000000), (mkRat (475481) 1000000)), ((mkRat (206117) 1000000), (mkRat (109491) 250000)), ((mkRat (17047) 62500), (mkRat (267319) 500000)), ((mkRat (239663) 500000), (mkRat (715947) 1000000)), ((mkRat (814547) 1000000), 1), ((mkRat (66001) 125000), (mkRat (218029) 250000)), ((mkRat (78899) 125000), (mkRat (175327) 200000)), ((mkRat (400073) 500000), 1), ((mkRat (72663) 100000), (mkRat (438661) 500000)), ((mkRat (68101) 200000), (mkRat (685323) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox13 bittt_node_rpmpmmpmpmmmmmStage0CutData14 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData15 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox15 : Box := [((mkRat (791663) 1000000), (mkRat (477149) 500000)), ((mkRat (102121) 250000), (mkRat (195819) 250000)), ((mkRat (118261) 1000000), (mkRat (400551) 1000000)), ((mkRat (97269) 1000000), (mkRat (343399) 1000000)), ((mkRat (222803) 1000000), (mkRat (475481) 1000000)), ((mkRat (206117) 1000000), (mkRat (109491) 250000)), ((mkRat (17047) 62500), (mkRat (267319) 500000)), ((mkRat (239663) 500000), (mkRat (715947) 1000000)), ((mkRat (814547) 1000000), 1), ((mkRat (66001) 125000), (mkRat (218029) 250000)), ((mkRat (78899) 125000), (mkRat (175327) 200000)), ((mkRat (400073) 500000), 1), ((mkRat (181809) 250000), (mkRat (175327) 200000)), ((mkRat (170889) 500000), (mkRat (136893) 200000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox14 bittt_node_rpmpmmpmpmmmmmStage0CutData15 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData16 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmpmpmmmmmStage0CutBox16 : Box := [((mkRat (791663) 1000000), (mkRat (477149) 500000)), ((mkRat (102121) 250000), (mkRat (195819) 250000)), ((mkRat (118261) 1000000), (mkRat (400551) 1000000)), ((mkRat (97269) 1000000), (mkRat (343399) 1000000)), ((mkRat (112977) 500000), (mkRat (9493) 20000)), ((mkRat (210641) 1000000), (mkRat (109491) 250000)), ((mkRat (280439) 1000000), (mkRat (267319) 500000)), ((mkRat (239663) 500000), (mkRat (710263) 1000000)), ((mkRat (814547) 1000000), 1), ((mkRat (66001) 125000), (mkRat (218029) 250000)), ((mkRat (78899) 125000), (mkRat (175327) 200000)), ((mkRat (400073) 500000), 1), ((mkRat (181809) 250000), (mkRat (175327) 200000)), ((mkRat (170889) 500000), (mkRat (136893) 200000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox15 bittt_node_rpmpmmpmpmmmmmStage0CutData16 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmStage0CutData17 : List Cut := (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates.drop 80).take 4
def bittt_node_rpmpmmpmpmmmmmStage0CutBox17 : Box := [((mkRat (791663) 1000000), (mkRat (477149) 500000)), ((mkRat (102121) 250000), (mkRat (195819) 250000)), ((mkRat (118261) 1000000), (mkRat (99899) 250000)), ((mkRat (97269) 1000000), (mkRat (343399) 1000000)), ((mkRat (112977) 500000), (mkRat (9493) 20000)), ((mkRat (210641) 1000000), (mkRat (434399) 1000000)), ((mkRat (280439) 1000000), (mkRat (133191) 250000)), ((mkRat (483641) 1000000), (mkRat (710263) 1000000)), ((mkRat (814547) 1000000), 1), ((mkRat (66001) 125000), (mkRat (218029) 250000)), ((mkRat (78899) 125000), (mkRat (175327) 200000)), ((mkRat (400073) 500000), 1), ((mkRat (181809) 250000), (mkRat (175327) 200000)), ((mkRat (170889) 500000), (mkRat (136893) 200000))]
theorem bittt_node_rpmpmmpmpmmmmmStage0Cut17_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0CutBox16 bittt_node_rpmpmmpmpmmmmmStage0CutData17 = some bittt_node_rpmpmmpmpmmmmmStage0CutBox17 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates = some bittt_node_rpmpmmpmpmmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmmmmmStage0CutData1 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData2 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData3 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData4 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData5 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData6 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData7 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData8 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData9 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData10 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData11 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData12 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData13 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData14 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData15 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData16 ++ (bittt_node_rpmpmmpmpmmmmmStage0CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpmmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmmmmmStage0CutBox17 = bittt_node_rpmpmmpmpmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0Input updates = some bittt_node_rpmpmmpmpmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmmStage0Cut16_checked (bittt_node_rpmpmmpmpmmmmmStage0Cut17_checked))))))))))))))))))

theorem bittt_node_rpmpmmpmpmmmmmStage0Coordinate_checked :
    bittt_node_rpmpmmpmpmmmmmStage0.coordinate.check .bittt bittt_node_rpmpmmpmpmmmmmStage0Input bittt_node_rpmpmmpmpmmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmmmmmStage0Factors_checked bittt_node_rpmpmmpmpmmmmmStage0Cuts_checked

theorem bittt_node_rpmpmmpmpmmmmmStage0_checked : bittt_node_rpmpmmpmpmmmmmStage0.check .bittt bittt_node_rpmpmmpmpmmmmmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmmmmmStage0Signs_checked bittt_node_rpmpmmpmpmmmmmStage0Area_checked (bittt_node_rpmpmmpmpmmmmmStage0Records_eq ▸ bittt_node_rpmpmmpmpmmmmmStage0Coordinate_checked)

def bittt_node_rpmpmmpmpmmmmmEndInput : Box := [((mkRat (791663) 1000000), (mkRat (477149) 500000)), ((mkRat (102121) 250000), (mkRat (195819) 250000)), ((mkRat (118261) 1000000), (mkRat (99899) 250000)), ((mkRat (97269) 1000000), (mkRat (343399) 1000000)), ((mkRat (112977) 500000), (mkRat (9493) 20000)), ((mkRat (210641) 1000000), (mkRat (434399) 1000000)), ((mkRat (280439) 1000000), (mkRat (133191) 250000)), ((mkRat (483641) 1000000), (mkRat (710263) 1000000)), ((mkRat (814547) 1000000), 1), ((mkRat (66001) 125000), (mkRat (218029) 250000)), ((mkRat (78899) 125000), (mkRat (175327) 200000)), ((mkRat (400073) 500000), 1), ((mkRat (181809) 250000), (mkRat (175327) 200000)), ((mkRat (170889) 500000), (mkRat (136893) 200000))]

def bittt_node_rpmpmmpmpmmmmmEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpmpmmmmmEndSignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmmmEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmmmEndFacts1 : List SFact := bittt_node_rpmpmmpmpmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmmEndFacts0
theorem bittt_node_rpmpmmpmpmmmmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts0 bittt_node_rpmpmmpmpmmmmmEndSignData1 = some bittt_node_rpmpmmpmpmmmmmEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmEndSignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmmmEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmmmEndFacts2 : List SFact := bittt_node_rpmpmmpmpmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmmEndFacts1
theorem bittt_node_rpmpmmpmpmmmmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts1 bittt_node_rpmpmmpmpmmmmmEndSignData2 = some bittt_node_rpmpmmpmpmmmmmEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmEndSignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmmmEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmmmEndFacts3 : List SFact := bittt_node_rpmpmmpmpmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmmEndFacts2
theorem bittt_node_rpmpmmpmpmmmmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts2 bittt_node_rpmpmmpmpmmmmmEndSignData3 = some bittt_node_rpmpmmpmpmmmmmEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmEndSignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmmmEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmmmEndFacts4 : List SFact := bittt_node_rpmpmmpmpmmmmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmmEndFacts3
theorem bittt_node_rpmpmmpmpmmmmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts3 bittt_node_rpmpmmpmpmmmmmEndSignData4 = some bittt_node_rpmpmmpmpmmmmmEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmEndSignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmmmEnd.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmmmEndFacts5 : List SFact := bittt_node_rpmpmmpmpmmmmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmmEndFacts4
theorem bittt_node_rpmpmmpmpmmmmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts4 bittt_node_rpmpmmpmpmmmmmEndSignData5 = some bittt_node_rpmpmmpmpmmmmmEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmmEndSignData6 : List SignStep := (bittt_node_rpmpmmpmpmmmmmEnd.signs.drop 40).take 3
def bittt_node_rpmpmmpmpmmmmmEndFacts6 : List SFact := bittt_node_rpmpmmpmpmmmmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmmEndFacts5
theorem bittt_node_rpmpmmpmpmmmmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts5 bittt_node_rpmpmmpmpmmmmmEndSignData6 = some bittt_node_rpmpmmpmpmmmmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts0 bittt_node_rpmpmmpmpmmmmmEnd.signs = some bittt_node_rpmpmmpmpmmmmmEndFacts6 := by
  let chunks := bittt_node_rpmpmmpmpmmmmmEndSignData1 ++ (bittt_node_rpmpmmpmpmmmmmEndSignData2 ++ (bittt_node_rpmpmmpmpmmmmmEndSignData3 ++ (bittt_node_rpmpmmpmpmmmmmEndSignData4 ++ (bittt_node_rpmpmmpmpmmmmmEndSignData5 ++ (bittt_node_rpmpmmpmpmmmmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts0 steps = some bittt_node_rpmpmmpmpmmmmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmmmEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmmEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmmEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmmEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmmEndSigns5_checked (bittt_node_rpmpmmpmpmmmmmEndSigns6_checked))))))

theorem bittt_node_rpmpmmpmpmmmmmEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndSeeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndSeeds8_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndSeeds9_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmEnd.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndSeeds10_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmmEnd.area.seeds (80,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndSeeds_checked : bittt_node_rpmpmmpmpmmmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmmEndSeeds0_checked, bittt_node_rpmpmmpmpmmmmmEndSeeds1_checked, bittt_node_rpmpmmpmpmmmmmEndSeeds2_checked, bittt_node_rpmpmmpmpmmmmmEndSeeds3_checked, bittt_node_rpmpmmpmpmmmmmEndSeeds4_checked, bittt_node_rpmpmmpmpmmmmmEndSeeds5_checked, bittt_node_rpmpmmpmpmmmmmEndSeeds6_checked, bittt_node_rpmpmmpmpmmmmmEndSeeds7_checked, bittt_node_rpmpmmpmpmmmmmEndSeeds8_checked, bittt_node_rpmpmmpmpmmmmmEndSeeds9_checked, bittt_node_rpmpmmpmpmmmmmEndSeeds10_checked]

def bittt_node_rpmpmmpmpmmmmmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (791663) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (89439710751) 500000000000))⟩,
    ⟨16, true, ((mkRat (222013180057) 1000000000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (62461419037) 125000000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (102121) 250000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨27, true, ((mkRat (6740088121) 31250000000))⟩,
    ⟨28, true, ((mkRat (40855854833) 125000000000))⟩,
    ⟨29, true, ((mkRat (17451355569) 125000000000))⟩,
    ⟨34, true, ((mkRat (215694783299) 250000000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (11149214793) 100000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (438332087881) 1000000000000))⟩,
    ⟨128, true, ((mkRat (30100106329) 62500000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨158, true, ((mkRat (279) 1000))⟩,
    ⟨159, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (33610602929) 250000000000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (93434840031) 125000000000))⟩,
    ⟨13, false, ((mkRat (477149) 500000))⟩,
    ⟨17, false, ((mkRat (477149) 500000))⟩,
    ⟨18, false, ((mkRat (83657102723) 100000000000))⟩,
    ⟨19, false, ((mkRat (83657102723) 100000000000))⟩,
    ⟨26, false, ((mkRat (139082990397) 250000000000))⟩,
    ⟨34, false, ((mkRat (988496870791) 1000000000000))⟩,
    ⟨38, false, ((mkRat (115669325361) 125000000000))⟩,
    ⟨47, false, ((mkRat (118580148731) 125000000000))⟩,
    ⟨48, false, ((mkRat (399402799363) 500000000000))⟩,
    ⟨49, false, ((mkRat (421695297859) 500000000000))⟩,
    ⟨78, false, ((mkRat (10417587101) 15625000000))⟩,
    ⟨123, false, ((mkRat (90963888529) 125000000000))⟩,
    ⟨234, false, ((mkRat (35793813457) 50000000000))⟩,
    ⟨236, false, ((mkRat (460252147) 976562500))⟩,
    ⟨238, false, ((mkRat (141294582303) 250000000000))⟩,
    ⟨247, false, ((mkRat (43146579047) 50000000000))⟩,
    ⟨248, false, ((mkRat (389683) 500000))⟩,
    ⟨348, false, ((mkRat (343598698737) 500000000000))⟩,
    ⟨357, false, ((mkRat (58351844733) 100000000000))⟩,
    ⟨458, false, ((mkRat (307599783197) 500000000000))⟩,
    ⟨12, true, ((mkRat (364879) 1000000))⟩,
    ⟨39, false, ((mkRat (110671) 200000))⟩,
    ⟨123, true, ((mkRat (160221) 500000))⟩,
    ⟨234, true, ((mkRat (160221) 500000))⟩,
    ⟨36, true, ((mkRat (296359) 1000000))⟩,
    ⟨35, true, ((mkRat (135721) 1000000))⟩,
    ⟨39, true, ((mkRat (105341) 500000))⟩,
    ⟨134, true, ((mkRat (13293) 100000))⟩,
    ⟨178, true, ((mkRat (23847) 250000))⟩,
    ⟨139, true, ((mkRat (49879) 500000))⟩,
    ⟨489, true, ((mkRat (163527) 1000000))⟩,
    ⟨258, true, ((mkRat (40829) 250000))⟩,
    ⟨126, true, ((mkRat (121971) 1000000))⟩,
    ⟨346, true, ((mkRat (66843) 500000))⟩,
    ⟨236, true, ((mkRat (86571) 500000))⟩,
    ⟨48, true, ((mkRat (36611) 125000))⟩,
    ⟨356, true, ((mkRat (32211) 250000))⟩,
    ⟨126, true, ((mkRat (32201) 250000))⟩,
    ⟨346, true, ((mkRat (18113) 125000))⟩,
    ⟨567, true, ((mkRat (52637) 500000))⟩,
    ⟨578, true, ((mkRat (149169) 1000000))⟩,
    ⟨46, true, ((mkRat (10217) 50000))⟩,
    ⟨467, true, ((mkRat (166237) 1000000))⟩,
    ⟨469, true, ((mkRat (127857) 1000000))⟩,
    ⟨167, true, ((mkRat (38551) 250000))⟩,
    ⟨168, true, ((mkRat (155511) 1000000))⟩,
    ⟨169, true, ((mkRat (53001) 500000))⟩,
    ⟨479, true, ((mkRat (10471) 62500))⟩,
    ⟨468, true, ((mkRat (30583) 250000))⟩,
    ⟨156, true, ((mkRat (99109) 1000000))⟩,
    ⟨589, true, ((mkRat (139561) 1000000))⟩,
    ⟨268, true, ((mkRat (3139) 20000))⟩,
    ⟨689, true, ((mkRat (4303) 40000))⟩,
    ⟨269, true, ((mkRat (140903) 1000000))⟩,
    ⟨69, false, ((mkRat (127139) 250000))⟩,
    ⟨28, true, ((mkRat (87329) 250000))⟩,
    ⟨36, false, ((mkRat (639253) 1000000))⟩,
    ⟨36, true, ((mkRat (71513) 200000))⟩,
    ⟨37, true, ((mkRat (198341) 500000))⟩,
    ⟨48, true, ((mkRat (52459) 125000))⟩,
    ⟨67, true, ((mkRat (145637) 500000))⟩,
    ⟨78, true, ((mkRat (335169) 1000000))⟩,
    ⟨89, true, ((mkRat (325561) 1000000))⟩,
    ⟨157, true, ((mkRat (358587) 1000000))⟩,
    ⟨158, true, ((mkRat (17381) 50000))⟩,
    ⟨234, true, ((mkRat (205523) 500000))⟩,
    ⟨249, true, ((mkRat (2261) 6250))⟩,
    ⟨347, true, ((mkRat (5524) 15625))⟩,
    ⟨348, true, ((mkRat (349527) 1000000))⟩,
    ⟨368, true, ((mkRat (11743) 40000))⟩,
    ⟨457, true, ((mkRat (364511) 1000000))⟩,
    ⟨458, true, ((mkRat (77083) 250000))⟩,
    ⟨459, true, ((mkRat (313857) 1000000))⟩,
    ⟨29, true, ((mkRat (70151) 500000))⟩,
    ⟨456, true, ((mkRat (26713) 250000))⟩,
    ⟨467, true, ((mkRat (106091) 500000))⟩,
    ⟨468, true, ((mkRat (36903) 200000))⟩,
    ⟨469, true, ((mkRat (151569) 1000000))⟩,
    ⟨35, true, ((mkRat (151507) 1000000))⟩,
    ⟨359, true, ((mkRat (3521) 31250))⟩,
    ⟨45, true, ((mkRat (43487) 250000))⟩,
    ⟨145, true, ((mkRat (98809) 1000000))⟩,
    ⟨39, false, ((mkRat (253397) 500000))⟩,
    ⟨149, true, ((mkRat (13381) 125000))⟩,
    ⟨249, false, ((mkRat (39853) 62500))⟩,
    ⟨489, true, ((mkRat (165149) 1000000))⟩,
    ⟨35, true, ((mkRat (3933) 25000))⟩,
    ⟨578, true, ((mkRat (2289) 12500))⟩,
    ⟨236, true, ((mkRat (49553) 250000))⟩,
    ⟨269, true, ((mkRat (144887) 1000000))⟩,
    ⟨358, false, ((mkRat (81779) 125000))⟩,
    ⟨457, false, ((mkRat (335511) 500000))⟩,
    ⟨156, true, ((mkRat (124553) 1000000))⟩,
    ⟨16, true, ((mkRat (1533) 6250))⟩,
    ⟨29, true, ((mkRat (170383) 1000000))⟩,
    ⟨49, false, ((mkRat (16581) 20000))⟩,
    ⟨489, true, ((mkRat (168203) 1000000))⟩,
    ⟨368, false, ((mkRat (552537) 1000000))⟩,
    ⟨268, true, ((mkRat (82501) 500000))⟩,
    ⟨36, false, ((mkRat (308009) 500000))⟩,
    ⟨47, true, ((mkRat (176949) 250000))⟩,
    ⟨48, true, ((mkRat (96371) 200000))⟩,
    ⟨46, false, ((mkRat (398481) 1000000))⟩,
    ⟨69, false, ((mkRat (473141) 1000000))⟩,
    ⟨78, true, ((mkRat (2307) 6250))⟩,
    ⟨234, true, ((mkRat (109029) 250000))⟩,
    ⟨248, true, ((mkRat (442517) 1000000))⟩,
    ⟨345, true, ((mkRat (1903) 5000))⟩,
    ⟨348, true, ((mkRat (354203) 1000000))⟩,
    ⟨458, true, ((mkRat (384367) 1000000))⟩,
    ⟨459, true, ((mkRat (351421) 1000000))⟩,
    ⟨15, true, ((mkRat (184623) 1000000))⟩,
    ⟨27, true, ((mkRat (115257) 500000))⟩,
    ⟨45, true, ((mkRat (91219) 500000))⟩,
    ⟨35, true, ((mkRat (16087) 100000))⟩,
    ⟨124, true, ((mkRat (117039) 1000000))⟩,
    ⟨134, true, ((mkRat (28337) 200000))⟩,
    ⟨147, true, ((mkRat (93231) 1000000))⟩,
    ⟨567, true, ((mkRat (15953) 125000))⟩,
    ⟨569, true, ((mkRat (110187) 1000000))⟩,
    ⟨489, true, ((mkRat (23387) 125000))⟩,
    ⟨245, true, ((mkRat (709) 6250))⟩,
    ⟨258, true, ((mkRat (187821) 1000000))⟩,
    ⟨346, true, ((mkRat (150881) 1000000))⟩,
    ⟨236, true, ((mkRat (104729) 500000))⟩,
    ⟨356, true, ((mkRat (154709) 1000000))⟩,
    ⟨46, true, ((mkRat (207697) 1000000))⟩,
    ⟨168, true, ((mkRat (49629) 250000))⟩,
    ⟨268, true, ((mkRat (194321) 1000000))⟩,
    ⟨578, true, ((mkRat (208707) 1000000))⟩,
    ⟨479, true, ((mkRat (176481) 1000000))⟩,
    ⟨589, true, ((mkRat (38619) 200000))⟩,
    ⟨269, true, ((mkRat (175783) 1000000))⟩,
    ⟨12, true, ((mkRat (370623) 1000000))⟩,
    ⟨28, true, ((mkRat (373821) 1000000))⟩,
    ⟨36, true, ((mkRat (408579) 1000000))⟩,
    ⟨47, true, ((mkRat (711153) 1000000))⟩,
    ⟨48, true, ((mkRat (121303) 250000))⟩,
    ⟨67, true, ((mkRat (39203) 125000))⟩,
    ⟨69, true, ((mkRat (296187) 1000000))⟩,
    ⟨78, true, ((mkRat (394707) 1000000))⟩,
    ⟨89, true, ((mkRat (75819) 200000))⟩,
    ⟨158, true, ((mkRat (416069) 1000000))⟩,
    ⟨234, true, ((mkRat (453339) 1000000))⟩,
    ⟨249, true, ((mkRat (6568) 15625))⟩,
    ⟨347, true, ((mkRat (362481) 1000000))⟩,
    ⟨348, true, ((mkRat (46637) 125000))⟩,
    ⟨457, true, ((mkRat (223329) 500000))⟩,
    ⟨459, true, ((mkRat (11519) 31250))⟩,
    ⟨456, true, ((mkRat (10727) 100000))⟩,
    ⟨467, true, ((mkRat (111327) 500000))⟩,
    ⟨468, true, ((mkRat (101607) 500000))⟩,
    ⟨469, true, ((mkRat (9849) 62500))⟩,
    ⟨45, true, ((mkRat (46123) 250000))⟩,
    ⟨145, true, ((mkRat (100349) 1000000))⟩,
    ⟨39, false, ((mkRat (22663) 50000))⟩,
    ⟨149, true, ((mkRat (22589) 200000))⟩,
    ⟨249, false, ((mkRat (25359) 40000))⟩,
    ⟨489, true, ((mkRat (201613) 1000000))⟩,
    ⟨35, true, ((mkRat (161729) 1000000))⟩,
    ⟨578, true, ((mkRat (227143) 1000000))⟩,
    ⟨46, false, ((mkRat (375279) 1000000))⟩,
    ⟨67, false, ((mkRat (50737) 100000))⟩,
    ⟨236, true, ((mkRat (110867) 500000))⟩,
    ⟨269, true, ((mkRat (182561) 1000000))⟩,
    ⟨689, true, ((mkRat (28817) 200000))⟩,
    ⟨25, true, ((mkRat (5837) 62500))⟩,
    ⟨156, true, ((mkRat (133383) 1000000))⟩,
    ⟨16, true, ((mkRat (25017) 100000))⟩,
    ⟨67, false, ((mkRat (502743) 1000000))⟩,
    ⟨29, true, ((mkRat (173699) 1000000))⟩,
    ⟨89, false, ((mkRat (598201) 1000000))⟩,
    ⟨368, false, ((mkRat (551537) 1000000))⟩,
    ⟨679, true, ((mkRat (105619) 1000000))⟩,
    ⟨36, false, ((mkRat (76391) 125000))⟩,
    ⟨18, true, ((mkRat (270843) 500000))⟩,
    ⟨26, true, ((mkRat (8731) 31250))⟩,
    ⟨28, true, ((mkRat (374213) 1000000))⟩,
    ⟨47, true, ((mkRat (29759) 40000))⟩,
    ⟨78, true, ((mkRat (413143) 1000000))⟩,
    ⟨135, true, ((mkRat (95273) 250000))⟩,
    ⟨234, true, ((mkRat (93123) 200000))⟩,
    ⟨248, true, ((mkRat (98107) 200000))⟩,
    ⟨345, true, ((mkRat (20643) 50000))⟩,
    ⟨348, true, ((mkRat (387613) 1000000))⟩,
    ⟨367, true, ((mkRat (291619) 1000000))⟩,
    ⟨458, true, ((mkRat (100871) 250000))⟩,
    ⟨459, true, ((mkRat (375041) 1000000))⟩,
    ⟨15, true, ((mkRat (192107) 1000000))⟩,
    ⟨27, true, ((mkRat (116959) 500000))⟩,
    ⟨25, true, ((mkRat (47477) 500000))⟩,
    ⟨45, true, ((mkRat (9313) 50000))⟩,
    ⟨35, true, ((mkRat (40617) 250000))⟩,
    ⟨124, true, ((mkRat (4971) 40000))⟩,
    ⟨134, true, ((mkRat (5823) 40000))⟩,
    ⟨147, true, ((mkRat (97443) 1000000))⟩,
    ⟨567, true, ((mkRat (144823) 1000000))⟩,
    ⟨569, true, ((mkRat (61857) 500000))⟩,
    ⟨139, true, ((mkRat (13319) 125000))⟩,
    ⟨489, true, ((mkRat (220177) 1000000))⟩,
    ⟨245, true, ((mkRat (57509) 500000))⟩,
    ⟨258, true, ((mkRat (39867) 200000))⟩,
    ⟨346, true, ((mkRat (159003) 1000000))⟩,
    ⟨236, true, ((mkRat (232029) 1000000))⟩,
    ⟨589, true, ((mkRat (112237) 500000))⟩,
    ⟨356, true, ((mkRat (32671) 200000))⟩,
    ⟨46, true, ((mkRat (209267) 1000000))⟩,
    ⟨167, true, ((mkRat (49763) 250000))⟩,
    ⟨268, true, ((mkRat (42711) 200000))⟩,
    ⟨269, true, ((mkRat (193739) 1000000))⟩,
    ⟨578, true, ((mkRat (389) 1600))⟩,
    ⟨479, true, ((mkRat (7339) 40000))⟩,
    ⟨267, true, ((mkRat (289183) 1000000))⟩,
    ⟨189, true, ((mkRat (15057) 62500))⟩,
    ⟨12, true, ((mkRat (380061) 1000000))⟩,
    ⟨26, true, ((mkRat (140477) 500000))⟩,
    ⟨28, true, ((mkRat (387289) 1000000))⟩,
    ⟨36, true, ((mkRat (418823) 1000000))⟩,
    ⟨47, true, ((mkRat (149109) 200000))⟩,
    ⟨48, true, ((mkRat (505481) 1000000))⟩,
    ⟨67, true, ((mkRat (330823) 1000000))⟩,
    ⟨69, true, ((mkRat (154857) 500000))⟩,
    ⟨78, true, ((mkRat (3433) 8000))⟩,
    ⟨89, true, ((mkRat (205237) 500000))⟩,
    ⟨138, true, ((mkRat (27529) 62500))⟩,
    ⟨157, true, ((mkRat (238629) 500000))⟩,
    ⟨234, true, ((mkRat (7563) 15625))⟩,
    ⟨249, true, ((mkRat (444323) 1000000))⟩,
    ⟨345, true, ((mkRat (107407) 250000))⟩,
    ⟨347, true, ((mkRat (14779) 40000))⟩,
    ⟨348, true, ((mkRat (406177) 1000000))⟩,
    ⟨358, true, ((mkRat (215073) 500000))⟩,
    ⟨457, true, ((mkRat (474747) 1000000))⟩,
    ⟨459, true, ((mkRat (48571) 125000))⟩,
    ⟨456, true, ((mkRat (21493) 200000))⟩,
    ⟨467, true, ((mkRat (57979) 250000))⟩,
    ⟨469, true, ((mkRat (160323) 1000000))⟩,
    ⟨45, true, ((mkRat (186929) 1000000))⟩,
    ⟨145, true, ((mkRat (101) 1000))⟩,
    ⟨39, false, ((mkRat (421881) 1000000))⟩,
    ⟨149, true, ((mkRat (116321) 1000000))⟩,
    ⟨249, false, ((mkRat (315911) 500000))⟩,
    ⟨489, true, ((mkRat (3609) 15625))⟩,
    ⟨35, true, ((mkRat (40687) 250000))⟩,
    ⟨457, false, ((mkRat (668713) 1000000))⟩,
    ⟨578, true, ((mkRat (125269) 500000))⟩,
    ⟨46, false, ((mkRat (359013) 1000000))⟩,
    ⟨67, false, ((mkRat (502263) 1000000))⟩,
    ⟨236, true, ((mkRat (5977) 25000))⟩,
    ⟨269, true, ((mkRat (199579) 1000000))⟩,
    ⟨689, true, ((mkRat (33133) 200000))⟩,
    ⟨25, true, ((mkRat (47667) 500000))⟩,
    ⟨135, false, ((mkRat (286267) 500000))⟩,
    ⟨345, false, ((mkRat (603537) 1000000))⟩,
    ⟨468, true, ((mkRat (108197) 500000))⟩,
    ⟨156, true, ((mkRat (137093) 1000000))⟩,
    ⟨16, true, ((mkRat (7947) 31250))⟩,
    ⟨67, false, ((mkRat (30953) 62500))⟩,
    ⟨29, true, ((mkRat (175521) 1000000))⟩,
    ⟨359, true, ((mkRat (23271) 200000))⟩,
    ⟨89, false, ((mkRat (597607) 1000000))⟩,
    ⟨368, false, ((mkRat (34399) 62500))⟩,
    ⟨36, false, ((mkRat (303497) 500000))⟩,
    ⟨17, true, ((mkRat (784179) 1000000))⟩,
    ⟨26, true, ((mkRat (140667) 500000))⟩,
    ⟨38, true, ((mkRat (178539) 250000))⟩,
    ⟨47, true, ((mkRat (386003) 500000))⟩,
    ⟨78, true, ((mkRat (218269) 500000))⟩,
    ⟨135, true, ((mkRat (49181) 125000))⟩,
    ⟨234, true, ((mkRat (491083) 1000000))⟩,
    ⟨248, true, ((mkRat (522949) 1000000))⟩,
    ⟨345, true, ((mkRat (429823) 1000000))⟩,
    ⟨348, true, ((mkRat (26061) 62500))⟩,
    ⟨357, true, ((mkRat (60471) 200000))⟩,
    ⟨358, true, ((mkRat (433829) 1000000))⟩,
    ⟨457, true, ((mkRat (121051) 250000))⟩,
    ⟨458, true, ((mkRat (416859) 1000000))⟩,
    ⟨459, true, ((mkRat (195751) 500000))⟩,
    ⟨15, true, ((mkRat (195011) 1000000))⟩,
    ⟨27, true, ((mkRat (47311) 200000))⟩,
    ⟨25, true, ((mkRat (97251) 1000000))⟩,
    ⟨45, true, ((mkRat (94149) 500000))⟩,
    ⟨35, true, ((mkRat (4083) 25000))⟩,
    ⟨39, true, ((mkRat (21341) 100000))⟩,
    ⟨359, true, ((mkRat (1461) 12500))⟩,
    ⟨124, true, ((mkRat (64953) 500000))⟩,
    ⟨134, true, ((mkRat (148993) 1000000))⟩,
    ⟨147, true, ((mkRat (100707) 1000000))⟩,
    ⟨567, true, ((mkRat (159103) 1000000))⟩,
    ⟨569, true, ((mkRat (67119) 500000))⟩,
    ⟨489, true, ((mkRat (243471) 1000000))⟩,
    ⟨245, true, ((mkRat (29039) 250000))⟩,
    ⟨258, true, ((mkRat (209539) 1000000))⟩,
    ⟨346, true, ((mkRat (165543) 1000000))⟩,
    ⟨138, true, ((mkRat (452137) 1000000))⟩,
    ⟨236, true, ((mkRat (10057) 40000))⟩,
    ⟨589, true, ((mkRat (244893) 1000000))⟩,
    ⟨356, true, ((mkRat (171109) 1000000))⟩,
    ⟨46, true, ((mkRat (210977) 1000000))⟩,
    ⟨167, true, ((mkRat (25641) 125000))⟩,
    ⟨168, true, ((mkRat (225799) 1000000))⟩,
    ⟨267, true, ((mkRat (309123) 1000000))⟩,
    ⟨269, true, ((mkRat (3277) 15625))⟩,
    ⟨568, true, ((mkRat (95243) 1000000))⟩,
    ⟨578, true, ((mkRat (4122) 15625))⟩,
    ⟨179, true, ((mkRat (97) 500))⟩,
    ⟨479, true, ((mkRat (189243) 1000000))⟩,
    ⟨139, true, ((mkRat (108649) 1000000))⟩,
    ⟨189, true, ((mkRat (265609) 1000000))⟩,
    ⟨12, true, ((mkRat (192631) 500000))⟩,
    ⟨67, false, ((mkRat (247433) 500000))⟩,
    ⟨18, true, ((mkRat (573103) 1000000))⟩,
    ⟨26, true, ((mkRat (283251) 1000000))⟩,
    ⟨28, true, ((mkRat (39979) 100000))⟩,
    ⟨36, true, ((mkRat (427429) 1000000))⟩,
    ⟨37, true, ((mkRat (39941) 100000))⟩,
    ⟨38, true, ((mkRat (179221) 250000))⟩,
    ⟨47, true, ((mkRat (193429) 250000))⟩,
    ⟨48, true, ((mkRat (520371) 1000000))⟩,
    ⟨67, true, ((mkRat (345103) 1000000))⟩,
    ⟨69, true, ((mkRat (160119) 500000))⟩,
    ⟨78, true, ((mkRat (28113) 62500))⟩,
    ⟨89, true, ((mkRat (430893) 1000000))⟩,
    ⟨137, true, ((mkRat (395649) 1000000))⟩,
    ⟨138, true, ((mkRat (233629) 500000))⟩,
    ⟨157, true, ((mkRat (125331) 250000))⟩,
    ⟨234, true, ((mkRat (31873) 62500))⟩,
    ⟨249, true, ((mkRat (463051) 1000000))⟩,
    ⟨345, true, ((mkRat (444117) 1000000))⟩,
    ⟨347, true, ((mkRat (375243) 1000000))⟩,
    ⟨348, true, ((mkRat (429471) 1000000))⟩,
    ⟨358, true, ((mkRat (454773) 1000000))⟩,
    ⟨457, true, ((mkRat (124621) 250000))⟩,
    ⟨458, true, ((mkRat (209551) 500000))⟩,
    ⟨459, true, ((mkRat (201013) 500000))⟩,
    ⟨456, true, ((mkRat (53839) 500000))⟩,
    ⟨467, true, ((mkRat (239453) 1000000))⟩,
    ⟨469, true, ((mkRat (32403) 200000))⟩,
    ⟨45, true, ((mkRat (47239) 250000))⟩,
    ⟨145, true, ((mkRat (50789) 500000))⟩,
    ⟨39, false, ((mkRat (200731) 500000))⟩,
    ⟨149, true, ((mkRat (119073) 1000000))⟩,
    ⟨249, false, ((mkRat (630421) 1000000))⟩,
    ⟨489, true, ((mkRat (126141) 500000))⟩,
    ⟨35, true, ((mkRat (164139) 1000000))⟩,
    ⟨157, false, ((mkRat (165197) 250000))⟩,
    ⟨467, false, ((mkRat (196281) 500000))⟩,
    ⟨578, true, ((mkRat (33253) 125000))⟩,
    ⟨46, false, ((mkRat (346797) 1000000))⟩,
    ⟨236, true, ((mkRat (127031) 500000))⟩,
    ⟨269, true, ((mkRat (213163) 1000000))⟩,
    ⟨689, true, ((mkRat (36331) 200000))⟩,
    ⟨25, true, ((mkRat (48843) 500000))⟩,
    ⟨457, false, ((mkRat (33293) 50000))⟩,
    ⟨15, true, ((mkRat (197187) 1000000))⟩,
    ⟨135, false, ((mkRat (283829) 500000))⟩,
    ⟨345, false, ((mkRat (599529) 1000000))⟩,
    ⟨468, true, ((mkRat (45537) 200000))⟩,
    ⟨136, false, ((mkRat (231123) 1000000))⟩,
    ⟨156, true, ((mkRat (70039) 500000))⟩,
    ⟨16, true, ((mkRat (256769) 1000000))⟩,
    ⟨67, false, ((mkRat (490389) 1000000))⟩,
    ⟨29, true, ((mkRat (177213) 1000000))⟩,
    ⟨39, true, ((mkRat (213779) 1000000))⟩,
    ⟨359, true, ((mkRat (7603) 62500))⟩,
    ⟨249, false, ((mkRat (628301) 1000000))⟩,
    ⟨89, false, ((mkRat (596921) 1000000))⟩,
    ⟨346, false, ((mkRat (298643) 1000000))⟩,
    ⟨12, true, ((mkRat (387873) 1000000))⟩,
    ⟨36, false, ((mkRat (604529) 1000000))⟩,
    ⟨17, true, ((mkRat (807) 1000))⟩,
    ⟨26, true, ((mkRat (141843) 500000))⟩,
    ⟨37, true, ((mkRat (399779) 1000000))⟩,
    ⟨38, true, ((mkRat (92209) 125000))⟩,
    ⟨47, true, ((mkRat (795533) 1000000))⟩,
    ⟨48, true, ((mkRat (265831) 500000))⟩,
    ⟨78, true, ((mkRat (56503) 125000))⟩,
    ⟨135, true, ((mkRat (404187) 1000000))⟩,
    ⟨234, true, ((mkRat (102521) 200000))⟩,
    ⟨345, true, ((mkRat (44433) 100000))⟩,
    ⟨348, true, ((mkRat (219141) 500000))⟩,
    ⟨357, true, ((mkRat (4807) 15625))⟩,
    ⟨358, true, ((mkRat (459541) 1000000))⟩,
    ⟨457, true, ((mkRat (253117) 500000))⟩,
    ⟨458, true, ((mkRat (215303) 500000))⟩,
    ⟨459, true, ((mkRat (403931) 1000000))⟩,
    ⟨27, true, ((mkRat (120567) 500000))⟩,
    ⟨15, true, ((mkRat (100869) 500000))⟩,
    ⟨25, true, ((mkRat (99529) 1000000))⟩,
    ⟨45, true, ((mkRat (47503) 250000))⟩,
    ⟨35, true, ((mkRat (164657) 1000000))⟩,
    ⟨45, true, ((mkRat (190957) 1000000))⟩,
    ⟨39, true, ((mkRat (13537) 62500))⟩,
    ⟨359, true, ((mkRat (61161) 500000))⟩,
    ⟨124, true, ((mkRat (67241) 500000))⟩,
    ⟨134, true, ((mkRat (75737) 500000))⟩,
    ⟨147, true, ((mkRat (51723) 500000))⟩,
    ⟨567, true, ((mkRat (34273) 200000))⟩,
    ⟨569, true, ((mkRat (71439) 500000))⟩,
    ⟨178, true, ((mkRat (25681) 200000))⟩,
    ⟨489, true, ((mkRat (52117) 200000))⟩,
    ⟨245, true, ((mkRat (1831) 15625))⟩,
    ⟨346, true, ((mkRat (34253) 200000))⟩,
    ⟨138, true, ((mkRat (484211) 1000000))⟩,
    ⟨236, true, ((mkRat (67301) 250000))⟩,
    ⟨589, true, ((mkRat (32529) 125000))⟩,
    ⟨356, true, ((mkRat (178789) 1000000))⟩,
    ⟨46, true, ((mkRat (8497) 40000))⟩,
    ⟨167, true, ((mkRat (8557) 40000))⟩,
    ⟨168, true, ((mkRat (60121) 250000))⟩,
    ⟨267, true, ((mkRat (82107) 250000))⟩,
    ⟨269, true, ((mkRat (223459) 1000000))⟩,
    ⟨568, true, ((mkRat (99151) 1000000))⟩,
    ⟨578, true, ((mkRat (279723) 1000000))⟩,
    ⟨179, true, ((mkRat (199517) 1000000))⟩,
    ⟨479, true, ((mkRat (193749) 1000000))⟩,
    ⟨139, true, ((mkRat (2237) 20000))⟩,
    ⟨12, true, ((mkRat (394267) 1000000))⟩,
    ⟨67, false, ((mkRat (120901) 250000))⟩,
    ⟨17, true, ((mkRat (815797) 1000000))⟩,
    ⟨26, true, ((mkRat (285529) 1000000))⟩,
    ⟨36, true, ((mkRat (218223) 500000))⟩,
    ⟨37, true, ((mkRat (12581) 31250))⟩,
    ⟨38, true, ((mkRat (148097) 200000))⟩,
    ⟨47, true, ((mkRat (796981) 1000000))⟩,
    ⟨48, true, ((mkRat (53311) 100000))⟩,
    ⟨49, true, ((mkRat (347339) 500000))⟩,
    ⟨67, true, ((mkRat (71473) 200000))⟩,
    ⟨69, true, ((mkRat (164439) 500000))⟩,
    ⟨78, true, ((mkRat (465723) 1000000))⟩,
    ⟨89, true, ((mkRat (55779) 125000))⟩,
    ⟨137, true, ((mkRat (404367) 1000000))⟩,
    ⟨157, true, ((mkRat (65671) 125000))⟩,
    ⟨234, true, ((mkRat (533469) 1000000))⟩,
    ⟨249, true, ((mkRat (239237) 500000))⟩,
    ⟨345, true, ((mkRat (114433) 250000))⟩,
    ⟨347, true, ((mkRat (379749) 1000000))⟩,
    ⟨348, true, ((mkRat (89317) 200000))⟩,
    ⟨357, true, ((mkRat (154161) 500000))⟩,
    ⟨358, true, ((mkRat (237777) 500000))⟩,
    ⟨457, true, ((mkRat (16203) 31250))⟩,
    ⟨458, true, ((mkRat (217257) 500000))⟩,
    ⟨456, true, ((mkRat (53929) 500000))⟩,
    ⟨467, true, ((mkRat (245377) 1000000))⟩,
    ⟨469, true, ((mkRat (4089) 25000))⟩,
    ⟨15, false, ((mkRat (33593) 100000))⟩,
    ⟨167, false, ((mkRat (85041) 250000))⟩,
    ⟨145, true, ((mkRat (20399) 200000))⟩,
    ⟨39, false, ((mkRat (386123) 1000000))⟩,
    ⟨489, true, ((mkRat (134467) 500000))⟩,
    ⟨35, true, ((mkRat (82811) 500000))⟩,
    ⟨467, false, ((mkRat (94713) 250000))⟩,
    ⟨46, false, ((mkRat (84153) 250000))⟩,
    ⟨269, true, ((mkRat (3512) 15625))⟩,
    ⟨15, true, ((mkRat (10313) 50000))⟩,
    ⟨25, true, ((mkRat (633) 6250))⟩,
    ⟨45, true, ((mkRat (97057) 500000))⟩,
    ⟨135, false, ((mkRat (138487) 250000))⟩,
    ⟨157, false, ((mkRat (652679) 1000000))⟩,
    ⟨345, false, ((mkRat (74089) 125000))⟩,
    ⟨457, false, ((mkRat (328319) 500000))⟩,
    ⟨468, true, ((mkRat (239747) 1000000))⟩,
    ⟨156, true, ((mkRat (7151) 50000))⟩,
    ⟨16, true, ((mkRat (52077) 200000))⟩,
    ⟨46, true, ((mkRat (53273) 250000))⟩,
    ⟨567, false, ((mkRat (58261) 200000))⟩,
    ⟨39, true, ((mkRat (216973) 1000000))⟩,
    ⟨169, true, ((mkRat (112959) 1000000))⟩,
    ⟨359, true, ((mkRat (126303) 1000000))⟩,
    ⟨346, false, ((mkRat (34787) 125000))⟩,
    ⟨679, true, ((mkRat (109237) 1000000))⟩,
    ⟨12, true, ((mkRat (20027) 50000))⟩,
    ⟨17, true, ((mkRat (33267) 40000))⟩,
    ⟨67, false, ((mkRat (119997) 250000))⟩,
    ⟨19, true, ((mkRat (351111) 500000))⟩,
    ⟨24, true, ((mkRat (206289) 500000))⟩,
    ⟨26, true, ((mkRat (3591) 12500))⟩,
    ⟨36, true, ((mkRat (437411) 1000000))⟩,
    ⟨37, true, ((mkRat (402973) 1000000))⟩,
    ⟨38, true, ((mkRat (151241) 200000))⟩,
    ⟨47, true, ((mkRat (407917) 500000))⟩,
    ⟨49, true, ((mkRat (70553) 100000))⟩,
    ⟨157, true, ((mkRat (52831) 100000))⟩,
    ⟨345, true, ((mkRat (57239) 125000))⟩,
    ⟨348, true, ((mkRat (227467) 500000))⟩,
    ⟨357, true, ((mkRat (312303) 1000000))⟩,
    ⟨358, true, ((mkRat (95907) 200000))⟩,
    ⟨367, true, ((mkRat (295237) 1000000))⟩,
    ⟨457, true, ((mkRat (2623) 5000))⟩,
    ⟨458, true, ((mkRat (111689) 250000))⟩,
    ⟨459, true, ((mkRat (51787) 125000))⟩,
    ⟨27, true, ((mkRat (125093) 500000))⟩,
    ⟨25, true, ((mkRat (13017) 125000))⟩,
    ⟨35, true, ((mkRat (522) 3125))⟩,
    ⟨147, true, ((mkRat (10673) 100000))⟩,
    ⟨39, true, ((mkRat (2191) 10000))⟩,
    ⟨359, true, ((mkRat (63433) 500000))⟩,
    ⟨124, true, ((mkRat (69841) 500000))⟩,
    ⟨134, true, ((mkRat (153413) 1000000))⟩,
    ⟨15, true, ((mkRat (53581) 250000))⟩,
    ⟨567, true, ((mkRat (185853) 1000000))⟩,
    ⟨45, true, ((mkRat (100957) 500000))⟩,
    ⟨489, true, ((mkRat (8669) 31250))⟩,
    ⟨245, true, ((mkRat (59929) 500000))⟩,
    ⟨346, true, ((mkRat (176227) 1000000))⟩,
    ⟨138, true, ((mkRat (256831) 500000))⟩,
    ⟨589, true, ((mkRat (137193) 500000))⟩,
    ⟨16, true, ((mkRat (266077) 1000000))⟩,
    ⟨167, true, ((mkRat (222947) 1000000))⟩,
    ⟨46, true, ((mkRat (221617) 1000000))⟩,
    ⟨356, true, ((mkRat (4739) 25000))⟩,
    ⟨267, true, ((mkRat (86957) 250000))⟩,
    ⟨179, true, ((mkRat (205783) 1000000))⟩,
    ⟨479, true, ((mkRat (198621) 1000000))⟩,
    ⟨139, true, ((mkRat (115301) 1000000))⟩,
    ⟨13, true, ((mkRat (99561) 125000))⟩,
    ⟨67, false, ((mkRat (232637) 500000))⟩,
    ⟨17, true, ((mkRat (846389) 1000000))⟩,
    ⟨36, false, ((mkRat (590653) 1000000))⟩,
    ⟨36, true, ((mkRat (281) 625))⟩,
    ⟨37, true, ((mkRat (4051) 10000))⟩,
    ⟨47, true, ((mkRat (824359) 1000000))⟩,
    ⟨48, true, ((mkRat (138591) 250000))⟩,
    ⟨67, true, ((mkRat (371853) 1000000))⟩,
    ⟨89, true, ((mkRat (230193) 500000))⟩,
    ⟨135, true, ((mkRat (21279) 50000))⟩,
    ⟨137, true, ((mkRat (103521) 250000))⟩,
    ⟨157, true, ((mkRat (27591) 50000))⟩,
    ⟨345, true, ((mkRat (94729) 200000))⟩,
    ⟨347, true, ((mkRat (384621) 1000000))⟩,
    ⟨348, true, ((mkRat (28963) 62500))⟩,
    ⟨357, true, ((mkRat (156433) 500000))⟩,
    ⟨358, true, ((mkRat (123563) 250000))⟩,
    ⟨457, true, ((mkRat (33693) 62500))⟩,
    ⟨456, true, ((mkRat (54501) 500000))⟩,
    ⟨467, true, ((mkRat (254147) 1000000))⟩,
    ⟨15, false, ((mkRat (154739) 500000))⟩,
    ⟨35, true, ((mkRat (168601) 1000000))⟩,
    ⟨145, true, ((mkRat (6407) 62500))⟩,
    ⟨489, true, ((mkRat (286271) 1000000))⟩,
    ⟨136, false, ((mkRat (100209) 500000))⟩,
    ⟨167, false, ((mkRat (315453) 1000000))⟩,
    ⟨467, false, ((mkRat (88793) 250000))⟩,
    ⟨15, true, ((mkRat (111181) 500000))⟩,
    ⟨135, false, ((mkRat (33131) 62500))⟩,
    ⟨157, false, ((mkRat (317929) 500000))⟩,
    ⟨345, false, ((mkRat (572079) 1000000))⟩,
    ⟨457, false, ((mkRat (640401) 1000000))⟩,
    ⟨467, true, ((mkRat (257557) 1000000))⟩,
    ⟨356, true, ((mkRat (97381) 500000))⟩,
    ⟨156, true, ((mkRat (73141) 500000))⟩,
    ⟨567, false, ((mkRat (32687) 125000))⟩,
    ⟨359, true, ((mkRat (130987) 1000000))⟩,
    ⟨16, true, ((mkRat (13663) 50000))⟩,
    ⟨17, true, ((mkRat (43403) 50000))⟩,
    ⟨157, true, ((mkRat (277541) 500000))⟩,
    ⟨357, true, ((mkRat (316987) 1000000))⟩,
    ⟨457, true, ((mkRat (138103) 250000))⟩,
    ⟨15, true, ((mkRat (249437) 1000000))⟩,
    ⟨567, true, ((mkRat (52691) 250000))⟩,
    ⟨45, true, ((mkRat (235229) 1000000))⟩,
    ⟨167, true, ((mkRat (119841) 500000))⟩,
    ⟨16, true, ((mkRat (147657) 500000))⟩,
    ⟨67, false, ((mkRat (209651) 500000))⟩,
    ⟨157, true, ((mkRat (74591) 125000))⟩,
    ⟨56, false, ((mkRat (21867) 250000))⟩]
theorem bittt_node_rpmpmmpmpmmmmmEndRecords_eq : bittt_node_rpmpmmpmpmmmmmEndRecords = bittt_node_rpmpmmpmpmmmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmmmmEndArea0_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea1_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea2_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea3_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea4_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea5_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea6_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea7_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea8_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea9_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea10_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea11_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea12_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea13_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea14_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea15_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea16_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea17_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea18_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea19_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea20_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea21_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea22_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea23_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea24_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea25_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea26_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea27_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea28_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea29_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea30_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea31_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea32_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea33_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea34_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea35_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea36_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea37_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea38_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea39_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea40_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea41_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea42_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea43_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea44_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea45_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 bittt_node_rpmpmmpmpmmmmmEndRecords (540,6) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmmEndArea_checked :
    bittt_node_rpmpmmpmpmmmmmEnd.area.check .bittt bittt_node_rpmpmmpmpmmmmmEndInput bittt_node_rpmpmmpmpmmmmmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 6)] bittt_node_rpmpmmpmpmmmmmEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpmpmmmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmmEndArea0_checked, bittt_node_rpmpmmpmpmmmmmEndArea1_checked, bittt_node_rpmpmmpmpmmmmmEndArea2_checked, bittt_node_rpmpmmpmpmmmmmEndArea3_checked, bittt_node_rpmpmmpmpmmmmmEndArea4_checked, bittt_node_rpmpmmpmpmmmmmEndArea5_checked, bittt_node_rpmpmmpmpmmmmmEndArea6_checked, bittt_node_rpmpmmpmpmmmmmEndArea7_checked, bittt_node_rpmpmmpmpmmmmmEndArea8_checked, bittt_node_rpmpmmpmpmmmmmEndArea9_checked, bittt_node_rpmpmmpmpmmmmmEndArea10_checked, bittt_node_rpmpmmpmpmmmmmEndArea11_checked, bittt_node_rpmpmmpmpmmmmmEndArea12_checked, bittt_node_rpmpmmpmpmmmmmEndArea13_checked, bittt_node_rpmpmmpmpmmmmmEndArea14_checked, bittt_node_rpmpmmpmpmmmmmEndArea15_checked, bittt_node_rpmpmmpmpmmmmmEndArea16_checked, bittt_node_rpmpmmpmpmmmmmEndArea17_checked, bittt_node_rpmpmmpmpmmmmmEndArea18_checked, bittt_node_rpmpmmpmpmmmmmEndArea19_checked, bittt_node_rpmpmmpmpmmmmmEndArea20_checked, bittt_node_rpmpmmpmpmmmmmEndArea21_checked, bittt_node_rpmpmmpmpmmmmmEndArea22_checked, bittt_node_rpmpmmpmpmmmmmEndArea23_checked, bittt_node_rpmpmmpmpmmmmmEndArea24_checked, bittt_node_rpmpmmpmpmmmmmEndArea25_checked, bittt_node_rpmpmmpmpmmmmmEndArea26_checked, bittt_node_rpmpmmpmpmmmmmEndArea27_checked, bittt_node_rpmpmmpmpmmmmmEndArea28_checked, bittt_node_rpmpmmpmpmmmmmEndArea29_checked, bittt_node_rpmpmmpmpmmmmmEndArea30_checked, bittt_node_rpmpmmpmpmmmmmEndArea31_checked, bittt_node_rpmpmmpmpmmmmmEndArea32_checked, bittt_node_rpmpmmpmpmmmmmEndArea33_checked, bittt_node_rpmpmmpmpmmmmmEndArea34_checked, bittt_node_rpmpmmpmpmmmmmEndArea35_checked, bittt_node_rpmpmmpmpmmmmmEndArea36_checked, bittt_node_rpmpmmpmpmmmmmEndArea37_checked, bittt_node_rpmpmmpmpmmmmmEndArea38_checked, bittt_node_rpmpmmpmpmmmmmEndArea39_checked, bittt_node_rpmpmmpmpmmmmmEndArea40_checked, bittt_node_rpmpmmpmpmmmmmEndArea41_checked, bittt_node_rpmpmmpmpmmmmmEndArea42_checked, bittt_node_rpmpmmpmpmmmmmEndArea43_checked, bittt_node_rpmpmmpmpmmmmmEndArea44_checked, bittt_node_rpmpmmpmpmmmmmEndArea45_checked]

theorem bittt_node_rpmpmmpmpmmmmmEnd_checked : bittt_node_rpmpmmpmpmmmmmEnd.check .bittt bittt_node_rpmpmmpmpmmmmmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpmmpmpmmmmmEndSigns_checked bittt_node_rpmpmmpmpmmmmmEndArea_checked
  rw [← bittt_node_rpmpmmpmpmmmmmEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpmpmmmmm : Branch :=
  .refine bittt_node_rpmpmmpmpmmmmmStage0 (.area bittt_node_rpmpmmpmpmmmmmEnd)

theorem bittt_node_rpmpmmpmpmmmmm_checked : bittt_node_rpmpmmpmpmmmmm.check .bittt [((mkRat (78671) 100000), 1), ((mkRat (185479) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (201649) 1000000), (mkRat (530291) 1000000)), ((mkRat (48059) 250000), (mkRat (516551) 1000000)), ((mkRat (241381) 1000000), (mkRat (71833) 125000)), ((mkRat (13391) 31250), (mkRat (376053) 500000)), ((mkRat (23119) 31250), 1), ((mkRat (61571) 125000), (mkRat (11027) 12500)), ((mkRat (565189) 1000000), (mkRat (441077) 500000)), ((mkRat (186633) 250000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (715851) 1000000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rpmpmmpmpmmmmmStage0.check .bittt bittt_node_rpmpmmpmpmmmmmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) && (bittt_node_rpmpmmpmpmmmmmEnd.check .bittt bittt_node_rpmpmmpmpmmmmmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true
  rw [bittt_node_rpmpmmpmpmmmmmStage0_checked, bittt_node_rpmpmmpmpmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
