module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpmpmmmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmpmmmmpStage0 : Stage :=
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
    .support ⟨(2, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(6, 8, 9), [], 0, ((0, 6, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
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
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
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
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 1, 9) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (947437423) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (119273897) 125000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (203181631) 250000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (90200748081) 125000000000))),
    (.cap (0, 8, 9) false .box, ((mkRat (705034505991) 1000000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (12015000829) 22675000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (45364468667) 50000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (155836845851) 226750000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (41262452567) 50000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (394577) 500000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (15750666879) 25000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (79681273957) 125000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [64, 49, 26], ⟨areaIndex (0, 3, 9), false, ((mkRat (287719) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [7, 14, 8, 10, 63], ⟨areaIndex (0, 2, 7), true, ((mkRat (13021) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [7, 15, 8, 11, 63], ⟨areaIndex (0, 2, 8), true, ((mkRat (512011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 8⟩), [79, 19, 80, 18, 68], ⟨areaIndex (0, 2, 5), true, ((mkRat (1991) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [9, 23, 12, 13, 67], ⟨areaIndex (0, 3, 6), true, ((mkRat (35531) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [10, 19, 11, 18, 68], ⟨areaIndex (0, 3, 5), true, ((mkRat (125399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [15, 20, 16, 19, 69], ⟨areaIndex (0, 4, 5), true, ((mkRat (64173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [27, 36, 28, 33, 71], ⟨areaIndex (1, 3, 4), true, ((mkRat (114393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [44, 0, 85, 11, 63], ⟨areaIndex (1, 3, 8), true, ((mkRat (18843) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [45, 11, 49, 9, 75], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [44, 1, 36, 9, 66], ⟨areaIndex (1, 3, 4), true, ((mkRat (7989) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [51, 4, 35, 24, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (94833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [45, 6, 37, 87, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (48683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [45, 26, 49, 16, 78], ⟨areaIndex (4, 8, 9), true, ((mkRat (39313) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [88, 21, 34, 10, 31, 14, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (126151) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [27, 22, 31, 80, 29, 11, 60], ⟨areaIndex (2, 3, 6), true, ((mkRat (31311) 200000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [40, 22, 50, 80, 41, 19, 66], ⟨areaIndex (2, 5, 6), true, ((mkRat (101157) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [42, 22, 50, 11, 92, 19, 66], ⟨areaIndex (3, 5, 6), true, ((mkRat (5031) 40000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [88, 23, 34, 87, 31, 16, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (134577) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [84, 31, 50, 0, 17, 88, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (141121) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 8), [18, 86, 24, 30, 19, 32, 58], ⟨areaIndex (5, 7, 8), true, ((mkRat (65913) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [43, 3, 14, 31, 10, 34, 63], ⟨areaIndex (1, 6, 7), true, ((mkRat (144721) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [45, 3, 16, 31, 87, 34, 63], ⟨areaIndex (1, 6, 9), true, ((mkRat (101593) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 49, 25, 44, 16, 47, 64], ⟨areaIndex (4, 7, 9), true, ((mkRat (163631) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [5, 101, 26, 35, 6, 51, 65], ⟨areaIndex (1, 8, 9), true, ((mkRat (85541) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [31, 15, 82, 36, 3, 44, 58], ⟨areaIndex (4, 6, 8), true, ((mkRat (105363) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 50, 88, 17, 1, 95, 63], ⟨areaIndex (1, 5, 6), true, ((mkRat (12199) 125000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 7 8), [89, 20, 24, 38, 5, 55, 59], ⟨areaIndex (5, 8, 9), true, ((mkRat (128011) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [89, 23, 24, 100, 5, 56, 59], ⟨areaIndex (6, 8, 9), true, ((mkRat (48077) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [94, 81, 17], ⟨areaIndex (0, 2, 6), true, ((mkRat (293707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [95, 83, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (172087) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [48, 87, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (192531) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [49, 64, 87], ⟨areaIndex (0, 8, 9), false, ((mkRat (40961) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [103, 97, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (84871) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 98], ⟨areaIndex (0, 7, 8), true, ((mkRat (158913) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 105], ⟨areaIndex (0, 8, 9), true, ((mkRat (314011) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [93, 29, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (68511) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [49, 90, 102], ⟨areaIndex (1, 3, 8), true, ((mkRat (45181) 125000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [104, 99, 52], ⟨areaIndex (1, 5, 7), true, ((mkRat (335313) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [41, 94, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (287157) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [96, 95, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (44169) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 48, 101], ⟨areaIndex (3, 4, 7), true, ((mkRat (349631) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [45, 49, 91], ⟨areaIndex (3, 4, 8), true, ((mkRat (85813) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [49, 46, 106], ⟨areaIndex (3, 6, 8), true, ((mkRat (141077) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [50, 103, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (291363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [58, 31, 108, 3, 14, 35, 119], ⟨areaIndex (4, 6, 7), true, ((mkRat (98813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [58, 31, 108, 3, 111, 36, 120], ⟨areaIndex (4, 6, 8), true, ((mkRat (32689) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [58, 31, 108, 3, 16, 37, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (148893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 3, false⟩, [59, 116, 18, 2, 0, 109], ⟨areaIndex (0, 3, 5), true, ((mkRat (134249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [61, 100, 23, 3, 7, 114, 39], ⟨areaIndex (2, 3, 6), true, ((mkRat (171927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 117, 84, 81, 87, 39, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (1929) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [62, 41, 97, 107, 87, 39, 45], ⟨areaIndex (3, 6, 9), true, ((mkRat (102863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [63, 118, 84, 126, 112, 47, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (34627) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [64, 49, 113, 87, 64], ⟨areaIndex (0, 3, 9), false, ((mkRat (540427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [64, 49, 113, 87, 1, 88, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (104541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [67, 125, 23, 97, 112, 51, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (132243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [68, 130, 19, 18, 63, 119, 120], ⟨areaIndex (3, 4, 5), false, ((mkRat (161631) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [68, 130, 19, 18, 64, 47], ⟨areaIndex (3, 5, 8), false, ((mkRat (345621) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [68, 130, 19, 18, 65, 51], ⟨areaIndex (4, 5, 7), false, ((mkRat (139251) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [110, 105, 20, 19, 5, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (20197) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [110, 105, 20, 19, 111, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (73327) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [73, 49, 102, 90, 58, 60], ⟨areaIndex (0, 1, 9), false, ((mkRat (873403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [134, 50, 95, 96, 75, 135], ⟨areaIndex (3, 6, 8), false, ((mkRat (607699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [75, 91, 49, 45, 63, 66], ⟨areaIndex (0, 4, 9), false, ((mkRat (167867) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [76, 55, 48, 128, 120, 122, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (159221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [76, 55, 48, 128, 121, 53, 133], ⟨areaIndex (6, 8, 9), true, ((mkRat (128611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [135, 105, 49, 128, 134, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (3487) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [140, 143, 49, 129, 64, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (156961) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [136, 52, 123, 50, 75, 135, 47], ⟨areaIndex (3, 6, 8), false, ((mkRat (24031) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [77, 53, 124, 50, 101, 55, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (12913) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [144, 54, 125, 50, 1, 137, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (105741) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [144, 54, 125, 50, 138, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (154821) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (83999331521) 113375000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (11166385129) 22675000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [114, 70], ⟨areaIndex (2, 3, 4), true, ((mkRat (201901) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [124, 149, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (205633) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [141, 125, 23], ⟨areaIndex (0, 4, 6), false, ((mkRat (205721) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 130], ⟨areaIndex (0, 7, 8), true, ((mkRat (71827) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [127, 29, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (357927) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [45, 49, 142], ⟨areaIndex (3, 4, 8), true, ((mkRat (345221) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [48, 128, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (19341) 62500))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [48, 129, 147], ⟨areaIndex (3, 6, 7), true, ((mkRat (299167) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [49, 129, 143], ⟨areaIndex (3, 6, 8), true, ((mkRat (162237) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [50, 124, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (69889) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [50, 125, 54], ⟨areaIndex (4, 5, 9), true, ((mkRat (334893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [7, 14, 8, 109, 63], ⟨areaIndex (0, 2, 7), true, ((mkRat (334669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [7, 151, 8, 11, 63], ⟨areaIndex (0, 2, 8), true, ((mkRat (524419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 18, 161, 138, 65], ⟨areaIndex (0, 2, 5), true, ((mkRat (119077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 109, 138, 65], ⟨areaIndex (0, 3, 5), true, ((mkRat (70431) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [151, 20, 16, 19, 145], ⟨areaIndex (0, 4, 5), true, ((mkRat (81859) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [154, 36, 28, 115, 71], ⟨areaIndex (1, 3, 4), true, ((mkRat (147837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [45, 0, 166, 87, 63], ⟨areaIndex (1, 3, 9), true, ((mkRat (103487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [150, 151, 155, 8, 63], ⟨areaIndex (2, 4, 8), true, ((mkRat (325433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [50, 16, 125, 165, 144], ⟨areaIndex (0, 4, 6), true, ((mkRat (79687) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [50, 23, 125, 17, 152], ⟨areaIndex (5, 6, 9), true, ((mkRat (48359) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [45, 113, 49, 16, 131], ⟨areaIndex (4, 8, 9), true, ((mkRat (21683) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [166, 21, 34, 109, 31, 14, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (141599) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [159, 25, 171, 18, 160, 153, 65], ⟨areaIndex (5, 8, 9), true, ((mkRat (177011) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [117, 22, 50, 162, 41, 19, 66], ⟨areaIndex (2, 5, 6), true, ((mkRat (10351) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [118, 22, 50, 11, 172, 19, 66], ⟨areaIndex (3, 5, 6), true, ((mkRat (136051) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [175, 153, 157, 19, 156, 22, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (111313) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [155, 148, 151, 31, 11, 34, 63], ⟨areaIndex (1, 6, 8), true, ((mkRat (177331) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [45, 148, 16, 31, 87, 34, 63], ⟨areaIndex (1, 6, 9), true, ((mkRat (51809) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 155, 153, 118, 19, 119, 63], ⟨areaIndex (5, 7, 8), true, ((mkRat (193193) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [28, 158, 168, 31, 36, 127, 71], ⟨areaIndex (3, 4, 6), true, ((mkRat (150759) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 49, 25, 155, 16, 47, 64], ⟨areaIndex (4, 7, 9), true, ((mkRat (42533) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [7, 124, 150, 22, 8, 158, 63], ⟨areaIndex (2, 6, 8), true, ((mkRat (261423) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 4 7 9), [181, 22, 25, 124, 16, 133, 65], ⟨areaIndex (6, 8, 9), true, ((mkRat (64347) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 171, 166, 113, 1, 49, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (24151) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [177, 148, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (481813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [175, 164, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (369913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [124, 169, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (415819) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 176], ⟨areaIndex (0, 6, 7), true, ((mkRat (297313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 170], ⟨areaIndex (0, 6, 9), true, ((mkRat (141359) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 179], ⟨areaIndex (0, 7, 8), true, ((mkRat (379193) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 173], ⟨areaIndex (0, 8, 9), true, ((mkRat (363011) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [182, 29, 177], ⟨areaIndex (1, 2, 8), true, ((mkRat (265877) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [49, 167, 184], ⟨areaIndex (1, 3, 8), true, ((mkRat (77939) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [41, 174, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (28951) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [180, 175, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (37981) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 48, 181], ⟨areaIndex (3, 4, 7), true, ((mkRat (89033) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [45, 49, 171], ⟨areaIndex (3, 4, 8), true, ((mkRat (44933) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [49, 129, 183], ⟨areaIndex (3, 6, 8), true, ((mkRat (324557) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [50, 125, 170], ⟨areaIndex (4, 5, 9), true, ((mkRat (338611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [58, 31, 186, 148, 14, 35, 196], ⟨areaIndex (4, 6, 7), true, ((mkRat (10227) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [58, 31, 186, 148, 187, 36, 197], ⟨areaIndex (4, 6, 8), true, ((mkRat (89687) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [58, 31, 186, 148, 16, 132, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (76581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [139, 178, 189, 148, 7, 154, 39], ⟨areaIndex (2, 3, 6), true, ((mkRat (44689) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 194, 165, 163, 87, 39, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (61853) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [64, 49, 191, 87, 64], ⟨areaIndex (0, 3, 9), false, ((mkRat (491427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [64, 49, 191, 87, 1, 166, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (11401) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [64, 49, 191, 87, 185, 193], ⟨areaIndex (1, 8, 9), true, ((mkRat (98303) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [64, 49, 191, 87, 187, 197], ⟨areaIndex (4, 8, 9), true, ((mkRat (35709) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [141, 199, 20, 165, 190, 51, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (104229) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [141, 202, 189, 169, 141], ⟨areaIndex (0, 4, 6), false, ((mkRat (80691) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [141, 202, 189, 169, 190, 51, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (18153) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [145, 173, 20, 19, 185, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (21771) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [145, 173, 20, 19, 187, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (164393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [145, 173, 20, 19, 63, 197, 45], ⟨areaIndex (3, 4, 5), false, ((mkRat (7883) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [73, 49, 207, 167, 58, 60], ⟨areaIndex (0, 1, 9), false, ((mkRat (872529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [76, 55, 48, 204, 198, 53, 211], ⟨areaIndex (6, 8, 9), true, ((mkRat (68717) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [135, 173, 49, 204, 214, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (68743) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [146, 216, 49, 129, 64, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (624161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [136, 176, 200, 50, 75, 135, 47], ⟨areaIndex (3, 6, 8), false, ((mkRat (150133) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [77, 53, 201, 50, 181, 55, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (104253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [217, 170, 202, 50, 1, 212, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (217239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [217, 170, 202, 50, 213, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (32629) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (83999331521) 113375000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (11166385129) 22675000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [154, 70], ⟨areaIndex (2, 3, 4), true, ((mkRat (210961) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [201, 222, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (435519) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 209], ⟨areaIndex (0, 7, 8), true, ((mkRat (197229) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [203, 29, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (91189) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [49, 167, 207], ⟨areaIndex (1, 3, 8), true, ((mkRat (393093) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [45, 49, 208], ⟨areaIndex (3, 4, 8), true, ((mkRat (72909) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [48, 204, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (154853) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [48, 129, 220], ⟨areaIndex (3, 6, 7), true, ((mkRat (75029) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [49, 129, 216], ⟨areaIndex (3, 6, 8), true, ((mkRat (333297) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [50, 201, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (182687) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [50, 202, 170], ⟨areaIndex (4, 5, 9), true, ((mkRat (2143) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [7, 224, 8, 11, 63], ⟨areaIndex (0, 2, 8), true, ((mkRat (263347) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 18, 161, 213, 65], ⟨areaIndex (0, 2, 5), true, ((mkRat (125299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 109, 213, 65], ⟨areaIndex (0, 3, 5), true, ((mkRat (148021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [224, 20, 16, 19, 218], ⟨areaIndex (0, 4, 5), true, ((mkRat (84149) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [226, 36, 28, 227, 71], ⟨areaIndex (1, 3, 4), true, ((mkRat (39567) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [223, 224, 228, 8, 63], ⟨areaIndex (2, 4, 8), true, ((mkRat (8697) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [50, 16, 202, 237, 217], ⟨areaIndex (0, 4, 6), true, ((mkRat (20529) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [50, 189, 202, 17, 210], ⟨areaIndex (5, 6, 9), true, ((mkRat (50237) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [45, 191, 49, 16, 205], ⟨areaIndex (4, 8, 9), true, ((mkRat (200033) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [232, 25, 242, 18, 233, 225, 65], ⟨areaIndex (5, 8, 9), true, ((mkRat (49213) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [201, 25, 242, 188, 202, 225, 65], ⟨areaIndex (6, 8, 9), true, ((mkRat (71563) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [194, 22, 50, 234, 41, 19, 66], ⟨areaIndex (2, 5, 6), true, ((mkRat (104039) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [195, 22, 50, 11, 180, 19, 66], ⟨areaIndex (3, 5, 6), true, ((mkRat (70063) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [246, 225, 230, 19, 229, 22, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (591) 5000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [228, 221, 224, 31, 11, 34, 63], ⟨areaIndex (1, 6, 8), true, ((mkRat (92923) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [45, 221, 16, 31, 87, 34, 63], ⟨areaIndex (1, 6, 9), true, ((mkRat (52079) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 228, 225, 195, 19, 196, 63], ⟨areaIndex (5, 7, 8), true, ((mkRat (218733) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [28, 231, 239, 31, 36, 203, 71], ⟨areaIndex (3, 4, 6), true, ((mkRat (156473) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 49, 25, 228, 16, 47, 64], ⟨areaIndex (4, 7, 9), true, ((mkRat (43007) 250000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [28, 49, 36, 39, 192, 45, 74], ⟨areaIndex (1, 3, 9), true, ((mkRat (21301) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [7, 201, 223, 22, 8, 231, 63], ⟨areaIndex (2, 6, 8), true, ((mkRat (33743) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 242, 238, 191, 1, 49, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (225419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [248, 221, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (99217) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [246, 236, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (381147) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [65, 237, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (346447) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [201, 240, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (218303) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 247], ⟨areaIndex (0, 6, 7), true, ((mkRat (1521) 5000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 241], ⟨areaIndex (0, 6, 9), true, ((mkRat (143237) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 250], ⟨areaIndex (0, 7, 8), true, ((mkRat (404733) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 243], ⟨areaIndex (0, 8, 9), true, ((mkRat (95713) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [254, 29, 248], ⟨areaIndex (1, 2, 8), true, ((mkRat (54879) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [49, 253, 255], ⟨areaIndex (1, 3, 8), true, ((mkRat (106231) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [41, 245, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (290039) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [251, 246, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (389599) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 48, 252], ⟨areaIndex (3, 4, 7), true, ((mkRat (89507) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [45, 49, 242], ⟨areaIndex (3, 4, 8), true, ((mkRat (386033) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [49, 129, 244], ⟨areaIndex (3, 6, 8), true, ((mkRat (338989) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [50, 202, 241], ⟨areaIndex (4, 5, 9), true, ((mkRat (86659) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [58, 31, 257, 221, 14, 35, 268], ⟨areaIndex (4, 6, 7), true, ((mkRat (206467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [58, 31, 257, 221, 259, 36, 269], ⟨areaIndex (4, 6, 8), true, ((mkRat (188613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [58, 31, 257, 221, 16, 206, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (1569) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [215, 249, 261, 221, 7, 226, 39], ⟨areaIndex (2, 3, 6), true, ((mkRat (11389) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 266, 237, 235, 87, 39, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (61881) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [64, 49, 263, 87, 64], ⟨areaIndex (0, 3, 9), false, ((mkRat (235793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [64, 49, 263, 87, 1, 238, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (59687) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [64, 49, 263, 87, 22, 270], ⟨areaIndex (6, 8, 9), true, ((mkRat (146111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [141, 271, 20, 237, 262, 51, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (110871) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [141, 274, 261, 240, 141], ⟨areaIndex (0, 4, 6), false, ((mkRat (395961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [218, 243, 20, 19, 256, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (88661) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [218, 243, 20, 19, 259, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (8423) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [218, 243, 20, 19, 58, 265, 253], ⟨areaIndex (1, 3, 5), false, ((mkRat (311409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [218, 243, 20, 19, 63, 269, 45], ⟨areaIndex (3, 4, 5), false, ((mkRat (624553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [73, 49, 255, 253, 58, 60], ⟨areaIndex (0, 1, 9), false, ((mkRat (436049) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [285, 50, 246, 251, 9, 283], ⟨areaIndex (0, 4, 6), true, ((mkRat (166997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 242, 49, 45, 31, 34, 248], ⟨areaIndex (1, 6, 9), true, ((mkRat (105063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [135, 243, 49, 276, 285, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (109603) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [219, 279, 49, 129, 64, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (62403) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [258, 247, 272, 50, 75, 135, 47], ⟨areaIndex (3, 6, 8), false, ((mkRat (119981) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [77, 53, 273, 50, 252, 55, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (104529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [289, 241, 274, 50, 1, 282, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (219133) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (83999331521) 113375000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (11166385129) 22675000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [226, 70], ⟨areaIndex (2, 3, 4), true, ((mkRat (107493) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [248, 293, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (497979) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [273, 287, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (44861) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 280], ⟨areaIndex (0, 7, 8), true, ((mkRat (203871) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [275, 29, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (11507) 31250))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [48, 276, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (154881) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [48, 129, 292], ⟨areaIndex (3, 6, 7), true, ((mkRat (37549) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [49, 129, 279], ⟨areaIndex (3, 6, 8), true, ((mkRat (170987) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [50, 273, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (374613) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [50, 274, 241], ⟨areaIndex (4, 5, 9), true, ((mkRat (175187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [295, 20, 6, 19, 290], ⟨areaIndex (0, 1, 5), true, ((mkRat (88821) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [7, 296, 8, 11, 63], ⟨areaIndex (0, 2, 8), true, ((mkRat (263961) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 18, 161, 283, 65], ⟨areaIndex (0, 2, 5), true, ((mkRat (5069) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 109, 283, 65], ⟨areaIndex (0, 3, 5), true, ((mkRat (74831) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [296, 20, 16, 19, 290], ⟨areaIndex (0, 4, 5), true, ((mkRat (42571) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [298, 36, 28, 265, 71], ⟨areaIndex (1, 3, 4), true, ((mkRat (42103) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [294, 296, 269, 8, 63], ⟨areaIndex (2, 4, 8), true, ((mkRat (36753) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [50, 261, 274, 17, 281], ⟨areaIndex (5, 6, 9), true, ((mkRat (20827) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [45, 263, 49, 16, 277], ⟨areaIndex (4, 8, 9), true, ((mkRat (106181) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [302, 25, 312, 18, 303, 297, 65], ⟨areaIndex (5, 8, 9), true, ((mkRat (20693) 100000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [273, 25, 312, 260, 274, 297, 65], ⟨areaIndex (6, 8, 9), true, ((mkRat (153131) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [266, 22, 50, 305, 41, 19, 66], ⟨areaIndex (2, 5, 6), true, ((mkRat (1303) 12500))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [267, 22, 50, 11, 251, 19, 66], ⟨areaIndex (3, 5, 6), true, ((mkRat (1419) 10000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [316, 297, 300, 19, 299, 22, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (378) 3125))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [308, 31, 50, 0, 17, 309, 284], ⟨areaIndex (0, 4, 6), true, ((mkRat (168047) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [269, 293, 296, 31, 11, 34, 63], ⟨areaIndex (1, 6, 8), true, ((mkRat (4813) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 269, 297, 267, 19, 268, 63], ⟨areaIndex (5, 7, 8), true, ((mkRat (230043) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [28, 301, 310, 31, 36, 275, 71], ⟨areaIndex (3, 4, 6), true, ((mkRat (161511) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 49, 25, 269, 16, 47, 64], ⟨areaIndex (4, 7, 9), true, ((mkRat (87069) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [28, 49, 36, 39, 264, 45, 74], ⟨areaIndex (1, 3, 9), true, ((mkRat (108513) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 50, 309, 17, 1, 316, 63], ⟨areaIndex (1, 5, 6), true, ((mkRat (102913) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [7, 273, 294, 22, 8, 301, 63], ⟨areaIndex (2, 6, 8), true, ((mkRat (138631) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 312, 309, 263, 1, 49, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (15143) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [319, 293, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (504653) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [316, 307, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (192281) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [65, 308, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (172727) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [273, 318, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (22483) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 317], ⟨areaIndex (0, 6, 7), true, ((mkRat (3837) 12500))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 311], ⟨areaIndex (0, 6, 9), true, ((mkRat (58027) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 320], ⟨areaIndex (0, 7, 8), true, ((mkRat (416043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 313], ⟨areaIndex (0, 8, 9), true, ((mkRat (39293) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [325, 29, 319], ⟨areaIndex (1, 2, 8), true, ((mkRat (281391) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [49, 323, 326], ⟨areaIndex (1, 3, 8), true, ((mkRat (443801) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [324, 288, 311], ⟨areaIndex (1, 5, 9), true, ((mkRat (312111) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [41, 315, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (907) 3125))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [321, 316, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (396411) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 48, 322], ⟨areaIndex (3, 4, 7), true, ((mkRat (180069) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [45, 49, 312], ⟨areaIndex (3, 4, 8), true, ((mkRat (199181) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [49, 129, 314], ⟨areaIndex (3, 6, 8), true, ((mkRat (174497) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [58, 31, 328, 293, 14, 35, 340], ⟨areaIndex (4, 6, 7), true, ((mkRat (207431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [58, 31, 328, 293, 330, 36, 341], ⟨areaIndex (4, 6, 8), true, ((mkRat (48271) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [58, 31, 328, 293, 16, 278, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (31807) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [286, 337, 20, 304, 7, 298, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (122349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [286, 288, 332, 293, 7, 298, 39], ⟨areaIndex (2, 3, 6), true, ((mkRat (184563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 338, 308, 306, 87, 39, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (123783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [64, 49, 334, 87, 64], ⟨areaIndex (0, 3, 9), false, ((mkRat (115377) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [64, 49, 334, 87, 1, 309, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (4971) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [64, 49, 334, 87, 22, 342], ⟨areaIndex (6, 8, 9), true, ((mkRat (76933) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [141, 345, 332, 318, 141], ⟨areaIndex (0, 4, 6), false, ((mkRat (78033) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [290, 313, 20, 19, 327, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (44659) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [290, 313, 20, 19, 330, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (170441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [290, 313, 20, 19, 58, 336, 323], ⟨areaIndex (1, 3, 5), false, ((mkRat (309813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [290, 313, 20, 19, 63, 341, 45], ⟨areaIndex (3, 4, 5), false, ((mkRat (622639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [73, 49, 326, 323, 58, 60], ⟨areaIndex (0, 1, 9), false, ((mkRat (217953) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [356, 50, 316, 321, 9, 354], ⟨areaIndex (0, 4, 6), true, ((mkRat (169387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 312, 49, 45, 31, 34, 319], ⟨areaIndex (1, 6, 9), true, ((mkRat (10593) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [135, 313, 49, 348, 356, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (273627) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [291, 351, 49, 129, 64, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (155923) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [329, 317, 343, 50, 75, 135, 47], ⟨areaIndex (3, 6, 8), false, ((mkRat (599537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [77, 53, 344, 50, 322, 55, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (104837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [360, 311, 345, 50, 1, 353, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (220019) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (83999331521) 113375000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (11166385129) 22675000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [298, 70], ⟨areaIndex (2, 3, 4), true, ((mkRat (21703) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [319, 364, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (505539) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [344, 358, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (455471) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [347, 29, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (370563) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [48, 348, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (309783) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [48, 129, 363], ⟨areaIndex (3, 6, 7), true, ((mkRat (3007) 10000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [49, 129, 351], ⟨areaIndex (3, 6, 8), true, ((mkRat (349729) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [50, 344, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (94771) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [50, 345, 311], ⟨areaIndex (4, 5, 9), true, ((mkRat (35617) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [366, 20, 6, 19, 361], ⟨areaIndex (0, 1, 5), true, ((mkRat (35773) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [7, 367, 8, 11, 63], ⟨areaIndex (0, 2, 8), true, ((mkRat (264283) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 18, 161, 354, 65], ⟨areaIndex (0, 2, 5), true, ((mkRat (6371) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 109, 354, 65], ⟨areaIndex (0, 3, 5), true, ((mkRat (75231) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [367, 20, 16, 19, 361], ⟨areaIndex (0, 4, 5), true, ((mkRat (171399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [368, 36, 28, 336, 71], ⟨areaIndex (1, 3, 4), true, ((mkRat (21807) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [365, 367, 341, 8, 63], ⟨areaIndex (2, 4, 8), true, ((mkRat (94647) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [50, 332, 345, 17, 352], ⟨areaIndex (5, 6, 9), true, ((mkRat (13383) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [45, 334, 49, 16, 349], ⟨areaIndex (4, 8, 9), true, ((mkRat (21903) 100000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [372, 25, 382, 18, 373, 333, 65], ⟨areaIndex (5, 8, 9), true, ((mkRat (21359) 100000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [344, 25, 382, 331, 345, 333, 65], ⟨areaIndex (6, 8, 9), true, ((mkRat (158621) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [338, 22, 50, 375, 41, 19, 66], ⟨areaIndex (2, 5, 6), true, ((mkRat (104337) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [339, 22, 50, 11, 321, 19, 66], ⟨areaIndex (3, 5, 6), true, ((mkRat (17907) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [386, 333, 370, 19, 369, 22, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (122831) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [378, 31, 50, 0, 17, 379, 355], ⟨areaIndex (0, 4, 6), true, ((mkRat (169987) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [341, 364, 367, 31, 11, 34, 63], ⟨areaIndex (1, 6, 8), true, ((mkRat (39249) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [341, 376, 367, 346, 11, 338, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (155299) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 341, 333, 339, 19, 340, 63], ⟨areaIndex (5, 7, 8), true, ((mkRat (118759) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [28, 371, 380, 31, 36, 347, 71], ⟨areaIndex (3, 4, 6), true, ((mkRat (165269) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 49, 25, 341, 16, 47, 64], ⟨areaIndex (4, 7, 9), true, ((mkRat (43837) 250000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [28, 49, 36, 39, 335, 45, 74], ⟨areaIndex (1, 3, 9), true, ((mkRat (110161) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 50, 379, 17, 1, 386, 63], ⟨areaIndex (1, 5, 6), true, ((mkRat (103607) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [7, 344, 365, 22, 8, 371, 63], ⟨areaIndex (2, 6, 8), true, ((mkRat (141651) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 382, 379, 334, 1, 49, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (251687) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [389, 364, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (31829) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [386, 377, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (193359) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [65, 378, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (689793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [344, 388, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (456071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 387], ⟨areaIndex (0, 6, 7), true, ((mkRat (308831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 381], ⟨areaIndex (0, 6, 9), true, ((mkRat (36633) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 391], ⟨areaIndex (0, 7, 8), true, ((mkRat (211759) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 383], ⟨areaIndex (0, 8, 9), true, ((mkRat (39959) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [396, 29, 389], ⟨areaIndex (1, 2, 8), true, ((mkRat (572547) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [49, 394, 397], ⟨areaIndex (1, 3, 8), true, ((mkRat (7107) 15625))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [395, 359, 381], ⟨areaIndex (1, 5, 9), true, ((mkRat (316601) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [41, 385, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (290337) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [392, 386, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (16061) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 48, 393], ⟨areaIndex (3, 4, 7), true, ((mkRat (90337) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [45, 49, 382], ⟨areaIndex (3, 4, 8), true, ((mkRat (40503) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [49, 129, 384], ⟨areaIndex (3, 6, 8), true, ((mkRat (88621) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [50, 343, 387], ⟨areaIndex (4, 5, 7), true, ((mkRat (211631) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [58, 31, 399, 364, 14, 35, 411], ⟨areaIndex (4, 6, 7), true, ((mkRat (103967) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [58, 31, 399, 364, 401, 36, 412], ⟨areaIndex (4, 6, 8), true, ((mkRat (97709) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [58, 31, 399, 364, 16, 350, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (160987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [357, 408, 20, 374, 7, 368, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (7663) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [357, 359, 403, 364, 7, 368, 39], ⟨areaIndex (2, 3, 6), true, ((mkRat (2911) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 409, 378, 376, 87, 39, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (123793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [64, 49, 405, 87, 64], ⟨areaIndex (0, 3, 9), false, ((mkRat (7107) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [64, 49, 405, 87, 1, 379, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (63677) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [64, 49, 405, 87, 22, 413], ⟨areaIndex (6, 8, 9), true, ((mkRat (31727) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [65, 414, 18, 378, 8, 161], ⟨areaIndex (0, 2, 5), true, ((mkRat (31939) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [141, 417, 403, 388, 141], ⟨areaIndex (0, 4, 6), false, ((mkRat (96321) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [361, 383, 20, 19, 398, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (179421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [361, 383, 20, 19, 401, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (171489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [361, 383, 20, 19, 58, 407, 394], ⟨areaIndex (1, 3, 5), false, ((mkRat (617527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [361, 383, 20, 19, 63, 412, 45], ⟨areaIndex (3, 4, 5), false, ((mkRat (155361) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [73, 49, 397, 394, 58, 60], ⟨areaIndex (0, 1, 9), false, ((mkRat (108947) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [429, 50, 386, 392, 9, 427], ⟨areaIndex (0, 4, 6), true, ((mkRat (85511) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 382, 49, 45, 31, 34, 389], ⟨areaIndex (1, 6, 9), true, ((mkRat (53207) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [135, 383, 49, 420, 429, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (273371) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [362, 423, 49, 129, 64, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (623493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [400, 387, 415, 50, 75, 135, 47], ⟨areaIndex (3, 6, 8), false, ((mkRat (149833) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [433, 381, 417, 50, 1, 426, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (8827) 40000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (83999331521) 113375000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (11166385129) 22675000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [368, 70], ⟨areaIndex (2, 3, 4), true, ((mkRat (218409) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [389, 436, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (3187) 6250))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [390, 424, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (265677) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [416, 431, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (5743) 12500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [419, 29, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (23269) 62500))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [49, 129, 423], ⟨areaIndex (3, 6, 8), true, ((mkRat (177249) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [50, 416, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (190709) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [50, 417, 381], ⟨areaIndex (4, 5, 9), true, ((mkRat (361051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [438, 20, 6, 19, 434], ⟨areaIndex (0, 1, 5), true, ((mkRat (22447) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 18, 161, 427, 65], ⟨areaIndex (0, 2, 5), true, ((mkRat (127787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 109, 427, 65], ⟨areaIndex (0, 3, 5), true, ((mkRat (30177) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [440, 20, 16, 19, 434], ⟨areaIndex (0, 4, 5), true, ((mkRat (86023) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [441, 36, 28, 407, 71], ⟨areaIndex (1, 3, 4), true, ((mkRat (11127) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [437, 440, 412, 8, 63], ⟨areaIndex (2, 4, 8), true, ((mkRat (96191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [50, 402, 415, 17, 425], ⟨areaIndex (5, 6, 7), true, ((mkRat (1949) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [50, 403, 417, 17, 425], ⟨areaIndex (5, 6, 9), true, ((mkRat (109599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [45, 405, 49, 16, 421], ⟨areaIndex (4, 8, 9), true, ((mkRat (223599) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [443, 25, 453, 18, 444, 404, 65], ⟨areaIndex (5, 8, 9), true, ((mkRat (10961) 50000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [416, 25, 453, 402, 417, 404, 65], ⟨areaIndex (6, 8, 9), true, ((mkRat (162869) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [409, 22, 50, 439, 41, 19, 66], ⟨areaIndex (2, 5, 6), true, ((mkRat (104667) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [410, 22, 50, 11, 392, 19, 66], ⟨areaIndex (3, 5, 6), true, ((mkRat (9017) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [448, 31, 50, 0, 17, 449, 428], ⟨areaIndex (0, 4, 6), true, ((mkRat (171201) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [411, 436, 14, 31, 109, 34, 63], ⟨areaIndex (1, 6, 7), true, ((mkRat (5677) 31250))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [412, 436, 440, 31, 11, 34, 63], ⟨areaIndex (1, 6, 8), true, ((mkRat (39673) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [412, 446, 440, 418, 11, 409, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (312283) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 412, 404, 410, 19, 411, 63], ⟨areaIndex (5, 7, 8), true, ((mkRat (243431) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [28, 442, 450, 31, 36, 419, 71], ⟨areaIndex (3, 4, 6), true, ((mkRat (167547) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 49, 25, 412, 16, 47, 64], ⟨areaIndex (4, 7, 9), true, ((mkRat (88001) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [28, 49, 36, 39, 406, 45, 74], ⟨areaIndex (1, 3, 9), true, ((mkRat (6957) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 50, 449, 17, 1, 457, 63], ⟨areaIndex (1, 5, 6), true, ((mkRat (52019) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [7, 416, 437, 22, 8, 442, 63], ⟨areaIndex (2, 6, 8), true, ((mkRat (286989) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 453, 449, 405, 1, 49, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (257927) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [460, 436, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (12801) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [457, 447, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (388157) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [65, 448, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (344573) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [416, 458, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (459619) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 451], ⟨areaIndex (0, 6, 7), true, ((mkRat (19421) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 452], ⟨areaIndex (0, 6, 9), true, ((mkRat (295599) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 462], ⟨areaIndex (0, 7, 8), true, ((mkRat (429431) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 454], ⟨areaIndex (0, 8, 9), true, ((mkRat (20261) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [467, 29, 460], ⟨areaIndex (1, 2, 8), true, ((mkRat (289177) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [49, 465, 468], ⟨areaIndex (1, 3, 8), true, ((mkRat (462239) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [466, 432, 452], ⟨areaIndex (1, 5, 9), true, ((mkRat (320051) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [41, 456, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (290667) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [463, 457, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (404819) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 48, 464], ⟨areaIndex (3, 4, 7), true, ((mkRat (181001) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [45, 49, 453], ⟨areaIndex (3, 4, 8), true, ((mkRat (409599) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [49, 129, 455], ⟨areaIndex (3, 6, 8), true, ((mkRat (89683) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [50, 415, 451], ⟨areaIndex (4, 5, 7), true, ((mkRat (42567) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [58, 31, 470, 436, 14, 35, 482], ⟨areaIndex (4, 6, 7), true, ((mkRat (41651) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [58, 31, 470, 436, 472, 36, 483], ⟨areaIndex (4, 6, 8), true, ((mkRat (196961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [58, 31, 470, 436, 16, 422, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (162227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [430, 479, 20, 445, 7, 441, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (61401) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [430, 432, 474, 436, 7, 441, 39], ⟨areaIndex (2, 3, 6), true, ((mkRat (187727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 480, 448, 446, 87, 39, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (30957) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [64, 49, 476, 87, 64], ⟨areaIndex (0, 3, 9), false, ((mkRat (224609) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [64, 49, 476, 87, 1, 449, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (16171) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [65, 485, 18, 448, 8, 161], ⟨areaIndex (0, 2, 5), true, ((mkRat (127983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [141, 488, 474, 458, 141], ⟨areaIndex (0, 4, 6), false, ((mkRat (381509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [434, 454, 20, 19, 469, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (44973) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [434, 454, 20, 19, 472, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (172073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [434, 454, 20, 19, 63, 483, 45], ⟨areaIndex (3, 4, 5), false, ((mkRat (124129) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [73, 49, 468, 465, 58, 60], ⟨areaIndex (0, 1, 9), false, ((mkRat (217853) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [498, 50, 457, 463, 9, 497], ⟨areaIndex (0, 4, 6), true, ((mkRat (17203) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 453, 49, 45, 31, 34, 460], ⟨areaIndex (1, 6, 9), true, ((mkRat (10669) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [135, 454, 49, 491, 498, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (273179) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [435, 455, 49, 129, 64, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (311691) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [471, 451, 486, 50, 75, 135, 47], ⟨areaIndex (3, 6, 8), false, ((mkRat (599211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [77, 53, 487, 50, 464, 55, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (105109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [502, 452, 488, 50, 1, 496, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (221101) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (83999331521) 113375000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (11166385129) 22675000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [441, 70], ⟨areaIndex (2, 3, 4), true, ((mkRat (43887) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [459, 506, 473], ⟨areaIndex (0, 1, 7), true, ((mkRat (713501) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [460, 506, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (256233) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [461, 494, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (266633) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [49, 87, 476], ⟨areaIndex (0, 3, 8), true, ((mkRat (348641) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [487, 500, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (461991) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [490, 29, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (373727) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [48, 129, 505], ⟨areaIndex (3, 6, 7), true, ((mkRat (75243) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [50, 487, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (382961) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [50, 488, 452], ⟨areaIndex (4, 5, 9), true, ((mkRat (182413) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [509, 20, 6, 19, 503], ⟨areaIndex (0, 1, 5), true, ((mkRat (44997) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 18, 161, 497, 65], ⟨areaIndex (0, 2, 5), true, ((mkRat (15999) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 109, 497, 65], ⟨areaIndex (0, 3, 5), true, ((mkRat (1889) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [512, 20, 16, 19, 503], ⟨areaIndex (0, 4, 5), true, ((mkRat (172457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [513, 36, 28, 478, 71], ⟨areaIndex (1, 3, 4), true, ((mkRat (180451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [45, 511, 49, 9, 75], ⟨areaIndex (0, 3, 9), true, ((mkRat (3117) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [507, 512, 483, 8, 63], ⟨areaIndex (2, 4, 8), true, ((mkRat (389003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [463, 520, 50, 9, 498], ⟨areaIndex (0, 4, 6), true, ((mkRat (172133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [50, 473, 486, 17, 495], ⟨areaIndex (5, 6, 7), true, ((mkRat (126513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [50, 474, 488, 17, 495], ⟨areaIndex (5, 6, 9), true, ((mkRat (111603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [51, 508, 35, 475, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (22279) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [45, 476, 49, 16, 492], ⟨areaIndex (4, 8, 9), true, ((mkRat (227567) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [515, 25, 528, 18, 516, 475, 65], ⟨areaIndex (5, 8, 9), true, ((mkRat (223693) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [487, 25, 528, 473, 488, 475, 65], ⟨areaIndex (6, 8, 9), true, ((mkRat (83157) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [480, 22, 50, 510, 41, 19, 66], ⟨areaIndex (2, 5, 6), true, ((mkRat (26231) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [481, 22, 50, 511, 463, 19, 66], ⟨areaIndex (3, 5, 6), true, ((mkRat (29057) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [482, 506, 14, 31, 109, 34, 63], ⟨areaIndex (1, 6, 7), true, ((mkRat (36393) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [483, 506, 512, 31, 511, 34, 63], ⟨areaIndex (1, 6, 8), true, ((mkRat (40021) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [483, 518, 512, 489, 511, 480, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (78639) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 483, 475, 481, 19, 482, 63], ⟨areaIndex (5, 7, 8), true, ((mkRat (247743) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [28, 484, 523, 31, 36, 490, 71], ⟨areaIndex (3, 4, 6), true, ((mkRat (16943) 100000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 49, 25, 483, 16, 47, 64], ⟨areaIndex (4, 7, 9), true, ((mkRat (176451) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [28, 49, 36, 39, 477, 45, 74], ⟨areaIndex (1, 3, 9), true, ((mkRat (111997) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 50, 521, 17, 1, 532, 63], ⟨areaIndex (1, 5, 6), true, ((mkRat (2609) 25000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [7, 486, 507, 473, 8, 514, 63], ⟨areaIndex (2, 6, 7), true, ((mkRat (149507) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [7, 487, 507, 22, 8, 484, 63], ⟨areaIndex (2, 6, 8), true, ((mkRat (145097) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 528, 521, 476, 1, 49, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (10523) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [534, 506, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (257103) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [531, 518, 17], ⟨areaIndex (0, 2, 6), true, ((mkRat (81479) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [532, 519, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (77881) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [49, 522, 476], ⟨areaIndex (0, 3, 8), true, ((mkRat (174427) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [65, 520, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (137747) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [487, 524, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (231047) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 525], ⟨areaIndex (0, 6, 7), true, ((mkRat (312513) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 526], ⟨areaIndex (0, 6, 9), true, ((mkRat (297603) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 536], ⟨areaIndex (0, 7, 8), true, ((mkRat (433743) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 529], ⟨areaIndex (0, 8, 9), true, ((mkRat (409693) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [541, 29, 533], ⟨areaIndex (1, 2, 7), true, ((mkRat (573979) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [542, 29, 534], ⟨areaIndex (1, 2, 8), true, ((mkRat (583299) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [49, 539, 543], ⟨areaIndex (1, 3, 8), true, ((mkRat (58509) 125000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [540, 501, 526], ⟨areaIndex (1, 5, 9), true, ((mkRat (322653) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [41, 531, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (72731) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [537, 532, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (81543) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 48, 538], ⟨areaIndex (3, 4, 7), true, ((mkRat (362451) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [45, 49, 528], ⟨areaIndex (3, 4, 8), true, ((mkRat (413567) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [50, 486, 525], ⟨areaIndex (4, 5, 7), true, ((mkRat (53471) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [58, 31, 546, 506, 14, 35, 560], ⟨areaIndex (4, 6, 7), true, ((mkRat (52117) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [58, 31, 546, 506, 549, 36, 561], ⟨areaIndex (4, 6, 8), true, ((mkRat (198203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [58, 31, 546, 506, 16, 493, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (81527) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [499, 557, 20, 517, 7, 513, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (1537) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [499, 501, 551, 506, 7, 513, 39], ⟨areaIndex (2, 3, 6), true, ((mkRat (188873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 558, 520, 518, 522, 39, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (123979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [62, 41, 524, 545, 522, 39, 45], ⟨areaIndex (3, 6, 9), true, ((mkRat (102903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [64, 49, 553, 522, 64], ⟨areaIndex (0, 3, 9), false, ((mkRat (88949) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [64, 49, 553, 522, 1, 521, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (26163) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [65, 562, 18, 520, 8, 161], ⟨areaIndex (0, 2, 5), true, ((mkRat (128127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [141, 565, 551, 524, 141], ⟨areaIndex (0, 4, 6), false, ((mkRat (189339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [503, 529, 20, 19, 544, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (180247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [503, 529, 20, 19, 549, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (172473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [503, 529, 20, 19, 63, 561, 45], ⟨areaIndex (3, 4, 5), false, ((mkRat (619987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [73, 49, 543, 539, 58, 60], ⟨areaIndex (0, 1, 9), false, ((mkRat (435657) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [576, 50, 532, 537, 9, 575], ⟨areaIndex (0, 4, 6), true, ((mkRat (43211) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [75, 528, 49, 45, 9, 547], ⟨areaIndex (0, 3, 9), true, ((mkRat (24943) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 528, 49, 45, 31, 34, 534], ⟨areaIndex (1, 6, 9), true, ((mkRat (26729) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [135, 529, 49, 568, 576, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (546037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [504, 530, 49, 569, 64, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (311627) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [548, 525, 563, 50, 75, 135, 47], ⟨areaIndex (3, 6, 8), false, ((mkRat (299567) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [77, 53, 564, 50, 538, 55, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (52587) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [581, 526, 565, 50, 1, 574, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (110707) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (83999331521) 113375000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (11166385129) 22675000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [513, 70], ⟨areaIndex (2, 3, 4), true, ((mkRat (110137) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [533, 585, 550], ⟨areaIndex (0, 1, 7), true, ((mkRat (178973) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [535, 572, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (535683) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [48, 579, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (48193) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [49, 579, 553], ⟨areaIndex (0, 3, 8), true, ((mkRat (702237) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [564, 578, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (464047) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [567, 29, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (374873) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [48, 569, 584], ⟨areaIndex (3, 6, 7), true, ((mkRat (301077) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [49, 569, 530], ⟨areaIndex (3, 6, 8), true, ((mkRat (362217) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [50, 564, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (384203) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [50, 565, 526], ⟨areaIndex (4, 5, 9), true, ((mkRat (367657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [7, 14, 8, 589, 63], ⟨areaIndex (0, 2, 7), true, ((mkRat (335007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 18, 597, 575, 65], ⟨areaIndex (0, 2, 5), true, ((mkRat (64097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 589, 575, 65], ⟨areaIndex (0, 3, 5), true, ((mkRat (151369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [591, 20, 16, 19, 582], ⟨areaIndex (0, 4, 5), true, ((mkRat (108) 625))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [592, 36, 28, 556, 71], ⟨areaIndex (1, 3, 4), true, ((mkRat (91181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [28, 527, 554, 36, 71], ⟨areaIndex (1, 4, 7), true, ((mkRat (93089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [45, 590, 49, 9, 75], ⟨areaIndex (0, 3, 9), true, ((mkRat (50033) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [586, 591, 561, 8, 63], ⟨areaIndex (2, 4, 8), true, ((mkRat (98157) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [537, 600, 50, 9, 576], ⟨areaIndex (0, 4, 6), true, ((mkRat (172933) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [50, 550, 563, 17, 573], ⟨areaIndex (5, 6, 7), true, ((mkRat (31987) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [50, 551, 565, 17, 573], ⟨areaIndex (5, 6, 9), true, ((mkRat (113133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [51, 587, 602, 552, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (112089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [45, 553, 49, 16, 570], ⟨areaIndex (4, 8, 9), true, ((mkRat (230791) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [595, 25, 609, 18, 596, 552, 65], ⟨areaIndex (5, 8, 9), true, ((mkRat (28383) 125000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [564, 25, 609, 550, 565, 552, 65], ⟨areaIndex (6, 8, 9), true, ((mkRat (2641) 15625))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [558, 22, 50, 588, 41, 19, 66], ⟨areaIndex (2, 5, 6), true, ((mkRat (10523) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [559, 22, 50, 590, 537, 19, 66], ⟨areaIndex (3, 5, 6), true, ((mkRat (146399) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [560, 585, 14, 31, 589, 34, 63], ⟨areaIndex (1, 6, 7), true, ((mkRat (7289) 40000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [561, 585, 591, 31, 590, 34, 63], ⟨areaIndex (1, 6, 8), true, ((mkRat (201779) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [561, 598, 591, 566, 590, 558, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (79279) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 561, 552, 559, 19, 560, 63], ⟨areaIndex (5, 7, 8), true, ((mkRat (50237) 200000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [28, 594, 604, 31, 36, 567, 71], ⟨areaIndex (3, 4, 6), true, ((mkRat (17099) 100000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 49, 25, 561, 16, 47, 64], ⟨areaIndex (4, 7, 9), true, ((mkRat (4421) 25000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [28, 49, 36, 39, 555, 45, 74], ⟨areaIndex (1, 3, 9), true, ((mkRat (112579) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [7, 563, 586, 550, 8, 593, 63], ⟨areaIndex (2, 6, 7), true, ((mkRat (149883) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [7, 564, 586, 22, 8, 594, 63], ⟨areaIndex (2, 6, 8), true, ((mkRat (292829) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 609, 601, 553, 1, 49, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (133619) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [615, 585, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (516193) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [612, 598, 17], ⟨areaIndex (0, 2, 6), true, ((mkRat (40803) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [613, 599, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (24423) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [49, 603, 553], ⟨areaIndex (0, 3, 8), true, ((mkRat (28113) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [65, 600, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (86049) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [564, 605, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (58017) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 606], ⟨areaIndex (0, 6, 7), true, ((mkRat (78487) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 607], ⟨areaIndex (0, 6, 9), true, ((mkRat (299133) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 617], ⟨areaIndex (0, 7, 8), true, ((mkRat (87437) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 610], ⟨areaIndex (0, 8, 9), true, ((mkRat (51633) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [621, 29, 614], ⟨areaIndex (1, 2, 7), true, ((mkRat (574991) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [622, 29, 615], ⟨areaIndex (1, 2, 8), true, ((mkRat (73451) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [49, 620, 623], ⟨areaIndex (1, 3, 8), true, ((mkRat (472817) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [41, 612, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (29123) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [618, 613, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (410389) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 48, 619], ⟨areaIndex (3, 4, 7), true, ((mkRat (9071) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [45, 49, 609], ⟨areaIndex (3, 4, 8), true, ((mkRat (416791) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [50, 563, 606], ⟨areaIndex (4, 5, 7), true, ((mkRat (53677) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [58, 31, 626, 585, 14, 602, 639], ⟨areaIndex (4, 6, 7), true, ((mkRat (2087) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [58, 31, 626, 585, 629, 36, 640], ⟨areaIndex (4, 6, 8), true, ((mkRat (199207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [58, 31, 626, 585, 16, 571, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (163669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [577, 580, 631, 585, 7, 592, 39], ⟨areaIndex (2, 3, 6), true, ((mkRat (18977) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 637, 600, 598, 603, 39, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (621) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [62, 41, 605, 625, 603, 39, 45], ⟨areaIndex (3, 6, 9), true, ((mkRat (102963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [64, 49, 633, 603, 64], ⟨areaIndex (0, 3, 9), false, ((mkRat (220687) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [64, 49, 633, 603, 1, 601, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (3299) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [65, 641, 18, 600, 8, 597], ⟨areaIndex (0, 2, 5), true, ((mkRat (32077) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [141, 644, 631, 605, 141], ⟨areaIndex (0, 4, 6), false, ((mkRat (376533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [582, 610, 20, 19, 624, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (180581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [582, 610, 20, 19, 629, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (172813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [582, 610, 20, 19, 63, 640, 45], ⟨areaIndex (3, 4, 5), false, ((mkRat (61943) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [73, 49, 623, 620, 58, 60], ⟨areaIndex (0, 1, 9), false, ((mkRat (871231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [654, 50, 613, 618, 9, 653], ⟨areaIndex (0, 4, 6), true, ((mkRat (21691) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [75, 609, 49, 45, 9, 627], ⟨areaIndex (0, 3, 9), true, ((mkRat (12513) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 609, 49, 45, 31, 34, 615], ⟨areaIndex (1, 6, 9), true, ((mkRat (107133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [135, 610, 49, 646, 654, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (68221) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [583, 611, 49, 647, 64, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (623117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [628, 606, 642, 50, 75, 135, 47], ⟨areaIndex (3, 6, 8), false, ((mkRat (599067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [659, 607, 644, 50, 1, 652, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (55419) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (83999331521) 113375000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (11166385129) 22675000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [592, 70], ⟨areaIndex (2, 3, 4), true, ((mkRat (220949) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [615, 662, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (103291) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [616, 650, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (67303) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [48, 657, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (12069) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [49, 657, 633], ⟨areaIndex (0, 3, 8), true, ((mkRat (22071) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [642, 656, 630], ⟨areaIndex (0, 4, 7), true, ((mkRat (43511) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [643, 656, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (93147) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [645, 29, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (37577) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [49, 647, 611], ⟨areaIndex (3, 6, 8), true, ((mkRat (364987) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [50, 643, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (385207) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [50, 644, 607], ⟨areaIndex (4, 5, 9), true, ((mkRat (184901) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [664, 20, 6, 19, 660], ⟨areaIndex (0, 1, 5), true, ((mkRat (180659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [7, 668, 8, 666, 63], ⟨areaIndex (0, 2, 7), true, ((mkRat (13427) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 18, 675, 653, 65], ⟨areaIndex (0, 2, 5), true, ((mkRat (64217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 666, 653, 65], ⟨areaIndex (0, 3, 5), true, ((mkRat (75813) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [669, 20, 16, 19, 660], ⟨areaIndex (0, 4, 5), true, ((mkRat (17309) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [670, 36, 28, 636, 71], ⟨areaIndex (1, 3, 4), true, ((mkRat (183913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [28, 608, 634, 36, 71], ⟨areaIndex (1, 4, 7), true, ((mkRat (46703) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [45, 667, 49, 9, 75], ⟨areaIndex (0, 3, 9), true, ((mkRat (12541) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [663, 669, 640, 8, 63], ⟨areaIndex (2, 4, 8), true, ((mkRat (395577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [618, 678, 50, 9, 654], ⟨areaIndex (0, 4, 6), true, ((mkRat (43401) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [50, 630, 642, 17, 651], ⟨areaIndex (5, 6, 7), true, ((mkRat (2017) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [50, 631, 644, 17, 651], ⟨areaIndex (5, 6, 9), true, ((mkRat (114307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [45, 633, 49, 16, 648], ⟨areaIndex (4, 8, 9), true, ((mkRat (14579) 62500))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [672, 25, 686, 18, 673, 632, 65], ⟨areaIndex (5, 8, 9), true, ((mkRat (14357) 62500))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [643, 25, 686, 630, 644, 632, 65], ⟨areaIndex (6, 8, 9), true, ((mkRat (10697) 62500))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [637, 22, 50, 665, 41, 19, 66], ⟨areaIndex (2, 5, 6), true, ((mkRat (52789) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [638, 22, 50, 667, 618, 19, 66], ⟨areaIndex (3, 5, 6), true, ((mkRat (29469) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [640, 662, 669, 31, 667, 34, 63], ⟨areaIndex (1, 6, 8), true, ((mkRat (101573) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [17, 640, 22, 638, 19, 618, 63], ⟨areaIndex (5, 6, 8), true, ((mkRat (93639) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 640, 632, 638, 19, 639, 63], ⟨areaIndex (5, 7, 8), true, ((mkRat (254119) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [28, 671, 682, 31, 36, 645, 71], ⟨areaIndex (3, 4, 6), true, ((mkRat (43059) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [668, 49, 25, 640, 16, 47, 64], ⟨areaIndex (4, 7, 9), true, ((mkRat (177371) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [28, 49, 36, 39, 635, 45, 74], ⟨areaIndex (1, 3, 9), true, ((mkRat (113087) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 50, 679, 17, 1, 690, 63], ⟨areaIndex (1, 5, 6), true, ((mkRat (52439) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 686, 679, 633, 1, 49, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (270467) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [691, 662, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (258911) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [689, 676, 17], ⟨areaIndex (0, 2, 6), true, ((mkRat (81753) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [690, 677, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (391971) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [49, 681, 633], ⟨areaIndex (0, 3, 8), true, ((mkRat (4417) 6250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [642, 683, 630], ⟨areaIndex (0, 4, 7), true, ((mkRat (174063) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [643, 683, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (465811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 684], ⟨areaIndex (0, 6, 7), true, ((mkRat (19693) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 685], ⟨areaIndex (0, 6, 9), true, ((mkRat (300307) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 693], ⟨areaIndex (0, 7, 8), true, ((mkRat (440119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 687], ⟨areaIndex (0, 8, 9), true, ((mkRat (12991) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [49, 696, 698], ⟨areaIndex (1, 3, 8), true, ((mkRat (238277) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [697, 658, 685], ⟨areaIndex (1, 5, 9), true, ((mkRat (163159) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [41, 689, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (145789) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [694, 690, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (412581) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 48, 695], ⟨areaIndex (3, 4, 7), true, ((mkRat (363371) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [45, 49, 686], ⟨areaIndex (3, 4, 8), true, ((mkRat (6551) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [58, 31, 701, 662, 703, 680, 713], ⟨areaIndex (4, 6, 7), true, ((mkRat (41863) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [58, 31, 701, 662, 704, 36, 714], ⟨areaIndex (4, 6, 8), true, ((mkRat (49999) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [58, 31, 701, 662, 16, 649, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (41041) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [655, 710, 20, 674, 7, 670, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (7699) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [655, 658, 706, 662, 7, 670, 39], ⟨areaIndex (2, 3, 6), true, ((mkRat (47617) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 711, 678, 676, 681, 39, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (12439) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [62, 41, 683, 700, 681, 39, 45], ⟨areaIndex (3, 6, 9), true, ((mkRat (25753) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [64, 49, 708, 681, 64], ⟨areaIndex (0, 3, 9), false, ((mkRat (219363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [141, 717, 706, 683, 141], ⟨areaIndex (0, 4, 6), false, ((mkRat (23429) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [660, 687, 20, 19, 699, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (2826) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [660, 687, 20, 19, 704, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (173101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [660, 687, 20, 19, 63, 714, 45], ⟨areaIndex (3, 4, 5), false, ((mkRat (618979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [726, 50, 690, 694, 9, 725], ⟨areaIndex (0, 4, 6), true, ((mkRat (87041) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [75, 686, 49, 45, 9, 702], ⟨areaIndex (0, 3, 9), true, ((mkRat (100357) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [135, 687, 49, 720, 726, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (10911) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [661, 688, 49, 721, 64, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (623003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [729, 685, 717, 50, 1, 724, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (55473) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [48, 728, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (193357) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [49, 728, 708], ⟨areaIndex (0, 3, 8), true, ((mkRat (354713) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [715, 727, 705], ⟨areaIndex (0, 4, 7), true, ((mkRat (139697) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [716, 727, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (233539) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [719, 29, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (94117) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [50, 716, 692], ⟨areaIndex (4, 5, 8), true, ((mkRat (77327) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [50, 717, 685], ⟨areaIndex (4, 5, 9), true, ((mkRat (371471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [7, 734, 8, 732, 63], ⟨areaIndex (0, 2, 7), true, ((mkRat (168123) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 18, 739, 725, 65], ⟨areaIndex (0, 2, 5), true, ((mkRat (128639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 732, 725, 65], ⟨areaIndex (0, 3, 5), true, ((mkRat (30367) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [735, 20, 16, 19, 730], ⟨areaIndex (0, 4, 5), true, ((mkRat (86661) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [736, 36, 28, 709, 71], ⟨areaIndex (1, 3, 4), true, ((mkRat (185133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [45, 733, 49, 9, 75], ⟨areaIndex (0, 3, 9), true, ((mkRat (100533) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [694, 742, 50, 9, 726], ⟨areaIndex (0, 4, 6), true, ((mkRat (2721) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [50, 705, 715, 17, 723], ⟨areaIndex (5, 6, 7), true, ((mkRat (130099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [50, 706, 717, 17, 723], ⟨areaIndex (5, 6, 9), true, ((mkRat (11523) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [45, 708, 49, 16, 722], ⟨areaIndex (4, 8, 9), true, ((mkRat (235233) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [737, 25, 748, 18, 738, 707, 65], ⟨areaIndex (5, 8, 9), true, ((mkRat (4639) 20000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [716, 25, 748, 705, 717, 707, 65], ⟨areaIndex (6, 8, 9), true, ((mkRat (17289) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [712, 22, 50, 733, 694, 19, 66], ⟨areaIndex (3, 5, 6), true, ((mkRat (148099) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [714, 740, 735, 718, 733, 711, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (3211) 10000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [17, 714, 22, 712, 19, 694, 63], ⟨areaIndex (5, 6, 8), true, ((mkRat (47097) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [734, 49, 25, 714, 16, 47, 64], ⟨areaIndex (4, 7, 9), true, ((mkRat (2223) 12500))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 748, 743, 708, 1, 49, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (34129) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [752, 740, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (542739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [751, 741, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (196467) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [49, 744, 708], ⟨areaIndex (0, 3, 8), true, ((mkRat (354889) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [715, 745, 705], ⟨areaIndex (0, 4, 7), true, ((mkRat (698547) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [716, 745, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (23357) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 746], ⟨areaIndex (0, 6, 7), true, ((mkRat (316099) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 48, 754], ⟨areaIndex (3, 4, 7), true, ((mkRat (1137) 3125))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [45, 49, 748], ⟨areaIndex (3, 4, 8), true, ((mkRat (421233) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [49, 720, 749], ⟨areaIndex (3, 5, 8), true, ((mkRat (22467) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [49, 721, 750], ⟨areaIndex (3, 6, 8), true, ((mkRat (184451) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [50, 716, 753], ⟨areaIndex (4, 5, 8), true, ((mkRat (38719) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [50, 717, 747], ⟨areaIndex (4, 5, 9), true, ((mkRat (186197) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [58, 31, 757, 731, 760, 36, 763], ⟨areaIndex (4, 6, 8), true, ((mkRat (200627) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 739 (0, 2, 7) true, [((mkRat (-168123) 500000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 756 (0, 2, 8) true, [((mkRat (-542739) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 8 (0, 2, 4) true, [((mkRat (-347) 500), []), (1, [1])]⟩,
    ⟨.endpoint 758 (0, 3, 8) true, [((mkRat (-354889) 500000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 759 (0, 4, 7) false, [((mkRat (-698547) 1000000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 736 (1, 2, 3) true, [((mkRat (-94117) 250000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 47 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 762 (3, 4, 7) false, [((mkRat (-4262) 3125), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 51 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 766 (4, 5, 8) true, [((mkRat (-38719) 100000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 768 (4, 6, 8) true, [((mkRat (-200627) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 48 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 748 (4, 8, 9) false, [((mkRat (-235233) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 45 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 6 (0, 1, 9) false, [((mkRat (-347) 500), []), (1, [0, 12])]⟩,
    ⟨.endpoint 50 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 18 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 19 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 16 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 755 (1, 8, 9) false, [((mkRat (-34129) 125000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 764 (3, 5, 8) false, [((mkRat (-22467) 50000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 765 (3, 6, 8) false, [((mkRat (-184451) 500000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 767 (4, 5, 9) true, [((mkRat (-186197) 500000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 761 (0, 6, 7) false, [((mkRat (-316099) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 36 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩],
    [⟨0, 1, true, ((mkRat (190581) 500000))⟩,
    ⟨1, 1, true, ((mkRat (542739) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (347) 500))⟩,
    ⟨3, 11, true, ((mkRat (38117) 50000))⟩,
    ⟨4, 8, true, ((mkRat (148871) 200000))⟩,
    ⟨5, 2, true, ((mkRat (50769) 500000))⟩,
    ⟨6, 10, false, ((mkRat (176173) 200000))⟩,
    ⟨7, 9, true, ((mkRat (125671) 250000))⟩,
    ⟨8, 9, false, ((mkRat (22049) 25000))⟩,
    ⟨9, 5, false, ((mkRat (254279) 500000))⟩,
    ⟨9, 10, true, ((mkRat (114467) 200000))⟩,
    ⟨10, 7, false, ((mkRat (372677) 500000))⟩,
    ⟨11, 12, false, ((mkRat (440417) 500000))⟩,
    ⟨12, 13, false, ((mkRat (70143) 100000))⟩,
    ⟨13, 13, true, ((mkRat (161059) 500000))⟩,
    ⟨14, 0, true, ((mkRat (787889) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (15149) 62500))⟩,
    ⟨16, 5, true, ((mkRat (38873) 200000))⟩,
    ⟨17, 4, true, ((mkRat (204241) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (180989) 250000))⟩,
    ⟨19, 13, false, ((mkRat (345021) 500000))⟩,
    ⟨20, 4, false, ((mkRat (48757) 100000))⟩,
    ⟨21, 6, false, ((mkRat (546051) 1000000))⟩,
    ⟨22, 5, false, ((mkRat (100483) 200000))⟩,
    ⟨23, 7, true, ((mkRat (437941) 1000000))⟩,
    ⟨24, 3, false, ((mkRat (396743) 1000000))⟩,
    ⟨25, 10, false, ((mkRat (440417) 500000))⟩,
    ⟨3, 11, true, ((mkRat (767891) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (46581) 62500))⟩,
    ⟨26, 0, false, ((mkRat (249529) 250000))⟩,
    ⟨9, 10, true, ((mkRat (286801) 500000))⟩,
    ⟨10, 7, false, ((mkRat (11646) 15625))⟩,
    ⟨15, 6, true, ((mkRat (243599) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (48917) 250000))⟩,
    ⟨17, 4, true, ((mkRat (41047) 200000))⟩,
    ⟨19, 13, false, ((mkRat (690031) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (243697) 500000))⟩,
    ⟨21, 6, false, ((mkRat (544789) 1000000))⟩,
    ⟨22, 5, false, ((mkRat (124727) 250000))⟩,
    ⟨23, 7, true, ((mkRat (54819) 125000))⟩,
    ⟨27, 1, false, ((mkRat (249529) 250000))⟩,
    ⟨3, 11, true, ((mkRat (38401) 50000))⟩,
    ⟨28, 3, true, ((mkRat (3727) 40000))⟩,
    ⟨5, 2, true, ((mkRat (102369) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (880707) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (503593) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (88191) 100000))⟩,
    ⟨26, 0, false, ((mkRat (99801) 100000))⟩,
    ⟨9, 10, true, ((mkRat (114911) 200000))⟩,
    ⟨10, 7, false, ((mkRat (372623) 500000))⟩,
    ⟨11, 12, false, ((mkRat (8807) 10000))⟩,
    ⟨13, 13, true, ((mkRat (64603) 200000))⟩,
    ⟨14, 0, true, ((mkRat (788009) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (244291) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (98177) 500000))⟩,
    ⟨17, 4, true, ((mkRat (25727) 125000))⟩,
    ⟨18, 12, true, ((mkRat (11314) 15625))⟩,
    ⟨19, 13, false, ((mkRat (344993) 500000))⟩,
    ⟨20, 4, false, ((mkRat (243463) 500000))⟩,
    ⟨21, 6, false, ((mkRat (10887) 20000))⟩,
    ⟨22, 5, false, ((mkRat (248801) 500000))⟩,
    ⟨23, 7, true, ((mkRat (219561) 500000))⟩,
    ⟨27, 1, false, ((mkRat (99801) 100000))⟩,
    ⟨24, 2, false, ((mkRat (201153) 500000))⟩,
    ⟨24, 3, false, ((mkRat (49523) 125000))⟩],
    [((mkRat (788009) 1000000), (mkRat (99801) 100000)), ((mkRat (347) 500), (mkRat (99801) 100000)), ((mkRat (102369) 1000000), (mkRat (201153) 500000)), ((mkRat (3727) 40000), (mkRat (49523) 125000)), ((mkRat (25727) 125000), (mkRat (243463) 500000)), ((mkRat (98177) 500000), (mkRat (248801) 500000)), ((mkRat (244291) 1000000), (mkRat (10887) 20000)), ((mkRat (219561) 500000), (mkRat (372623) 500000)), ((mkRat (46581) 62500), 1), ((mkRat (503593) 1000000), (mkRat (88191) 100000)), ((mkRat (114911) 200000), (mkRat (880707) 1000000)), ((mkRat (38401) 50000), 1), ((mkRat (11314) 15625), (mkRat (8807) 10000)), ((mkRat (64603) 200000), (mkRat (344993) 500000))]⟩⟩

def bittt_node_rpmpmmpmpmmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-2201267289) 10000000000)),
    .box (0, 3, 9) true ((mkRat (156479471) 5000000000)),
    .box (0, 4, 5) false ((mkRat (-542128077) 62500000000)),
    .box (0, 4, 6) false ((mkRat (3185221329) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-28170911661) 62500000000)),
    .box (0, 6, 9) false ((mkRat (14406848847) 250000000000)),
    .box (0, 8, 9) false ((mkRat (25777645091) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-4900328901) 100000000000)),
    .box (1, 3, 5) false ((mkRat (543111783) 12500000000)),
    .box (1, 5, 7) true ((mkRat (-4871851891) 62500000000)),
    .box (1, 5, 8) true ((mkRat (-157121630071) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (4033780343) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-2737736663) 200000000000)),
    .box (1, 8, 9) false ((mkRat (19980831) 781250000)),
    .box (2, 4, 5) true ((mkRat (1837954433) 20000000000)),
    .box (2, 4, 9) false ((mkRat (7951517461) 100000000000)),
    .box (2, 5, 7) false ((mkRat (-57176595833) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-9960090259) 100000000000)),
    .box (2, 5, 9) false ((mkRat (-224903469) 7812500000)),
    .box (2, 6, 7) false ((mkRat (-2507868921) 62500000000)),
    .box (2, 6, 8) false ((mkRat (-2591828453) 100000000000)),
    .box (2, 6, 9) false ((mkRat (7199290993) 125000000000)),
    .box (3, 4, 5) true ((mkRat (-102143962469) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-36773784529) 250000000000)),
    .box (3, 5, 9) false ((mkRat (11158023891) 125000000000)),
    .box (3, 6, 8) false ((mkRat (-103677379) 5000000000)),
    .box (4, 5, 7) true ((mkRat (-65174103291) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-50409927823) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (57835994991) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (14700219343) 250000000000)),
    .box (6, 8, 9) false ((mkRat (1263088127) 50000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .capacity ⟨(0, 6, 9), [5], 7, ((6, 7, 9), false)⟩ false ((mkRat (115485698967) 200000000000)),
    .capacity ⟨(2, 3, 7), [], 9, ((2, 7, 9), true)⟩ true ((mkRat (2067291717) 7812500000)),
    .capacity ⟨(3, 5, 7), [9], 6, ((5, 6, 7), false)⟩ false ((mkRat (77387373693) 125000000000))],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (273439123) 500000000))),
    (.floor (0, 1, 3) false, ((mkRat (788009) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (20273107543) 125000000000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (90550902199) 200000000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 2, 5) true, ((mkRat (34067419) 250000000))),
    (.floor (0, 2, 8) true, ((mkRat (13325147) 25000000))),
    (.floor (0, 2, 9) true, ((mkRat (22417241) 100000000))),
    (.floor (0, 3, 4) true, ((mkRat (52538299981) 62500000000))),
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
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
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
    (.cap (0, 1, 2) false .box, ((mkRat (9960239601) 10000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (99801) 100000))),
    (.cap (0, 1, 7) false .box, ((mkRat (99801) 100000))),
    (.cap (0, 1, 8) false .box, ((mkRat (87895439307) 100000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (878947407) 1000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (20075270553) 50000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (99801) 100000))),
    (.cap (0, 2, 7) true .box, ((mkRat (8801549991) 10000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (39618470737) 40000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (188236675841) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (38123108889) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (1618293473) 2000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (6804824619) 8000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (142131624777) 200000000000))),
    (.cap (0, 8, 9) false .box, ((mkRat (27804404667) 40000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (9134241) 15625000))),
    (.cap (1, 2, 4) true .box, ((mkRat (261882847783) 500000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (4587183) 5000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (905574180273) 1000000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (10610165399) 15625000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (20395973687) 25000000000))),
    (.cap (1, 5, 8) true .box, ((mkRat (176748258383) 250000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (3343494303) 4000000000))),
    (.cap (2, 5, 7) false .box, ((mkRat (17490850963) 25000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (28276290693) 40000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (176728284173) 250000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (77387373693) 125000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (79112117709) 125000000000)))], #[⟨.relation (.fan (0, 2, 6) 5), [49, 9, 20], ⟨areaIndex (0, 2, 6), true, ((mkRat (322269) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [50, 11, 28], ⟨areaIndex (0, 2, 7), true, ((mkRat (102543) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [75, 58, 29], ⟨areaIndex (0, 3, 9), false, ((mkRat (17787) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [12, 26, 15, 16, 78], ⟨areaIndex (0, 3, 6), true, ((mkRat (285891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [13, 22, 14, 21, 79], ⟨areaIndex (0, 3, 5), true, ((mkRat (127331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [18, 23, 19, 22, 80], ⟨areaIndex (0, 4, 5), true, ((mkRat (130179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [33, 1, 36, 0, 81], ⟨areaIndex (0, 1, 6), true, ((mkRat (212361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [30, 40, 31, 38, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (11461) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 7⟩), [34, 36, 33, 37, 81], ⟨areaIndex (1, 6, 7), true, ((mkRat (15479) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [31, 43, 34, 40, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (24981) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [52, 1, 101, 14, 74], ⟨areaIndex (1, 3, 8), true, ((mkRat (302277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [46, 12, 53, 7, 96], ⟨areaIndex (2, 3, 4), true, ((mkRat (4767) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [53, 14, 58, 12, 91], ⟨areaIndex (0, 3, 9), true, ((mkRat (20189) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [52, 2, 40, 12, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (128683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [105, 19, 53, 8, 74], ⟨areaIndex (2, 4, 9), true, ((mkRat (10753) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [60, 4, 103, 27, 76], ⟨areaIndex (1, 7, 8), true, ((mkRat (9697) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [53, 29, 58, 19, 96], ⟨areaIndex (4, 8, 9), true, ((mkRat (7949) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [107, 24, 39, 13, 36, 17, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (126643) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [30, 25, 36, 10, 33, 14, 69], ⟨areaIndex (2, 3, 6), true, ((mkRat (79673) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [47, 25, 59, 10, 48, 22, 77], ⟨areaIndex (2, 5, 6), true, ((mkRat (104017) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [51, 25, 59, 14, 111, 22, 77], ⟨areaIndex (3, 5, 6), true, ((mkRat (31597) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [107, 26, 39, 106, 36, 19, 70], ⟨areaIndex (3, 4, 6), true, ((mkRat (135639) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 7), [20, 34, 24, 32, 21, 33, 66], ⟨areaIndex (5, 6, 7), true, ((mkRat (99533) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [99, 36, 59, 1, 20, 107, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (1147) 8000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 8), [21, 104, 27, 35, 22, 37, 67], ⟨areaIndex (5, 7, 8), true, ((mkRat (66081) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [52, 100, 18, 36, 14, 39, 74], ⟨areaIndex (1, 6, 8), true, ((mkRat (151179) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [53, 100, 19, 36, 106, 39, 74], ⟨areaIndex (1, 6, 9), true, ((mkRat (104059) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [53, 9, 19, 44, 106, 47, 74], ⟨areaIndex (2, 5, 9), true, ((mkRat (33707) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [53, 94, 19, 112, 106, 48, 74], ⟨areaIndex (2, 6, 9), true, ((mkRat (160867) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [12, 50, 53, 95, 19, 45, 88], ⟨areaIndex (0, 3, 9), true, ((mkRat (108189) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [4, 58, 28, 104, 6, 56, 75], ⟨areaIndex (1, 7, 9), true, ((mkRat (167019) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [17, 58, 28, 52, 19, 56, 75], ⟨areaIndex (4, 7, 9), true, ((mkRat (164719) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [31, 57, 103, 46, 34, 53, 88], ⟨areaIndex (1, 3, 9), true, ((mkRat (59687) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [5, 125, 29, 103, 6, 60, 76], ⟨areaIndex (1, 8, 9), true, ((mkRat (175219) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [36, 18, 97, 40, 100, 52, 67], ⟨areaIndex (4, 6, 8), true, ((mkRat (56003) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [1, 59, 107, 20, 2, 114, 74], ⟨areaIndex (1, 5, 6), true, ((mkRat (4897) 50000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 7 8), [109, 23, 27, 42, 5, 63, 68], ⟨areaIndex (5, 8, 9), true, ((mkRat (64611) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [7, 128, 105, 25, 8, 54, 74], ⟨areaIndex (2, 6, 8), true, ((mkRat (22033) 100000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [109, 26, 27, 120, 5, 64, 68], ⟨areaIndex (6, 8, 9), true, ((mkRat (98389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [119, 100, 25], ⟨areaIndex (0, 1, 8), true, ((mkRat (22827) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [113, 9, 20], ⟨areaIndex (0, 2, 6), true, ((mkRat (166643) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [114, 98, 20], ⟨areaIndex (0, 3, 6), true, ((mkRat (346719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [57, 123, 28], ⟨areaIndex (0, 3, 7), true, ((mkRat (201189) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [58, 75, 123], ⟨areaIndex (0, 8, 9), false, ((mkRat (315903) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [128, 117, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (348381) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [21, 20, 116], ⟨areaIndex (0, 6, 7), true, ((mkRat (285533) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [21, 22, 118], ⟨areaIndex (0, 7, 8), true, ((mkRat (159081) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [22, 23, 130], ⟨areaIndex (0, 8, 9), true, ((mkRat (157611) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [112, 33, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (172673) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [131, 33, 119], ⟨areaIndex (1, 2, 8), true, ((mkRat (464509) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 126, 127], ⟨areaIndex (1, 3, 8), true, ((mkRat (387593) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [129, 102, 116], ⟨areaIndex (1, 5, 7), true, ((mkRat (352263) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [129, 119, 61], ⟨areaIndex (1, 5, 8), true, ((mkRat (342119) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [129, 120, 62], ⟨areaIndex (1, 5, 9), true, ((mkRat (294999) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [48, 113, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (290017) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [108, 50, 125], ⟨areaIndex (2, 4, 7), true, ((mkRat (429767) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 7, 9)), [50, 121, 63], ⟨areaIndex (2, 5, 7), true, ((mkRat (80207) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [115, 114, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (355027) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [53, 57, 125], ⟨areaIndex (3, 4, 7), true, ((mkRat (350719) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [53, 58, 110], ⟨areaIndex (3, 4, 8), true, ((mkRat (17249) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [58, 55, 132], ⟨areaIndex (3, 6, 8), true, ((mkRat (284389) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [59, 128, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (149003) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 36, 135, 100, 17, 103, 152], ⟨areaIndex (4, 6, 7), true, ((mkRat (26081) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 36, 135, 100, 138, 40, 153], ⟨areaIndex (4, 6, 8), true, ((mkRat (34083) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 36, 135, 100, 19, 41, 53], ⟨areaIndex (4, 6, 9), true, ((mkRat (37251) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 3, false⟩, [68, 145, 21, 3, 1, 136], ⟨areaIndex (0, 3, 5), true, ((mkRat (6941) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [70, 147, 23, 3, 7, 142, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (1197) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [70, 120, 26, 100, 7, 142, 46], ⟨areaIndex (2, 3, 6), true, ((mkRat (1731) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [72, 148, 99, 9, 123, 46, 53], ⟨areaIndex (3, 5, 9), true, ((mkRat (128853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [72, 48, 117, 134, 123, 46, 53], ⟨areaIndex (3, 6, 9), true, ((mkRat (104497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [74, 151, 99, 159, 140, 56, 60], ⟨areaIndex (5, 7, 8), true, ((mkRat (43427) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [75, 58, 141, 123, 75], ⟨areaIndex (0, 3, 9), false, ((mkRat (266481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [78, 158, 26, 117, 140, 60, 65], ⟨areaIndex (6, 7, 8), true, ((mkRat (66221) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [79, 164, 22, 21, 75, 56], ⟨areaIndex (3, 5, 8), false, ((mkRat (341339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [79, 164, 22, 21, 76, 60], ⟨areaIndex (4, 5, 7), false, ((mkRat (34573) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [137, 130, 23, 22, 133, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (42339) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [137, 130, 23, 22, 138, 19], ⟨areaIndex (0, 4, 5), true, ((mkRat (30687) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [137, 130, 23, 22, 67, 144, 126], ⟨areaIndex (1, 3, 5), false, ((mkRat (314789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [137, 130, 23, 22, 74, 153, 53], ⟨areaIndex (3, 4, 5), false, ((mkRat (634407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 3, true⟩, [81, 161, 36, 33, 67, 7], ⟨areaIndex (0, 3, 6), false, ((mkRat (332839) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 7, true⟩, [81, 161, 36, 33, 83, 45], ⟨areaIndex (2, 6, 7), false, ((mkRat (30537) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [86, 58, 127, 126, 67, 69], ⟨areaIndex (0, 1, 9), false, ((mkRat (108353) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 7, 9, true⟩, [87, 61, 119, 129, 124, 63, 65], ⟨areaIndex (6, 7, 9), true, ((mkRat (6421) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 5), 9, 1, 8, true⟩, [89, 63, 50, 121, 143, 146, 109], ⟨areaIndex (1, 8, 9), true, ((mkRat (44603) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 6), 9, 1, 4, true⟩, [174, 176, 50, 122, 31, 39, 103], ⟨areaIndex (1, 4, 9), true, ((mkRat (126111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [172, 59, 114, 115, 91, 167], ⟨areaIndex (3, 6, 8), false, ((mkRat (598103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [90, 125, 57, 53, 160, 148, 150], ⟨areaIndex (2, 5, 9), true, ((mkRat (84283) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [91, 110, 58, 53, 7, 8, 10], ⟨areaIndex (0, 2, 9), true, ((mkRat (3593) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [91, 110, 58, 53, 74, 77], ⟨areaIndex (0, 4, 9), false, ((mkRat (418153) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [92, 63, 57, 162, 153, 155, 60], ⟨areaIndex (4, 8, 9), true, ((mkRat (161647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [92, 63, 57, 162, 154, 61, 166], ⟨areaIndex (6, 8, 9), true, ((mkRat (129959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [167, 130, 58, 162, 172, 93], ⟨areaIndex (4, 5, 9), false, ((mkRat (273849) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [179, 184, 58, 163, 75, 25], ⟨areaIndex (0, 8, 9), false, ((mkRat (615939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [168, 116, 156, 59, 91, 167, 56], ⟨areaIndex (3, 6, 8), false, ((mkRat (296007) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [93, 61, 157, 59, 125, 63, 65], ⟨areaIndex (6, 7, 9), true, ((mkRat (51769) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [185, 62, 158, 59, 2, 169, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (215823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [185, 62, 158, 59, 170, 19], ⟨areaIndex (0, 4, 6), true, ((mkRat (31917) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (10954310049) 20000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (755672809) 1562500000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [142, 82], ⟨areaIndex (2, 3, 4), true, ((mkRat (102591) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [119, 189, 25], ⟨areaIndex (0, 1, 8), true, ((mkRat (230001) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [50, 181, 28], ⟨areaIndex (0, 2, 7), true, ((mkRat (25997) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [157, 190, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (423) 1000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [182, 158, 26], ⟨areaIndex (0, 4, 6), false, ((mkRat (204151) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [21, 22, 164], ⟨areaIndex (0, 7, 8), true, ((mkRat (89927) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [161, 33, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (3591) 10000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [58, 126, 177], ⟨areaIndex (1, 3, 8), true, ((mkRat (195393) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 9), [50, 180, 63], ⟨areaIndex (2, 5, 7), true, ((mkRat (177283) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [53, 58, 183], ⟨areaIndex (3, 4, 8), true, ((mkRat (347647) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [57, 162, 63], ⟨areaIndex (3, 5, 7), true, ((mkRat (314853) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [57, 163, 188], ⟨areaIndex (3, 6, 7), true, ((mkRat (60207) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [58, 163, 184], ⟨areaIndex (3, 6, 8), true, ((mkRat (10233) 31250))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [59, 157, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (71283) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [59, 158, 62], ⟨areaIndex (4, 5, 9), true, ((mkRat (83751) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [192, 23, 6, 22, 186], ⟨areaIndex (0, 1, 5), true, ((mkRat (174241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [12, 21, 136, 170, 76], ⟨areaIndex (0, 3, 5), true, ((mkRat (36701) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [194, 23, 19, 22, 186], ⟨areaIndex (0, 4, 5), true, ((mkRat (84327) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [197, 40, 31, 198, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (39319) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [31, 109, 34, 40, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (101147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [191, 19, 53, 8, 74], ⟨areaIndex (2, 4, 9), true, ((mkRat (208931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [59, 26, 158, 20, 195], ⟨areaIndex (5, 6, 9), true, ((mkRat (97487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [60, 4, 210, 196, 76], ⟨areaIndex (1, 7, 8), true, ((mkRat (52947) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [53, 141, 58, 19, 165], ⟨areaIndex (4, 8, 9), true, ((mkRat (35221) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [197, 139, 36, 193, 33, 136, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (35799) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [209, 139, 39, 136, 36, 17, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (147163) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [204, 28, 214, 21, 205, 196, 76], ⟨areaIndex (5, 8, 9), true, ((mkRat (89199) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [148, 25, 59, 10, 48, 22, 77], ⟨areaIndex (2, 5, 6), true, ((mkRat (105283) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [151, 25, 59, 14, 216, 22, 77], ⟨areaIndex (3, 5, 6), true, ((mkRat (27497) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [219, 196, 202, 22, 201, 25, 75], ⟨areaIndex (5, 6, 7), true, ((mkRat (113401) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [208, 36, 59, 1, 20, 209, 171], ⟨areaIndex (0, 4, 6), true, ((mkRat (41137) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [152, 189, 17, 36, 136, 39, 74], ⟨areaIndex (1, 6, 7), true, ((mkRat (179367) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [200, 189, 194, 36, 14, 39, 74], ⟨areaIndex (1, 6, 8), true, ((mkRat (90317) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [53, 189, 19, 36, 123, 39, 74], ⟨areaIndex (1, 6, 9), true, ((mkRat (21149) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [200, 9, 194, 160, 14, 148, 74], ⟨areaIndex (2, 5, 8), true, ((mkRat (3777) 12500))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [12, 50, 53, 193, 19, 45, 88], ⟨areaIndex (0, 3, 9), true, ((mkRat (217021) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [21, 200, 196, 151, 22, 152, 74], ⟨areaIndex (5, 7, 8), true, ((mkRat (194509) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [31, 202, 149, 36, 210, 215, 83], ⟨areaIndex (3, 4, 6), true, ((mkRat (77423) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [17, 58, 28, 200, 19, 56, 75], ⟨areaIndex (4, 7, 9), true, ((mkRat (85751) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [31, 57, 210, 46, 34, 53, 88], ⟨areaIndex (1, 3, 9), true, ((mkRat (11951) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 9), [2, 212, 178, 20, 6, 59, 182], ⟨areaIndex (1, 5, 6), true, ((mkRat (102039) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 214, 209, 141, 2, 58, 74], ⟨areaIndex (1, 8, 9), true, ((mkRat (39779) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [223, 189, 25], ⟨areaIndex (0, 1, 8), true, ((mkRat (489457) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [48, 72, 221], ⟨areaIndex (0, 2, 6), false, ((mkRat (370231) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [218, 9, 20], ⟨areaIndex (0, 2, 6), true, ((mkRat (41819) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [219, 207, 20], ⟨areaIndex (0, 3, 6), true, ((mkRat (377289) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [57, 226, 28], ⟨areaIndex (0, 3, 7), true, ((mkRat (403021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [76, 208, 21], ⟨areaIndex (4, 5, 7), false, ((mkRat (21607) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [157, 221, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (427963) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [21, 20, 220], ⟨areaIndex (0, 6, 7), true, ((mkRat (299401) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [23, 20, 212], ⟨areaIndex (0, 6, 9), true, ((mkRat (283487) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [21, 22, 227], ⟨areaIndex (0, 7, 8), true, ((mkRat (380509) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [22, 23, 217], ⟨areaIndex (0, 8, 9), true, ((mkRat (182199) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [215, 33, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (72999) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 230, 232], ⟨areaIndex (1, 3, 8), true, ((mkRat (82281) 200000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [231, 224, 212], ⟨areaIndex (1, 5, 9), true, ((mkRat (305271) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [48, 218, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (291283) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [211, 50, 229], ⟨areaIndex (2, 4, 7), true, ((mkRat (473433) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [228, 219, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (385331) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [53, 57, 229], ⟨areaIndex (3, 4, 7), true, ((mkRat (178751) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [53, 58, 214], ⟨areaIndex (3, 4, 8), true, ((mkRat (72421) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [59, 156, 220], ⟨areaIndex (4, 5, 7), true, ((mkRat (415049) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [59, 158, 212], ⟨areaIndex (4, 5, 9), true, ((mkRat (339491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 36, 236, 189, 17, 210, 250], ⟨areaIndex (4, 6, 7), true, ((mkRat (211829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 36, 236, 189, 239, 40, 251], ⟨areaIndex (4, 6, 8), true, ((mkRat (22801) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 36, 236, 189, 19, 178, 53], ⟨areaIndex (4, 6, 9), true, ((mkRat (161521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [175, 246, 23, 206, 7, 244, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (122181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [175, 224, 241, 189, 7, 244, 46], ⟨areaIndex (2, 3, 6), true, ((mkRat (181953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [72, 247, 208, 9, 226, 46, 53], ⟨areaIndex (3, 5, 9), true, ((mkRat (129197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [72, 48, 221, 235, 226, 46, 53], ⟨areaIndex (3, 6, 9), true, ((mkRat (26139) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [234, 218, 20, 9, 2, 31, 39], ⟨areaIndex (1, 4, 5), true, ((mkRat (116361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 2, 7, true⟩, [173, 219, 20, 207, 73, 45, 174], ⟨areaIndex (2, 5, 7), false, ((mkRat (42799) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [75, 58, 243, 226, 75], ⟨areaIndex (0, 3, 9), false, ((mkRat (241893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [75, 58, 243, 226, 233, 245], ⟨areaIndex (1, 8, 9), true, ((mkRat (207647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [75, 58, 243, 226, 239, 251], ⟨areaIndex (4, 8, 9), true, ((mkRat (182483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [76, 252, 21, 208, 8, 193], ⟨areaIndex (0, 2, 5), true, ((mkRat (5653) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [182, 253, 23, 208, 242, 60, 65], ⟨areaIndex (5, 7, 8), true, ((mkRat (209711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [182, 256, 241, 221, 182], ⟨areaIndex (0, 4, 6), false, ((mkRat (195649) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [182, 256, 241, 221, 242, 60, 65], ⟨areaIndex (6, 7, 8), true, ((mkRat (9283) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [186, 217, 23, 22, 233, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (2792) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [186, 217, 23, 22, 239, 19], ⟨areaIndex (0, 4, 5), true, ((mkRat (42351) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [186, 217, 23, 22, 67, 245, 230], ⟨areaIndex (1, 3, 5), false, ((mkRat (616471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [186, 217, 23, 22, 74, 251, 53], ⟨areaIndex (3, 4, 5), false, ((mkRat (622649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [86, 58, 264, 230, 67, 69], ⟨areaIndex (0, 1, 9), false, ((mkRat (216701) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 5), 9, 1, 4, true⟩, [262, 63, 50, 180, 31, 261, 210], ⟨areaIndex (1, 4, 9), true, ((mkRat (127367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [90, 229, 57, 53, 257, 247, 199], ⟨areaIndex (2, 5, 9), true, ((mkRat (7) 40))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [92, 63, 57, 259, 203, 61, 269], ⟨areaIndex (6, 8, 9), true, ((mkRat (139807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [167, 217, 58, 259, 273, 93], ⟨areaIndex (4, 5, 9), false, ((mkRat (544001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [187, 277, 58, 260, 75, 25], ⟨areaIndex (0, 8, 9), false, ((mkRat (49) 80))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [238, 220, 254, 59, 91, 167, 56], ⟨areaIndex (3, 6, 8), false, ((mkRat (73987) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [93, 61, 255, 59, 229, 63, 65], ⟨areaIndex (6, 7, 9), true, ((mkRat (20907) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [278, 212, 256, 59, 2, 270, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (110593) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [278, 212, 256, 59, 271, 19], ⟨areaIndex (0, 4, 6), true, ((mkRat (168941) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [222, 282, 240], ⟨areaIndex (0, 1, 7), true, ((mkRat (349977) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [223, 282, 25], ⟨areaIndex (0, 1, 8), true, ((mkRat (24741) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [225, 266, 22], ⟨areaIndex (0, 2, 8), true, ((mkRat (107297) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [255, 283, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (444349) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [21, 22, 267], ⟨areaIndex (0, 7, 8), true, ((mkRat (395711) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [258, 33, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (367953) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [58, 230, 264], ⟨areaIndex (1, 3, 8), true, ((mkRat (420157) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 9), [50, 276, 63], ⟨areaIndex (2, 5, 7), true, ((mkRat (361) 1000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [53, 58, 265], ⟨areaIndex (3, 4, 8), true, ((mkRat (368483) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [57, 260, 281], ⟨areaIndex (3, 6, 7), true, ((mkRat (302091) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [59, 255, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (46051) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [59, 256, 212], ⟨areaIndex (4, 5, 9), true, ((mkRat (44001) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [285, 23, 6, 22, 279], ⟨areaIndex (0, 1, 5), true, ((mkRat (90253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 21, 193, 271, 76], ⟨areaIndex (0, 2, 5), true, ((mkRat (35413) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [12, 21, 237, 271, 76], ⟨areaIndex (0, 3, 5), true, ((mkRat (7683) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [287, 23, 19, 22, 279], ⟨areaIndex (0, 4, 5), true, ((mkRat (172843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [289, 40, 31, 290, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (83617) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [31, 213, 34, 40, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (12987) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 7⟩), [45, 31, 248, 289, 83], ⟨areaIndex (2, 3, 4), true, ((mkRat (2727) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [302, 287, 292, 8, 74], ⟨areaIndex (2, 4, 8), true, ((mkRat (178031) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [302, 19, 53, 8, 74], ⟨areaIndex (2, 4, 9), true, ((mkRat (27253) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 240, 254, 20, 268], ⟨areaIndex (5, 6, 7), true, ((mkRat (3797) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [59, 241, 256, 20, 268], ⟨areaIndex (5, 6, 9), true, ((mkRat (21153) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [60, 284, 301, 288, 76], ⟨areaIndex (1, 7, 8), true, ((mkRat (111437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [53, 243, 58, 19, 263], ⟨areaIndex (4, 8, 9), true, ((mkRat (203459) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [289, 240, 36, 193, 33, 237, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (186701) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 8), [247, 288, 294, 193, 303, 21, 76], ⟨areaIndex (2, 5, 8), true, ((mkRat (316467) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [294, 28, 308, 21, 295, 288, 76], ⟨areaIndex (5, 8, 9), true, ((mkRat (201953) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [255, 28, 308, 240, 256, 288, 76], ⟨areaIndex (6, 8, 9), true, ((mkRat (18597) 125000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [247, 25, 59, 286, 48, 22, 77], ⟨areaIndex (2, 5, 6), true, ((mkRat (105829) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [249, 25, 59, 14, 228, 22, 77], ⟨areaIndex (3, 5, 6), true, ((mkRat (141851) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [299, 36, 59, 1, 20, 300, 272], ⟨areaIndex (0, 4, 6), true, ((mkRat (170181) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [250, 282, 17, 36, 237, 39, 74], ⟨areaIndex (1, 6, 7), true, ((mkRat (182841) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [292, 282, 287, 36, 14, 39, 74], ⟨areaIndex (1, 6, 8), true, ((mkRat (94587) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [53, 282, 19, 36, 226, 39, 74], ⟨areaIndex (1, 6, 9), true, ((mkRat (106309) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [21, 292, 288, 249, 22, 250, 74], ⟨areaIndex (5, 7, 8), true, ((mkRat (111057) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [31, 293, 248, 36, 301, 309, 83], ⟨areaIndex (3, 4, 6), true, ((mkRat (161003) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [17, 58, 28, 292, 19, 56, 75], ⟨areaIndex (4, 7, 9), true, ((mkRat (173561) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [31, 57, 301, 46, 34, 53, 88], ⟨areaIndex (1, 3, 9), true, ((mkRat (14977) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 9), [2, 306, 275, 20, 6, 59, 182], ⟨areaIndex (1, 5, 6), true, ((mkRat (1031) 10000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 308, 300, 243, 2, 58, 74], ⟨areaIndex (1, 8, 9), true, ((mkRat (23213) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [317, 282, 25], ⟨areaIndex (0, 1, 8), true, ((mkRat (1573) 3125))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [48, 72, 315], ⟨areaIndex (0, 2, 6), false, ((mkRat (734829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [310, 297, 22], ⟨areaIndex (0, 2, 8), true, ((mkRat (551119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [320, 74, 315], ⟨areaIndex (0, 3, 6), false, ((mkRat (329639) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [314, 298, 20], ⟨areaIndex (0, 3, 6), true, ((mkRat (388511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [76, 299, 21], ⟨areaIndex (4, 5, 7), false, ((mkRat (137447) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [255, 315, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (445589) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [21, 20, 305], ⟨areaIndex (0, 6, 7), true, ((mkRat (19219) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [23, 20, 306], ⟨areaIndex (0, 6, 9), true, ((mkRat (58353) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [21, 22, 319], ⟨areaIndex (0, 7, 8), true, ((mkRat (204057) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [22, 23, 311], ⟨areaIndex (0, 8, 9), true, ((mkRat (387953) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [309, 33, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (372701) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 322, 324], ⟨areaIndex (1, 3, 8), true, ((mkRat (222473) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [323, 318, 306], ⟨areaIndex (1, 5, 9), true, ((mkRat (157587) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [48, 313, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (291829) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [304, 50, 321], ⟨areaIndex (2, 4, 7), true, ((mkRat (96917) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [320, 314, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (197927) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [53, 57, 321], ⟨areaIndex (3, 4, 7), true, ((mkRat (359561) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [53, 58, 308], ⟨areaIndex (3, 4, 8), true, ((mkRat (389459) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [58, 260, 312], ⟨areaIndex (3, 6, 8), true, ((mkRat (86583) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [59, 254, 305], ⟨areaIndex (4, 5, 7), true, ((mkRat (426333) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [59, 256, 306], ⟨areaIndex (4, 5, 9), true, ((mkRat (180143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 36, 329, 282, 17, 301, 342], ⟨areaIndex (4, 6, 7), true, ((mkRat (215547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 36, 329, 282, 331, 40, 343], ⟨areaIndex (4, 6, 8), true, ((mkRat (191559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 36, 329, 282, 19, 275, 53], ⟨areaIndex (4, 6, 9), true, ((mkRat (162383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [274, 338, 23, 296, 7, 336, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (123009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [274, 318, 333, 282, 7, 336, 46], ⟨areaIndex (2, 3, 6), true, ((mkRat (93573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [72, 339, 299, 297, 226, 46, 53], ⟨areaIndex (3, 5, 9), true, ((mkRat (25853) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [326, 313, 20, 297, 2, 31, 39], ⟨areaIndex (1, 4, 5), true, ((mkRat (5827) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 2, 7, true⟩, [328, 314, 20, 298, 73, 45, 174], ⟨areaIndex (2, 5, 7), false, ((mkRat (340043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [75, 58, 335, 226, 75], ⟨areaIndex (0, 3, 9), false, ((mkRat (460231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [75, 58, 335, 226, 325, 337], ⟨areaIndex (1, 8, 9), true, ((mkRat (233143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [75, 58, 335, 226, 331, 343], ⟨areaIndex (4, 8, 9), true, ((mkRat (204563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [75, 58, 335, 226, 25, 344], ⟨areaIndex (6, 8, 9), true, ((mkRat (75973) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [76, 345, 21, 299, 8, 193], ⟨areaIndex (0, 2, 5), true, ((mkRat (143153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [182, 346, 23, 299, 334, 60, 65], ⟨areaIndex (5, 7, 8), true, ((mkRat (228753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [182, 349, 333, 315, 182], ⟨areaIndex (0, 4, 6), false, ((mkRat (191079) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [279, 311, 23, 22, 325, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (181803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [279, 311, 23, 22, 331, 19], ⟨areaIndex (0, 4, 5), true, ((mkRat (173031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [279, 311, 23, 22, 67, 337, 322], ⟨areaIndex (1, 3, 5), false, ((mkRat (60919) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [279, 311, 23, 22, 74, 343, 53], ⟨areaIndex (3, 4, 5), false, ((mkRat (61643) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [86, 58, 356, 322, 67, 69], ⟨areaIndex (0, 1, 9), false, ((mkRat (866759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 5), 9, 1, 4, true⟩, [354, 63, 50, 276, 31, 353, 301], ⟨areaIndex (1, 4, 9), true, ((mkRat (12957) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [365, 59, 314, 320, 12, 363], ⟨areaIndex (0, 4, 6), true, ((mkRat (34403) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [90, 321, 57, 53, 350, 339, 291], ⟨areaIndex (2, 5, 9), true, ((mkRat (11033) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [91, 357, 58, 53, 7, 8, 327], ⟨areaIndex (0, 2, 9), true, ((mkRat (46467) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [167, 311, 58, 352, 365, 93], ⟨areaIndex (4, 5, 9), false, ((mkRat (33863) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [280, 358, 58, 260, 75, 25], ⟨areaIndex (0, 8, 9), false, ((mkRat (122487) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [330, 305, 347, 59, 91, 167, 56], ⟨areaIndex (3, 6, 8), false, ((mkRat (73883) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [371, 306, 349, 59, 2, 362, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (111387) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [316, 374, 332], ⟨areaIndex (0, 1, 7), true, ((mkRat (713119) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [317, 374, 25], ⟨areaIndex (0, 1, 8), true, ((mkRat (126237) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [50, 370, 28], ⟨areaIndex (0, 2, 7), true, ((mkRat (83667) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [310, 359, 22], ⟨areaIndex (0, 2, 8), true, ((mkRat (27631) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [58, 226, 335], ⟨areaIndex (0, 3, 8), true, ((mkRat (348987) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [347, 368, 332], ⟨areaIndex (0, 4, 7), true, ((mkRat (347533) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [348, 368, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (228287) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [21, 22, 360], ⟨areaIndex (0, 7, 8), true, ((mkRat (414753) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [351, 33, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (186573) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [58, 322, 356], ⟨areaIndex (1, 3, 8), true, ((mkRat (445959) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 9), [50, 369, 63], ⟨areaIndex (2, 5, 7), true, ((mkRat (11329) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [53, 58, 357], ⟨areaIndex (3, 4, 8), true, ((mkRat (390563) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [58, 260, 358], ⟨areaIndex (3, 6, 8), true, ((mkRat (174751) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [59, 347, 305], ⟨areaIndex (4, 5, 7), true, ((mkRat (430051) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [59, 348, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (377559) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [59, 349, 306], ⟨areaIndex (4, 5, 9), true, ((mkRat (90287) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [376, 23, 6, 22, 372], ⟨areaIndex (0, 1, 5), true, ((mkRat (182063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 21, 377, 363, 76], ⟨areaIndex (0, 2, 5), true, ((mkRat (35917) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [12, 21, 237, 363, 76], ⟨areaIndex (0, 3, 5), true, ((mkRat (77597) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [381, 23, 19, 22, 372], ⟨areaIndex (0, 4, 5), true, ((mkRat (174717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [383, 40, 31, 384, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (175717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [31, 307, 34, 40, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (26401) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 7⟩), [45, 31, 340, 383, 83], ⟨areaIndex (2, 3, 4), true, ((mkRat (1803) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [397, 381, 386, 8, 74], ⟨areaIndex (2, 4, 8), true, ((mkRat (23597) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [397, 19, 53, 8, 74], ⟨areaIndex (2, 4, 9), true, ((mkRat (5577) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 332, 347, 20, 361], ⟨areaIndex (5, 6, 7), true, ((mkRat (63643) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [59, 333, 349, 20, 361], ⟨areaIndex (5, 6, 9), true, ((mkRat (110519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [60, 375, 396, 382, 76], ⟨areaIndex (1, 7, 8), true, ((mkRat (115541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [53, 335, 58, 19, 355], ⟨areaIndex (4, 8, 9), true, ((mkRat (27329) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [383, 332, 36, 377, 33, 237, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (191511) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 8), [339, 382, 389, 377, 398, 21, 76], ⟨areaIndex (2, 5, 8), true, ((mkRat (329559) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [389, 28, 403, 21, 390, 382, 76], ⟨areaIndex (5, 8, 9), true, ((mkRat (215337) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [348, 28, 403, 332, 349, 382, 76], ⟨areaIndex (6, 8, 9), true, ((mkRat (19987) 125000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [339, 25, 59, 378, 48, 22, 77], ⟨areaIndex (2, 5, 6), true, ((mkRat (53873) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [341, 25, 59, 379, 320, 22, 77], ⟨areaIndex (3, 5, 6), true, ((mkRat (5769) 40000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [394, 36, 59, 1, 20, 395, 364], ⟨areaIndex (0, 4, 6), true, ((mkRat (43449) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [342, 374, 380, 36, 237, 39, 74], ⟨areaIndex (1, 6, 7), true, ((mkRat (183977) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [386, 374, 381, 36, 379, 39, 74], ⟨areaIndex (1, 6, 8), true, ((mkRat (49063) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [53, 374, 19, 36, 226, 39, 74], ⟨areaIndex (1, 6, 9), true, ((mkRat (53229) 500000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [12, 50, 53, 377, 19, 45, 88], ⟨areaIndex (0, 3, 9), true, ((mkRat (108643) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [21, 386, 382, 341, 22, 342, 74], ⟨areaIndex (5, 7, 8), true, ((mkRat (59049) 250000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [31, 387, 398, 36, 40, 404, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (166119) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [380, 58, 28, 386, 19, 56, 75], ⟨areaIndex (4, 7, 9), true, ((mkRat (21981) 125000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [31, 57, 396, 46, 34, 53, 88], ⟨areaIndex (1, 3, 9), true, ((mkRat (60003) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [1, 59, 395, 20, 2, 409, 74], ⟨areaIndex (1, 5, 6), true, ((mkRat (104031) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 403, 395, 335, 2, 58, 74], ⟨areaIndex (1, 8, 9), true, ((mkRat (251501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [412, 374, 25], ⟨areaIndex (0, 1, 8), true, ((mkRat (256013) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [48, 72, 410], ⟨areaIndex (0, 2, 6), false, ((mkRat (365607) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [408, 392, 20], ⟨areaIndex (0, 2, 6), true, ((mkRat (172207) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [405, 392, 22], ⟨areaIndex (0, 2, 8), true, ((mkRat (566227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [416, 74, 410], ⟨areaIndex (0, 3, 6), false, ((mkRat (650547) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [409, 393, 20], ⟨areaIndex (0, 3, 6), true, ((mkRat (392419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [57, 414, 28], ⟨areaIndex (0, 3, 7), true, ((mkRat (201643) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [388, 394, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (87221) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [76, 394, 21], ⟨areaIndex (4, 5, 7), false, ((mkRat (685361) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [348, 410, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (91671) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [21, 20, 400], ⟨areaIndex (0, 6, 7), true, ((mkRat (156643) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [23, 20, 401], ⟨areaIndex (0, 6, 9), true, ((mkRat (296519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [21, 22, 415], ⟨areaIndex (0, 7, 8), true, ((mkRat (105549) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [22, 23, 406], ⟨areaIndex (0, 8, 9), true, ((mkRat (401337) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [404, 33, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (377511) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 418, 420], ⟨areaIndex (1, 3, 8), true, ((mkRat (464507) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [419, 413, 401], ⟨areaIndex (1, 5, 9), true, ((mkRat (20063) 62500))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [48, 408, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (146873) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [399, 50, 417], ⟨areaIndex (2, 4, 7), true, ((mkRat (61491) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [416, 409, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (25209) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [53, 57, 417], ⟨areaIndex (3, 4, 7), true, ((mkRat (45231) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [53, 58, 403], ⟨areaIndex (3, 4, 8), true, ((mkRat (50579) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [58, 260, 407], ⟨areaIndex (3, 6, 8), true, ((mkRat (89363) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [59, 347, 400], ⟨areaIndex (4, 5, 7), true, ((mkRat (435833) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [59, 349, 401], ⟨areaIndex (4, 5, 9), true, ((mkRat (182951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 36, 426, 374, 428, 396, 441], ⟨areaIndex (4, 6, 7), true, ((mkRat (217983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 36, 426, 374, 430, 40, 442], ⟨areaIndex (4, 6, 8), true, ((mkRat (196607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 36, 426, 374, 19, 367, 53], ⟨areaIndex (4, 6, 9), true, ((mkRat (163383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [366, 437, 23, 391, 7, 435, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (61763) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [72, 438, 394, 392, 414, 46, 53], ⟨areaIndex (3, 5, 9), true, ((mkRat (129581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [72, 48, 410, 423, 414, 46, 53], ⟨areaIndex (3, 6, 9), true, ((mkRat (104581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [422, 408, 20, 392, 2, 31, 39], ⟨areaIndex (1, 4, 5), true, ((mkRat (7291) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [74, 416, 410, 426, 71, 72], ⟨areaIndex (0, 2, 6), false, ((mkRat (725957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 2, 7, true⟩, [425, 409, 20, 393, 73, 45, 174], ⟨areaIndex (2, 5, 7), false, ((mkRat (135353) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [75, 58, 434, 414, 75], ⟨areaIndex (0, 3, 9), false, ((mkRat (446847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [75, 58, 434, 414, 25, 443], ⟨areaIndex (6, 8, 9), true, ((mkRat (161613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [76, 444, 21, 394, 8, 377], ⟨areaIndex (0, 2, 5), true, ((mkRat (18051) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [182, 445, 23, 394, 433, 60, 65], ⟨areaIndex (5, 7, 8), true, ((mkRat (23703) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [182, 448, 432, 410, 182], ⟨areaIndex (0, 4, 6), false, ((mkRat (94101) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [372, 406, 23, 22, 421, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (91569) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [372, 406, 23, 22, 430, 19], ⟨areaIndex (0, 4, 5), true, ((mkRat (43747) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [372, 406, 23, 22, 67, 436, 418], ⟨areaIndex (1, 3, 5), false, ((mkRat (606149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [372, 406, 23, 22, 74, 442, 53], ⟨areaIndex (3, 4, 5), false, ((mkRat (614087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 5), 9, 1, 4, true⟩, [454, 63, 50, 369, 31, 452, 396], ⟨areaIndex (1, 4, 9), true, ((mkRat (2619) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [463, 59, 409, 416, 12, 461], ⟨areaIndex (0, 4, 6), true, ((mkRat (87321) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [90, 417, 57, 53, 449, 438, 385], ⟨areaIndex (2, 5, 9), true, ((mkRat (88681) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [91, 403, 58, 53, 7, 8, 424], ⟨areaIndex (0, 2, 9), true, ((mkRat (234323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [167, 406, 58, 450, 463, 93], ⟨areaIndex (4, 5, 9), false, ((mkRat (270373) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [373, 456, 58, 451, 75, 25], ⟨areaIndex (0, 8, 9), false, ((mkRat (152983) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [429, 400, 446, 59, 91, 167, 56], ⟨areaIndex (3, 6, 8), false, ((mkRat (590661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [468, 401, 448, 59, 2, 460, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (223597) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [411, 471, 431], ⟨areaIndex (0, 1, 7), true, ((mkRat (36043) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [50, 467, 28], ⟨areaIndex (0, 2, 7), true, ((mkRat (420323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [405, 457, 22], ⟨areaIndex (0, 2, 8), true, ((mkRat (566967) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [58, 414, 434], ⟨areaIndex (0, 3, 8), true, ((mkRat (711623) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [446, 465, 431], ⟨areaIndex (0, 4, 7), true, ((mkRat (705911) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [447, 465, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (464249) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [21, 22, 458], ⟨areaIndex (0, 7, 8), true, ((mkRat (42303) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [58, 451, 456], ⟨areaIndex (3, 6, 8), true, ((mkRat (179597) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [59, 446, 400], ⟨areaIndex (4, 5, 7), true, ((mkRat (438269) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [59, 447, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (382607) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [59, 448, 401], ⟨areaIndex (4, 5, 9), true, ((mkRat (183451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 21, 473, 461, 76], ⟨areaIndex (0, 2, 5), true, ((mkRat (36223) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [12, 21, 427, 461, 76], ⟨areaIndex (0, 3, 5), true, ((mkRat (15607) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [477, 23, 19, 22, 469], ⟨areaIndex (0, 4, 5), true, ((mkRat (176027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [435, 40, 31, 436, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (4547) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [31, 402, 34, 40, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (106869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 7⟩), [45, 31, 439, 435, 83], ⟨areaIndex (2, 3, 4), true, ((mkRat (115351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [488, 477, 442, 8, 74], ⟨areaIndex (2, 4, 8), true, ((mkRat (391653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [488, 19, 53, 8, 74], ⟨areaIndex (2, 4, 9), true, ((mkRat (56703) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 431, 446, 20, 459], ⟨areaIndex (5, 6, 7), true, ((mkRat (131263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [59, 432, 448, 20, 459], ⟨areaIndex (5, 6, 9), true, ((mkRat (11363) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [60, 472, 487, 478, 76], ⟨areaIndex (1, 7, 8), true, ((mkRat (4711) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [53, 434, 58, 19, 455], ⟨areaIndex (4, 8, 9), true, ((mkRat (113983) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [435, 431, 36, 473, 33, 427, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (195253) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 8), [438, 478, 481, 473, 489, 21, 76], ⟨areaIndex (2, 5, 8), true, ((mkRat (168667) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [481, 28, 494, 21, 482, 478, 76], ⟨areaIndex (5, 8, 9), true, ((mkRat (22243) 100000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [447, 28, 494, 431, 448, 478, 76], ⟨areaIndex (6, 8, 9), true, ((mkRat (166637) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [438, 25, 59, 474, 48, 22, 77], ⟨areaIndex (2, 5, 6), true, ((mkRat (21923) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [440, 25, 59, 475, 416, 22, 77], ⟨areaIndex (3, 5, 6), true, ((mkRat (73621) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [485, 36, 59, 1, 20, 486, 462], ⟨areaIndex (0, 4, 6), true, ((mkRat (35163) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [441, 471, 476, 36, 427, 39, 74], ⟨areaIndex (1, 6, 7), true, ((mkRat (37167) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [442, 471, 477, 36, 475, 39, 74], ⟨areaIndex (1, 6, 8), true, ((mkRat (100877) 500000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [12, 50, 53, 473, 19, 45, 88], ⟨areaIndex (0, 3, 9), true, ((mkRat (217507) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [21, 442, 478, 440, 22, 441, 74], ⟨areaIndex (5, 7, 8), true, ((mkRat (122119) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [31, 479, 489, 36, 40, 495, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (85469) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [476, 58, 28, 442, 19, 56, 75], ⟨areaIndex (4, 7, 9), true, ((mkRat (17831) 100000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [31, 57, 487, 46, 34, 53, 88], ⟨areaIndex (1, 3, 9), true, ((mkRat (120147) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 494, 486, 434, 2, 58, 74], ⟨areaIndex (1, 8, 9), true, ((mkRat (263799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [503, 471, 25], ⟨areaIndex (0, 1, 8), true, ((mkRat (518351) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [499, 483, 20], ⟨areaIndex (0, 2, 6), true, ((mkRat (347507) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [496, 483, 22], ⟨areaIndex (0, 2, 8), true, ((mkRat (287613) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [506, 74, 501], ⟨areaIndex (0, 3, 6), false, ((mkRat (643709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [500, 484, 20], ⟨areaIndex (0, 3, 6), true, ((mkRat (49539) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [57, 504, 28], ⟨areaIndex (0, 3, 7), true, ((mkRat (403507) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [480, 485, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (22103) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [76, 485, 21], ⟨areaIndex (4, 5, 7), false, ((mkRat (684051) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [447, 501, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (232711) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [21, 20, 491], ⟨areaIndex (0, 6, 7), true, ((mkRat (317263) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [23, 20, 492], ⟨areaIndex (0, 6, 9), true, ((mkRat (29963) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [21, 22, 505], ⟨areaIndex (0, 7, 8), true, ((mkRat (215119) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [22, 23, 497], ⟨areaIndex (0, 8, 9), true, ((mkRat (40843) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [495, 33, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (381253) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 508, 509], ⟨areaIndex (1, 3, 8), true, ((mkRat (238473) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [48, 499, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (59123) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [490, 50, 507], ⟨areaIndex (2, 4, 7), true, ((mkRat (249061) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [506, 500, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (20559) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [53, 57, 507], ⟨areaIndex (3, 4, 7), true, ((mkRat (36431) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [53, 58, 494], ⟨areaIndex (3, 4, 8), true, ((mkRat (206983) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [58, 451, 498], ⟨areaIndex (3, 6, 8), true, ((mkRat (182109) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [59, 446, 491], ⟨areaIndex (4, 5, 7), true, ((mkRat (221123) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 36, 514, 471, 516, 487, 528], ⟨areaIndex (4, 6, 7), true, ((mkRat (220497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 36, 514, 471, 518, 40, 529], ⟨areaIndex (4, 6, 8), true, ((mkRat (99807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 36, 514, 471, 19, 464, 53], ⟨areaIndex (4, 6, 9), true, ((mkRat (82037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [72, 525, 485, 483, 504, 46, 53], ⟨areaIndex (3, 5, 9), true, ((mkRat (129879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [72, 48, 501, 511, 504, 46, 53], ⟨areaIndex (3, 6, 9), true, ((mkRat (52301) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [453, 499, 20, 483, 2, 31, 39], ⟨areaIndex (1, 4, 5), true, ((mkRat (116827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 2, 7, true⟩, [513, 500, 20, 484, 73, 45, 174], ⟨areaIndex (2, 5, 7), false, ((mkRat (337119) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [75, 58, 522, 504, 75], ⟨areaIndex (0, 3, 9), false, ((mkRat (219877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [75, 58, 522, 504, 25, 530], ⟨areaIndex (6, 8, 9), true, ((mkRat (167243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [76, 531, 21, 485, 8, 473], ⟨areaIndex (0, 2, 5), true, ((mkRat (2907) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [182, 534, 520, 501, 182], ⟨areaIndex (0, 4, 6), false, ((mkRat (186301) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [469, 497, 23, 22, 510, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (737) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [469, 497, 23, 22, 518, 19], ⟨areaIndex (0, 4, 5), true, ((mkRat (88103) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [469, 497, 23, 22, 67, 524, 508], ⟨areaIndex (1, 3, 5), false, ((mkRat (120783) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [469, 497, 23, 22, 74, 529, 53], ⟨areaIndex (3, 4, 5), false, ((mkRat (612359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 5), 9, 1, 4, true⟩, [538, 63, 50, 466, 31, 537, 487], ⟨areaIndex (1, 4, 9), true, ((mkRat (26397) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [546, 59, 500, 506, 12, 544], ⟨areaIndex (0, 4, 6), true, ((mkRat (44213) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [91, 494, 58, 53, 7, 8, 512], ⟨areaIndex (0, 2, 9), true, ((mkRat (117753) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [167, 497, 58, 535, 546, 93], ⟨areaIndex (4, 5, 9), false, ((mkRat (539987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [470, 540, 58, 536, 75, 25], ⟨areaIndex (0, 8, 9), false, ((mkRat (305837) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [517, 491, 532, 59, 91, 167, 56], ⟨areaIndex (3, 6, 8), false, ((mkRat (11807) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [550, 492, 534, 59, 2, 543, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (112117) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [502, 553, 519], ⟨areaIndex (0, 1, 7), true, ((mkRat (181833) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [50, 549, 28], ⟨areaIndex (0, 2, 7), true, ((mkRat (210753) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [496, 541, 22], ⟨areaIndex (0, 2, 8), true, ((mkRat (143921) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [58, 504, 522], ⟨areaIndex (0, 3, 8), true, ((mkRat (718937) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [532, 548, 519], ⟨areaIndex (0, 4, 7), true, ((mkRat (178653) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [533, 548, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (234733) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [58, 536, 540], ⟨areaIndex (3, 6, 8), true, ((mkRat (72969) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [59, 533, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (192807) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [59, 534, 492], ⟨areaIndex (4, 5, 9), true, ((mkRat (23169) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 21, 555, 544, 76], ⟨areaIndex (0, 2, 5), true, ((mkRat (9103) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [12, 21, 515, 544, 76], ⟨areaIndex (0, 3, 5), true, ((mkRat (78313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [559, 23, 19, 22, 551], ⟨areaIndex (0, 4, 5), true, ((mkRat (35379) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [523, 40, 31, 524, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (11631) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [31, 493, 34, 40, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (107557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 7⟩), [45, 31, 526, 523, 83], ⟨areaIndex (2, 3, 4), true, ((mkRat (235283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [568, 559, 529, 8, 74], ⟨areaIndex (2, 4, 8), true, ((mkRat (20079) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [568, 19, 53, 8, 74], ⟨areaIndex (2, 4, 9), true, ((mkRat (115011) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 519, 532, 20, 542], ⟨areaIndex (5, 6, 7), true, ((mkRat (67111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [59, 520, 534, 20, 542], ⟨areaIndex (5, 6, 9), true, ((mkRat (57869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [60, 554, 567, 521, 76], ⟨areaIndex (1, 7, 8), true, ((mkRat (4781) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [53, 522, 58, 19, 539], ⟨areaIndex (4, 8, 9), true, ((mkRat (233143) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [523, 519, 36, 555, 33, 515, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (198077) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 8), [525, 521, 561, 555, 569, 21, 76], ⟨areaIndex (2, 5, 8), true, ((mkRat (85793) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [561, 28, 574, 21, 562, 521, 76], ⟨areaIndex (5, 8, 9), true, ((mkRat (5693) 25000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [533, 28, 574, 519, 534, 521, 76], ⟨areaIndex (6, 8, 9), true, ((mkRat (171153) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [525, 25, 59, 556, 48, 22, 77], ⟨areaIndex (2, 5, 6), true, ((mkRat (6927) 62500))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [527, 25, 59, 557, 506, 22, 77], ⟨areaIndex (3, 5, 6), true, ((mkRat (149537) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [565, 36, 59, 1, 20, 566, 545], ⟨areaIndex (0, 4, 6), true, ((mkRat (5539) 31250))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [528, 553, 558, 36, 515, 39, 74], ⟨areaIndex (1, 6, 7), true, ((mkRat (187463) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [529, 553, 559, 36, 557, 39, 74], ⟨areaIndex (1, 6, 8), true, ((mkRat (25663) 125000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [12, 50, 53, 555, 19, 45, 88], ⟨areaIndex (0, 3, 9), true, ((mkRat (217639) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [20, 529, 25, 527, 22, 506, 74], ⟨areaIndex (5, 6, 8), true, ((mkRat (93527) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [21, 529, 521, 527, 22, 528, 74], ⟨areaIndex (5, 7, 8), true, ((mkRat (50337) 200000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [31, 560, 569, 36, 40, 575, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (43497) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [558, 58, 28, 529, 19, 56, 75], ⟨areaIndex (4, 7, 9), true, ((mkRat (45023) 250000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [31, 57, 567, 46, 34, 53, 88], ⟨areaIndex (1, 3, 9), true, ((mkRat (120223) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 574, 566, 522, 2, 58, 74], ⟨areaIndex (1, 8, 9), true, ((mkRat (270959) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [583, 553, 25], ⟨areaIndex (0, 1, 8), true, ((mkRat (261269) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [579, 563, 20], ⟨areaIndex (0, 2, 6), true, ((mkRat (8737) 25000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [576, 563, 22], ⟨areaIndex (0, 2, 8), true, ((mkRat (29091) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [580, 564, 20], ⟨areaIndex (0, 3, 6), true, ((mkRat (399163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [57, 584, 28], ⟨areaIndex (0, 3, 7), true, ((mkRat (403639) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [76, 565, 21], ⟨areaIndex (4, 5, 7), false, ((mkRat (683183) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [532, 581, 519], ⟨areaIndex (0, 4, 7), true, ((mkRat (11172) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [533, 581, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (234931) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [21, 20, 571], ⟨areaIndex (0, 6, 7), true, ((mkRat (160111) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [23, 20, 572], ⟨areaIndex (0, 6, 9), true, ((mkRat (150869) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [21, 22, 586], ⟨areaIndex (0, 7, 8), true, ((mkRat (87537) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [22, 23, 577], ⟨areaIndex (0, 8, 9), true, ((mkRat (10343) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [575, 33, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (384077) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 589, 590], ⟨areaIndex (1, 3, 8), true, ((mkRat (242091) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [48, 579, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (4638) 15625))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [570, 50, 588], ⟨areaIndex (2, 4, 7), true, ((mkRat (251557) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [587, 580, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (16661) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [53, 57, 588], ⟨areaIndex (3, 4, 7), true, ((mkRat (91523) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [53, 58, 574], ⟨areaIndex (3, 4, 8), true, ((mkRat (419143) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [58, 536, 578], ⟨areaIndex (3, 6, 8), true, ((mkRat (73751) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [59, 532, 571], ⟨areaIndex (4, 5, 7), true, ((mkRat (447719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 36, 594, 553, 597, 567, 608], ⟨areaIndex (4, 6, 7), true, ((mkRat (889) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 36, 594, 553, 598, 40, 609], ⟨areaIndex (4, 6, 8), true, ((mkRat (50349) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 36, 594, 553, 19, 547, 53], ⟨areaIndex (4, 6, 9), true, ((mkRat (41149) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [72, 48, 581, 592, 584, 46, 53], ⟨areaIndex (3, 6, 9), true, ((mkRat (52307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [75, 58, 602, 584, 75], ⟨areaIndex (0, 3, 9), false, ((mkRat (13577) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [75, 58, 602, 584, 2, 566, 40], ⟨areaIndex (1, 4, 9), true, ((mkRat (66961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [75, 58, 602, 584, 25, 610], ⟨areaIndex (6, 8, 9), true, ((mkRat (42821) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [76, 611, 21, 565, 8, 555], ⟨areaIndex (0, 2, 5), true, ((mkRat (4561) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [182, 614, 600, 581, 182], ⟨areaIndex (0, 4, 6), false, ((mkRat (92493) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [551, 577, 23, 22, 591, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (46241) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [551, 577, 23, 22, 598, 19], ⟨areaIndex (0, 4, 5), true, ((mkRat (35391) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [551, 577, 23, 22, 74, 609, 53], ⟨areaIndex (3, 4, 5), false, ((mkRat (152853) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [623, 59, 580, 587, 1, 2, 621], ⟨areaIndex (0, 1, 6), true, ((mkRat (44977) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [623, 59, 580, 587, 12, 622], ⟨areaIndex (0, 4, 6), true, ((mkRat (89109) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [91, 574, 58, 53, 7, 8, 593], ⟨areaIndex (0, 2, 9), true, ((mkRat (118187) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [552, 618, 58, 615, 75, 25], ⟨areaIndex (0, 8, 9), false, ((mkRat (611481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [596, 571, 612, 59, 91, 167, 56], ⟨areaIndex (3, 6, 8), false, ((mkRat (590139) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [582, 624, 599], ⟨areaIndex (0, 1, 7), true, ((mkRat (73257) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [579, 619, 20], ⟨areaIndex (0, 2, 6), true, ((mkRat (43723) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [50, 626, 28], ⟨areaIndex (0, 2, 7), true, ((mkRat (211187) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [576, 619, 22], ⟨areaIndex (0, 2, 8), true, ((mkRat (145531) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [58, 584, 602], ⟨areaIndex (0, 3, 8), true, ((mkRat (724359) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [612, 625, 599], ⟨areaIndex (0, 4, 7), true, ((mkRat (72069) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [613, 625, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (236307) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [58, 615, 618], ⟨areaIndex (3, 6, 8), true, ((mkRat (184449) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [59, 613, 585], ⟨areaIndex (4, 5, 8), true, ((mkRat (387923) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [59, 614, 572], ⟨areaIndex (4, 5, 9), true, ((mkRat (186667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 21, 631, 622, 76], ⟨areaIndex (0, 2, 5), true, ((mkRat (7307) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [12, 21, 595, 622, 76], ⟨areaIndex (0, 3, 5), true, ((mkRat (19621) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [635, 23, 19, 22, 627], ⟨areaIndex (0, 4, 5), true, ((mkRat (17743) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [603, 40, 31, 604, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (23577) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [31, 573, 34, 40, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (1689) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 7⟩), [45, 31, 606, 603, 83], ⟨areaIndex (2, 3, 4), true, ((mkRat (119453) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [644, 635, 609, 8, 74], ⟨areaIndex (2, 4, 8), true, ((mkRat (101921) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [644, 19, 53, 8, 74], ⟨areaIndex (2, 4, 9), true, ((mkRat (2907) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [587, 641, 59, 12, 623], ⟨areaIndex (0, 4, 6), true, ((mkRat (178353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 599, 612, 20, 620], ⟨areaIndex (5, 6, 7), true, ((mkRat (136361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [59, 600, 614, 20, 620], ⟨areaIndex (5, 6, 9), true, ((mkRat (58611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [60, 629, 643, 601, 76], ⟨areaIndex (1, 7, 8), true, ((mkRat (30281) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [53, 602, 58, 19, 616], ⟨areaIndex (4, 8, 9), true, ((mkRat (47423) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [603, 599, 36, 631, 33, 595, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (200207) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 8), [605, 601, 637, 631, 645, 21, 76], ⟨areaIndex (2, 5, 8), true, ((mkRat (348011) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [637, 28, 651, 21, 638, 601, 76], ⟨areaIndex (5, 8, 9), true, ((mkRat (232437) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [613, 28, 651, 599, 614, 601, 76], ⟨areaIndex (6, 8, 9), true, ((mkRat (174907) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [605, 25, 59, 632, 48, 22, 77], ⟨areaIndex (2, 5, 6), true, ((mkRat (3491) 31250))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [607, 25, 59, 633, 587, 22, 77], ⟨areaIndex (3, 5, 6), true, ((mkRat (1209) 8000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [608, 624, 634, 36, 595, 39, 74], ⟨areaIndex (1, 6, 7), true, ((mkRat (18869) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [609, 624, 635, 36, 633, 39, 74], ⟨areaIndex (1, 6, 8), true, ((mkRat (207557) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [53, 630, 19, 652, 584, 48, 74], ⟨areaIndex (2, 6, 9), true, ((mkRat (4839) 25000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [12, 50, 53, 631, 19, 45, 88], ⟨areaIndex (0, 3, 9), true, ((mkRat (27217) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [20, 609, 25, 607, 22, 587, 74], ⟨areaIndex (5, 6, 8), true, ((mkRat (47401) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [21, 609, 601, 607, 22, 608, 74], ⟨areaIndex (5, 7, 8), true, ((mkRat (4028) 15625))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [31, 636, 645, 36, 40, 652, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (176083) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [634, 58, 28, 609, 19, 56, 75], ⟨areaIndex (4, 7, 9), true, ((mkRat (45301) 250000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [31, 57, 643, 46, 34, 53, 88], ⟨areaIndex (1, 3, 9), true, ((mkRat (120283) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 651, 642, 602, 2, 58, 74], ⟨areaIndex (1, 8, 9), true, ((mkRat (138083) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [659, 624, 25], ⟨areaIndex (0, 1, 8), true, ((mkRat (262721) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [656, 639, 20], ⟨areaIndex (0, 2, 6), true, ((mkRat (87713) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [653, 639, 22], ⟨areaIndex (0, 2, 8), true, ((mkRat (587151) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [657, 640, 20], ⟨areaIndex (0, 3, 6), true, ((mkRat (401093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [57, 661, 28], ⟨areaIndex (0, 3, 7), true, ((mkRat (50467) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [76, 641, 21], ⟨areaIndex (4, 5, 7), false, ((mkRat (85331) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [612, 647, 599], ⟨areaIndex (0, 4, 7), true, ((mkRat (28833) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [613, 647, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (472749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [21, 20, 648], ⟨areaIndex (0, 6, 7), true, ((mkRat (322361) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [23, 20, 649], ⟨areaIndex (0, 6, 9), true, ((mkRat (151611) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [21, 22, 663], ⟨areaIndex (0, 7, 8), true, ((mkRat (27737) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [22, 23, 654], ⟨areaIndex (0, 8, 9), true, ((mkRat (418437) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [652, 33, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (386207) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 666, 667], ⟨areaIndex (1, 3, 8), true, ((mkRat (489449) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [48, 656, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (18607) 62500))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [646, 50, 665], ⟨areaIndex (2, 4, 7), true, ((mkRat (126691) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [664, 657, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (26263) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [53, 57, 665], ⟨areaIndex (3, 4, 7), true, ((mkRat (91801) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [53, 58, 651], ⟨areaIndex (3, 4, 8), true, ((mkRat (84623) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [59, 612, 648], ⟨areaIndex (4, 5, 7), true, ((mkRat (451611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 36, 671, 624, 674, 643, 685], ⟨areaIndex (4, 6, 7), true, ((mkRat (223579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 36, 671, 624, 675, 40, 686], ⟨areaIndex (4, 6, 8), true, ((mkRat (202773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 36, 671, 624, 19, 617, 53], ⟨areaIndex (4, 6, 9), true, ((mkRat (3309) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [72, 48, 647, 669, 661, 46, 53], ⟨areaIndex (3, 6, 9), true, ((mkRat (104623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [75, 58, 679, 661, 75], ⟨areaIndex (0, 3, 9), false, ((mkRat (429747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [75, 58, 679, 661, 2, 642, 40], ⟨areaIndex (1, 4, 9), true, ((mkRat (135509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [76, 687, 21, 641, 8, 631], ⟨areaIndex (0, 2, 5), true, ((mkRat (2927) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [182, 690, 677, 647, 182], ⟨areaIndex (0, 4, 6), false, ((mkRat (183817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [627, 654, 23, 22, 668, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (23183) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [627, 654, 23, 22, 675, 19], ⟨areaIndex (0, 4, 5), true, ((mkRat (3549) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [627, 654, 23, 22, 74, 686, 53], ⟨areaIndex (3, 4, 5), false, ((mkRat (9542) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [698, 59, 657, 664, 1, 2, 696], ⟨areaIndex (0, 1, 6), true, ((mkRat (225501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [698, 59, 657, 664, 12, 697], ⟨areaIndex (0, 4, 6), true, ((mkRat (179179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [91, 651, 58, 53, 7, 8, 670], ⟨areaIndex (0, 2, 9), true, ((mkRat (9483) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [91, 651, 58, 53, 36, 39, 659], ⟨areaIndex (1, 6, 9), true, ((mkRat (10807) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [628, 655, 58, 691, 75, 25], ⟨areaIndex (0, 8, 9), false, ((mkRat (611349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [673, 648, 688, 59, 91, 167, 56], ⟨areaIndex (3, 6, 8), false, ((mkRat (590001) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [658, 699, 676], ⟨areaIndex (0, 1, 7), true, ((mkRat (92069) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [656, 694, 20], ⟨areaIndex (0, 2, 6), true, ((mkRat (175531) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [50, 701, 28], ⟨areaIndex (0, 2, 7), true, ((mkRat (16923) 40000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [653, 694, 22], ⟨areaIndex (0, 2, 8), true, ((mkRat (587361) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [58, 661, 679], ⟨areaIndex (0, 3, 8), true, ((mkRat (729173) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [688, 700, 676], ⟨areaIndex (0, 4, 7), true, ((mkRat (725119) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [689, 700, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (59369) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [660, 33, 702], ⟨areaIndex (1, 2, 9), true, ((mkRat (39463) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [58, 691, 655], ⟨areaIndex (3, 6, 8), true, ((mkRat (37253) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [59, 689, 662], ⟨areaIndex (4, 5, 8), true, ((mkRat (15623) 40000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [59, 690, 649], ⟨areaIndex (4, 5, 9), true, ((mkRat (46959) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 21, 707, 697, 76], ⟨areaIndex (0, 2, 5), true, ((mkRat (14649) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [12, 21, 672, 697, 76], ⟨areaIndex (0, 3, 5), true, ((mkRat (31439) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [711, 23, 19, 22, 703], ⟨areaIndex (0, 4, 5), true, ((mkRat (5557) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [680, 40, 31, 681, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (190457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [31, 650, 34, 40, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (108589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 7, 9⟩), [50, 0, 712, 707, 83], ⟨areaIndex (0, 2, 9), true, ((mkRat (237419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 7⟩), [45, 31, 683, 680, 83], ⟨areaIndex (2, 3, 4), true, ((mkRat (241611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [722, 711, 686, 8, 74], ⟨areaIndex (2, 4, 8), true, ((mkRat (51541) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [722, 19, 53, 8, 74], ⟨areaIndex (2, 4, 9), true, ((mkRat (29307) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [664, 718, 59, 12, 698], ⟨areaIndex (0, 4, 6), true, ((mkRat (179287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 676, 688, 20, 695], ⟨areaIndex (5, 6, 7), true, ((mkRat (27621) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [59, 677, 690, 20, 695], ⟨areaIndex (5, 6, 9), true, ((mkRat (118559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [60, 705, 720, 678, 76], ⟨areaIndex (1, 7, 8), true, ((mkRat (24487) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [53, 679, 58, 19, 692], ⟨areaIndex (4, 8, 9), true, ((mkRat (120369) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [680, 676, 36, 707, 33, 672, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (201793) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [714, 28, 729, 21, 715, 678, 76], ⟨areaIndex (5, 8, 9), true, ((mkRat (23653) 100000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [689, 28, 729, 676, 690, 678, 76], ⟨areaIndex (6, 8, 9), true, ((mkRat (178251) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [682, 25, 59, 708, 48, 22, 77], ⟨areaIndex (2, 5, 6), true, ((mkRat (22483) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [684, 25, 59, 709, 664, 22, 77], ⟨areaIndex (3, 5, 6), true, ((mkRat (152343) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [685, 699, 710, 36, 672, 39, 74], ⟨areaIndex (1, 6, 7), true, ((mkRat (47399) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [686, 699, 711, 36, 709, 39, 74], ⟨areaIndex (1, 6, 8), true, ((mkRat (209393) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [53, 706, 19, 730, 661, 48, 74], ⟨areaIndex (2, 6, 9), true, ((mkRat (487) 2500))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [12, 50, 53, 707, 19, 45, 88], ⟨areaIndex (0, 3, 9), true, ((mkRat (217813) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [20, 686, 25, 684, 22, 664, 74], ⟨areaIndex (5, 6, 8), true, ((mkRat (95717) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [21, 686, 678, 684, 22, 685, 74], ⟨areaIndex (5, 7, 8), true, ((mkRat (32811) 125000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [31, 713, 723, 36, 40, 730, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (177841) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [705, 58, 28, 681, 6, 56, 75], ⟨areaIndex (1, 7, 9), true, ((mkRat (94859) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [710, 58, 28, 686, 19, 56, 75], ⟨areaIndex (4, 7, 9), true, ((mkRat (91017) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [31, 57, 720, 46, 34, 53, 88], ⟨areaIndex (1, 3, 9), true, ((mkRat (60169) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 729, 719, 679, 2, 58, 74], ⟨areaIndex (1, 8, 9), true, ((mkRat (70181) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [736, 699, 25], ⟨areaIndex (0, 1, 8), true, ((mkRat (263947) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [733, 716, 20], ⟨areaIndex (0, 2, 6), true, ((mkRat (70381) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 9)), [50, 721, 28], ⟨areaIndex (0, 2, 7), true, ((mkRat (423419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [734, 717, 20], ⟨areaIndex (0, 3, 6), true, ((mkRat (201269) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [57, 738, 28], ⟨areaIndex (0, 3, 7), true, ((mkRat (403813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [76, 718, 21], ⟨areaIndex (4, 5, 7), false, ((mkRat (341127) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [688, 725, 676], ⟨areaIndex (0, 4, 7), true, ((mkRat (725227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [689, 725, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (23753) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [21, 20, 726], ⟨areaIndex (0, 6, 7), true, ((mkRat (64821) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [23, 20, 727], ⟨areaIndex (0, 6, 9), true, ((mkRat (304559) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [21, 22, 740], ⟨areaIndex (0, 7, 8), true, ((mkRat (56061) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [22, 23, 731], ⟨areaIndex (0, 8, 9), true, ((mkRat (42253) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [730, 33, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (387793) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [737, 33, 702], ⟨areaIndex (1, 2, 9), true, ((mkRat (39587) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 744, 745], ⟨areaIndex (1, 3, 8), true, ((mkRat (247031) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [724, 50, 743], ⟨areaIndex (2, 4, 7), true, ((mkRat (50949) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [741, 734, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (26449) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [53, 57, 743], ⟨areaIndex (3, 4, 7), true, ((mkRat (184017) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [53, 58, 729], ⟨areaIndex (3, 4, 8), true, ((mkRat (213369) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [59, 688, 726], ⟨areaIndex (4, 5, 7), true, ((mkRat (113671) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 36, 749, 699, 752, 720, 763], ⟨areaIndex (4, 6, 7), true, ((mkRat (7021) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 36, 749, 699, 753, 40, 764], ⟨areaIndex (4, 6, 8), true, ((mkRat (20401) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 36, 749, 699, 19, 693, 53], ⟨areaIndex (4, 6, 9), true, ((mkRat (3323) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [72, 48, 725, 747, 738, 46, 53], ⟨areaIndex (3, 6, 9), true, ((mkRat (10463) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [75, 58, 757, 738, 75], ⟨areaIndex (0, 3, 9), false, ((mkRat (212827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [75, 58, 757, 738, 2, 719, 40], ⟨areaIndex (1, 4, 9), true, ((mkRat (136751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [76, 765, 21, 718, 8, 748], ⟨areaIndex (0, 2, 5), true, ((mkRat (917) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [182, 768, 755, 725, 182], ⟨areaIndex (0, 4, 6), false, ((mkRat (365597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [703, 731, 23, 22, 746, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (185877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [703, 731, 23, 22, 753, 19], ⟨areaIndex (0, 4, 5), true, ((mkRat (2223) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [703, 731, 23, 22, 74, 764, 53], ⟨areaIndex (3, 4, 5), false, ((mkRat (122011) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 2, false⟩, [83, 50, 742, 759, 0, 748], ⟨areaIndex (0, 2, 9), true, ((mkRat (11907) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [776, 59, 734, 741, 1, 2, 774], ⟨areaIndex (0, 1, 6), true, ((mkRat (9041) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [776, 59, 734, 741, 12, 775], ⟨areaIndex (0, 4, 6), true, ((mkRat (17999) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [91, 729, 58, 53, 36, 39, 736], ⟨areaIndex (1, 6, 9), true, ((mkRat (13539) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [704, 732, 58, 769, 75, 25], ⟨areaIndex (0, 8, 9), false, ((mkRat (611261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [751, 726, 766, 59, 91, 167, 56], ⟨areaIndex (3, 6, 8), false, ((mkRat (294947) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [735, 778, 754], ⟨areaIndex (0, 1, 7), true, ((mkRat (369863) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [733, 772, 20], ⟨areaIndex (0, 2, 6), true, ((mkRat (70427) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [50, 777, 28], ⟨areaIndex (0, 2, 7), true, ((mkRat (21207) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [58, 738, 757], ⟨areaIndex (0, 3, 8), true, ((mkRat (733343) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [766, 779, 754], ⟨areaIndex (0, 4, 7), true, ((mkRat (728767) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [767, 779, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (477) 1000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [737, 33, 780], ⟨areaIndex (1, 2, 9), true, ((mkRat (24757) 62500))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [58, 769, 732], ⟨areaIndex (3, 6, 8), true, ((mkRat (375881) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [59, 767, 739], ⟨areaIndex (4, 5, 8), true, ((mkRat (392727) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [59, 768, 727], ⟨areaIndex (4, 5, 9), true, ((mkRat (377709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [8, 21, 785, 775, 76], ⟨areaIndex (0, 2, 5), true, ((mkRat (73431) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [12, 21, 750, 775, 76], ⟨areaIndex (0, 3, 5), true, ((mkRat (1259) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [788, 23, 19, 22, 781], ⟨areaIndex (0, 4, 5), true, ((mkRat (178161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [758, 40, 31, 760, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (192041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [31, 728, 34, 40, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (108993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 7, 9⟩), [50, 0, 789, 785, 83], ⟨areaIndex (0, 2, 9), true, ((mkRat (238563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 7⟩), [45, 31, 761, 758, 83], ⟨areaIndex (2, 3, 4), true, ((mkRat (243639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [799, 788, 764, 8, 74], ⟨areaIndex (2, 4, 8), true, ((mkRat (416343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [741, 795, 59, 12, 776], ⟨areaIndex (0, 4, 6), true, ((mkRat (45021) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 5⟩), [48, 20, 59, 784, 773], ⟨areaIndex (2, 5, 6), true, ((mkRat (7077) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 754, 766, 20, 773], ⟨areaIndex (5, 6, 7), true, ((mkRat (139597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [59, 755, 768, 20, 773], ⟨areaIndex (5, 6, 9), true, ((mkRat (59869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [60, 783, 797, 756, 76], ⟨areaIndex (1, 7, 8), true, ((mkRat (12347) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [53, 757, 58, 19, 770], ⟨areaIndex (4, 8, 9), true, ((mkRat (243947) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [758, 754, 36, 785, 33, 750, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (203089) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [791, 28, 806, 21, 792, 756, 76], ⟨areaIndex (5, 8, 9), true, ((mkRat (239863) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [767, 28, 806, 754, 768, 756, 76], ⟨areaIndex (6, 8, 9), true, ((mkRat (22631) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [762, 25, 59, 786, 741, 22, 77], ⟨areaIndex (3, 5, 6), true, ((mkRat (76683) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [764, 778, 788, 36, 786, 39, 74], ⟨areaIndex (1, 6, 8), true, ((mkRat (52757) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [53, 784, 19, 807, 738, 48, 74], ⟨areaIndex (2, 6, 9), true, ((mkRat (24477) 125000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [12, 50, 53, 785, 19, 45, 88], ⟨areaIndex (0, 3, 9), true, ((mkRat (54483) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [20, 764, 25, 762, 22, 741, 74], ⟨areaIndex (5, 6, 8), true, ((mkRat (48251) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [21, 764, 756, 762, 22, 763, 74], ⟨areaIndex (5, 7, 8), true, ((mkRat (133123) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [31, 790, 800, 36, 40, 807, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (179419) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [783, 58, 28, 760, 6, 56, 75], ⟨areaIndex (1, 7, 9), true, ((mkRat (23811) 125000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [787, 58, 28, 764, 19, 56, 75], ⟨areaIndex (4, 7, 9), true, ((mkRat (5711) 31250))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [31, 57, 797, 46, 34, 53, 88], ⟨areaIndex (1, 3, 9), true, ((mkRat (120383) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 806, 796, 757, 2, 58, 74], ⟨areaIndex (1, 8, 9), true, ((mkRat (14237) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [811, 778, 25], ⟨areaIndex (0, 1, 8), true, ((mkRat (530053) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [802, 793, 20], ⟨areaIndex (0, 2, 6), true, ((mkRat (176547) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 9)), [50, 798, 28], ⟨areaIndex (0, 2, 7), true, ((mkRat (424563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [810, 794, 20], ⟨areaIndex (0, 3, 6), true, ((mkRat (403741) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [57, 813, 28], ⟨areaIndex (0, 3, 7), true, ((mkRat (100983) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [766, 801, 754], ⟨areaIndex (0, 4, 7), true, ((mkRat (728861) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [767, 801, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (238547) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [21, 20, 803], ⟨areaIndex (0, 6, 7), true, ((mkRat (325597) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [23, 20, 804], ⟨areaIndex (0, 6, 9), true, ((mkRat (152869) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [21, 22, 815], ⟨areaIndex (0, 7, 8), true, ((mkRat (226123) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [22, 23, 808], ⟨areaIndex (0, 8, 9), true, ((mkRat (425863) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [807, 33, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (389089) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [812, 33, 780], ⟨areaIndex (1, 2, 9), true, ((mkRat (49641) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 819, 820], ⟨areaIndex (1, 3, 8), true, ((mkRat (498123) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [48, 802, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (9351) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [816, 810, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (85157) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [53, 57, 818], ⟨areaIndex (3, 4, 7), true, ((mkRat (23047) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [53, 58, 806], ⟨areaIndex (3, 4, 8), true, ((mkRat (429947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 36, 824, 778, 826, 797, 837], ⟨areaIndex (4, 6, 7), true, ((mkRat (14099) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 36, 824, 778, 827, 40, 838], ⟨areaIndex (4, 6, 8), true, ((mkRat (102551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 36, 824, 778, 19, 771, 53], ⟨areaIndex (4, 6, 9), true, ((mkRat (166703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [72, 835, 795, 793, 813, 46, 53], ⟨areaIndex (3, 5, 9), true, ((mkRat (65229) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [72, 48, 801, 822, 813, 46, 53], ⟨areaIndex (3, 6, 9), true, ((mkRat (104641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [75, 58, 831, 813, 75], ⟨areaIndex (0, 3, 9), false, ((mkRat (422321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [182, 841, 829, 801, 182], ⟨areaIndex (0, 4, 6), false, ((mkRat (72773) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [781, 808, 23, 22, 821, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (23279) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [781, 808, 23, 22, 827, 19], ⟨areaIndex (0, 4, 5), true, ((mkRat (7127) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [781, 808, 23, 22, 74, 838, 53], ⟨areaIndex (3, 4, 5), false, ((mkRat (76189) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 2, false⟩, [83, 50, 817, 833, 0, 823], ⟨areaIndex (0, 2, 9), true, ((mkRat (14951) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [848, 59, 810, 816, 1, 2, 846], ⟨areaIndex (0, 1, 6), true, ((mkRat (226489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [848, 59, 810, 816, 12, 847], ⟨areaIndex (0, 4, 6), true, ((mkRat (18071) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [782, 809, 58, 843, 75, 25], ⟨areaIndex (0, 8, 9), false, ((mkRat (611183) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [50, 849, 28], ⟨areaIndex (0, 2, 7), true, ((mkRat (6644) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [58, 813, 831], ⟨areaIndex (0, 3, 8), true, ((mkRat (147359) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [839, 851, 828], ⟨areaIndex (0, 4, 7), true, ((mkRat (731891) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [840, 851, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (119703) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [59, 840, 814], ⟨areaIndex (4, 5, 8), true, ((mkRat (98651) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [59, 841, 804], ⟨areaIndex (4, 5, 9), true, ((mkRat (379441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [12, 21, 825, 847, 76], ⟨areaIndex (0, 3, 5), true, ((mkRat (157539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [856, 23, 19, 22, 852], ⟨areaIndex (0, 4, 5), true, ((mkRat (178459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [832, 40, 31, 834, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (96713) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [31, 805, 34, 40, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (1708) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [816, 860, 59, 12, 848], ⟨areaIndex (0, 4, 6), true, ((mkRat (180793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 828, 839, 20, 845], ⟨areaIndex (5, 6, 7), true, ((mkRat (1127) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [59, 829, 841, 20, 845], ⟨areaIndex (5, 6, 9), true, ((mkRat (483) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [53, 831, 58, 19, 844], ⟨areaIndex (4, 8, 9), true, ((mkRat (123303) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [832, 828, 36, 853, 33, 825, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (204203) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [857, 28, 866, 21, 858, 830, 76], ⟨areaIndex (5, 8, 9), true, ((mkRat (242617) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [840, 28, 866, 828, 841, 830, 76], ⟨areaIndex (6, 8, 9), true, ((mkRat (183363) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [836, 25, 59, 854, 816, 22, 77], ⟨areaIndex (3, 5, 6), true, ((mkRat (154243) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [12, 50, 53, 853, 19, 45, 88], ⟨areaIndex (0, 3, 9), true, ((mkRat (54513) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [20, 838, 25, 836, 22, 816, 74], ⟨areaIndex (5, 6, 8), true, ((mkRat (24299) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [21, 838, 830, 836, 22, 837, 74], ⟨areaIndex (5, 7, 8), true, ((mkRat (8419) 31250))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [855, 58, 28, 838, 19, 56, 75], ⟨areaIndex (4, 7, 9), true, ((mkRat (91689) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [1, 59, 861, 20, 2, 870, 74], ⟨areaIndex (1, 5, 6), true, ((mkRat (21327) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 866, 861, 831, 2, 58, 74], ⟨areaIndex (1, 8, 9), true, ((mkRat (288097) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [870, 859, 20], ⟨areaIndex (0, 3, 6), true, ((mkRat (202391) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [58, 871, 831], ⟨areaIndex (0, 3, 8), true, ((mkRat (147383) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [839, 863, 828], ⟨areaIndex (0, 4, 7), true, ((mkRat (365987) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [840, 863, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (95779) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [21, 20, 864], ⟨areaIndex (0, 6, 7), true, ((mkRat (523) 1600))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [23, 20, 865], ⟨areaIndex (0, 6, 9), true, ((mkRat (1227) 4000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [21, 22, 873], ⟨areaIndex (0, 7, 8), true, ((mkRat (28463) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [867, 33, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (390203) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [870, 36, 875], ⟨areaIndex (1, 3, 5), true, ((mkRat (176939) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [53, 57, 874], ⟨areaIndex (3, 4, 7), true, ((mkRat (184689) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [53, 58, 866], ⟨areaIndex (3, 4, 8), true, ((mkRat (216303) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [58, 842, 868], ⟨areaIndex (3, 5, 8), true, ((mkRat (18643) 40000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [58, 843, 869], ⟨areaIndex (3, 6, 8), true, ((mkRat (95251) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [59, 839, 864], ⟨areaIndex (4, 5, 7), true, ((mkRat (459459) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [59, 840, 872], ⟨areaIndex (4, 5, 8), true, ((mkRat (197649) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [59, 841, 865], ⟨areaIndex (4, 5, 9), true, ((mkRat (380453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 36, 877, 850, 879, 862, 886], ⟨areaIndex (4, 6, 7), true, ((mkRat (113177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 36, 877, 850, 880, 40, 887], ⟨areaIndex (4, 6, 8), true, ((mkRat (20603) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 878 (0, 3, 8) true, [((mkRat (-147383) 200000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 879 (0, 4, 7) false, [((mkRat (-365987) 500000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 45 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 884 (1, 2, 3) true, [((mkRat (-390203) 1000000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 34 (1, 2, 7) true, [((mkRat (-347) 500), []), (-1, [0, 1]), (1, [0, 8]), (1, [1, 9])]⟩,
    ⟨.endpoint 56 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 887 (3, 4, 8) false, [((mkRat (-716303) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 60 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 40 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 891 (4, 5, 8) true, [((mkRat (-197649) 500000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 894 (4, 6, 8) true, [((mkRat (-20603) 100000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 57 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 866 (4, 8, 9) false, [((mkRat (-123303) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 53 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 6 (0, 1, 9) false, [((mkRat (-347) 500), []), (1, [0, 12])]⟩,
    ⟨.endpoint 59 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 21 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 22 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 19 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 882 (0, 6, 9) false, [((mkRat (-1227) 4000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 885 (1, 3, 5) false, [((mkRat (-176939) 500000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 876 (1, 8, 9) false, [((mkRat (-288097) 1000000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 888 (3, 5, 8) false, [((mkRat (-18643) 40000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 889 (3, 6, 8) false, [((mkRat (-95251) 250000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 890 (4, 5, 7) true, [((mkRat (-459459) 1000000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 892 (4, 5, 9) true, [((mkRat (-380453) 1000000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 893 (4, 6, 7) true, [((mkRat (-113177) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 881 (0, 6, 7) false, [((mkRat (-523) 1600), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 883 (0, 7, 8) true, [((mkRat (-28463) 62500), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 31 (1, 2, 4) true, [((mkRat (-279) 1000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 36 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 58 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩],
    [⟨0, 11, true, ((mkRat (795731) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (48681) 62500))⟩,
    ⟨2, 3, true, ((mkRat (18637) 200000))⟩,
    ⟨3, 1, false, ((mkRat (991559) 1000000))⟩,
    ⟨4, 2, true, ((mkRat (122207) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (111991) 200000))⟩,
    ⟨6, 10, false, ((mkRat (54849) 62500))⟩,
    ⟨7, 3, false, ((mkRat (384751) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (293009) 500000))⟩,
    ⟨8, 9, false, ((mkRat (440719) 500000))⟩,
    ⟨9, 0, false, ((mkRat (970767) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (9921) 20000))⟩,
    ⟨11, 7, false, ((mkRat (737341) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (219377) 250000))⟩,
    ⟨13, 13, false, ((mkRat (171403) 250000))⟩,
    ⟨14, 13, true, ((mkRat (68667) 200000))⟩,
    ⟨15, 0, true, ((mkRat (6327) 8000))⟩,
    ⟨16, 6, true, ((mkRat (245719) 1000000))⟩,
    ⟨17, 5, true, ((mkRat (208247) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (53759) 250000))⟩,
    ⟨19, 12, true, ((mkRat (725993) 1000000))⟩,
    ⟨20, 7, true, ((mkRat (445709) 1000000))⟩,
    ⟨21, 5, false, ((mkRat (9893) 20000))⟩,
    ⟨22, 13, false, ((mkRat (335857) 500000))⟩,
    ⟨23, 4, false, ((mkRat (457039) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (260419) 500000))⟩,
    ⟨25, 5, false, ((mkRat (119349) 250000))⟩,
    ⟨26, 5, false, ((mkRat (463927) 1000000))⟩,
    ⟨27, 7, false, ((mkRat (365767) 500000))⟩,
    ⟨28, 7, true, ((mkRat (232233) 500000))⟩,
    ⟨29, 1, false, ((mkRat (970767) 1000000))⟩,
    ⟨30, 3, false, ((mkRat (191269) 500000))⟩,
    ⟨31, 10, false, ((mkRat (219377) 250000))⟩,
    ⟨32, 9, false, ((mkRat (881427) 1000000))⟩,
    ⟨0, 11, true, ((mkRat (80853) 100000))⟩,
    ⟨33, 8, true, ((mkRat (783551) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (784153) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (479) 5000))⟩,
    ⟨4, 2, true, ((mkRat (134219) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (571967) 1000000))⟩,
    ⟨34, 3, true, ((mkRat (96081) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (875537) 1000000))⟩,
    ⟨7, 3, false, ((mkRat (187933) 500000))⟩,
    ⟨7, 10, true, ((mkRat (74469) 125000))⟩,
    ⟨8, 9, false, ((mkRat (880687) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (957907) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (437707) 500000))⟩,
    ⟨14, 13, true, ((mkRat (356433) 1000000))⟩,
    ⟨15, 0, true, ((mkRat (792767) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (63469) 250000))⟩,
    ⟨17, 5, true, ((mkRat (215993) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (110839) 500000))⟩,
    ⟨35, 7, false, ((mkRat (361927) 500000))⟩,
    ⟨19, 12, true, ((mkRat (364123) 500000))⟩,
    ⟨22, 13, false, ((mkRat (670943) 1000000))⟩,
    ⟨23, 4, false, ((mkRat (112479) 250000))⟩,
    ⟨24, 6, false, ((mkRat (102491) 200000))⟩,
    ⟨26, 5, false, ((mkRat (57349) 125000))⟩,
    ⟨28, 7, true, ((mkRat (472083) 1000000))⟩,
    ⟨29, 1, false, ((mkRat (957907) 1000000))⟩,
    ⟨30, 2, false, ((mkRat (80077) 200000))⟩,
    ⟨30, 3, false, ((mkRat (93493) 250000))⟩,
    ⟨31, 10, false, ((mkRat (437707) 500000))⟩,
    ⟨32, 9, false, ((mkRat (220167) 250000))⟩,
    ⟨0, 11, true, ((mkRat (204219) 250000))⟩,
    ⟨33, 8, true, ((mkRat (398079) 500000))⟩,
    ⟨2, 3, true, ((mkRat (48543) 500000))⟩,
    ⟨4, 2, true, ((mkRat (139889) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (577637) 1000000))⟩,
    ⟨34, 3, true, ((mkRat (10153) 100000))⟩,
    ⟨6, 10, false, ((mkRat (874457) 1000000))⟩,
    ⟨7, 3, false, ((mkRat (92873) 250000))⟩,
    ⟨7, 10, true, ((mkRat (120899) 200000))⟩,
    ⟨8, 9, false, ((mkRat (879679) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (950353) 1000000))⟩,
    ⟨10, 10, true, ((mkRat (151433) 250000))⟩,
    ⟨12, 12, false, ((mkRat (874289) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (181871) 500000))⟩,
    ⟨15, 0, true, ((mkRat (793787) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (365127) 500000))⟩,
    ⟨36, 12, false, ((mkRat (173799) 200000))⟩,
    ⟨16, 6, true, ((mkRat (26247) 100000))⟩,
    ⟨17, 5, true, ((mkRat (221049) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (14181) 62500))⟩,
    ⟨35, 7, false, ((mkRat (713003) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (73093) 100000))⟩,
    ⟨22, 13, false, ((mkRat (83779) 125000))⟩,
    ⟨23, 4, false, ((mkRat (446277) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (254271) 500000))⟩,
    ⟨26, 5, false, ((mkRat (225203) 500000))⟩,
    ⟨28, 7, true, ((mkRat (478487) 1000000))⟩,
    ⟨29, 1, false, ((mkRat (950353) 1000000))⟩,
    ⟨30, 2, false, ((mkRat (99187) 250000))⟩,
    ⟨30, 3, false, ((mkRat (73969) 200000))⟩,
    ⟨31, 10, false, ((mkRat (874289) 1000000))⟩,
    ⟨32, 9, false, ((mkRat (879653) 1000000))⟩],
    [((mkRat (793787) 1000000), (mkRat (950353) 1000000)), ((mkRat (347) 500), (mkRat (950353) 1000000)), ((mkRat (139889) 1000000), (mkRat (99187) 250000)), ((mkRat (10153) 100000), (mkRat (73969) 200000)), ((mkRat (14181) 62500), (mkRat (446277) 1000000)), ((mkRat (221049) 1000000), (mkRat (225203) 500000)), ((mkRat (26247) 100000), (mkRat (254271) 500000)), ((mkRat (478487) 1000000), (mkRat (713003) 1000000)), ((mkRat (398079) 500000), 1), ((mkRat (577637) 1000000), (mkRat (879653) 1000000)), ((mkRat (151433) 250000), (mkRat (874289) 1000000)), ((mkRat (204219) 250000), 1), ((mkRat (73093) 100000), (mkRat (173799) 200000)), ((mkRat (181871) 500000), (mkRat (83779) 125000))]⟩⟩

def bittt_node_rpmpmmpmpmmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-34590497323) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-948498587) 50000000000)),
    .box (0, 4, 5) false ((mkRat (-6031559293) 100000000000)),
    .box (0, 4, 6) false ((mkRat (246118907) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-12076201149) 25000000000)),
    .box (0, 6, 7) false ((mkRat (3319462149) 50000000000)),
    .box (0, 6, 9) false ((mkRat (-4449690583) 500000000000)),
    .box (0, 8, 9) false ((mkRat (-86739919) 7812500000)),
    .box (1, 2, 9) true ((mkRat (-137153994607) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (-25780681127) 500000000000)),
    .box (1, 5, 6) true ((mkRat (2480057931) 31250000000)),
    .box (1, 5, 7) true ((mkRat (-22115344581) 125000000000)),
    .box (1, 5, 8) true ((mkRat (-53308915409) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-11813656373) 200000000000)),
    .box (1, 6, 7) true ((mkRat (11401131357) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-27496811859) 500000000000)),
    .box (1, 8, 9) false ((mkRat (-53687407957) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (956452141) 50000000000)),
    .box (2, 4, 9) false ((mkRat (1033482383) 125000000000)),
    .box (2, 5, 6) false ((mkRat (75831466079) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-165675894293) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-8130126827) 50000000000)),
    .box (2, 5, 9) false ((mkRat (-42262088327) 500000000000)),
    .box (2, 6, 7) false ((mkRat (-72632441511) 500000000000)),
    .box (2, 6, 8) false ((mkRat (-22140210101) 250000000000)),
    .box (2, 6, 9) false ((mkRat (-4255959493) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-197273034263) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-1057394521) 5000000000)),
    .box (3, 5, 9) false ((mkRat (9988707171) 250000000000)),
    .box (3, 6, 8) false ((mkRat (-20446510071) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-101008509053) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-63283213437) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-686233569) 25000000000)),
    .box (4, 6, 9) true ((mkRat (4895545581) 62500000000)),
    .box (5, 8, 9) false ((mkRat (4530354233) 200000000000)),
    .box (6, 8, 9) false ((mkRat (-5123494417) 1000000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(2, 3, 7), [], 9, ((2, 7, 9), true)⟩ true ((mkRat (127441518769) 500000000000)),
    .capacity ⟨(3, 5, 7), [9], 6, ((5, 6, 7), false)⟩ false ((mkRat (8936164179) 15625000000))],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (275444089) 500000000))),
    (.floor (0, 1, 3) false, ((mkRat (793787) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (11256693447) 62500000000))),
    (.floor (0, 1, 6) false, ((mkRat (20834527389) 100000000000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (120205546771) 250000000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 2, 3) true, ((mkRat (48541483) 500000000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 2, 5) true, ((mkRat (76704003) 500000000))),
    (.floor (0, 2, 8) true, ((mkRat (70863993) 125000000))),
    (.floor (0, 2, 9) true, ((mkRat (63109237) 250000000))),
    (.floor (0, 3, 4) true, ((mkRat (42663236797) 50000000000))),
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
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 2, 8) true, ((mkRat (89761791203) 200000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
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
    (.cap (0, 1, 2) false .box, ((mkRat (903170824609) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (950353) 1000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (950353) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (830883174017) 1000000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (165170401047) 200000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (94262663011) 250000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (950353) 1000000))),
    (.cap (0, 2, 6) true .box, ((mkRat (677604540059) 1000000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (835980867509) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (98579706983) 100000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (228816189063) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (94135251539) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (19783789493) 25000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (41603213737) 50000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (162526696179) 250000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (56615113) 100000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (122388324051) 250000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (1126609) 1250000))),
    (.cap (1, 2, 8) true .box, ((mkRat (27811699551) 31250000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (7546165499) 12500000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (184941) 250000))),
    (.cap (1, 3, 8) true .box, ((mkRat (388954414261) 500000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (7903811347) 20000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (82716801291) 100000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (772759) 1000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (95911302751) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (16616394027) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (664658516249) 1000000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (8936164179) 15625000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (601941395809) 1000000000000)))], #[⟨.relation (.fan (0, 1, 3) 6), [67, 37, 4], ⟨areaIndex (0, 3, 6), false, ((mkRat (40563) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [50, 10, 21], ⟨areaIndex (0, 2, 6), true, ((mkRat (21213) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [51, 12, 29], ⟨areaIndex (0, 2, 7), true, ((mkRat (109609) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [76, 58, 30], ⟨areaIndex (0, 3, 9), false, ((mkRat (108653) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [14, 3, 1, 22, 68], ⟨areaIndex (0, 3, 5), true, ((mkRat (130553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [13, 21, 100, 17, 96], ⟨areaIndex (0, 4, 5), true, ((mkRat (8811) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [13, 27, 16, 17, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (296503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [14, 23, 15, 22, 80], ⟨areaIndex (0, 3, 5), true, ((mkRat (13919) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [34, 1, 37, 0, 81], ⟨areaIndex (0, 1, 6), true, ((mkRat (44177) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [39, 2, 41, 1, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (30019) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 7⟩), [35, 37, 34, 38, 81], ⟨areaIndex (1, 6, 7), true, ((mkRat (159831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [32, 44, 35, 41, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (4067) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [53, 1, 105, 15, 75], ⟨areaIndex (1, 3, 8), true, ((mkRat (30919) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [47, 13, 54, 8, 99], ⟨areaIndex (2, 3, 4), true, ((mkRat (162687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [54, 15, 58, 13, 93], ⟨areaIndex (0, 3, 9), true, ((mkRat (43299) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [53, 2, 41, 13, 78], ⟨areaIndex (1, 3, 4), true, ((mkRat (16633) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [109, 20, 54, 9, 75], ⟨areaIndex (2, 4, 9), true, ((mkRat (180003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [60, 5, 107, 28, 77], ⟨areaIndex (1, 7, 8), true, ((mkRat (98697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [54, 7, 42, 110, 79], ⟨areaIndex (1, 3, 9), true, ((mkRat (50883) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [54, 30, 58, 20, 99], ⟨areaIndex (4, 8, 9), true, ((mkRat (33313) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [111, 25, 40, 14, 37, 18, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (3357) 25000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [31, 26, 37, 11, 34, 15, 69], ⟨areaIndex (2, 3, 6), true, ((mkRat (4309) 25000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [48, 26, 59, 11, 49, 23, 78], ⟨areaIndex (2, 5, 6), true, ((mkRat (110341) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [52, 26, 59, 15, 116, 23, 78], ⟨areaIndex (3, 5, 6), true, ((mkRat (8133) 62500))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [111, 27, 40, 110, 37, 20, 70], ⟨areaIndex (3, 4, 6), true, ((mkRat (29497) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 7), [21, 35, 25, 33, 22, 34, 66], ⟨areaIndex (5, 6, 7), true, ((mkRat (54883) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 7 8), [22, 36, 28, 33, 23, 35, 66], ⟨areaIndex (5, 7, 8), true, ((mkRat (36601) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [101, 37, 59, 1, 21, 111, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (329) 2000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 9), [123, 114, 27, 111, 20, 37, 67], ⟨areaIndex (4, 6, 9), true, ((mkRat (124593) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [54, 104, 20, 37, 110, 40, 75], ⟨areaIndex (1, 6, 9), true, ((mkRat (53367) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [54, 10, 20, 45, 110, 48, 75], ⟨areaIndex (2, 5, 9), true, ((mkRat (4413) 31250))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [54, 97, 20, 117, 110, 49, 75], ⟨areaIndex (2, 6, 9), true, ((mkRat (34757) 200000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [13, 51, 54, 98, 20, 46, 89], ⟨areaIndex (0, 3, 9), true, ((mkRat (44651) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [5, 58, 29, 108, 7, 56, 76], ⟨areaIndex (1, 7, 9), true, ((mkRat (172451) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [18, 58, 29, 53, 20, 56, 76], ⟨areaIndex (4, 7, 9), true, ((mkRat (169383) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [32, 57, 107, 47, 35, 54, 89], ⟨areaIndex (1, 3, 9), true, ((mkRat (120827) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [6, 130, 30, 107, 7, 60, 77], ⟨areaIndex (1, 8, 9), true, ((mkRat (92607) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [37, 19, 102, 41, 104, 53, 67], ⟨areaIndex (4, 6, 8), true, ((mkRat (30291) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [1, 59, 111, 21, 2, 119, 75], ⟨areaIndex (1, 5, 6), true, ((mkRat (19943) 200000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 7 8), [113, 24, 28, 43, 6, 63, 68], ⟨areaIndex (5, 8, 9), true, ((mkRat (69309) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [113, 27, 28, 125, 6, 64, 68], ⟨areaIndex (6, 8, 9), true, ((mkRat (107361) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [37, 67, 104], ⟨areaIndex (0, 3, 6), false, ((mkRat (159117) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [118, 10, 21], ⟨areaIndex (0, 2, 6), true, ((mkRat (356749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [119, 103, 21], ⟨areaIndex (0, 3, 6), true, ((mkRat (181159) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [57, 128, 29], ⟨areaIndex (0, 3, 7), true, ((mkRat (81851) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [58, 76, 128], ⟨areaIndex (0, 8, 9), false, ((mkRat (59901) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [133, 123, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (47333) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [22, 21, 121], ⟨areaIndex (0, 6, 7), true, ((mkRat (147883) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [22, 23, 122], ⟨areaIndex (0, 7, 8), true, ((mkRat (83101) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [23, 24, 135], ⟨areaIndex (0, 8, 9), true, ((mkRat (162309) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [117, 34, 37], ⟨areaIndex (1, 2, 3), true, ((mkRat (8959) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [127, 34, 125], ⟨areaIndex (1, 2, 9), true, ((mkRat (373519) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [57, 131, 129], ⟨areaIndex (1, 3, 7), true, ((mkRat (193139) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 131, 132], ⟨areaIndex (1, 3, 8), true, ((mkRat (399041) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [134, 106, 121], ⟨areaIndex (1, 5, 7), true, ((mkRat (11541) 31250))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [134, 125, 62], ⟨areaIndex (1, 5, 9), true, ((mkRat (299449) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [49, 118, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (296341) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [112, 51, 130], ⟨areaIndex (2, 4, 7), true, ((mkRat (221193) 500000))⟩⟩,
    ⟨.relation (.affine (2, 5, 7, 9)), [51, 126, 63], ⟨areaIndex (2, 5, 7), true, ((mkRat (20451) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [120, 119, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (370613) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [54, 57, 130], ⟨areaIndex (3, 4, 7), true, ((mkRat (355383) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [54, 58, 115], ⟨areaIndex (3, 4, 8), true, ((mkRat (70513) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [58, 55, 136], ⟨areaIndex (3, 6, 8), true, ((mkRat (293361) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [59, 133, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (76791) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [59, 124, 62], ⟨areaIndex (4, 5, 9), true, ((mkRat (310593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 37, 139, 104, 18, 107, 156], ⟨areaIndex (4, 6, 7), true, ((mkRat (109303) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 37, 139, 104, 142, 41, 157], ⟨areaIndex (4, 6, 8), true, ((mkRat (181283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 37, 139, 104, 20, 42, 54], ⟨areaIndex (4, 6, 9), true, ((mkRat (37953) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 3, false⟩, [68, 150, 22, 3, 1, 140], ⟨areaIndex (0, 3, 5), true, ((mkRat (155239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [70, 151, 24, 3, 8, 146, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (62181) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [70, 125, 27, 104, 8, 146, 47], ⟨areaIndex (2, 3, 6), true, ((mkRat (7327) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [72, 152, 101, 10, 128, 47, 54], ⟨areaIndex (3, 5, 9), true, ((mkRat (8351) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [72, 49, 123, 138, 128, 47, 54], ⟨areaIndex (3, 6, 9), true, ((mkRat (52873) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [73, 118, 21, 10, 2, 32, 40], ⟨areaIndex (1, 4, 5), true, ((mkRat (1852) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [75, 155, 101, 164, 144, 56, 60], ⟨areaIndex (5, 7, 8), true, ((mkRat (45751) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [137, 119, 21, 164, 13, 123], ⟨areaIndex (0, 4, 5), true, ((mkRat (103) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [76, 58, 145, 128, 76], ⟨areaIndex (0, 3, 9), false, ((mkRat (497647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [76, 58, 145, 128, 6, 149], ⟨areaIndex (1, 8, 9), true, ((mkRat (11899) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 8, 9, true⟩, [79, 160, 24, 171, 145, 115], ⟨areaIndex (5, 8, 9), true, ((mkRat (13979) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [79, 163, 27, 123, 144, 60, 65], ⟨areaIndex (6, 7, 8), true, ((mkRat (136679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 3, false⟩, [80, 170, 23, 22, 140, 15], ⟨areaIndex (0, 3, 5), true, ((mkRat (2466) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 1, 3, false⟩, [80, 170, 23, 22, 67, 148, 149], ⟨areaIndex (1, 3, 5), false, ((mkRat (141527) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 2, 7, true⟩, [80, 170, 23, 22, 74, 91], ⟨areaIndex (2, 5, 7), false, ((mkRat (651683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [80, 170, 23, 22, 75, 156, 157], ⟨areaIndex (3, 4, 5), false, ((mkRat (7531) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [80, 170, 23, 22, 76, 56], ⟨areaIndex (3, 5, 8), false, ((mkRat (320049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [80, 170, 23, 22, 77, 60], ⟨areaIndex (4, 5, 7), false, ((mkRat (329361) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [141, 174, 24, 23, 6, 7], ⟨areaIndex (0, 1, 5), true, ((mkRat (91199) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [141, 174, 24, 23, 142, 20], ⟨areaIndex (0, 4, 5), true, ((mkRat (166537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 2, true⟩, [81, 166, 37, 34, 66, 71], ⟨areaIndex (0, 2, 6), false, ((mkRat (334193) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 3, true⟩, [81, 166, 37, 34, 67, 8], ⟨areaIndex (0, 3, 6), false, ((mkRat (622183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 7, true⟩, [81, 166, 37, 34, 35, 148], ⟨areaIndex (1, 6, 7), true, ((mkRat (88727) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 7, true⟩, [81, 166, 37, 34, 83, 46], ⟨areaIndex (2, 6, 7), false, ((mkRat (589907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 2, 5, true⟩, [83, 51, 129, 147, 33, 154], ⟨areaIndex (2, 5, 9), true, ((mkRat (145203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [87, 58, 173, 131, 67, 69], ⟨areaIndex (0, 1, 9), false, ((mkRat (818181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 5), 9, 1, 4, true⟩, [178, 63, 51, 188, 32, 169, 107], ⟨areaIndex (1, 4, 9), true, ((mkRat (25877) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [179, 59, 119, 120, 93, 180], ⟨areaIndex (3, 6, 8), false, ((mkRat (556049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [92, 130, 57, 54, 165, 152, 154], ⟨areaIndex (2, 5, 9), true, ((mkRat (176809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [93, 115, 58, 54, 75, 78], ⟨areaIndex (0, 4, 9), false, ((mkRat (51291) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [94, 63, 57, 167, 157, 159, 60], ⟨areaIndex (4, 8, 9), true, ((mkRat (170033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [94, 63, 57, 167, 158, 61, 175], ⟨areaIndex (6, 8, 9), true, ((mkRat (27157) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [180, 174, 58, 167, 179, 95], ⟨areaIndex (4, 5, 9), false, ((mkRat (257417) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [191, 195, 58, 168, 76, 26], ⟨areaIndex (0, 8, 9), false, ((mkRat (143143) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [181, 121, 161, 59, 93, 180, 56], ⟨areaIndex (3, 6, 8), false, ((mkRat (27477) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [95, 61, 162, 59, 130, 63, 65], ⟨areaIndex (6, 7, 9), true, ((mkRat (104801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [196, 62, 163, 59, 2, 182, 7], ⟨areaIndex (0, 1, 6), true, ((mkRat (113963) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [196, 62, 163, 59, 183, 20], ⟨areaIndex (0, 4, 6), true, ((mkRat (21809) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (13526532189) 25000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (44805390581) 100000000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [146, 82], ⟨areaIndex (2, 3, 4), true, ((mkRat (44483) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [186, 200, 143], ⟨areaIndex (0, 1, 7), true, ((mkRat (350573) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [162, 201, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (89751) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [193, 163, 27], ⟨areaIndex (0, 4, 6), false, ((mkRat (97461) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [22, 23, 170], ⟨areaIndex (0, 7, 8), true, ((mkRat (92251) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [23, 24, 174], ⟨areaIndex (0, 8, 9), true, ((mkRat (32579) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [166, 34, 37], ⟨areaIndex (1, 2, 3), true, ((mkRat (14767) 40000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [58, 131, 173], ⟨areaIndex (1, 3, 8), true, ((mkRat (404211) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 9), [51, 192, 63], ⟨areaIndex (2, 5, 7), true, ((mkRat (362809) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 58, 194], ⟨areaIndex (3, 4, 8), true, ((mkRat (356033) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [57, 168, 199], ⟨areaIndex (3, 6, 7), true, ((mkRat (303547) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [59, 162, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (367283) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [59, 163, 62], ⟨areaIndex (4, 5, 9), true, ((mkRat (84453) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [6, 24, 7, 23, 197], ⟨areaIndex (0, 1, 5), true, ((mkRat (9541) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [13, 21, 176, 201, 185], ⟨areaIndex (0, 4, 5), true, ((mkRat (171797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [13, 22, 140, 216, 77], ⟨areaIndex (0, 3, 5), true, ((mkRat (79493) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [204, 24, 20, 23, 197], ⟨areaIndex (0, 4, 5), true, ((mkRat (185611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [208, 41, 32, 209, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (82647) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [32, 113, 35, 41, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (103461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [202, 20, 54, 9, 75], ⟨areaIndex (2, 4, 9), true, ((mkRat (222051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 143, 161, 21, 205], ⟨areaIndex (5, 6, 7), true, ((mkRat (122707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [59, 27, 163, 21, 205], ⟨areaIndex (5, 6, 9), true, ((mkRat (102773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [60, 203, 220, 206, 77], ⟨areaIndex (1, 7, 8), true, ((mkRat (4393) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [54, 207, 58, 20, 172], ⟨areaIndex (4, 8, 9), true, ((mkRat (190577) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [208, 143, 37, 98, 34, 140, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (197847) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [219, 143, 40, 140, 37, 18, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (31881) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [213, 29, 225, 22, 214, 206, 77], ⟨areaIndex (5, 8, 9), true, ((mkRat (187533) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [162, 29, 225, 143, 163, 206, 77], ⟨areaIndex (6, 8, 9), true, ((mkRat (8581) 62500))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [152, 26, 59, 11, 49, 23, 78], ⟨areaIndex (2, 5, 6), true, ((mkRat (112379) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [155, 26, 59, 15, 227, 23, 78], ⟨areaIndex (3, 5, 6), true, ((mkRat (143847) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [218, 37, 59, 1, 21, 219, 177], ⟨areaIndex (0, 4, 6), true, ((mkRat (188049) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [156, 200, 18, 37, 140, 40, 75], ⟨areaIndex (1, 6, 7), true, ((mkRat (186249) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [211, 200, 204, 37, 15, 40, 75], ⟨areaIndex (1, 6, 8), true, ((mkRat (1521) 8000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [54, 200, 20, 37, 128, 40, 75], ⟨areaIndex (1, 6, 9), true, ((mkRat (27009) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [22, 211, 206, 155, 23, 156, 75], ⟨areaIndex (5, 7, 8), true, ((mkRat (102921) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [32, 212, 153, 37, 220, 226, 83], ⟨areaIndex (3, 4, 6), true, ((mkRat (40581) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [18, 58, 29, 211, 20, 56, 76], ⟨areaIndex (4, 7, 9), true, ((mkRat (177211) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [32, 57, 220, 47, 35, 54, 89], ⟨areaIndex (1, 3, 9), true, ((mkRat (30257) 250000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 6 9), [235, 218, 27, 169, 7, 59, 196], ⟨areaIndex (0, 1, 6), true, ((mkRat (228547) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 9), [2, 223, 190, 21, 7, 59, 193], ⟨areaIndex (1, 5, 6), true, ((mkRat (20991) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 225, 219, 207, 2, 58, 75], ⟨areaIndex (1, 8, 9), true, ((mkRat (216857) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [234, 240, 26], ⟨areaIndex (0, 1, 8), true, ((mkRat (63959) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [231, 217, 21], ⟨areaIndex (0, 3, 6), true, ((mkRat (395833) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [161, 232, 143], ⟨areaIndex (0, 4, 7), true, ((mkRat (702421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [162, 232, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (115583) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [22, 21, 222], ⟨areaIndex (0, 6, 7), true, ((mkRat (308707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [24, 21, 223], ⟨areaIndex (0, 6, 9), true, ((mkRat (288773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [22, 23, 236], ⟨areaIndex (0, 7, 8), true, ((mkRat (195921) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [23, 24, 228], ⟨areaIndex (0, 8, 9), true, ((mkRat (373533) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [226, 34, 37], ⟨areaIndex (1, 2, 3), true, ((mkRat (383847) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 239, 242], ⟨areaIndex (1, 3, 8), true, ((mkRat (86177) 200000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [241, 233, 222], ⟨areaIndex (1, 5, 7), true, ((mkRat (413911) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [241, 235, 223], ⟨areaIndex (1, 5, 9), true, ((mkRat (78941) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [49, 230, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (298379) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [221, 51, 238], ⟨areaIndex (2, 4, 7), true, ((mkRat (246131) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [237, 231, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (399171) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [54, 57, 238], ⟨areaIndex (3, 4, 7), true, ((mkRat (363211) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [54, 58, 225], ⟨areaIndex (3, 4, 8), true, ((mkRat (376577) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [58, 168, 229], ⟨areaIndex (3, 6, 8), true, ((mkRat (168021) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [59, 161, 222], ⟨areaIndex (4, 5, 7), true, ((mkRat (434313) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [59, 163, 223], ⟨areaIndex (4, 5, 9), true, ((mkRat (69517) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 37, 244, 240, 245, 220, 258], ⟨areaIndex (4, 6, 7), true, ((mkRat (11227) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 37, 244, 240, 246, 41, 259], ⟨areaIndex (4, 6, 8), true, ((mkRat (98669) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 37, 244, 240, 20, 190, 54], ⟨areaIndex (4, 6, 9), true, ((mkRat (166967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 3, false⟩, [68, 253, 22, 215, 1, 140], ⟨areaIndex (0, 3, 5), true, ((mkRat (39963) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [189, 254, 24, 215, 8, 251, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (25527) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [72, 255, 218, 10, 128, 47, 54], ⟨areaIndex (3, 5, 9), true, ((mkRat (26779) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [184, 230, 21, 10, 2, 32, 40], ⟨areaIndex (1, 4, 5), true, ((mkRat (743) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 2, 7, true⟩, [185, 231, 21, 266, 74, 46, 187], ⟨areaIndex (2, 5, 7), false, ((mkRat (316951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [76, 58, 250, 128, 76], ⟨areaIndex (0, 3, 9), false, ((mkRat (112183) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [76, 58, 250, 128, 243, 252], ⟨areaIndex (1, 8, 9), true, ((mkRat (227841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [76, 58, 250, 128, 246, 259], ⟨areaIndex (4, 8, 9), true, ((mkRat (25083) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [77, 261, 22, 218, 9, 98], ⟨areaIndex (0, 2, 5), true, ((mkRat (155011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [77, 261, 22, 218, 13, 140], ⟨areaIndex (0, 3, 5), true, ((mkRat (2578) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [193, 262, 24, 218, 249, 60, 65], ⟨areaIndex (5, 7, 8), true, ((mkRat (219573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [193, 265, 248, 232, 193], ⟨areaIndex (0, 4, 6), false, ((mkRat (91229) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [193, 265, 248, 232, 249, 60, 65], ⟨areaIndex (6, 7, 8), true, ((mkRat (153801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [197, 228, 24, 23, 243, 7], ⟨areaIndex (0, 1, 5), true, ((mkRat (195831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [197, 228, 24, 23, 246, 20], ⟨areaIndex (0, 4, 5), true, ((mkRat (187817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [197, 228, 24, 23, 67, 252, 239], ⟨areaIndex (1, 3, 5), false, ((mkRat (551987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [197, 228, 24, 23, 75, 259, 54], ⟨areaIndex (3, 4, 5), false, ((mkRat (58929) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [87, 58, 272, 239, 67, 69], ⟨areaIndex (0, 1, 9), false, ((mkRat (16363) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 5), 9, 1, 4, true⟩, [270, 63, 51, 192, 32, 269, 220], ⟨areaIndex (1, 4, 9), true, ((mkRat (32869) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [92, 238, 57, 54, 267, 255, 210], ⟨areaIndex (2, 5, 9), true, ((mkRat (184431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [94, 63, 57, 268, 260, 61, 278], ⟨areaIndex (6, 8, 9), true, ((mkRat (36689) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [180, 228, 58, 268, 282, 95], ⟨areaIndex (4, 5, 9), false, ((mkRat (510779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [198, 286, 58, 168, 76, 26], ⟨areaIndex (0, 8, 9), false, ((mkRat (568513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [181, 222, 263, 59, 93, 180, 56], ⟨areaIndex (3, 6, 8), false, ((mkRat (549319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [287, 223, 265, 59, 2, 279, 7], ⟨areaIndex (0, 1, 6), true, ((mkRat (236041) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [233, 290, 247], ⟨areaIndex (0, 1, 7), true, ((mkRat (730997) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [234, 290, 26], ⟨areaIndex (0, 1, 8), true, ((mkRat (259583) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [230, 274, 21], ⟨areaIndex (0, 2, 6), true, ((mkRat (36039) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [231, 275, 21], ⟨areaIndex (0, 3, 6), true, ((mkRat (401839) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [263, 232, 247], ⟨areaIndex (0, 4, 7), true, ((mkRat (45081) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [264, 232, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (478387) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [22, 23, 276], ⟨areaIndex (0, 7, 8), true, ((mkRat (405573) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [58, 239, 272], ⟨areaIndex (1, 3, 8), true, ((mkRat (441869) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 9), [51, 285, 63], ⟨areaIndex (2, 5, 7), true, ((mkRat (370431) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 58, 273], ⟨areaIndex (3, 4, 8), true, ((mkRat (48333) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [58, 168, 286], ⟨areaIndex (3, 6, 8), true, ((mkRat (172751) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [59, 264, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (191669) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [59, 265, 223], ⟨areaIndex (4, 5, 9), true, ((mkRat (18137) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [292, 24, 7, 23, 288], ⟨areaIndex (0, 1, 5), true, ((mkRat (39691) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [9, 22, 98, 280, 77], ⟨areaIndex (0, 2, 5), true, ((mkRat (156039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [13, 22, 140, 280, 77], ⟨areaIndex (0, 3, 5), true, ((mkRat (165951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [296, 24, 20, 23, 288], ⟨areaIndex (0, 4, 5), true, ((mkRat (23973) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [251, 41, 32, 298, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (178633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [32, 224, 35, 41, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (2139) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 7⟩), [46, 32, 256, 251, 83], ⟨areaIndex (2, 3, 4), true, ((mkRat (238437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [310, 296, 300, 9, 75], ⟨areaIndex (2, 4, 8), true, ((mkRat (387919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [310, 20, 54, 9, 75], ⟨areaIndex (2, 4, 9), true, ((mkRat (233331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 5⟩), [49, 21, 59, 293, 277], ⟨areaIndex (2, 5, 6), true, ((mkRat (115547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 247, 263, 21, 277], ⟨areaIndex (5, 6, 7), true, ((mkRat (135899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [59, 248, 265, 21, 277], ⟨areaIndex (5, 6, 9), true, ((mkRat (58073) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [60, 291, 309, 297, 77], ⟨areaIndex (1, 7, 8), true, ((mkRat (14787) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [54, 250, 58, 20, 271], ⟨areaIndex (4, 8, 9), true, ((mkRat (110623) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [251, 247, 37, 98, 34, 140, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (5191) 25000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [308, 247, 40, 140, 37, 295, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (168659) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 8), [255, 297, 302, 98, 311, 22, 77], ⟨areaIndex (2, 5, 8), true, ((mkRat (172709) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [302, 29, 317, 22, 303, 297, 77], ⟨areaIndex (5, 8, 9), true, ((mkRat (54003) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [264, 29, 317, 247, 265, 297, 77], ⟨areaIndex (6, 8, 9), true, ((mkRat (163987) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [257, 26, 59, 15, 319, 23, 78], ⟨areaIndex (3, 5, 6), true, ((mkRat (14829) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [307, 37, 59, 1, 21, 308, 281], ⟨areaIndex (0, 4, 6), true, ((mkRat (196147) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [258, 290, 295, 37, 140, 40, 75], ⟨areaIndex (1, 6, 7), true, ((mkRat (193623) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [300, 290, 296, 37, 15, 40, 75], ⟨areaIndex (1, 6, 8), true, ((mkRat (101593) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [54, 290, 20, 37, 128, 40, 75], ⟨areaIndex (1, 6, 9), true, ((mkRat (108801) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [54, 293, 20, 318, 128, 49, 75], ⟨areaIndex (2, 6, 9), true, ((mkRat (201239) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [22, 300, 297, 257, 23, 258, 75], ⟨areaIndex (5, 7, 8), true, ((mkRat (29371) 125000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [32, 301, 311, 37, 41, 318, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (85273) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [291, 58, 29, 298, 7, 56, 76], ⟨areaIndex (1, 7, 9), true, ((mkRat (47423) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [295, 58, 29, 300, 20, 56, 76], ⟨areaIndex (4, 7, 9), true, ((mkRat (183097) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [32, 57, 309, 47, 35, 54, 89], ⟨areaIndex (1, 3, 9), true, ((mkRat (6071) 50000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [1, 59, 37, 307, 294, 269, 282], ⟨areaIndex (0, 1, 6), true, ((mkRat (59151) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 9), [2, 315, 284, 21, 7, 59, 193], ⟨areaIndex (1, 5, 6), true, ((mkRat (26677) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 317, 308, 250, 2, 58, 75], ⟨areaIndex (1, 8, 9), true, ((mkRat (63653) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [326, 334, 26], ⟨areaIndex (0, 1, 8), true, ((mkRat (53279) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [49, 72, 324], ⟨areaIndex (0, 2, 6), false, ((mkRat (330603) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [330, 75, 324], ⟨areaIndex (0, 3, 6), false, ((mkRat (123821) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [323, 306, 21], ⟨areaIndex (0, 3, 6), true, ((mkRat (407241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [77, 307, 22], ⟨areaIndex (4, 5, 7), false, ((mkRat (656569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [263, 324, 247], ⟨areaIndex (0, 4, 7), true, ((mkRat (364697) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [264, 324, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (97297) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [22, 21, 314], ⟨areaIndex (0, 6, 7), true, ((mkRat (321899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [24, 21, 315], ⟨areaIndex (0, 6, 9), true, ((mkRat (151073) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [22, 23, 329], ⟨areaIndex (0, 7, 8), true, ((mkRat (52621) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [23, 24, 321], ⟨areaIndex (0, 8, 9), true, ((mkRat (100503) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [318, 34, 37], ⟨areaIndex (1, 2, 3), true, ((mkRat (9841) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [328, 34, 327], ⟨areaIndex (1, 2, 9), true, ((mkRat (2519) 6250))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [57, 333, 331], ⟨areaIndex (1, 3, 7), true, ((mkRat (25257) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 333, 336], ⟨areaIndex (1, 3, 8), true, ((mkRat (58629) 125000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [335, 327, 315], ⟨areaIndex (1, 5, 9), true, ((mkRat (66331) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [49, 313, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (301547) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [312, 51, 332], ⟨areaIndex (2, 4, 7), true, ((mkRat (127357) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [330, 323, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (102959) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [54, 57, 332], ⟨areaIndex (3, 4, 7), true, ((mkRat (369097) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [54, 58, 317], ⟨areaIndex (3, 4, 8), true, ((mkRat (203623) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [58, 168, 322], ⟨areaIndex (3, 6, 8), true, ((mkRat (362733) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [59, 263, 314], ⟨areaIndex (4, 5, 7), true, ((mkRat (453439) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [59, 265, 315], ⟨areaIndex (4, 5, 9), true, ((mkRat (376113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 37, 340, 334, 342, 309, 356], ⟨areaIndex (4, 6, 7), true, ((mkRat (116563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 37, 340, 334, 343, 41, 357], ⟨areaIndex (4, 6, 8), true, ((mkRat (209741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 37, 340, 334, 20, 284, 54], ⟨areaIndex (4, 6, 9), true, ((mkRat (1683) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [283, 352, 24, 304, 8, 348, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (128829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [72, 353, 307, 305, 128, 47, 54], ⟨areaIndex (3, 5, 9), true, ((mkRat (134329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [338, 313, 21, 305, 2, 32, 40], ⟨areaIndex (1, 4, 5), true, ((mkRat (119161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 2, 7, true⟩, [339, 323, 21, 306, 74, 46, 187], ⟨areaIndex (2, 5, 7), false, ((mkRat (630473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [76, 58, 347, 128, 76], ⟨areaIndex (0, 3, 9), false, ((mkRat (420253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [76, 58, 347, 128, 337, 351], ⟨areaIndex (1, 8, 9), true, ((mkRat (260149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [76, 58, 347, 128, 343, 357], ⟨areaIndex (4, 8, 9), true, ((mkRat (114153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [76, 58, 347, 128, 26, 358], ⟨areaIndex (6, 8, 9), true, ((mkRat (168773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [77, 359, 22, 307, 9, 98], ⟨areaIndex (0, 2, 5), true, ((mkRat (78943) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [77, 359, 22, 307, 13, 140], ⟨areaIndex (0, 3, 5), true, ((mkRat (6707) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [193, 360, 24, 307, 346, 60, 65], ⟨areaIndex (5, 7, 8), true, ((mkRat (24331) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [193, 363, 345, 324, 193], ⟨areaIndex (0, 4, 6), false, ((mkRat (35021) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [288, 321, 24, 23, 337, 7], ⟨areaIndex (0, 1, 5), true, ((mkRat (50171) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [288, 321, 24, 23, 343, 20], ⟨areaIndex (0, 4, 5), true, ((mkRat (193109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [288, 321, 24, 23, 67, 351, 333], ⟨areaIndex (1, 3, 5), false, ((mkRat (271419) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [288, 321, 24, 23, 75, 357, 54], ⟨areaIndex (3, 4, 5), false, ((mkRat (290721) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 2, false⟩, [83, 51, 331, 349, 0, 98], ⟨areaIndex (0, 2, 9), true, ((mkRat (31613) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [87, 58, 369, 333, 67, 69], ⟨areaIndex (0, 1, 9), false, ((mkRat (81809) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 5), 9, 1, 4, true⟩, [367, 63, 51, 285, 32, 366, 309], ⟨areaIndex (1, 4, 9), true, ((mkRat (13413) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [92, 332, 57, 54, 364, 353, 299], ⟨areaIndex (2, 5, 9), true, ((mkRat (186801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [180, 321, 58, 365, 379, 95], ⟨areaIndex (4, 5, 9), false, ((mkRat (31723) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [289, 371, 58, 168, 76, 26], ⟨areaIndex (0, 8, 9), false, ((mkRat (284187) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [341, 314, 361, 59, 93, 180, 56], ⟨areaIndex (3, 6, 8), false, ((mkRat (27431) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [95, 61, 362, 59, 332, 63, 65], ⟨areaIndex (6, 7, 9), true, ((mkRat (106919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [384, 315, 363, 59, 2, 376, 7], ⟨areaIndex (0, 1, 6), true, ((mkRat (9553) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [325, 388, 344], ⟨areaIndex (0, 1, 7), true, ((mkRat (754347) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [326, 388, 26], ⟨areaIndex (0, 1, 8), true, ((mkRat (535011) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [313, 372, 21], ⟨areaIndex (0, 2, 6), true, ((mkRat (366433) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [51, 380, 29], ⟨areaIndex (0, 2, 7), true, ((mkRat (54863) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [320, 372, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (37269) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [323, 373, 21], ⟨areaIndex (0, 3, 6), true, ((mkRat (81793) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [58, 128, 347], ⟨areaIndex (0, 3, 8), true, ((mkRat (718267) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [361, 324, 344], ⟨areaIndex (0, 4, 7), true, ((mkRat (187793) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [362, 324, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (62361) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [22, 23, 374], ⟨areaIndex (0, 7, 8), true, ((mkRat (42931) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [58, 333, 369], ⟨areaIndex (1, 3, 8), true, ((mkRat (474569) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 9), [51, 383, 63], ⟨areaIndex (2, 5, 7), true, ((mkRat (372801) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 58, 370], ⟨areaIndex (3, 4, 8), true, ((mkRat (207153) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [57, 168, 387], ⟨areaIndex (3, 6, 7), true, ((mkRat (61133) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [58, 168, 371], ⟨areaIndex (3, 6, 8), true, ((mkRat (367519) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [59, 361, 314], ⟨areaIndex (4, 5, 7), true, ((mkRat (18481) 40000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [59, 362, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (395741) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [59, 363, 315], ⟨areaIndex (4, 5, 9), true, ((mkRat (188723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [390, 24, 7, 23, 385], ⟨areaIndex (0, 1, 5), true, ((mkRat (25137) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [9, 22, 392, 377, 77], ⟨areaIndex (0, 2, 5), true, ((mkRat (158599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [13, 22, 140, 377, 77], ⟨areaIndex (0, 3, 5), true, ((mkRat (42063) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [397, 24, 20, 23, 385], ⟨areaIndex (0, 4, 5), true, ((mkRat (39037) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [348, 41, 32, 399, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (47477) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [32, 316, 35, 41, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (54803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 7, 9⟩), [51, 0, 349, 392, 83], ⟨areaIndex (0, 2, 9), true, ((mkRat (126557) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 7⟩), [46, 32, 354, 348, 83], ⟨areaIndex (2, 3, 4), true, ((mkRat (251283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [46, 399, 56, 348, 86], ⟨areaIndex (2, 3, 8), true, ((mkRat (109147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [414, 397, 401, 9, 75], ⟨areaIndex (2, 4, 8), true, ((mkRat (418839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [414, 20, 54, 9, 75], ⟨areaIndex (2, 4, 9), true, ((mkRat (121187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 5⟩), [49, 21, 59, 391, 375], ⟨areaIndex (2, 5, 6), true, ((mkRat (30501) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [330, 21, 59, 394, 375], ⟨areaIndex (3, 5, 6), true, ((mkRat (38473) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 344, 361, 21, 375], ⟨areaIndex (5, 6, 7), true, ((mkRat (147389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [59, 345, 363, 21, 375], ⟨areaIndex (5, 6, 9), true, ((mkRat (124929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [60, 389, 412, 398, 77], ⟨areaIndex (1, 7, 8), true, ((mkRat (124511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [415, 398, 56, 393, 76], ⟨areaIndex (2, 7, 8), true, ((mkRat (55893) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [54, 347, 58, 20, 368], ⟨areaIndex (4, 8, 9), true, ((mkRat (121271) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [348, 344, 37, 392, 34, 140, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (216331) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [411, 344, 40, 140, 37, 396, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (88941) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 8), [353, 398, 405, 392, 416, 22, 77], ⟨areaIndex (2, 5, 8), true, ((mkRat (181707) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [405, 29, 424, 22, 406, 398, 77], ⟨areaIndex (5, 8, 9), true, ((mkRat (47039) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [362, 29, 424, 344, 363, 398, 77], ⟨areaIndex (6, 8, 9), true, ((mkRat (180413) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [410, 37, 59, 1, 21, 411, 378], ⟨areaIndex (0, 4, 6), true, ((mkRat (201967) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [401, 388, 397, 37, 395, 40, 75], ⟨areaIndex (1, 6, 8), true, ((mkRat (107599) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [54, 388, 20, 37, 128, 40, 75], ⟨areaIndex (1, 6, 9), true, ((mkRat (13633) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [401, 391, 397, 425, 395, 49, 75], ⟨areaIndex (2, 6, 8), true, ((mkRat (331243) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [54, 391, 20, 425, 128, 49, 75], ⟨areaIndex (2, 6, 9), true, ((mkRat (207927) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [13, 51, 54, 392, 20, 46, 89], ⟨areaIndex (0, 3, 9), true, ((mkRat (55827) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [21, 401, 26, 355, 23, 426, 75], ⟨areaIndex (5, 6, 8), true, ((mkRat (94719) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [22, 401, 398, 355, 23, 356, 75], ⟨areaIndex (5, 7, 8), true, ((mkRat (126629) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [32, 403, 416, 37, 41, 425, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (181587) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [389, 58, 29, 399, 7, 56, 76], ⟨areaIndex (1, 7, 9), true, ((mkRat (195387) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [396, 58, 29, 401, 20, 56, 76], ⟨areaIndex (4, 7, 9), true, ((mkRat (188941) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [32, 57, 412, 47, 35, 54, 89], ⟨areaIndex (1, 3, 9), true, ((mkRat (121719) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [1, 59, 37, 410, 394, 366, 379], ⟨areaIndex (0, 1, 6), true, ((mkRat (60499) 250000))⟩⟩,
    ⟨.relation (.six 4 5 1 3 6 7), [37, 404, 402, 366, 350, 59, 379], ⟨areaIndex (1, 6, 7), true, ((mkRat (201179) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 9), [2, 421, 382, 21, 7, 59, 193], ⟨areaIndex (1, 5, 6), true, ((mkRat (27001) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 424, 411, 347, 2, 58, 75], ⟨areaIndex (1, 8, 9), true, ((mkRat (281519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [431, 442, 26], ⟨areaIndex (0, 1, 8), true, ((mkRat (275097) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [49, 72, 430], ⟨areaIndex (0, 2, 6), false, ((mkRat (327693) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [418, 408, 21], ⟨areaIndex (0, 2, 6), true, ((mkRat (373603) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 9)), [51, 413, 29], ⟨areaIndex (0, 2, 7), true, ((mkRat (219557) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [419, 409, 21], ⟨areaIndex (0, 3, 6), true, ((mkRat (51893) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [57, 435, 29], ⟨areaIndex (0, 3, 7), true, ((mkRat (102327) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [77, 410, 22], ⟨areaIndex (4, 5, 7), false, ((mkRat (40823) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [361, 430, 344], ⟨areaIndex (0, 4, 7), true, ((mkRat (11828) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [362, 430, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (126177) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [22, 21, 420], ⟨areaIndex (0, 6, 7), true, ((mkRat (333389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [24, 21, 421], ⟨areaIndex (0, 6, 9), true, ((mkRat (310929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [22, 23, 437], ⟨areaIndex (0, 7, 8), true, ((mkRat (219629) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [23, 24, 428], ⟨areaIndex (0, 8, 9), true, ((mkRat (84239) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [425, 34, 37], ⟨areaIndex (1, 2, 3), true, ((mkRat (402331) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [433, 34, 431], ⟨areaIndex (1, 2, 8), true, ((mkRat (639441) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [434, 34, 432], ⟨areaIndex (1, 2, 9), true, ((mkRat (409991) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [57, 441, 439], ⟨areaIndex (1, 3, 7), true, ((mkRat (205053) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 441, 445], ⟨areaIndex (1, 3, 8), true, ((mkRat (248119) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [444, 432, 421], ⟨areaIndex (1, 5, 9), true, ((mkRat (341997) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [49, 418, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (77001) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [417, 51, 440], ⟨areaIndex (2, 4, 7), true, ((mkRat (104863) 200000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [51, 434, 387], ⟨areaIndex (2, 6, 7), true, ((mkRat (203923) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [438, 419, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (428479) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [54, 57, 440], ⟨areaIndex (3, 4, 7), true, ((mkRat (374941) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [54, 58, 424], ⟨areaIndex (3, 4, 8), true, ((mkRat (214271) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [58, 168, 429], ⟨areaIndex (3, 6, 8), true, ((mkRat (379159) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [59, 361, 420], ⟨areaIndex (4, 5, 7), true, ((mkRat (94703) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [59, 363, 421], ⟨areaIndex (4, 5, 9), true, ((mkRat (386229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 37, 450, 442, 453, 412, 469], ⟨areaIndex (4, 6, 7), true, ((mkRat (120261) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 37, 450, 442, 454, 41, 470], ⟨areaIndex (4, 6, 8), true, ((mkRat (21873) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 37, 450, 442, 20, 382, 54], ⟨areaIndex (4, 6, 9), true, ((mkRat (169779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [381, 464, 24, 407, 8, 459, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (129871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [72, 465, 410, 408, 435, 47, 54], ⟨areaIndex (3, 5, 9), true, ((mkRat (2113) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [72, 49, 430, 448, 435, 47, 54], ⟨areaIndex (3, 6, 9), true, ((mkRat (105751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [447, 418, 21, 408, 2, 32, 40], ⟨areaIndex (1, 4, 5), true, ((mkRat (119393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [76, 58, 458, 435, 76], ⟨areaIndex (0, 3, 9), false, ((mkRat (40107) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [76, 58, 458, 435, 2, 411, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (34399) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [76, 58, 458, 435, 446, 463], ⟨areaIndex (1, 8, 9), true, ((mkRat (71067) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [76, 58, 458, 435, 454, 470], ⟨areaIndex (4, 8, 9), true, ((mkRat (248493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [76, 58, 458, 435, 26, 471], ⟨areaIndex (6, 8, 9), true, ((mkRat (91967) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [77, 472, 22, 410, 9, 449], ⟨areaIndex (0, 2, 5), true, ((mkRat (159611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [77, 472, 22, 410, 13, 451], ⟨areaIndex (0, 3, 5), true, ((mkRat (33833) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 4, 7, false⟩, [77, 474, 455, 430, 77], ⟨areaIndex (4, 6, 7), false, ((mkRat (405997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [193, 473, 24, 410, 457, 60, 65], ⟨areaIndex (5, 7, 8), true, ((mkRat (6399) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [193, 476, 456, 430, 193], ⟨areaIndex (0, 4, 6), false, ((mkRat (84987) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [385, 428, 24, 23, 454, 20], ⟨areaIndex (0, 4, 5), true, ((mkRat (98069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [385, 428, 24, 23, 67, 463, 441], ⟨areaIndex (1, 3, 5), false, ((mkRat (269119) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [385, 428, 24, 23, 75, 470, 54], ⟨areaIndex (3, 4, 5), false, ((mkRat (577859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 2, false⟩, [83, 51, 439, 461, 0, 449], ⟨areaIndex (0, 2, 9), true, ((mkRat (128297) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [87, 58, 483, 441, 67, 69], ⟨areaIndex (0, 1, 9), false, ((mkRat (204511) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [92, 440, 57, 54, 477, 465, 400], ⟨areaIndex (2, 5, 9), true, ((mkRat (188787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [93, 484, 58, 54, 37, 40, 431], ⟨areaIndex (1, 6, 9), true, ((mkRat (55049) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [386, 485, 58, 479, 76, 26], ⟨areaIndex (0, 8, 9), false, ((mkRat (567923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 2, 5, true⟩, [452, 420, 474, 59, 465, 400], ⟨areaIndex (2, 5, 6), true, ((mkRat (61291) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [452, 420, 474, 59, 93, 180, 56], ⟨areaIndex (3, 6, 8), false, ((mkRat (547737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [95, 436, 475, 59, 440, 63, 65], ⟨areaIndex (6, 7, 9), true, ((mkRat (1689) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [443, 442, 455], ⟨areaIndex (0, 1, 7), true, ((mkRat (194141) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [499, 486, 21], ⟨areaIndex (0, 2, 6), true, ((mkRat (375193) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [51, 494, 29], ⟨areaIndex (0, 2, 7), true, ((mkRat (221297) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [427, 486, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (24641) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [419, 487, 21], ⟨areaIndex (0, 3, 6), true, ((mkRat (416057) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [58, 435, 458], ⟨areaIndex (0, 3, 8), true, ((mkRat (737503) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [474, 430, 455], ⟨areaIndex (0, 4, 7), true, ((mkRat (387939) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [475, 430, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (513697) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [22, 23, 489], ⟨areaIndex (0, 7, 8), true, ((mkRat (11049) 25000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [467, 34, 443], ⟨areaIndex (1, 2, 7), true, ((mkRat (28081) 40000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [434, 34, 497], ⟨areaIndex (1, 2, 9), true, ((mkRat (16441) 40000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [58, 441, 483], ⟨areaIndex (1, 3, 8), true, ((mkRat (498987) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [49, 499, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (154291) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 9), [51, 496, 63], ⟨areaIndex (2, 5, 7), true, ((mkRat (374787) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 6, 7) 9), [51, 434, 501], ⟨areaIndex (2, 6, 7), true, ((mkRat (409023) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 58, 484], ⟨areaIndex (3, 4, 8), true, ((mkRat (434493) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [57, 478, 63], ⟨areaIndex (3, 5, 7), true, ((mkRat (20077) 62500))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [57, 479, 501], ⟨areaIndex (3, 6, 7), true, ((mkRat (306847) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [58, 479, 485], ⟨areaIndex (3, 6, 8), true, ((mkRat (76537) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [59, 474, 420], ⟨areaIndex (4, 5, 7), true, ((mkRat (480911) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [59, 475, 436], ⟨areaIndex (4, 5, 8), true, ((mkRat (406449) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [59, 476, 421], ⟨areaIndex (4, 5, 9), true, ((mkRat (96927) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [446, 24, 7, 23, 498], ⟨areaIndex (0, 1, 5), true, ((mkRat (101871) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [9, 22, 504, 491, 77], ⟨areaIndex (0, 2, 5), true, ((mkRat (8039) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [13, 22, 451, 491, 77], ⟨areaIndex (0, 3, 5), true, ((mkRat (169579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [509, 24, 20, 23, 498], ⟨areaIndex (0, 4, 5), true, ((mkRat (39553) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [459, 41, 32, 513, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (198471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [32, 422, 511, 41, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (112393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 7, 9⟩), [51, 0, 512, 504, 83], ⟨areaIndex (0, 2, 9), true, ((mkRat (51737) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 7⟩), [46, 32, 466, 459, 83], ⟨areaIndex (2, 3, 4), true, ((mkRat (6571) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [46, 460, 423, 459, 83], ⟨areaIndex (2, 3, 8), true, ((mkRat (57941) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [531, 509, 517, 9, 75], ⟨areaIndex (2, 4, 8), true, ((mkRat (13839) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [531, 20, 54, 9, 75], ⟨areaIndex (2, 4, 9), true, ((mkRat (25051) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [438, 21, 59, 506, 490], ⟨areaIndex (3, 5, 6), true, ((mkRat (81749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 455, 474, 21, 490], ⟨areaIndex (5, 6, 7), true, ((mkRat (31401) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [59, 456, 476, 21, 490], ⟨areaIndex (5, 6, 9), true, ((mkRat (131507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 5, 7⟩), [49, 536, 516, 59, 488], ⟨areaIndex (2, 5, 6), true, ((mkRat (129657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [60, 502, 529, 510, 77], ⟨areaIndex (1, 7, 8), true, ((mkRat (129487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [532, 510, 56, 505, 76], ⟨areaIndex (2, 7, 8), true, ((mkRat (2371) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [54, 458, 58, 20, 481], ⟨areaIndex (4, 8, 9), true, ((mkRat (258591) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [459, 455, 37, 504, 34, 451, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (44901) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [528, 455, 40, 451, 37, 508, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (37121) 200000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 8), [514, 510, 522, 504, 533, 22, 77], ⟨areaIndex (2, 5, 8), true, ((mkRat (379727) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [522, 29, 541, 22, 523, 510, 77], ⟨areaIndex (5, 8, 9), true, ((mkRat (15483) 62500))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [475, 29, 541, 455, 476, 510, 77], ⟨areaIndex (6, 8, 9), true, ((mkRat (96451) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [517, 0, 509, 459, 507, 32, 75], ⟨areaIndex (1, 2, 8), true, ((mkRat (661187) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [527, 37, 59, 1, 21, 528, 492], ⟨areaIndex (0, 4, 6), true, ((mkRat (205619) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [517, 503, 509, 542, 507, 49, 75], ⟨areaIndex (2, 6, 8), true, ((mkRat (87983) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [54, 503, 20, 542, 435, 49, 75], ⟨areaIndex (2, 6, 9), true, ((mkRat (214513) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [13, 51, 54, 504, 20, 46, 89], ⟨areaIndex (0, 3, 9), true, ((mkRat (223723) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [21, 517, 26, 468, 23, 543, 75], ⟨areaIndex (5, 6, 8), true, ((mkRat (49461) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [22, 517, 510, 468, 23, 469, 75], ⟨areaIndex (5, 7, 8), true, ((mkRat (13423) 50000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [32, 520, 533, 37, 41, 542, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (37941) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [502, 58, 29, 513, 7, 56, 76], ⟨areaIndex (1, 7, 9), true, ((mkRat (1601) 8000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [508, 58, 29, 517, 20, 56, 76], ⟨areaIndex (4, 7, 9), true, ((mkRat (193503) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [32, 58, 41, 47, 547, 54, 90], ⟨areaIndex (1, 3, 9), true, ((mkRat (124341) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [1, 59, 37, 527, 506, 480, 493], ⟨areaIndex (0, 1, 6), true, ((mkRat (245541) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 1 3 6 7), [37, 521, 519, 480, 462, 59, 493], ⟨areaIndex (1, 6, 7), true, ((mkRat (206797) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 1 3 6 8), [37, 522, 520, 480, 513, 59, 493], ⟨areaIndex (1, 6, 8), true, ((mkRat (224787) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 9), [2, 537, 482, 21, 7, 59, 193], ⟨areaIndex (1, 5, 6), true, ((mkRat (54571) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 541, 528, 458, 2, 58, 75], ⟨areaIndex (1, 8, 9), true, ((mkRat (75449) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [560, 558, 26], ⟨areaIndex (0, 1, 8), true, ((mkRat (8802) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [49, 72, 548], ⟨areaIndex (0, 2, 6), false, ((mkRat (325867) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [538, 525, 21], ⟨areaIndex (0, 2, 6), true, ((mkRat (383437) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 9)), [51, 530, 29], ⟨areaIndex (0, 2, 7), true, ((mkRat (88937) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [535, 526, 21], ⟨areaIndex (0, 3, 6), true, ((mkRat (426077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [57, 551, 29], ⟨areaIndex (0, 3, 7), true, ((mkRat (409723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [77, 527, 22], ⟨areaIndex (4, 5, 7), false, ((mkRat (162647) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [474, 548, 455], ⟨areaIndex (0, 4, 7), true, ((mkRat (77953) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [475, 548, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (517349) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [22, 21, 536], ⟨areaIndex (0, 6, 7), true, ((mkRat (68601) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [24, 21, 537], ⟨areaIndex (0, 6, 9), true, ((mkRat (317507) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [22, 23, 553], ⟨areaIndex (0, 7, 8), true, ((mkRat (22723) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [23, 24, 545], ⟨areaIndex (0, 8, 9), true, ((mkRat (6777) 15625))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [542, 34, 37], ⟨areaIndex (1, 2, 3), true, ((mkRat (82101) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [549, 34, 560], ⟨areaIndex (1, 2, 8), true, ((mkRat (669719) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [550, 34, 497], ⟨areaIndex (1, 2, 9), true, ((mkRat (417611) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [57, 557, 555], ⟨areaIndex (1, 3, 7), true, ((mkRat (208733) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 557, 562], ⟨areaIndex (1, 3, 8), true, ((mkRat (519137) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [561, 497, 537], ⟨areaIndex (1, 5, 9), true, ((mkRat (350747) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [49, 538, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (315657) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [534, 51, 556], ⟨areaIndex (2, 4, 7), true, ((mkRat (537013) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [51, 550, 501], ⟨areaIndex (2, 6, 7), true, ((mkRat (415609) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [554, 535, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (446203) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [54, 57, 556], ⟨areaIndex (3, 4, 7), true, ((mkRat (379503) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [54, 58, 541], ⟨areaIndex (3, 4, 8), true, ((mkRat (444591) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [58, 479, 546], ⟨areaIndex (3, 6, 8), true, ((mkRat (391653) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [59, 474, 536], ⟨areaIndex (4, 5, 7), true, ((mkRat (490527) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [59, 476, 537], ⟨areaIndex (4, 5, 9), true, ((mkRat (197143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 37, 567, 558, 570, 529, 586], ⟨areaIndex (4, 6, 7), true, ((mkRat (24669) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 37, 567, 558, 571, 41, 587], ⟨areaIndex (4, 6, 8), true, ((mkRat (112683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 37, 567, 558, 20, 482, 54], ⟨areaIndex (4, 6, 9), true, ((mkRat (85903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [495, 581, 24, 524, 8, 576, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (65423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [72, 49, 548, 565, 551, 47, 54], ⟨areaIndex (3, 6, 9), true, ((mkRat (1653) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [564, 538, 21, 525, 2, 32, 40], ⟨areaIndex (1, 4, 5), true, ((mkRat (119541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [75, 554, 548, 567, 71, 72], ⟨areaIndex (0, 2, 6), false, ((mkRat (647889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [76, 58, 575, 551, 76], ⟨areaIndex (0, 3, 9), false, ((mkRat (388537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [76, 58, 575, 551, 2, 528, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (7149) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [76, 58, 575, 551, 563, 580], ⟨areaIndex (1, 8, 9), true, ((mkRat (303249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [76, 58, 575, 551, 571, 587], ⟨areaIndex (4, 8, 9), true, ((mkRat (263251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [76, 58, 575, 551, 26, 588], ⟨areaIndex (6, 8, 9), true, ((mkRat (195047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 2, false⟩, [77, 589, 22, 527, 9, 566], ⟨areaIndex (0, 2, 5), true, ((mkRat (32397) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [77, 589, 22, 527, 13, 568], ⟨areaIndex (0, 3, 5), true, ((mkRat (85187) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 4, 7, false⟩, [77, 591, 572, 548, 77], ⟨areaIndex (4, 6, 7), false, ((mkRat (392729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [193, 590, 24, 527, 193], ⟨areaIndex (0, 4, 5), false, ((mkRat (33337) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [193, 593, 573, 548, 193], ⟨areaIndex (0, 4, 6), false, ((mkRat (331343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [498, 545, 24, 23, 571, 20], ⟨areaIndex (0, 4, 5), true, ((mkRat (198363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [498, 545, 24, 23, 67, 580, 557], ⟨areaIndex (1, 3, 5), false, ((mkRat (133433) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [498, 545, 24, 23, 75, 587, 54], ⟨areaIndex (3, 4, 5), false, ((mkRat (574907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 1, 3, false⟩, [83, 584, 559, 34, 81, 579], ⟨areaIndex (1, 3, 6), false, ((mkRat (50897) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 2, false⟩, [83, 51, 555, 578, 0, 566], ⟨areaIndex (0, 2, 9), true, ((mkRat (32861) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [87, 58, 600, 557, 67, 69], ⟨areaIndex (0, 1, 9), false, ((mkRat (408821) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 5, 7, true⟩, [610, 59, 535, 554, 518, 569], ⟨areaIndex (5, 6, 7), false, ((mkRat (17419) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [93, 601, 58, 54, 37, 40, 560], ⟨areaIndex (1, 6, 9), true, ((mkRat (111439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [93, 601, 58, 54, 594, 582, 544], ⟨areaIndex (2, 5, 9), true, ((mkRat (23941) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [500, 602, 58, 595, 76, 26], ⟨areaIndex (0, 8, 9), false, ((mkRat (113459) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 2, 5, true⟩, [569, 536, 591, 59, 582, 515], ⟨areaIndex (2, 5, 6), true, ((mkRat (129751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [95, 552, 592, 59, 556, 63, 65], ⟨areaIndex (6, 7, 9), true, ((mkRat (27379) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [559, 558, 572], ⟨areaIndex (0, 1, 7), true, ((mkRat (795343) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [618, 603, 21], ⟨areaIndex (0, 2, 6), true, ((mkRat (12023) 31250))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [51, 612, 29], ⟨areaIndex (0, 2, 7), true, ((mkRat (56111) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [544, 603, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (79339) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [535, 604, 21], ⟨areaIndex (0, 3, 6), true, ((mkRat (53359) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [58, 551, 575], ⟨areaIndex (0, 3, 8), true, ((mkRat (750451) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [591, 548, 572], ⟨areaIndex (0, 4, 7), true, ((mkRat (397657) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [592, 548, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (104797) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [593, 548, 573], ⟨areaIndex (0, 4, 9), true, ((mkRat (173733) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [584, 34, 559], ⟨areaIndex (1, 2, 7), true, ((mkRat (357703) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [550, 34, 615], ⟨areaIndex (1, 2, 9), true, ((mkRat (52369) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [58, 557, 600], ⟨areaIndex (1, 3, 8), true, ((mkRat (52059) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [49, 618, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (315751) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 9), [51, 616, 63], ⟨areaIndex (2, 5, 7), true, ((mkRat (47191) 125000))⟩⟩,
    ⟨.relation (.fan (2, 6, 7) 9), [51, 550, 619], ⟨areaIndex (2, 6, 7), true, ((mkRat (417029) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 58, 601], ⟨areaIndex (3, 4, 8), true, ((mkRat (449251) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [57, 595, 619], ⟨areaIndex (3, 6, 7), true, ((mkRat (77077) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [58, 595, 602], ⟨areaIndex (3, 6, 8), true, ((mkRat (393839) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [59, 591, 536], ⟨areaIndex (4, 5, 7), true, ((mkRat (99339) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [59, 592, 552], ⟨areaIndex (4, 5, 8), true, ((mkRat (52161) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [59, 593, 537], ⟨areaIndex (4, 5, 9), true, ((mkRat (396313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [563, 24, 7, 23, 617], ⟨areaIndex (0, 1, 5), true, ((mkRat (206121) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [9, 22, 622, 608, 77], ⟨areaIndex (0, 2, 5), true, ((mkRat (163153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [13, 22, 568, 608, 77], ⟨areaIndex (0, 3, 5), true, ((mkRat (85317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [627, 24, 628, 23, 617], ⟨areaIndex (0, 4, 5), true, ((mkRat (12489) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [576, 41, 32, 631, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (206097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [32, 539, 629, 41, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (115351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 7, 9⟩), [51, 0, 630, 622, 83], ⟨areaIndex (0, 2, 9), true, ((mkRat (265503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 7⟩), [46, 32, 583, 576, 83], ⟨areaIndex (2, 3, 4), true, ((mkRat (273379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [46, 577, 540, 576, 83], ⟨areaIndex (2, 3, 8), true, ((mkRat (1231) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [54, 625, 58, 13, 93], ⟨areaIndex (0, 3, 9), true, ((mkRat (112197) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [648, 627, 635, 9, 75], ⟨areaIndex (2, 4, 8), true, ((mkRat (230791) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 6⟩), [632, 21, 59, 642, 606], ⟨areaIndex (2, 5, 6), true, ((mkRat (133599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 6, 7⟩), [633, 21, 652, 22, 614], ⟨areaIndex (0, 2, 5), true, ((mkRat (42639) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [554, 21, 59, 624, 607], ⟨areaIndex (3, 5, 6), true, ((mkRat (86529) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 572, 591, 21, 607], ⟨areaIndex (5, 6, 7), true, ((mkRat (165513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [59, 573, 593, 21, 607], ⟨areaIndex (5, 6, 9), true, ((mkRat (68669) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 5, 7⟩), [49, 655, 634, 59, 605], ⟨areaIndex (2, 5, 6), true, ((mkRat (34487) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [60, 620, 646, 574, 77], ⟨areaIndex (1, 7, 8), true, ((mkRat (134263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [649, 574, 56, 623, 76], ⟨areaIndex (2, 7, 8), true, ((mkRat (7851) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [54, 575, 58, 628, 598], ⟨areaIndex (4, 8, 9), true, ((mkRat (54031) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [576, 572, 37, 622, 34, 568, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (232183) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [645, 572, 40, 568, 37, 626, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (48077) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 8), [632, 574, 639, 622, 651, 22, 77], ⟨areaIndex (2, 5, 8), true, ((mkRat (397023) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [639, 29, 660, 22, 640, 574, 77], ⟨areaIndex (5, 8, 9), true, ((mkRat (64811) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [592, 29, 660, 572, 593, 574, 77], ⟨areaIndex (6, 8, 9), true, ((mkRat (40729) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [635, 0, 627, 576, 625, 32, 75], ⟨areaIndex (1, 2, 8), true, ((mkRat (340821) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [644, 37, 59, 1, 21, 645, 609], ⟨areaIndex (0, 4, 6), true, ((mkRat (104521) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [635, 621, 627, 661, 625, 49, 75], ⟨areaIndex (2, 6, 8), true, ((mkRat (369543) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [54, 621, 628, 661, 650, 49, 75], ⟨areaIndex (2, 6, 9), true, ((mkRat (221141) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [13, 51, 54, 622, 628, 46, 89], ⟨areaIndex (0, 3, 9), true, ((mkRat (44907) 200000))⟩⟩,
    ⟨.relation (.six 2 7 3 4 5 9), [585, 51, 640, 46, 54, 633, 89], ⟨areaIndex (3, 5, 9), true, ((mkRat (137171) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [21, 635, 26, 585, 23, 662, 75], ⟨areaIndex (5, 6, 8), true, ((mkRat (102619) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [22, 635, 574, 585, 23, 586, 75], ⟨areaIndex (5, 7, 8), true, ((mkRat (283887) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [32, 637, 651, 37, 41, 661, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (97981) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [620, 58, 29, 631, 7, 56, 76], ⟨areaIndex (1, 7, 9), true, ((mkRat (204229) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [626, 58, 29, 635, 628, 56, 76], ⟨areaIndex (4, 7, 9), true, ((mkRat (12317) 62500))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [32, 58, 41, 47, 666, 54, 90], ⟨areaIndex (1, 3, 9), true, ((mkRat (126803) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [1, 59, 37, 644, 624, 596, 610], ⟨areaIndex (0, 1, 6), true, ((mkRat (249491) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 1 3 6 7), [37, 638, 636, 596, 579, 59, 610], ⟨areaIndex (1, 6, 7), true, ((mkRat (105993) 500000))⟩⟩,
    ⟨.relation (.six 4 5 1 3 6 8), [37, 639, 637, 596, 631, 59, 610], ⟨areaIndex (1, 6, 8), true, ((mkRat (233607) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [1, 59, 645, 21, 2, 654, 75], ⟨areaIndex (1, 5, 6), true, ((mkRat (22131) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 660, 645, 575, 2, 58, 75], ⟨areaIndex (1, 8, 9), true, ((mkRat (158493) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [680, 678, 26], ⟨areaIndex (0, 1, 8), true, ((mkRat (288049) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [657, 653, 21], ⟨areaIndex (0, 2, 6), true, ((mkRat (12547) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [663, 653, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (660579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 9)), [51, 647, 29], ⟨areaIndex (0, 2, 7), true, ((mkRat (451503) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [674, 75, 667], ⟨areaIndex (0, 3, 6), false, ((mkRat (290397) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [654, 643, 21], ⟨areaIndex (0, 3, 6), true, ((mkRat (109173) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [57, 670, 29], ⟨areaIndex (0, 3, 7), true, ((mkRat (82107) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [591, 667, 572], ⟨areaIndex (0, 4, 7), true, ((mkRat (798737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [592, 667, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (32963) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [593, 667, 573], ⟨areaIndex (0, 4, 9), true, ((mkRat (139671) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [22, 21, 655], ⟨areaIndex (0, 6, 7), true, ((mkRat (351513) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [24, 21, 656], ⟨areaIndex (0, 6, 9), true, ((mkRat (161669) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [22, 23, 673], ⟨areaIndex (0, 7, 8), true, ((mkRat (469887) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [23, 24, 664], ⟨areaIndex (0, 8, 9), true, ((mkRat (111311) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [661, 34, 37], ⟨areaIndex (1, 2, 3), true, ((mkRat (418183) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [668, 34, 680], ⟨areaIndex (1, 2, 8), true, ((mkRat (13923) 20000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [669, 34, 615], ⟨areaIndex (1, 2, 9), true, ((mkRat (21279) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [57, 677, 675], ⟨areaIndex (1, 3, 7), true, ((mkRat (13251) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 677, 682], ⟨areaIndex (1, 3, 8), true, ((mkRat (536789) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [681, 615, 656], ⟨areaIndex (1, 5, 9), true, ((mkRat (44929) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [49, 657, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (80987) 250000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [51, 669, 619], ⟨areaIndex (2, 6, 7), true, ((mkRat (423657) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [674, 654, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (23101) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [54, 57, 676], ⟨areaIndex (3, 4, 7), true, ((mkRat (11971) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [54, 58, 660], ⟨areaIndex (3, 4, 8), true, ((mkRat (91231) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [57, 671, 63], ⟨areaIndex (3, 5, 7), true, ((mkRat (323171) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [58, 595, 665], ⟨areaIndex (3, 6, 8), true, ((mkRat (402437) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [59, 591, 655], ⟨areaIndex (4, 5, 7), true, ((mkRat (505203) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [59, 593, 656], ⟨areaIndex (4, 5, 9), true, ((mkRat (12567) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 37, 688, 678, 690, 646, 706], ⟨areaIndex (4, 6, 7), true, ((mkRat (252509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 37, 688, 678, 691, 41, 707], ⟨areaIndex (4, 6, 8), true, ((mkRat (230847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 37, 688, 678, 692, 599, 54], ⟨areaIndex (4, 6, 9), true, ((mkRat (35041) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [613, 702, 24, 641, 8, 697, 47], ⟨areaIndex (2, 3, 5), true, ((mkRat (131781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [72, 703, 644, 653, 670, 47, 54], ⟨areaIndex (3, 5, 9), true, ((mkRat (34459) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [72, 49, 667, 684, 670, 47, 54], ⟨areaIndex (3, 6, 9), true, ((mkRat (105871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 1, 4, true⟩, [597, 657, 21, 653, 2, 32, 40], ⟨areaIndex (1, 4, 5), true, ((mkRat (119699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, true⟩, [75, 674, 667, 688, 689, 77], ⟨areaIndex (0, 6, 7), false, ((mkRat (467553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 7, true⟩, [687, 654, 21, 643, 689, 719], ⟨areaIndex (0, 5, 7), false, ((mkRat (187633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [76, 58, 696, 670, 76], ⟨areaIndex (0, 3, 9), false, ((mkRat (377021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [76, 58, 696, 670, 2, 645, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (148017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [76, 58, 696, 670, 683, 701], ⟨areaIndex (1, 8, 9), true, ((mkRat (159833) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [76, 58, 696, 670, 691, 707], ⟨areaIndex (4, 8, 9), true, ((mkRat (275493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [76, 58, 696, 670, 26, 709], ⟨areaIndex (6, 8, 9), true, ((mkRat (205221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [77, 710, 22, 644, 13, 689], ⟨areaIndex (0, 3, 5), true, ((mkRat (171443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 4, 7, false⟩, [77, 712, 693, 667, 77], ⟨areaIndex (4, 6, 7), false, ((mkRat (190399) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [193, 711, 24, 644, 193], ⟨areaIndex (0, 4, 5), false, ((mkRat (40689) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [193, 714, 694, 667, 193], ⟨areaIndex (0, 4, 6), false, ((mkRat (322113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 1, 3, false⟩, [719, 655, 22, 21, 67, 611, 700], ⟨areaIndex (1, 3, 5), false, ((mkRat (13211) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 4, 7, false⟩, [719, 655, 22, 21, 77, 727], ⟨areaIndex (4, 5, 7), false, ((mkRat (160653) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [617, 664, 24, 23, 691, 692], ⟨areaIndex (0, 4, 5), true, ((mkRat (100473) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [617, 664, 24, 23, 75, 707, 54], ⟨areaIndex (3, 4, 5), false, ((mkRat (143139) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 2, false⟩, [83, 51, 675, 699, 0, 686], ⟨areaIndex (0, 2, 9), true, ((mkRat (270039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, true⟩, [733, 59, 654, 674, 689, 77, 720], ⟨areaIndex (0, 6, 7), false, ((mkRat (2319) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 5, 7, true⟩, [733, 59, 654, 674, 708, 731], ⟨areaIndex (5, 6, 7), false, ((mkRat (132901) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [93, 724, 58, 54, 37, 40, 680], ⟨areaIndex (1, 6, 9), true, ((mkRat (112673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [93, 724, 58, 54, 715, 703, 663], ⟨areaIndex (2, 5, 9), true, ((mkRat (97891) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 2, 5, true⟩, [731, 655, 712, 59, 703, 633], ⟨areaIndex (2, 5, 6), true, ((mkRat (138073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 4, true⟩, [731, 655, 712, 59, 733, 706], ⟨areaIndex (3, 4, 6), false, ((mkRat (286787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [95, 672, 713, 59, 676, 63, 65], ⟨areaIndex (6, 7, 9), true, ((mkRat (55371) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [679, 678, 693], ⟨areaIndex (0, 1, 7), true, ((mkRat (81299) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [49, 684, 667], ⟨areaIndex (0, 2, 4), true, ((mkRat (351773) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [739, 653, 21], ⟨areaIndex (0, 2, 6), true, ((mkRat (401629) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [51, 734, 29], ⟨areaIndex (0, 2, 7), true, ((mkRat (456039) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [654, 726, 21], ⟨areaIndex (0, 3, 6), true, ((mkRat (437501) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [58, 670, 696], ⟨areaIndex (0, 3, 8), true, ((mkRat (762779) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [712, 667, 693], ⟨areaIndex (0, 4, 7), true, ((mkRat (101633) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [713, 667, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (532889) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [714, 667, 694], ⟨areaIndex (0, 4, 9), true, ((mkRat (141517) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [704, 34, 679], ⟨areaIndex (1, 2, 7), true, ((mkRat (728643) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [669, 34, 737], ⟨areaIndex (1, 2, 9), true, ((mkRat (213407) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [58, 677, 723], ⟨areaIndex (1, 3, 8), true, ((mkRat (539469) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [49, 739, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (324073) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 9), [51, 738, 63], ⟨areaIndex (2, 5, 7), true, ((mkRat (190891) 500000))⟩⟩,
    ⟨.relation (.fan (2, 6, 7) 9), [51, 669, 741], ⟨areaIndex (2, 6, 7), true, ((mkRat (424883) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 58, 724], ⟨areaIndex (3, 4, 8), true, ((mkRat (461493) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [57, 716, 63], ⟨areaIndex (3, 5, 7), true, ((mkRat (80959) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [58, 717, 725], ⟨areaIndex (3, 6, 8), true, ((mkRat (101023) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [59, 712, 655], ⟨areaIndex (4, 5, 7), true, ((mkRat (255511) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [59, 713, 672], ⟨areaIndex (4, 5, 8), true, ((mkRat (213233) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [59, 714, 656], ⟨areaIndex (4, 5, 9), true, ((mkRat (405543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 7⟩), [745, 21, 744, 22, 735], ⟨areaIndex (0, 2, 5), true, ((mkRat (171977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [13, 22, 689, 732, 77], ⟨areaIndex (0, 3, 5), true, ((mkRat (42983) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [697, 41, 32, 753, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (106409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [32, 658, 751, 41, 84], ⟨areaIndex (1, 4, 7), true, ((mkRat (118231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 7, 9⟩), [51, 0, 752, 745, 83], ⟨areaIndex (0, 2, 9), true, ((mkRat (54561) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [46, 698, 659, 697, 83], ⟨areaIndex (2, 3, 8), true, ((mkRat (32529) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [54, 747, 58, 13, 93], ⟨areaIndex (0, 3, 9), true, ((mkRat (226119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 8⟩), [768, 765, 757, 697, 87], ⟨areaIndex (2, 3, 4), true, ((mkRat (283683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [770, 749, 757, 743, 75], ⟨areaIndex (2, 4, 8), true, ((mkRat (120677) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 6⟩), [754, 21, 59, 763, 728], ⟨areaIndex (2, 5, 6), true, ((mkRat (141723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 6, 7⟩), [755, 21, 772, 22, 736], ⟨areaIndex (0, 2, 5), true, ((mkRat (91583) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [705, 21, 59, 764, 728], ⟨areaIndex (3, 5, 6), true, ((mkRat (90561) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [758, 21, 774, 22, 736], ⟨areaIndex (0, 3, 5), true, ((mkRat (44169) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 7⟩), [760, 21, 59, 22, 736], ⟨areaIndex (0, 4, 5), true, ((mkRat (211337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [674, 21, 59, 746, 729], ⟨areaIndex (3, 5, 6), true, ((mkRat (45723) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 693, 712, 21, 729], ⟨areaIndex (5, 6, 7), true, ((mkRat (21799) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [59, 694, 714, 21, 729], ⟨areaIndex (5, 6, 9), true, ((mkRat (71969) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 5, 7⟩), [49, 778, 756, 59, 727], ⟨areaIndex (2, 5, 6), true, ((mkRat (146357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [768, 695, 56, 685, 76], ⟨areaIndex (2, 7, 8), true, ((mkRat (133921) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [54, 696, 58, 750, 721], ⟨areaIndex (4, 8, 9), true, ((mkRat (284369) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [697, 693, 37, 745, 34, 689, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (239477) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [765, 693, 40, 689, 37, 748, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (39691) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 8), [765, 695, 757, 742, 41, 689, 77], ⟨areaIndex (1, 3, 8), true, ((mkRat (68169) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 8), [754, 695, 761, 745, 771, 22, 77], ⟨areaIndex (2, 5, 8), true, ((mkRat (83211) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [761, 29, 782, 22, 762, 695, 77], ⟨areaIndex (5, 8, 9), true, ((mkRat (272657) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [713, 29, 782, 693, 714, 695, 77], ⟨areaIndex (6, 8, 9), true, ((mkRat (3382) 15625))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [757, 0, 749, 697, 747, 32, 75], ⟨areaIndex (1, 2, 8), true, ((mkRat (699831) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [776, 37, 59, 1, 21, 765, 730], ⟨areaIndex (0, 4, 6), true, ((mkRat (42869) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [790, 700, 693, 765, 748, 37, 67], ⟨areaIndex (4, 6, 7), true, ((mkRat (126959) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [757, 744, 749, 783, 747, 49, 75], ⟨areaIndex (2, 6, 8), true, ((mkRat (389433) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [54, 744, 750, 783, 769, 49, 75], ⟨areaIndex (2, 6, 9), true, ((mkRat (231113) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 3 4 5 9), [705, 51, 762, 46, 54, 755, 89], ⟨areaIndex (3, 5, 9), true, ((mkRat (70233) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [21, 757, 26, 705, 23, 784, 75], ⟨areaIndex (5, 6, 8), true, ((mkRat (52923) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [22, 757, 695, 705, 23, 706, 75], ⟨areaIndex (5, 7, 8), true, ((mkRat (299901) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [32, 759, 771, 37, 41, 783, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (101073) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [742, 58, 29, 785, 7, 56, 76], ⟨areaIndex (1, 7, 9), true, ((mkRat (104269) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [748, 58, 29, 757, 750, 56, 76], ⟨areaIndex (4, 7, 9), true, ((mkRat (40281) 200000))⟩⟩,
    ⟨.relation (.six 3 9 0 2 4 8), [743, 58, 749, 47, 685, 54, 90], ⟨areaIndex (0, 3, 9), true, ((mkRat (228301) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [32, 58, 41, 47, 789, 54, 90], ⟨areaIndex (1, 3, 9), true, ((mkRat (4031) 31250))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 6), [1, 59, 37, 776, 746, 718, 733], ⟨areaIndex (0, 1, 6), true, ((mkRat (127363) 500000))⟩⟩,
    ⟨.relation (.six 4 5 1 3 6 8), [37, 761, 759, 718, 785, 59, 733], ⟨areaIndex (1, 6, 8), true, ((mkRat (242331) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [1, 59, 765, 21, 2, 777, 75], ⟨areaIndex (1, 5, 6), true, ((mkRat (112217) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 782, 765, 696, 2, 58, 75], ⟨areaIndex (1, 8, 9), true, ((mkRat (2671) 8000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [803, 802, 26], ⟨areaIndex (0, 1, 8), true, ((mkRat (590057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [780, 773, 21], ⟨areaIndex (0, 2, 6), true, ((mkRat (422523) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [786, 773, 23], ⟨areaIndex (0, 2, 8), true, ((mkRat (692221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 9)), [51, 767, 29], ⟨areaIndex (0, 2, 7), true, ((mkRat (91761) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [797, 746, 790], ⟨areaIndex (0, 3, 4), true, ((mkRat (106749) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [797, 75, 790], ⟨areaIndex (0, 3, 6), false, ((mkRat (569307) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [777, 775, 21], ⟨areaIndex (0, 3, 6), true, ((mkRat (56571) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [57, 800, 29], ⟨areaIndex (0, 3, 7), true, ((mkRat (414301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [791, 790, 693], ⟨areaIndex (0, 4, 7), true, ((mkRat (12809) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [713, 790, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (33637) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [714, 790, 694], ⟨areaIndex (0, 4, 9), true, ((mkRat (89111) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [22, 21, 778], ⟨areaIndex (0, 6, 7), true, ((mkRat (45049) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [24, 21, 779], ⟨areaIndex (0, 6, 9), true, ((mkRat (164969) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [22, 23, 796], ⟨areaIndex (0, 7, 8), true, ((mkRat (485901) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [23, 24, 787], ⟨areaIndex (0, 8, 9), true, ((mkRat (458657) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [783, 34, 37], ⟨areaIndex (1, 2, 3), true, ((mkRat (425477) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [792, 34, 803], ⟨areaIndex (1, 2, 8), true, ((mkRat (181191) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [793, 34, 737], ⟨areaIndex (1, 2, 9), true, ((mkRat (218393) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [57, 801, 798], ⟨areaIndex (1, 3, 7), true, ((mkRat (43053) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [58, 801, 805], ⟨areaIndex (1, 3, 8), true, ((mkRat (555867) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [797, 777, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (239019) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [54, 57, 799], ⟨areaIndex (3, 4, 7), true, ((mkRat (77481) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [54, 58, 782], ⟨areaIndex (3, 4, 8), true, ((mkRat (470369) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [57, 794, 63], ⟨areaIndex (3, 5, 7), true, ((mkRat (163233) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [58, 717, 788], ⟨areaIndex (3, 6, 8), true, ((mkRat (415319) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [59, 791, 778], ⟨areaIndex (4, 5, 7), true, ((mkRat (52131) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [59, 714, 779], ⟨areaIndex (4, 5, 9), true, ((mkRat (412143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [67, 37, 812, 802, 814, 766, 827], ⟨areaIndex (4, 6, 7), true, ((mkRat (25903) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [67, 37, 812, 802, 815, 41, 828], ⟨areaIndex (4, 6, 8), true, ((mkRat (237713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [67, 37, 812, 802, 816, 722, 54], ⟨areaIndex (4, 6, 9), true, ((mkRat (8993) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [72, 49, 790, 807, 800, 47, 54], ⟨areaIndex (3, 6, 9), true, ((mkRat (332) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, true⟩, [75, 797, 790, 812, 813, 77], ⟨areaIndex (0, 6, 7), false, ((mkRat (453557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 7, true⟩, [811, 777, 21, 775, 813, 837], ⟨areaIndex (0, 5, 7), false, ((mkRat (519) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [76, 58, 820, 800, 76], ⟨areaIndex (0, 3, 9), false, ((mkRat (45451) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [76, 58, 820, 800, 806, 825], ⟨areaIndex (1, 8, 9), true, ((mkRat (338511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [76, 58, 820, 800, 815, 828], ⟨areaIndex (4, 8, 9), true, ((mkRat (72599) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [76, 58, 820, 800, 26, 830], ⟨areaIndex (6, 8, 9), true, ((mkRat (108787) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 7, 8, false⟩, [76, 58, 820, 800, 819, 56], ⟨areaIndex (7, 8, 9), true, ((mkRat (11997) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 8, false⟩, [77, 831, 22, 776, 69, 41, 88], ⟨areaIndex (1, 5, 8), false, ((mkRat (128359) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 4, 7, false⟩, [77, 833, 817, 790, 77], ⟨areaIndex (4, 6, 7), false, ((mkRat (45827) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [193, 832, 24, 776, 193], ⟨areaIndex (0, 4, 5), false, ((mkRat (315513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [193, 835, 818, 790, 193], ⟨areaIndex (0, 4, 6), false, ((mkRat (155429) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 0, 3, false⟩, [837, 778, 22, 21, 812, 813], ⟨areaIndex (0, 3, 5), true, ((mkRat (177747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 0, 4, true⟩, [837, 778, 22, 21, 790, 814], ⟨areaIndex (0, 4, 5), true, ((mkRat (106021) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 3, 4, true⟩, [837, 778, 22, 21, 75, 740, 827], ⟨areaIndex (3, 4, 5), false, ((mkRat (560899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 4, 7, false⟩, [837, 778, 22, 21, 77, 845], ⟨areaIndex (4, 5, 7), false, ((mkRat (126097) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 2, false⟩, [83, 51, 798, 823, 0, 809], ⟨areaIndex (0, 2, 9), true, ((mkRat (34899) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 7, 9, true⟩, [844, 795, 803, 804, 798, 63, 843], ⟨areaIndex (6, 7, 9), true, ((mkRat (4503) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [850, 59, 777, 797, 810, 849], ⟨areaIndex (0, 4, 6), true, ((mkRat (43603) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, true⟩, [850, 59, 777, 797, 813, 77, 838], ⟨areaIndex (0, 6, 7), false, ((mkRat (437173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 5, 7, true⟩, [850, 59, 777, 797, 829, 851], ⟨areaIndex (5, 6, 7), false, ((mkRat (244593) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [49, 807, 854], ⟨areaIndex (0, 2, 4), true, ((mkRat (366769) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 9), [51, 852, 29], ⟨areaIndex (0, 2, 7), true, ((mkRat (58149) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [797, 812, 854], ⟨areaIndex (0, 3, 4), true, ((mkRat (872729) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [777, 848, 21], ⟨areaIndex (0, 3, 6), true, ((mkRat (453639) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [833, 854, 817], ⟨areaIndex (0, 4, 7), true, ((mkRat (837437) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [834, 854, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (68591) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [835, 854, 818], ⟨areaIndex (0, 4, 9), true, ((mkRat (727813) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [58, 801, 840], ⟨areaIndex (1, 3, 8), true, ((mkRat (560503) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 58, 841], ⟨areaIndex (3, 4, 8), true, ((mkRat (119099) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [57, 836, 853], ⟨areaIndex (3, 6, 7), true, ((mkRat (62363) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [58, 836, 842], ⟨areaIndex (3, 6, 8), true, ((mkRat (208407) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [59, 833, 778], ⟨areaIndex (4, 5, 7), true, ((mkRat (263211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [813, 21, 860, 22, 855], ⟨areaIndex (0, 3, 5), true, ((mkRat (184637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [861, 21, 854, 22, 855], ⟨areaIndex (0, 4, 5), true, ((mkRat (112263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [821, 41, 32, 864, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (110087) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [46, 822, 781, 821, 83], ⟨areaIndex (2, 3, 8), true, ((mkRat (69003) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 8⟩), [872, 871, 865, 821, 87], ⟨areaIndex (2, 3, 4), true, ((mkRat (37453) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [873, 862, 865, 857, 75], ⟨areaIndex (2, 4, 8), true, ((mkRat (52127) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [797, 870, 59, 859, 850], ⟨areaIndex (0, 4, 6), true, ((mkRat (225621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [827, 875, 797, 861, 75], ⟨areaIndex (4, 6, 7), true, ((mkRat (260389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [826, 21, 59, 869, 846], ⟨areaIndex (3, 5, 6), true, ((mkRat (3052) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [829, 21, 877, 22, 856], ⟨areaIndex (0, 3, 5), true, ((mkRat (99199) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 7⟩), [868, 21, 59, 22, 856], ⟨areaIndex (0, 4, 5), true, ((mkRat (117759) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [797, 21, 59, 860, 847], ⟨areaIndex (3, 5, 6), true, ((mkRat (6131) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 817, 876, 21, 856], ⟨areaIndex (0, 4, 6), true, ((mkRat (47207) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [59, 817, 876, 21, 847], ⟨areaIndex (5, 6, 7), true, ((mkRat (4643) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [54, 29, 57, 863, 839], ⟨areaIndex (4, 7, 9), true, ((mkRat (209939) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [821, 817, 37, 858, 34, 813, 68], ⟨areaIndex (2, 3, 6), true, ((mkRat (123707) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [881, 824, 817, 871, 861, 37, 67], ⟨areaIndex (4, 6, 7), true, ((mkRat (272373) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [32, 867, 874, 37, 41, 884, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (210993) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 2 4 8), [857, 58, 862, 47, 808, 54, 90], ⟨areaIndex (0, 3, 9), true, ((mkRat (1901) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [886, 75, 881], ⟨areaIndex (0, 3, 6), false, ((mkRat (53877) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [880, 878, 21], ⟨areaIndex (0, 3, 6), true, ((mkRat (48759) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [57, 887, 29], ⟨areaIndex (0, 3, 7), true, ((mkRat (3389) 8000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [885, 881, 817], ⟨areaIndex (0, 4, 7), true, ((mkRat (543) 625))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [22, 21, 882], ⟨areaIndex (0, 6, 7), true, ((mkRat (9293) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [886, 880, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (100037) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [54, 57, 883], ⟨areaIndex (3, 4, 7), true, ((mkRat (395939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [75, 893, 879, 878, 75], ⟨areaIndex (0, 4, 5), false, ((mkRat (57443) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, true⟩, [75, 886, 881, 889, 890, 77], ⟨areaIndex (0, 6, 7), false, ((mkRat (51631) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [75, 886, 881, 889, 891, 894], ⟨areaIndex (4, 6, 7), true, ((mkRat (280753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 6, 7, true⟩, [888, 880, 21, 878, 892, 866], ⟨areaIndex (5, 6, 7), true, ((mkRat (37837) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 4, true⟩, [77, 897, 892, 881, 75, 894], ⟨areaIndex (3, 4, 6), false, ((mkRat (25007) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 0, 3, false⟩, [896, 898, 22, 21, 889, 890], ⟨areaIndex (0, 3, 5), true, ((mkRat (41033) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 5, 3, 4, true⟩, [896, 898, 22, 21, 75, 899, 894], ⟨areaIndex (3, 4, 5), false, ((mkRat (509039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 5, true⟩, [901, 59, 880, 886, 900, 895], ⟨areaIndex (0, 5, 6), false, ((mkRat (78211) 1000000))⟩⟩]⟩, .interval 21 902⟩

def bittt_node_rpmpmmpmpmmmmpStage0Input : Box := [((mkRat (78671) 100000), 1), ((mkRat (185479) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (201649) 1000000), (mkRat (530291) 1000000)), ((mkRat (48059) 250000), (mkRat (516551) 1000000)), ((mkRat (241381) 1000000), (mkRat (71833) 125000)), ((mkRat (13391) 31250), (mkRat (376053) 500000)), ((mkRat (23119) 31250), 1), ((mkRat (61571) 125000), (mkRat (11027) 12500)), ((mkRat (565189) 1000000), (mkRat (441077) 500000)), ((mkRat (186633) 250000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (715851) 1000000))]

def bittt_node_rpmpmmpmpmmmmpStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpmpmmmmpStage0SignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmmpStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmmpStage0Facts1 : List SFact := bittt_node_rpmpmmpmpmmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpStage0Facts0
theorem bittt_node_rpmpmmpmpmmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts0 bittt_node_rpmpmmpmpmmmmpStage0SignData1 = some bittt_node_rpmpmmpmpmmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0SignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmmpStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmmpStage0Facts2 : List SFact := bittt_node_rpmpmmpmpmmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpStage0Facts1
theorem bittt_node_rpmpmmpmpmmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts1 bittt_node_rpmpmmpmpmmmmpStage0SignData2 = some bittt_node_rpmpmmpmpmmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0SignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmmpStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmmpStage0Facts3 : List SFact := bittt_node_rpmpmmpmpmmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpStage0Facts2
theorem bittt_node_rpmpmmpmpmmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts2 bittt_node_rpmpmmpmpmmmmpStage0SignData3 = some bittt_node_rpmpmmpmpmmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0SignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmmpStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmmpStage0Facts4 : List SFact := bittt_node_rpmpmmpmpmmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpStage0Facts3
theorem bittt_node_rpmpmmpmpmmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts3 bittt_node_rpmpmmpmpmmmmpStage0SignData4 = some bittt_node_rpmpmmpmpmmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0SignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmmpStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmmpStage0Facts5 : List SFact := bittt_node_rpmpmmpmpmmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpStage0Facts4
theorem bittt_node_rpmpmmpmpmmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts4 bittt_node_rpmpmmpmpmmmmpStage0SignData5 = some bittt_node_rpmpmmpmpmmmmpStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0SignData6 : List SignStep := (bittt_node_rpmpmmpmpmmmmpStage0.signs.drop 40).take 3
def bittt_node_rpmpmmpmpmmmmpStage0Facts6 : List SFact := bittt_node_rpmpmmpmpmmmmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpStage0Facts5
theorem bittt_node_rpmpmmpmpmmmmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts5 bittt_node_rpmpmmpmpmmmmpStage0SignData6 = some bittt_node_rpmpmmpmpmmmmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts0 bittt_node_rpmpmmpmpmmmmpStage0.signs = some bittt_node_rpmpmmpmpmmmmpStage0Facts6 := by
  let chunks := bittt_node_rpmpmmpmpmmmmpStage0SignData1 ++ (bittt_node_rpmpmmpmpmmmmpStage0SignData2 ++ (bittt_node_rpmpmmpmpmmmmpStage0SignData3 ++ (bittt_node_rpmpmmpmpmmmmpStage0SignData4 ++ (bittt_node_rpmpmmpmpmmmmpStage0SignData5 ++ (bittt_node_rpmpmmpmpmmmmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts0 steps = some bittt_node_rpmpmmpmpmmmmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmpStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmpStage0Signs5_checked (bittt_node_rpmpmmpmpmmmmpStage0Signs6_checked))))))

theorem bittt_node_rpmpmmpmpmmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Seeds8_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Seeds9_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage0.area.seeds (72,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Seeds_checked : bittt_node_rpmpmmpmpmmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmpStage0Seeds0_checked, bittt_node_rpmpmmpmpmmmmpStage0Seeds1_checked, bittt_node_rpmpmmpmpmmmmpStage0Seeds2_checked, bittt_node_rpmpmmpmpmmmmpStage0Seeds3_checked, bittt_node_rpmpmmpmpmmmmpStage0Seeds4_checked, bittt_node_rpmpmmpmpmmmmpStage0Seeds5_checked, bittt_node_rpmpmmpmpmmmmpStage0Seeds6_checked, bittt_node_rpmpmmpmpmmmmpStage0Seeds7_checked, bittt_node_rpmpmmpmpmmmmpStage0Seeds8_checked, bittt_node_rpmpmmpmpmmmmpStage0Seeds9_checked]

def bittt_node_rpmpmmpmpmmmmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (78671) 100000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (15863928479) 100000000000))⟩,
    ⟨16, true, ((mkRat (18989684651) 100000000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (44463983819) 100000000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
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
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨17, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨19, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨38, false, ((mkRat (947437423) 1000000000))⟩,
    ⟨47, false, ((mkRat (119273897) 125000000))⟩,
    ⟨48, false, ((mkRat (203181631) 250000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨78, false, ((mkRat (90200748081) 125000000000))⟩,
    ⟨89, false, ((mkRat (705034505991) 1000000000000))⟩,
    ⟨124, false, ((mkRat (12015000829) 22675000000))⟩,
    ⟨128, false, ((mkRat (45364468667) 50000000000))⟩,
    ⟨135, false, ((mkRat (155836845851) 226750000000))⟩,
    ⟨138, false, ((mkRat (41262452567) 50000000000))⟩,
    ⟨248, false, ((mkRat (394577) 500000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨357, false, ((mkRat (15750666879) 25000000000))⟩,
    ⟨458, false, ((mkRat (79681273957) 125000000000))⟩,
    ⟨39, false, ((mkRat (287719) 500000))⟩,
    ⟨27, true, ((mkRat (13021) 50000))⟩,
    ⟨28, true, ((mkRat (512011) 1000000))⟩,
    ⟨25, true, ((mkRat (1991) 20000))⟩,
    ⟨36, true, ((mkRat (35531) 125000))⟩,
    ⟨35, true, ((mkRat (125399) 1000000))⟩,
    ⟨45, true, ((mkRat (64173) 500000))⟩,
    ⟨134, true, ((mkRat (114393) 1000000))⟩,
    ⟨138, true, ((mkRat (18843) 62500))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨134, true, ((mkRat (7989) 62500))⟩,
    ⟨178, true, ((mkRat (94833) 1000000))⟩,
    ⟨139, true, ((mkRat (48683) 500000))⟩,
    ⟨489, true, ((mkRat (39313) 250000))⟩,
    ⟨346, true, ((mkRat (126151) 1000000))⟩,
    ⟨236, true, ((mkRat (31311) 200000))⟩,
    ⟨256, true, ((mkRat (101157) 1000000))⟩,
    ⟨356, true, ((mkRat (5031) 40000))⟩,
    ⟨346, true, ((mkRat (134577) 1000000))⟩,
    ⟨46, true, ((mkRat (141121) 1000000))⟩,
    ⟨578, true, ((mkRat (65913) 500000))⟩,
    ⟨167, true, ((mkRat (144721) 1000000))⟩,
    ⟨169, true, ((mkRat (101593) 1000000))⟩,
    ⟨479, true, ((mkRat (163631) 1000000))⟩,
    ⟨189, true, ((mkRat (85541) 500000))⟩,
    ⟨468, true, ((mkRat (105363) 1000000))⟩,
    ⟨156, true, ((mkRat (12199) 125000))⟩,
    ⟨589, true, ((mkRat (128011) 1000000))⟩,
    ⟨689, true, ((mkRat (48077) 500000))⟩,
    ⟨26, true, ((mkRat (293707) 1000000))⟩,
    ⟨36, true, ((mkRat (172087) 500000))⟩,
    ⟨37, true, ((mkRat (192531) 500000))⟩,
    ⟨89, false, ((mkRat (40961) 62500))⟩,
    ⟨48, true, ((mkRat (84871) 250000))⟩,
    ⟨78, true, ((mkRat (158913) 500000))⟩,
    ⟨89, true, ((mkRat (314011) 1000000))⟩,
    ⟨123, true, ((mkRat (68511) 200000))⟩,
    ⟨138, true, ((mkRat (45181) 125000))⟩,
    ⟨157, true, ((mkRat (335313) 1000000))⟩,
    ⟨245, true, ((mkRat (287157) 1000000))⟩,
    ⟨345, true, ((mkRat (44169) 125000))⟩,
    ⟨347, true, ((mkRat (349631) 1000000))⟩,
    ⟨348, true, ((mkRat (85813) 250000))⟩,
    ⟨368, true, ((mkRat (141077) 500000))⟩,
    ⟨458, true, ((mkRat (291363) 1000000))⟩,
    ⟨467, true, ((mkRat (98813) 500000))⟩,
    ⟨468, true, ((mkRat (32689) 200000))⟩,
    ⟨469, true, ((mkRat (148893) 1000000))⟩,
    ⟨35, true, ((mkRat (134249) 1000000))⟩,
    ⟨236, true, ((mkRat (171927) 1000000))⟩,
    ⟨359, true, ((mkRat (1929) 15625))⟩,
    ⟨369, true, ((mkRat (102863) 1000000))⟩,
    ⟨578, true, ((mkRat (34627) 200000))⟩,
    ⟨39, false, ((mkRat (540427) 1000000))⟩,
    ⟨149, true, ((mkRat (104541) 1000000))⟩,
    ⟨678, true, ((mkRat (132243) 1000000))⟩,
    ⟨345, false, ((mkRat (161631) 250000))⟩,
    ⟨358, false, ((mkRat (345621) 500000))⟩,
    ⟨457, false, ((mkRat (139251) 200000))⟩,
    ⟨15, true, ((mkRat (20197) 125000))⟩,
    ⟨45, true, ((mkRat (73327) 500000))⟩,
    ⟨19, false, ((mkRat (873403) 1000000))⟩,
    ⟨368, false, ((mkRat (607699) 1000000))⟩,
    ⟨49, false, ((mkRat (167867) 200000))⟩,
    ⟨489, true, ((mkRat (159221) 1000000))⟩,
    ⟨689, true, ((mkRat (128611) 1000000))⟩,
    ⟨459, false, ((mkRat (3487) 6250))⟩,
    ⟨89, false, ((mkRat (156961) 250000))⟩,
    ⟨368, false, ((mkRat (24031) 40000))⟩,
    ⟨679, true, ((mkRat (12913) 125000))⟩,
    ⟨16, true, ((mkRat (105741) 500000))⟩,
    ⟨46, true, ((mkRat (154821) 1000000))⟩,
    ⟨234, true, ((mkRat (201901) 1000000))⟩,
    ⟨48, true, ((mkRat (205633) 500000))⟩,
    ⟨46, false, ((mkRat (205721) 500000))⟩,
    ⟨78, true, ((mkRat (71827) 200000))⟩,
    ⟨123, true, ((mkRat (357927) 1000000))⟩,
    ⟨348, true, ((mkRat (345221) 1000000))⟩,
    ⟨357, true, ((mkRat (19341) 62500))⟩,
    ⟨367, true, ((mkRat (299167) 1000000))⟩,
    ⟨368, true, ((mkRat (162237) 500000))⟩,
    ⟨458, true, ((mkRat (69889) 200000))⟩,
    ⟨459, true, ((mkRat (334893) 1000000))⟩,
    ⟨27, true, ((mkRat (334669) 1000000))⟩,
    ⟨28, true, ((mkRat (524419) 1000000))⟩,
    ⟨25, true, ((mkRat (119077) 1000000))⟩,
    ⟨35, true, ((mkRat (70431) 500000))⟩,
    ⟨45, true, ((mkRat (81859) 500000))⟩,
    ⟨134, true, ((mkRat (147837) 1000000))⟩,
    ⟨139, true, ((mkRat (103487) 1000000))⟩,
    ⟨248, true, ((mkRat (325433) 1000000))⟩,
    ⟨46, true, ((mkRat (79687) 500000))⟩,
    ⟨569, true, ((mkRat (48359) 500000))⟩,
    ⟨489, true, ((mkRat (21683) 125000))⟩,
    ⟨346, true, ((mkRat (141599) 1000000))⟩,
    ⟨589, true, ((mkRat (177011) 1000000))⟩,
    ⟨256, true, ((mkRat (10351) 100000))⟩,
    ⟨356, true, ((mkRat (136051) 1000000))⟩,
    ⟨567, true, ((mkRat (111313) 1000000))⟩,
    ⟨168, true, ((mkRat (177331) 1000000))⟩,
    ⟨169, true, ((mkRat (51809) 500000))⟩,
    ⟨578, true, ((mkRat (193193) 1000000))⟩,
    ⟨346, true, ((mkRat (150759) 1000000))⟩,
    ⟨479, true, ((mkRat (42533) 250000))⟩,
    ⟨268, true, ((mkRat (261423) 1000000))⟩,
    ⟨689, true, ((mkRat (64347) 500000))⟩,
    ⟨189, true, ((mkRat (24151) 125000))⟩,
    ⟨18, true, ((mkRat (481813) 1000000))⟩,
    ⟨36, true, ((mkRat (369913) 1000000))⟩,
    ⟨48, true, ((mkRat (415819) 1000000))⟩,
    ⟨67, true, ((mkRat (297313) 1000000))⟩,
    ⟨69, true, ((mkRat (141359) 500000))⟩,
    ⟨78, true, ((mkRat (379193) 1000000))⟩,
    ⟨89, true, ((mkRat (363011) 1000000))⟩,
    ⟨128, true, ((mkRat (265877) 500000))⟩,
    ⟨138, true, ((mkRat (77939) 200000))⟩,
    ⟨245, true, ((mkRat (28951) 100000))⟩,
    ⟨345, true, ((mkRat (37981) 100000))⟩,
    ⟨347, true, ((mkRat (89033) 250000))⟩,
    ⟨348, true, ((mkRat (44933) 125000))⟩,
    ⟨368, true, ((mkRat (324557) 1000000))⟩,
    ⟨459, true, ((mkRat (338611) 1000000))⟩,
    ⟨467, true, ((mkRat (10227) 50000))⟩,
    ⟨468, true, ((mkRat (89687) 500000))⟩,
    ⟨469, true, ((mkRat (76581) 500000))⟩,
    ⟨236, true, ((mkRat (44689) 250000))⟩,
    ⟨359, true, ((mkRat (61853) 500000))⟩,
    ⟨39, false, ((mkRat (491427) 1000000))⟩,
    ⟨149, true, ((mkRat (11401) 100000))⟩,
    ⟨189, true, ((mkRat (98303) 500000))⟩,
    ⟨489, true, ((mkRat (35709) 200000))⟩,
    ⟨578, true, ((mkRat (104229) 500000))⟩,
    ⟨46, false, ((mkRat (80691) 200000))⟩,
    ⟨678, true, ((mkRat (18153) 125000))⟩,
    ⟨15, true, ((mkRat (21771) 125000))⟩,
    ⟨45, true, ((mkRat (164393) 1000000))⟩,
    ⟨345, false, ((mkRat (7883) 12500))⟩,
    ⟨19, false, ((mkRat (872529) 1000000))⟩,
    ⟨689, true, ((mkRat (68717) 500000))⟩,
    ⟨459, false, ((mkRat (68743) 125000))⟩,
    ⟨89, false, ((mkRat (624161) 1000000))⟩,
    ⟨368, false, ((mkRat (150133) 250000))⟩,
    ⟨679, true, ((mkRat (104253) 1000000))⟩,
    ⟨16, true, ((mkRat (217239) 1000000))⟩,
    ⟨46, true, ((mkRat (32629) 200000))⟩,
    ⟨234, true, ((mkRat (210961) 1000000))⟩,
    ⟨48, true, ((mkRat (435519) 1000000))⟩,
    ⟨78, true, ((mkRat (197229) 500000))⟩,
    ⟨123, true, ((mkRat (91189) 250000))⟩,
    ⟨138, true, ((mkRat (393093) 1000000))⟩,
    ⟨348, true, ((mkRat (72909) 200000))⟩,
    ⟨357, true, ((mkRat (154853) 500000))⟩,
    ⟨367, true, ((mkRat (75029) 250000))⟩,
    ⟨368, true, ((mkRat (333297) 1000000))⟩,
    ⟨458, true, ((mkRat (182687) 500000))⟩,
    ⟨459, true, ((mkRat (2143) 6250))⟩,
    ⟨28, true, ((mkRat (263347) 500000))⟩,
    ⟨25, true, ((mkRat (125299) 1000000))⟩,
    ⟨35, true, ((mkRat (148021) 1000000))⟩,
    ⟨45, true, ((mkRat (84149) 500000))⟩,
    ⟨134, true, ((mkRat (39567) 250000))⟩,
    ⟨248, true, ((mkRat (8697) 25000))⟩,
    ⟨46, true, ((mkRat (20529) 125000))⟩,
    ⟨569, true, ((mkRat (50237) 500000))⟩,
    ⟨489, true, ((mkRat (200033) 1000000))⟩,
    ⟨589, true, ((mkRat (49213) 250000))⟩,
    ⟨689, true, ((mkRat (71563) 500000))⟩,
    ⟨256, true, ((mkRat (104039) 1000000))⟩,
    ⟨356, true, ((mkRat (70063) 500000))⟩,
    ⟨567, true, ((mkRat (591) 5000))⟩,
    ⟨168, true, ((mkRat (92923) 500000))⟩,
    ⟨169, true, ((mkRat (52079) 500000))⟩,
    ⟨578, true, ((mkRat (218733) 1000000))⟩,
    ⟨346, true, ((mkRat (156473) 1000000))⟩,
    ⟨479, true, ((mkRat (43007) 250000))⟩,
    ⟨139, true, ((mkRat (21301) 200000))⟩,
    ⟨268, true, ((mkRat (33743) 125000))⟩,
    ⟨189, true, ((mkRat (225419) 1000000))⟩,
    ⟨18, true, ((mkRat (99217) 200000))⟩,
    ⟨36, true, ((mkRat (381147) 1000000))⟩,
    ⟨457, false, ((mkRat (346447) 500000))⟩,
    ⟨48, true, ((mkRat (218303) 500000))⟩,
    ⟨67, true, ((mkRat (1521) 5000))⟩,
    ⟨69, true, ((mkRat (143237) 500000))⟩,
    ⟨78, true, ((mkRat (404733) 1000000))⟩,
    ⟨89, true, ((mkRat (95713) 250000))⟩,
    ⟨128, true, ((mkRat (54879) 100000))⟩,
    ⟨138, true, ((mkRat (106231) 250000))⟩,
    ⟨245, true, ((mkRat (290039) 1000000))⟩,
    ⟨345, true, ((mkRat (389599) 1000000))⟩,
    ⟨347, true, ((mkRat (89507) 250000))⟩,
    ⟨348, true, ((mkRat (386033) 1000000))⟩,
    ⟨368, true, ((mkRat (338989) 1000000))⟩,
    ⟨459, true, ((mkRat (86659) 250000))⟩,
    ⟨467, true, ((mkRat (206467) 1000000))⟩,
    ⟨468, true, ((mkRat (188613) 1000000))⟩,
    ⟨469, true, ((mkRat (1569) 10000))⟩,
    ⟨236, true, ((mkRat (11389) 62500))⟩,
    ⟨359, true, ((mkRat (61881) 500000))⟩,
    ⟨39, false, ((mkRat (235793) 500000))⟩,
    ⟨149, true, ((mkRat (59687) 500000))⟩,
    ⟨689, true, ((mkRat (146111) 1000000))⟩,
    ⟨578, true, ((mkRat (110871) 500000))⟩,
    ⟨46, false, ((mkRat (395961) 1000000))⟩,
    ⟨15, true, ((mkRat (88661) 500000))⟩,
    ⟨45, true, ((mkRat (8423) 50000))⟩,
    ⟨135, false, ((mkRat (311409) 500000))⟩,
    ⟨345, false, ((mkRat (624553) 1000000))⟩,
    ⟨19, false, ((mkRat (436049) 500000))⟩,
    ⟨46, true, ((mkRat (166997) 1000000))⟩,
    ⟨169, true, ((mkRat (105063) 1000000))⟩,
    ⟨459, false, ((mkRat (109603) 200000))⟩,
    ⟨89, false, ((mkRat (62403) 100000))⟩,
    ⟨368, false, ((mkRat (119981) 200000))⟩,
    ⟨679, true, ((mkRat (104529) 1000000))⟩,
    ⟨16, true, ((mkRat (219133) 1000000))⟩,
    ⟨234, true, ((mkRat (107493) 500000))⟩,
    ⟨18, true, ((mkRat (497979) 1000000))⟩,
    ⟨48, true, ((mkRat (44861) 100000))⟩,
    ⟨78, true, ((mkRat (203871) 500000))⟩,
    ⟨123, true, ((mkRat (11507) 31250))⟩,
    ⟨357, true, ((mkRat (154881) 500000))⟩,
    ⟨367, true, ((mkRat (37549) 125000))⟩,
    ⟨368, true, ((mkRat (170987) 500000))⟩,
    ⟨458, true, ((mkRat (374613) 1000000))⟩,
    ⟨459, true, ((mkRat (175187) 500000))⟩,
    ⟨15, true, ((mkRat (88821) 500000))⟩,
    ⟨28, true, ((mkRat (263961) 500000))⟩,
    ⟨25, true, ((mkRat (5069) 40000))⟩,
    ⟨35, true, ((mkRat (74831) 500000))⟩,
    ⟨45, true, ((mkRat (42571) 250000))⟩,
    ⟨134, true, ((mkRat (42103) 250000))⟩,
    ⟨248, true, ((mkRat (36753) 100000))⟩,
    ⟨569, true, ((mkRat (20827) 200000))⟩,
    ⟨489, true, ((mkRat (106181) 500000))⟩,
    ⟨589, true, ((mkRat (20693) 100000))⟩,
    ⟨689, true, ((mkRat (153131) 1000000))⟩,
    ⟨256, true, ((mkRat (1303) 12500))⟩,
    ⟨356, true, ((mkRat (1419) 10000))⟩,
    ⟨567, true, ((mkRat (378) 3125))⟩,
    ⟨46, true, ((mkRat (168047) 1000000))⟩,
    ⟨168, true, ((mkRat (4813) 25000))⟩,
    ⟨578, true, ((mkRat (230043) 1000000))⟩,
    ⟨346, true, ((mkRat (161511) 1000000))⟩,
    ⟨479, true, ((mkRat (87069) 500000))⟩,
    ⟨139, true, ((mkRat (108513) 1000000))⟩,
    ⟨156, true, ((mkRat (102913) 1000000))⟩,
    ⟨268, true, ((mkRat (138631) 500000))⟩,
    ⟨189, true, ((mkRat (15143) 62500))⟩,
    ⟨18, true, ((mkRat (504653) 1000000))⟩,
    ⟨36, true, ((mkRat (192281) 500000))⟩,
    ⟨457, false, ((mkRat (172727) 250000))⟩,
    ⟨48, true, ((mkRat (22483) 50000))⟩,
    ⟨67, true, ((mkRat (3837) 12500))⟩,
    ⟨69, true, ((mkRat (58027) 200000))⟩,
    ⟨78, true, ((mkRat (416043) 1000000))⟩,
    ⟨89, true, ((mkRat (39293) 100000))⟩,
    ⟨128, true, ((mkRat (281391) 500000))⟩,
    ⟨138, true, ((mkRat (443801) 1000000))⟩,
    ⟨159, true, ((mkRat (312111) 1000000))⟩,
    ⟨245, true, ((mkRat (907) 3125))⟩,
    ⟨345, true, ((mkRat (396411) 1000000))⟩,
    ⟨347, true, ((mkRat (180069) 500000))⟩,
    ⟨348, true, ((mkRat (199181) 500000))⟩,
    ⟨368, true, ((mkRat (174497) 500000))⟩,
    ⟨467, true, ((mkRat (207431) 1000000))⟩,
    ⟨468, true, ((mkRat (48271) 250000))⟩,
    ⟨469, true, ((mkRat (31807) 200000))⟩,
    ⟨235, true, ((mkRat (122349) 1000000))⟩,
    ⟨236, true, ((mkRat (184563) 1000000))⟩,
    ⟨359, true, ((mkRat (123783) 1000000))⟩,
    ⟨39, false, ((mkRat (115377) 250000))⟩,
    ⟨149, true, ((mkRat (4971) 40000))⟩,
    ⟨689, true, ((mkRat (76933) 500000))⟩,
    ⟨46, false, ((mkRat (78033) 200000))⟩,
    ⟨15, true, ((mkRat (44659) 250000))⟩,
    ⟨45, true, ((mkRat (170441) 1000000))⟩,
    ⟨135, false, ((mkRat (309813) 500000))⟩,
    ⟨345, false, ((mkRat (622639) 1000000))⟩,
    ⟨19, false, ((mkRat (217953) 250000))⟩,
    ⟨46, true, ((mkRat (169387) 1000000))⟩,
    ⟨169, true, ((mkRat (10593) 100000))⟩,
    ⟨459, false, ((mkRat (273627) 500000))⟩,
    ⟨89, false, ((mkRat (155923) 250000))⟩,
    ⟨368, false, ((mkRat (599537) 1000000))⟩,
    ⟨679, true, ((mkRat (104837) 1000000))⟩,
    ⟨16, true, ((mkRat (220019) 1000000))⟩,
    ⟨234, true, ((mkRat (21703) 100000))⟩,
    ⟨18, true, ((mkRat (505539) 1000000))⟩,
    ⟨48, true, ((mkRat (455471) 1000000))⟩,
    ⟨123, true, ((mkRat (370563) 1000000))⟩,
    ⟨357, true, ((mkRat (309783) 1000000))⟩,
    ⟨367, true, ((mkRat (3007) 10000))⟩,
    ⟨368, true, ((mkRat (349729) 1000000))⟩,
    ⟨458, true, ((mkRat (94771) 250000))⟩,
    ⟨459, true, ((mkRat (35617) 100000))⟩,
    ⟨15, true, ((mkRat (35773) 200000))⟩,
    ⟨28, true, ((mkRat (264283) 500000))⟩,
    ⟨25, true, ((mkRat (6371) 50000))⟩,
    ⟨35, true, ((mkRat (75231) 500000))⟩,
    ⟨45, true, ((mkRat (171399) 1000000))⟩,
    ⟨134, true, ((mkRat (21807) 125000))⟩,
    ⟨248, true, ((mkRat (94647) 250000))⟩,
    ⟨569, true, ((mkRat (13383) 125000))⟩,
    ⟨489, true, ((mkRat (21903) 100000))⟩,
    ⟨589, true, ((mkRat (21359) 100000))⟩,
    ⟨689, true, ((mkRat (158621) 1000000))⟩,
    ⟨256, true, ((mkRat (104337) 1000000))⟩,
    ⟨356, true, ((mkRat (17907) 125000))⟩,
    ⟨567, true, ((mkRat (122831) 1000000))⟩,
    ⟨46, true, ((mkRat (169987) 1000000))⟩,
    ⟨168, true, ((mkRat (39249) 200000))⟩,
    ⟨258, true, ((mkRat (155299) 500000))⟩,
    ⟨578, true, ((mkRat (118759) 500000))⟩,
    ⟨346, true, ((mkRat (165269) 1000000))⟩,
    ⟨479, true, ((mkRat (43837) 250000))⟩,
    ⟨139, true, ((mkRat (110161) 1000000))⟩,
    ⟨156, true, ((mkRat (103607) 1000000))⟩,
    ⟨268, true, ((mkRat (141651) 500000))⟩,
    ⟨189, true, ((mkRat (251687) 1000000))⟩,
    ⟨18, true, ((mkRat (31829) 62500))⟩,
    ⟨36, true, ((mkRat (193359) 500000))⟩,
    ⟨457, false, ((mkRat (689793) 1000000))⟩,
    ⟨48, true, ((mkRat (456071) 1000000))⟩,
    ⟨67, true, ((mkRat (308831) 1000000))⟩,
    ⟨69, true, ((mkRat (36633) 125000))⟩,
    ⟨78, true, ((mkRat (211759) 500000))⟩,
    ⟨89, true, ((mkRat (39959) 100000))⟩,
    ⟨128, true, ((mkRat (572547) 1000000))⟩,
    ⟨138, true, ((mkRat (7107) 15625))⟩,
    ⟨159, true, ((mkRat (316601) 1000000))⟩,
    ⟨245, true, ((mkRat (290337) 1000000))⟩,
    ⟨345, true, ((mkRat (16061) 40000))⟩,
    ⟨347, true, ((mkRat (90337) 250000))⟩,
    ⟨348, true, ((mkRat (40503) 100000))⟩,
    ⟨368, true, ((mkRat (88621) 250000))⟩,
    ⟨457, true, ((mkRat (211631) 500000))⟩,
    ⟨467, true, ((mkRat (103967) 500000))⟩,
    ⟨468, true, ((mkRat (97709) 500000))⟩,
    ⟨469, true, ((mkRat (160987) 1000000))⟩,
    ⟨235, true, ((mkRat (7663) 62500))⟩,
    ⟨236, true, ((mkRat (2911) 15625))⟩,
    ⟨359, true, ((mkRat (123793) 1000000))⟩,
    ⟨39, false, ((mkRat (7107) 15625))⟩,
    ⟨149, true, ((mkRat (63677) 500000))⟩,
    ⟨689, true, ((mkRat (31727) 200000))⟩,
    ⟨25, true, ((mkRat (31939) 250000))⟩,
    ⟨46, false, ((mkRat (96321) 250000))⟩,
    ⟨15, true, ((mkRat (179421) 1000000))⟩,
    ⟨45, true, ((mkRat (171489) 1000000))⟩,
    ⟨135, false, ((mkRat (617527) 1000000))⟩,
    ⟨345, false, ((mkRat (155361) 250000))⟩,
    ⟨19, false, ((mkRat (108947) 125000))⟩,
    ⟨46, true, ((mkRat (85511) 500000))⟩,
    ⟨169, true, ((mkRat (53207) 500000))⟩,
    ⟨459, false, ((mkRat (273371) 500000))⟩,
    ⟨89, false, ((mkRat (623493) 1000000))⟩,
    ⟨368, false, ((mkRat (149833) 250000))⟩,
    ⟨16, true, ((mkRat (8827) 40000))⟩,
    ⟨234, true, ((mkRat (218409) 1000000))⟩,
    ⟨18, true, ((mkRat (3187) 6250))⟩,
    ⟨28, true, ((mkRat (265677) 500000))⟩,
    ⟨48, true, ((mkRat (5743) 12500))⟩,
    ⟨123, true, ((mkRat (23269) 62500))⟩,
    ⟨368, true, ((mkRat (177249) 500000))⟩,
    ⟨458, true, ((mkRat (190709) 500000))⟩,
    ⟨459, true, ((mkRat (361051) 1000000))⟩,
    ⟨15, true, ((mkRat (22447) 125000))⟩,
    ⟨25, true, ((mkRat (127787) 1000000))⟩,
    ⟨35, true, ((mkRat (30177) 200000))⟩,
    ⟨45, true, ((mkRat (86023) 500000))⟩,
    ⟨134, true, ((mkRat (11127) 62500))⟩,
    ⟨248, true, ((mkRat (96191) 250000))⟩,
    ⟨567, true, ((mkRat (1949) 15625))⟩,
    ⟨569, true, ((mkRat (109599) 1000000))⟩,
    ⟨489, true, ((mkRat (223599) 1000000))⟩,
    ⟨589, true, ((mkRat (10961) 50000))⟩,
    ⟨689, true, ((mkRat (162869) 1000000))⟩,
    ⟨256, true, ((mkRat (104667) 1000000))⟩,
    ⟨356, true, ((mkRat (9017) 62500))⟩,
    ⟨46, true, ((mkRat (171201) 1000000))⟩,
    ⟨167, true, ((mkRat (5677) 31250))⟩,
    ⟨168, true, ((mkRat (39673) 200000))⟩,
    ⟨258, true, ((mkRat (312283) 1000000))⟩,
    ⟨578, true, ((mkRat (243431) 1000000))⟩,
    ⟨346, true, ((mkRat (167547) 1000000))⟩,
    ⟨479, true, ((mkRat (88001) 500000))⟩,
    ⟨139, true, ((mkRat (6957) 62500))⟩,
    ⟨156, true, ((mkRat (52019) 500000))⟩,
    ⟨268, true, ((mkRat (286989) 1000000))⟩,
    ⟨189, true, ((mkRat (257927) 1000000))⟩,
    ⟨18, true, ((mkRat (12801) 25000))⟩,
    ⟨36, true, ((mkRat (388157) 1000000))⟩,
    ⟨457, false, ((mkRat (344573) 500000))⟩,
    ⟨48, true, ((mkRat (459619) 1000000))⟩,
    ⟨67, true, ((mkRat (19421) 62500))⟩,
    ⟨69, true, ((mkRat (295599) 1000000))⟩,
    ⟨78, true, ((mkRat (429431) 1000000))⟩,
    ⟨89, true, ((mkRat (20261) 50000))⟩,
    ⟨128, true, ((mkRat (289177) 500000))⟩,
    ⟨138, true, ((mkRat (462239) 1000000))⟩,
    ⟨159, true, ((mkRat (320051) 1000000))⟩,
    ⟨245, true, ((mkRat (290667) 1000000))⟩,
    ⟨345, true, ((mkRat (404819) 1000000))⟩,
    ⟨347, true, ((mkRat (181001) 500000))⟩,
    ⟨348, true, ((mkRat (409599) 1000000))⟩,
    ⟨368, true, ((mkRat (89683) 250000))⟩,
    ⟨457, true, ((mkRat (42567) 100000))⟩,
    ⟨467, true, ((mkRat (41651) 200000))⟩,
    ⟨468, true, ((mkRat (196961) 1000000))⟩,
    ⟨469, true, ((mkRat (162227) 1000000))⟩,
    ⟨235, true, ((mkRat (61401) 500000))⟩,
    ⟨236, true, ((mkRat (187727) 1000000))⟩,
    ⟨359, true, ((mkRat (30957) 250000))⟩,
    ⟨39, false, ((mkRat (224609) 500000))⟩,
    ⟨149, true, ((mkRat (16171) 125000))⟩,
    ⟨25, true, ((mkRat (127983) 1000000))⟩,
    ⟨46, false, ((mkRat (381509) 1000000))⟩,
    ⟨15, true, ((mkRat (44973) 250000))⟩,
    ⟨45, true, ((mkRat (172073) 1000000))⟩,
    ⟨345, false, ((mkRat (124129) 200000))⟩,
    ⟨19, false, ((mkRat (217853) 250000))⟩,
    ⟨46, true, ((mkRat (17203) 100000))⟩,
    ⟨169, true, ((mkRat (10669) 100000))⟩,
    ⟨459, false, ((mkRat (273179) 500000))⟩,
    ⟨89, false, ((mkRat (311691) 500000))⟩,
    ⟨368, false, ((mkRat (599211) 1000000))⟩,
    ⟨679, true, ((mkRat (105109) 1000000))⟩,
    ⟨16, true, ((mkRat (221101) 1000000))⟩,
    ⟨234, true, ((mkRat (43887) 200000))⟩,
    ⟨17, true, ((mkRat (713501) 1000000))⟩,
    ⟨18, true, ((mkRat (256233) 500000))⟩,
    ⟨28, true, ((mkRat (266633) 500000))⟩,
    ⟨38, true, ((mkRat (348641) 500000))⟩,
    ⟨48, true, ((mkRat (461991) 1000000))⟩,
    ⟨123, true, ((mkRat (373727) 1000000))⟩,
    ⟨367, true, ((mkRat (75243) 250000))⟩,
    ⟨458, true, ((mkRat (382961) 1000000))⟩,
    ⟨459, true, ((mkRat (182413) 500000))⟩,
    ⟨15, true, ((mkRat (44997) 250000))⟩,
    ⟨25, true, ((mkRat (15999) 125000))⟩,
    ⟨35, true, ((mkRat (1889) 12500))⟩,
    ⟨45, true, ((mkRat (172457) 1000000))⟩,
    ⟨134, true, ((mkRat (180451) 1000000))⟩,
    ⟨39, true, ((mkRat (3117) 15625))⟩,
    ⟨248, true, ((mkRat (389003) 1000000))⟩,
    ⟨46, true, ((mkRat (172133) 1000000))⟩,
    ⟨567, true, ((mkRat (126513) 1000000))⟩,
    ⟨569, true, ((mkRat (111603) 1000000))⟩,
    ⟨178, true, ((mkRat (22279) 200000))⟩,
    ⟨489, true, ((mkRat (227567) 1000000))⟩,
    ⟨589, true, ((mkRat (223693) 1000000))⟩,
    ⟨689, true, ((mkRat (83157) 500000))⟩,
    ⟨256, true, ((mkRat (26231) 250000))⟩,
    ⟨356, true, ((mkRat (29057) 200000))⟩,
    ⟨167, true, ((mkRat (36393) 200000))⟩,
    ⟨168, true, ((mkRat (40021) 200000))⟩,
    ⟨258, true, ((mkRat (78639) 250000))⟩,
    ⟨578, true, ((mkRat (247743) 1000000))⟩,
    ⟨346, true, ((mkRat (16943) 100000))⟩,
    ⟨479, true, ((mkRat (176451) 1000000))⟩,
    ⟨139, true, ((mkRat (111997) 1000000))⟩,
    ⟨156, true, ((mkRat (2609) 25000))⟩,
    ⟨267, true, ((mkRat (149507) 500000))⟩,
    ⟨268, true, ((mkRat (145097) 500000))⟩,
    ⟨189, true, ((mkRat (10523) 40000))⟩,
    ⟨18, true, ((mkRat (257103) 500000))⟩,
    ⟨26, true, ((mkRat (81479) 250000))⟩,
    ⟨36, true, ((mkRat (77881) 200000))⟩,
    ⟨38, true, ((mkRat (174427) 250000))⟩,
    ⟨457, false, ((mkRat (137747) 200000))⟩,
    ⟨48, true, ((mkRat (231047) 500000))⟩,
    ⟨67, true, ((mkRat (312513) 1000000))⟩,
    ⟨69, true, ((mkRat (297603) 1000000))⟩,
    ⟨78, true, ((mkRat (433743) 1000000))⟩,
    ⟨89, true, ((mkRat (409693) 1000000))⟩,
    ⟨127, true, ((mkRat (573979) 1000000))⟩,
    ⟨128, true, ((mkRat (583299) 1000000))⟩,
    ⟨138, true, ((mkRat (58509) 125000))⟩,
    ⟨159, true, ((mkRat (322653) 1000000))⟩,
    ⟨245, true, ((mkRat (72731) 250000))⟩,
    ⟨345, true, ((mkRat (81543) 200000))⟩,
    ⟨347, true, ((mkRat (362451) 1000000))⟩,
    ⟨348, true, ((mkRat (413567) 1000000))⟩,
    ⟨457, true, ((mkRat (53471) 125000))⟩,
    ⟨467, true, ((mkRat (52117) 250000))⟩,
    ⟨468, true, ((mkRat (198203) 1000000))⟩,
    ⟨469, true, ((mkRat (81527) 500000))⟩,
    ⟨235, true, ((mkRat (1537) 12500))⟩,
    ⟨236, true, ((mkRat (188873) 1000000))⟩,
    ⟨359, true, ((mkRat (123979) 1000000))⟩,
    ⟨369, true, ((mkRat (102903) 1000000))⟩,
    ⟨39, false, ((mkRat (88949) 200000))⟩,
    ⟨149, true, ((mkRat (26163) 200000))⟩,
    ⟨25, true, ((mkRat (128127) 1000000))⟩,
    ⟨46, false, ((mkRat (189339) 500000))⟩,
    ⟨15, true, ((mkRat (180247) 1000000))⟩,
    ⟨45, true, ((mkRat (172473) 1000000))⟩,
    ⟨345, false, ((mkRat (619987) 1000000))⟩,
    ⟨19, false, ((mkRat (435657) 500000))⟩,
    ⟨46, true, ((mkRat (43211) 250000))⟩,
    ⟨39, true, ((mkRat (24943) 125000))⟩,
    ⟨169, true, ((mkRat (26729) 250000))⟩,
    ⟨459, false, ((mkRat (546037) 1000000))⟩,
    ⟨89, false, ((mkRat (311627) 500000))⟩,
    ⟨368, false, ((mkRat (299567) 500000))⟩,
    ⟨679, true, ((mkRat (52587) 500000))⟩,
    ⟨16, true, ((mkRat (110707) 500000))⟩,
    ⟨234, true, ((mkRat (110137) 500000))⟩,
    ⟨17, true, ((mkRat (178973) 250000))⟩,
    ⟨28, true, ((mkRat (535683) 1000000))⟩,
    ⟨37, true, ((mkRat (48193) 125000))⟩,
    ⟨38, true, ((mkRat (702237) 1000000))⟩,
    ⟨48, true, ((mkRat (464047) 1000000))⟩,
    ⟨123, true, ((mkRat (374873) 1000000))⟩,
    ⟨367, true, ((mkRat (301077) 1000000))⟩,
    ⟨368, true, ((mkRat (362217) 1000000))⟩,
    ⟨458, true, ((mkRat (384203) 1000000))⟩,
    ⟨459, true, ((mkRat (367657) 1000000))⟩,
    ⟨27, true, ((mkRat (335007) 1000000))⟩,
    ⟨25, true, ((mkRat (64097) 500000))⟩,
    ⟨35, true, ((mkRat (151369) 1000000))⟩,
    ⟨45, true, ((mkRat (108) 625))⟩,
    ⟨134, true, ((mkRat (91181) 500000))⟩,
    ⟨147, true, ((mkRat (93089) 1000000))⟩,
    ⟨39, true, ((mkRat (50033) 250000))⟩,
    ⟨248, true, ((mkRat (98157) 250000))⟩,
    ⟨46, true, ((mkRat (172933) 1000000))⟩,
    ⟨567, true, ((mkRat (31987) 250000))⟩,
    ⟨569, true, ((mkRat (113133) 1000000))⟩,
    ⟨178, true, ((mkRat (112089) 1000000))⟩,
    ⟨489, true, ((mkRat (230791) 1000000))⟩,
    ⟨589, true, ((mkRat (28383) 125000))⟩,
    ⟨689, true, ((mkRat (2641) 15625))⟩,
    ⟨256, true, ((mkRat (10523) 100000))⟩,
    ⟨356, true, ((mkRat (146399) 1000000))⟩,
    ⟨167, true, ((mkRat (7289) 40000))⟩,
    ⟨168, true, ((mkRat (201779) 1000000))⟩,
    ⟨258, true, ((mkRat (79279) 250000))⟩,
    ⟨578, true, ((mkRat (50237) 200000))⟩,
    ⟨346, true, ((mkRat (17099) 100000))⟩,
    ⟨479, true, ((mkRat (4421) 25000))⟩,
    ⟨139, true, ((mkRat (112579) 1000000))⟩,
    ⟨267, true, ((mkRat (149883) 500000))⟩,
    ⟨268, true, ((mkRat (292829) 1000000))⟩,
    ⟨189, true, ((mkRat (133619) 500000))⟩,
    ⟨18, true, ((mkRat (516193) 1000000))⟩,
    ⟨26, true, ((mkRat (40803) 125000))⟩,
    ⟨36, true, ((mkRat (24423) 62500))⟩,
    ⟨38, true, ((mkRat (28113) 40000))⟩,
    ⟨457, false, ((mkRat (86049) 125000))⟩,
    ⟨48, true, ((mkRat (58017) 125000))⟩,
    ⟨67, true, ((mkRat (78487) 250000))⟩,
    ⟨69, true, ((mkRat (299133) 1000000))⟩,
    ⟨78, true, ((mkRat (87437) 200000))⟩,
    ⟨89, true, ((mkRat (51633) 125000))⟩,
    ⟨127, true, ((mkRat (574991) 1000000))⟩,
    ⟨128, true, ((mkRat (73451) 125000))⟩,
    ⟨138, true, ((mkRat (472817) 1000000))⟩,
    ⟨245, true, ((mkRat (29123) 100000))⟩,
    ⟨345, true, ((mkRat (410389) 1000000))⟩,
    ⟨347, true, ((mkRat (9071) 25000))⟩,
    ⟨348, true, ((mkRat (416791) 1000000))⟩,
    ⟨457, true, ((mkRat (53677) 125000))⟩,
    ⟨467, true, ((mkRat (2087) 10000))⟩,
    ⟨468, true, ((mkRat (199207) 1000000))⟩,
    ⟨469, true, ((mkRat (163669) 1000000))⟩,
    ⟨236, true, ((mkRat (18977) 100000))⟩,
    ⟨359, true, ((mkRat (621) 5000))⟩,
    ⟨369, true, ((mkRat (102963) 1000000))⟩,
    ⟨39, false, ((mkRat (220687) 500000))⟩,
    ⟨149, true, ((mkRat (3299) 25000))⟩,
    ⟨25, true, ((mkRat (32077) 250000))⟩,
    ⟨46, false, ((mkRat (376533) 1000000))⟩,
    ⟨15, true, ((mkRat (180581) 1000000))⟩,
    ⟨45, true, ((mkRat (172813) 1000000))⟩,
    ⟨345, false, ((mkRat (61943) 100000))⟩,
    ⟨19, false, ((mkRat (871231) 1000000))⟩,
    ⟨46, true, ((mkRat (21691) 125000))⟩,
    ⟨39, true, ((mkRat (12513) 62500))⟩,
    ⟨169, true, ((mkRat (107133) 1000000))⟩,
    ⟨459, false, ((mkRat (68221) 125000))⟩,
    ⟨89, false, ((mkRat (623117) 1000000))⟩,
    ⟨368, false, ((mkRat (599067) 1000000))⟩,
    ⟨16, true, ((mkRat (55419) 250000))⟩,
    ⟨234, true, ((mkRat (220949) 1000000))⟩,
    ⟨18, true, ((mkRat (103291) 200000))⟩,
    ⟨28, true, ((mkRat (67303) 125000))⟩,
    ⟨37, true, ((mkRat (12069) 31250))⟩,
    ⟨38, true, ((mkRat (22071) 31250))⟩,
    ⟨47, true, ((mkRat (43511) 62500))⟩,
    ⟨48, true, ((mkRat (93147) 200000))⟩,
    ⟨123, true, ((mkRat (37577) 100000))⟩,
    ⟨368, true, ((mkRat (364987) 1000000))⟩,
    ⟨458, true, ((mkRat (385207) 1000000))⟩,
    ⟨459, true, ((mkRat (184901) 500000))⟩,
    ⟨15, true, ((mkRat (180659) 1000000))⟩,
    ⟨27, true, ((mkRat (13427) 40000))⟩,
    ⟨25, true, ((mkRat (64217) 500000))⟩,
    ⟨35, true, ((mkRat (75813) 500000))⟩,
    ⟨45, true, ((mkRat (17309) 100000))⟩,
    ⟨134, true, ((mkRat (183913) 1000000))⟩,
    ⟨147, true, ((mkRat (46703) 500000))⟩,
    ⟨39, true, ((mkRat (12541) 62500))⟩,
    ⟨248, true, ((mkRat (395577) 1000000))⟩,
    ⟨46, true, ((mkRat (43401) 250000))⟩,
    ⟨567, true, ((mkRat (2017) 15625))⟩,
    ⟨569, true, ((mkRat (114307) 1000000))⟩,
    ⟨489, true, ((mkRat (14579) 62500))⟩,
    ⟨589, true, ((mkRat (14357) 62500))⟩,
    ⟨689, true, ((mkRat (10697) 62500))⟩,
    ⟨256, true, ((mkRat (52789) 500000))⟩,
    ⟨356, true, ((mkRat (29469) 200000))⟩,
    ⟨168, true, ((mkRat (101573) 500000))⟩,
    ⟨568, true, ((mkRat (93639) 1000000))⟩,
    ⟨578, true, ((mkRat (254119) 1000000))⟩,
    ⟨346, true, ((mkRat (43059) 250000))⟩,
    ⟨479, true, ((mkRat (177371) 1000000))⟩,
    ⟨139, true, ((mkRat (113087) 1000000))⟩,
    ⟨156, true, ((mkRat (52439) 500000))⟩,
    ⟨189, true, ((mkRat (270467) 1000000))⟩,
    ⟨18, true, ((mkRat (258911) 500000))⟩,
    ⟨26, true, ((mkRat (81753) 250000))⟩,
    ⟨36, true, ((mkRat (391971) 1000000))⟩,
    ⟨38, true, ((mkRat (4417) 6250))⟩,
    ⟨47, true, ((mkRat (174063) 250000))⟩,
    ⟨48, true, ((mkRat (465811) 1000000))⟩,
    ⟨67, true, ((mkRat (19693) 62500))⟩,
    ⟨69, true, ((mkRat (300307) 1000000))⟩,
    ⟨78, true, ((mkRat (440119) 1000000))⟩,
    ⟨89, true, ((mkRat (12991) 31250))⟩,
    ⟨138, true, ((mkRat (238277) 500000))⟩,
    ⟨159, true, ((mkRat (163159) 500000))⟩,
    ⟨245, true, ((mkRat (145789) 500000))⟩,
    ⟨345, true, ((mkRat (412581) 1000000))⟩,
    ⟨347, true, ((mkRat (363371) 1000000))⟩,
    ⟨348, true, ((mkRat (6551) 15625))⟩,
    ⟨467, true, ((mkRat (41863) 200000))⟩,
    ⟨468, true, ((mkRat (49999) 250000))⟩,
    ⟨469, true, ((mkRat (41041) 250000))⟩,
    ⟨235, true, ((mkRat (7699) 62500))⟩,
    ⟨236, true, ((mkRat (47617) 250000))⟩,
    ⟨359, true, ((mkRat (12439) 100000))⟩,
    ⟨369, true, ((mkRat (25753) 250000))⟩,
    ⟨39, false, ((mkRat (219363) 500000))⟩,
    ⟨46, false, ((mkRat (23429) 62500))⟩,
    ⟨15, true, ((mkRat (2826) 15625))⟩,
    ⟨45, true, ((mkRat (173101) 1000000))⟩,
    ⟨345, false, ((mkRat (618979) 1000000))⟩,
    ⟨46, true, ((mkRat (87041) 500000))⟩,
    ⟨39, true, ((mkRat (100357) 500000))⟩,
    ⟨459, false, ((mkRat (10911) 20000))⟩,
    ⟨89, false, ((mkRat (623003) 1000000))⟩,
    ⟨16, true, ((mkRat (55473) 250000))⟩,
    ⟨37, true, ((mkRat (193357) 500000))⟩,
    ⟨38, true, ((mkRat (354713) 500000))⟩,
    ⟨47, true, ((mkRat (139697) 200000))⟩,
    ⟨48, true, ((mkRat (233539) 500000))⟩,
    ⟨123, true, ((mkRat (94117) 250000))⟩,
    ⟨458, true, ((mkRat (77327) 200000))⟩,
    ⟨459, true, ((mkRat (371471) 1000000))⟩,
    ⟨27, true, ((mkRat (168123) 500000))⟩,
    ⟨25, true, ((mkRat (128639) 1000000))⟩,
    ⟨35, true, ((mkRat (30367) 200000))⟩,
    ⟨45, true, ((mkRat (86661) 500000))⟩,
    ⟨134, true, ((mkRat (185133) 1000000))⟩,
    ⟨39, true, ((mkRat (100533) 500000))⟩,
    ⟨46, true, ((mkRat (2721) 15625))⟩,
    ⟨567, true, ((mkRat (130099) 1000000))⟩,
    ⟨569, true, ((mkRat (11523) 100000))⟩,
    ⟨489, true, ((mkRat (235233) 1000000))⟩,
    ⟨589, true, ((mkRat (4639) 20000))⟩,
    ⟨689, true, ((mkRat (17289) 100000))⟩,
    ⟨356, true, ((mkRat (148099) 1000000))⟩,
    ⟨258, true, ((mkRat (3211) 10000))⟩,
    ⟨568, true, ((mkRat (47097) 500000))⟩,
    ⟨479, true, ((mkRat (2223) 12500))⟩,
    ⟨189, true, ((mkRat (34129) 125000))⟩,
    ⟨28, true, ((mkRat (542739) 1000000))⟩,
    ⟨36, true, ((mkRat (196467) 500000))⟩,
    ⟨38, true, ((mkRat (354889) 500000))⟩,
    ⟨47, true, ((mkRat (698547) 1000000))⟩,
    ⟨48, true, ((mkRat (23357) 50000))⟩,
    ⟨67, true, ((mkRat (316099) 1000000))⟩,
    ⟨347, true, ((mkRat (1137) 3125))⟩,
    ⟨348, true, ((mkRat (421233) 1000000))⟩,
    ⟨358, true, ((mkRat (22467) 50000))⟩,
    ⟨368, true, ((mkRat (184451) 500000))⟩,
    ⟨458, true, ((mkRat (38719) 100000))⟩,
    ⟨459, true, ((mkRat (186197) 500000))⟩,
    ⟨468, true, ((mkRat (200627) 1000000))⟩]
theorem bittt_node_rpmpmmpmpmmmmpStage0Records_eq : bittt_node_rpmpmmpmpmmmmpStage0Records = bittt_node_rpmpmmpmpmmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmmmpStage0Area0_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area1_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area2_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area3_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area4_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area5_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area6_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area7_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area8_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area9_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area10_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area11_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area12_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area13_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area14_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area15_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area16_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area17_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area18_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area19_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area20_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area21_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area22_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area23_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area24_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area25_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area26_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area27_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area28_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area29_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area30_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area31_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area32_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area33_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area34_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area35_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area36_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area37_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area38_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area39_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area40_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area41_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area42_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area43_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area44_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area45_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area46_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area47_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area48_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area49_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (588,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area50_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (600,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area51_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (612,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area52_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (624,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area53_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (636,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area54_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (648,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area55_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (660,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area56_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (672,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area57_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records (684,7) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Area_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.area.check .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 12), (672, 12), (684, 7)] bittt_node_rpmpmmpmpmmmmpStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmpStage0Area0_checked, bittt_node_rpmpmmpmpmmmmpStage0Area1_checked, bittt_node_rpmpmmpmpmmmmpStage0Area2_checked, bittt_node_rpmpmmpmpmmmmpStage0Area3_checked, bittt_node_rpmpmmpmpmmmmpStage0Area4_checked, bittt_node_rpmpmmpmpmmmmpStage0Area5_checked, bittt_node_rpmpmmpmpmmmmpStage0Area6_checked, bittt_node_rpmpmmpmpmmmmpStage0Area7_checked, bittt_node_rpmpmmpmpmmmmpStage0Area8_checked, bittt_node_rpmpmmpmpmmmmpStage0Area9_checked, bittt_node_rpmpmmpmpmmmmpStage0Area10_checked, bittt_node_rpmpmmpmpmmmmpStage0Area11_checked, bittt_node_rpmpmmpmpmmmmpStage0Area12_checked, bittt_node_rpmpmmpmpmmmmpStage0Area13_checked, bittt_node_rpmpmmpmpmmmmpStage0Area14_checked, bittt_node_rpmpmmpmpmmmmpStage0Area15_checked, bittt_node_rpmpmmpmpmmmmpStage0Area16_checked, bittt_node_rpmpmmpmpmmmmpStage0Area17_checked, bittt_node_rpmpmmpmpmmmmpStage0Area18_checked, bittt_node_rpmpmmpmpmmmmpStage0Area19_checked, bittt_node_rpmpmmpmpmmmmpStage0Area20_checked, bittt_node_rpmpmmpmpmmmmpStage0Area21_checked, bittt_node_rpmpmmpmpmmmmpStage0Area22_checked, bittt_node_rpmpmmpmpmmmmpStage0Area23_checked, bittt_node_rpmpmmpmpmmmmpStage0Area24_checked, bittt_node_rpmpmmpmpmmmmpStage0Area25_checked, bittt_node_rpmpmmpmpmmmmpStage0Area26_checked, bittt_node_rpmpmmpmpmmmmpStage0Area27_checked, bittt_node_rpmpmmpmpmmmmpStage0Area28_checked, bittt_node_rpmpmmpmpmmmmpStage0Area29_checked, bittt_node_rpmpmmpmpmmmmpStage0Area30_checked, bittt_node_rpmpmmpmpmmmmpStage0Area31_checked, bittt_node_rpmpmmpmpmmmmpStage0Area32_checked, bittt_node_rpmpmmpmpmmmmpStage0Area33_checked, bittt_node_rpmpmmpmpmmmmpStage0Area34_checked, bittt_node_rpmpmmpmpmmmmpStage0Area35_checked, bittt_node_rpmpmmpmpmmmmpStage0Area36_checked, bittt_node_rpmpmmpmpmmmmpStage0Area37_checked, bittt_node_rpmpmmpmpmmmmpStage0Area38_checked, bittt_node_rpmpmmpmpmmmmpStage0Area39_checked, bittt_node_rpmpmmpmpmmmmpStage0Area40_checked, bittt_node_rpmpmmpmpmmmmpStage0Area41_checked, bittt_node_rpmpmmpmpmmmmpStage0Area42_checked, bittt_node_rpmpmmpmpmmmmpStage0Area43_checked, bittt_node_rpmpmmpmpmmmmpStage0Area44_checked, bittt_node_rpmpmmpmpmmmmpStage0Area45_checked, bittt_node_rpmpmmpmpmmmmpStage0Area46_checked, bittt_node_rpmpmmpmpmmmmpStage0Area47_checked, bittt_node_rpmpmmpmpmmmmpStage0Area48_checked, bittt_node_rpmpmmpmpmmmmpStage0Area49_checked, bittt_node_rpmpmmpmpmmmmpStage0Area50_checked, bittt_node_rpmpmmpmpmmmmpStage0Area51_checked, bittt_node_rpmpmmpmpmmmmpStage0Area52_checked, bittt_node_rpmpmmpmpmmmmpStage0Area53_checked, bittt_node_rpmpmmpmpmmmmpStage0Area54_checked, bittt_node_rpmpmmpmpmmmmpStage0Area55_checked, bittt_node_rpmpmmpmpmmmmpStage0Area56_checked, bittt_node_rpmpmmpmpmmmmpStage0Area57_checked]

theorem bittt_node_rpmpmmpmpmmmmpStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors (24,5)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Factors_checked : bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmpStage0Factors0_checked, bittt_node_rpmpmmpmpmmmmpStage0Factors1_checked, bittt_node_rpmpmmpmpmmmmpStage0Factors2_checked, bittt_node_rpmpmmpmpmmmmpStage0Factors3_checked]

def bittt_node_rpmpmmpmpmmmmpStage0CutData1 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmmmmpStage0CutBox1 : Box := [((mkRat (78671) 100000), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (201649) 1000000), (mkRat (530291) 1000000)), ((mkRat (48059) 250000), (mkRat (516551) 1000000)), ((mkRat (241381) 1000000), (mkRat (71833) 125000)), ((mkRat (13391) 31250), (mkRat (376053) 500000)), ((mkRat (148871) 200000), 1), ((mkRat (61571) 125000), (mkRat (11027) 12500)), ((mkRat (565189) 1000000), (mkRat (441077) 500000)), ((mkRat (38117) 50000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (715851) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0CutData1 = some bittt_node_rpmpmmpmpmmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0CutData2 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmmmmpStage0CutBox2 : Box := [((mkRat (78671) 100000), 1), ((mkRat (347) 500), 1), ((mkRat (50769) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (201649) 1000000), (mkRat (530291) 1000000)), ((mkRat (48059) 250000), (mkRat (254279) 500000)), ((mkRat (241381) 1000000), (mkRat (71833) 125000)), ((mkRat (13391) 31250), (mkRat (376053) 500000)), ((mkRat (148871) 200000), 1), ((mkRat (125671) 250000), (mkRat (22049) 25000)), ((mkRat (565189) 1000000), (mkRat (176173) 200000)), ((mkRat (38117) 50000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (715851) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0CutBox1 bittt_node_rpmpmmpmpmmmmpStage0CutData2 = some bittt_node_rpmpmmpmpmmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0CutData3 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpmmmmpStage0CutBox3 : Box := [((mkRat (78671) 100000), 1), ((mkRat (347) 500), 1), ((mkRat (50769) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (201649) 1000000), (mkRat (530291) 1000000)), ((mkRat (48059) 250000), (mkRat (254279) 500000)), ((mkRat (241381) 1000000), (mkRat (71833) 125000)), ((mkRat (13391) 31250), (mkRat (372677) 500000)), ((mkRat (148871) 200000), 1), ((mkRat (125671) 250000), (mkRat (22049) 25000)), ((mkRat (114467) 200000), (mkRat (176173) 200000)), ((mkRat (38117) 50000), 1), ((mkRat (90393) 125000), (mkRat (440417) 500000)), ((mkRat (161059) 500000), (mkRat (70143) 100000))]
theorem bittt_node_rpmpmmpmpmmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0CutBox2 bittt_node_rpmpmmpmpmmmmpStage0CutData3 = some bittt_node_rpmpmmpmpmmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0CutData4 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpmmmmpStage0CutBox4 : Box := [((mkRat (787889) 1000000), 1), ((mkRat (347) 500), 1), ((mkRat (50769) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (204241) 1000000), (mkRat (530291) 1000000)), ((mkRat (38873) 200000), (mkRat (254279) 500000)), ((mkRat (15149) 62500), (mkRat (71833) 125000)), ((mkRat (13391) 31250), (mkRat (372677) 500000)), ((mkRat (148871) 200000), 1), ((mkRat (125671) 250000), (mkRat (22049) 25000)), ((mkRat (114467) 200000), (mkRat (176173) 200000)), ((mkRat (38117) 50000), 1), ((mkRat (180989) 250000), (mkRat (440417) 500000)), ((mkRat (161059) 500000), (mkRat (70143) 100000))]
theorem bittt_node_rpmpmmpmpmmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0CutBox3 bittt_node_rpmpmmpmpmmmmpStage0CutData4 = some bittt_node_rpmpmmpmpmmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0CutData5 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmpmmmmpStage0CutBox5 : Box := [((mkRat (787889) 1000000), 1), ((mkRat (347) 500), 1), ((mkRat (50769) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (204241) 1000000), (mkRat (48757) 100000)), ((mkRat (38873) 200000), (mkRat (100483) 200000)), ((mkRat (15149) 62500), (mkRat (546051) 1000000)), ((mkRat (437941) 1000000), (mkRat (372677) 500000)), ((mkRat (148871) 200000), 1), ((mkRat (125671) 250000), (mkRat (22049) 25000)), ((mkRat (114467) 200000), (mkRat (176173) 200000)), ((mkRat (38117) 50000), 1), ((mkRat (180989) 250000), (mkRat (440417) 500000)), ((mkRat (161059) 500000), (mkRat (345021) 500000))]
theorem bittt_node_rpmpmmpmpmmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0CutBox4 bittt_node_rpmpmmpmpmmmmpStage0CutData5 = some bittt_node_rpmpmmpmpmmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0CutData6 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmpmmmmpStage0CutBox6 : Box := [((mkRat (787889) 1000000), (mkRat (249529) 250000)), ((mkRat (347) 500), 1), ((mkRat (50769) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (396743) 1000000)), ((mkRat (204241) 1000000), (mkRat (48757) 100000)), ((mkRat (38873) 200000), (mkRat (100483) 200000)), ((mkRat (15149) 62500), (mkRat (546051) 1000000)), ((mkRat (437941) 1000000), (mkRat (372677) 500000)), ((mkRat (46581) 62500), 1), ((mkRat (125671) 250000), (mkRat (22049) 25000)), ((mkRat (114467) 200000), (mkRat (440417) 500000)), ((mkRat (767891) 1000000), 1), ((mkRat (180989) 250000), (mkRat (440417) 500000)), ((mkRat (161059) 500000), (mkRat (345021) 500000))]
theorem bittt_node_rpmpmmpmpmmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0CutBox5 bittt_node_rpmpmmpmpmmmmpStage0CutData6 = some bittt_node_rpmpmmpmpmmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0CutData7 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmpmmmmpStage0CutBox7 : Box := [((mkRat (787889) 1000000), (mkRat (249529) 250000)), ((mkRat (347) 500), 1), ((mkRat (50769) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (396743) 1000000)), ((mkRat (41047) 200000), (mkRat (48757) 100000)), ((mkRat (48917) 250000), (mkRat (100483) 200000)), ((mkRat (243599) 1000000), (mkRat (546051) 1000000)), ((mkRat (437941) 1000000), (mkRat (11646) 15625)), ((mkRat (46581) 62500), 1), ((mkRat (125671) 250000), (mkRat (22049) 25000)), ((mkRat (286801) 500000), (mkRat (440417) 500000)), ((mkRat (767891) 1000000), 1), ((mkRat (180989) 250000), (mkRat (440417) 500000)), ((mkRat (161059) 500000), (mkRat (345021) 500000))]
theorem bittt_node_rpmpmmpmpmmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0CutBox6 bittt_node_rpmpmmpmpmmmmpStage0CutData7 = some bittt_node_rpmpmmpmpmmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0CutData8 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpmpmmmmpStage0CutBox8 : Box := [((mkRat (787889) 1000000), (mkRat (249529) 250000)), ((mkRat (347) 500), 1), ((mkRat (50769) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (396743) 1000000)), ((mkRat (41047) 200000), (mkRat (243697) 500000)), ((mkRat (48917) 250000), (mkRat (124727) 250000)), ((mkRat (243599) 1000000), (mkRat (544789) 1000000)), ((mkRat (54819) 125000), (mkRat (11646) 15625)), ((mkRat (46581) 62500), 1), ((mkRat (125671) 250000), (mkRat (22049) 25000)), ((mkRat (286801) 500000), (mkRat (440417) 500000)), ((mkRat (767891) 1000000), 1), ((mkRat (180989) 250000), (mkRat (440417) 500000)), ((mkRat (161059) 500000), (mkRat (690031) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0CutBox7 bittt_node_rpmpmmpmpmmmmpStage0CutData8 = some bittt_node_rpmpmmpmpmmmmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0CutData9 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpmpmmmmpStage0CutBox9 : Box := [((mkRat (787889) 1000000), (mkRat (249529) 250000)), ((mkRat (347) 500), (mkRat (249529) 250000)), ((mkRat (102369) 1000000), (mkRat (91249) 226750)), ((mkRat (3727) 40000), (mkRat (396743) 1000000)), ((mkRat (41047) 200000), (mkRat (243697) 500000)), ((mkRat (48917) 250000), (mkRat (124727) 250000)), ((mkRat (243599) 1000000), (mkRat (544789) 1000000)), ((mkRat (54819) 125000), (mkRat (11646) 15625)), ((mkRat (46581) 62500), 1), ((mkRat (125671) 250000), (mkRat (22049) 25000)), ((mkRat (286801) 500000), (mkRat (880707) 1000000)), ((mkRat (38401) 50000), 1), ((mkRat (180989) 250000), (mkRat (440417) 500000)), ((mkRat (161059) 500000), (mkRat (690031) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0CutBox8 bittt_node_rpmpmmpmpmmmmpStage0CutData9 = some bittt_node_rpmpmmpmpmmmmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0CutData10 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpmpmmmmpStage0CutBox10 : Box := [((mkRat (787889) 1000000), (mkRat (99801) 100000)), ((mkRat (347) 500), (mkRat (249529) 250000)), ((mkRat (102369) 1000000), (mkRat (91249) 226750)), ((mkRat (3727) 40000), (mkRat (396743) 1000000)), ((mkRat (41047) 200000), (mkRat (243697) 500000)), ((mkRat (48917) 250000), (mkRat (124727) 250000)), ((mkRat (243599) 1000000), (mkRat (544789) 1000000)), ((mkRat (54819) 125000), (mkRat (372623) 500000)), ((mkRat (46581) 62500), 1), ((mkRat (503593) 1000000), (mkRat (88191) 100000)), ((mkRat (114911) 200000), (mkRat (880707) 1000000)), ((mkRat (38401) 50000), 1), ((mkRat (180989) 250000), (mkRat (440417) 500000)), ((mkRat (161059) 500000), (mkRat (690031) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0CutBox9 bittt_node_rpmpmmpmpmmmmpStage0CutData10 = some bittt_node_rpmpmmpmpmmmmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0CutData11 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpmpmmmmpStage0CutBox11 : Box := [((mkRat (788009) 1000000), (mkRat (99801) 100000)), ((mkRat (347) 500), (mkRat (249529) 250000)), ((mkRat (102369) 1000000), (mkRat (91249) 226750)), ((mkRat (3727) 40000), (mkRat (396743) 1000000)), ((mkRat (41047) 200000), (mkRat (243697) 500000)), ((mkRat (98177) 500000), (mkRat (124727) 250000)), ((mkRat (244291) 1000000), (mkRat (544789) 1000000)), ((mkRat (54819) 125000), (mkRat (372623) 500000)), ((mkRat (46581) 62500), 1), ((mkRat (503593) 1000000), (mkRat (88191) 100000)), ((mkRat (114911) 200000), (mkRat (880707) 1000000)), ((mkRat (38401) 50000), 1), ((mkRat (180989) 250000), (mkRat (8807) 10000)), ((mkRat (64603) 200000), (mkRat (690031) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmpStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0CutBox10 bittt_node_rpmpmmpmpmmmmpStage0CutData11 = some bittt_node_rpmpmmpmpmmmmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0CutData12 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpmpmmmmpStage0CutBox12 : Box := [((mkRat (788009) 1000000), (mkRat (99801) 100000)), ((mkRat (347) 500), (mkRat (249529) 250000)), ((mkRat (102369) 1000000), (mkRat (91249) 226750)), ((mkRat (3727) 40000), (mkRat (396743) 1000000)), ((mkRat (25727) 125000), (mkRat (243463) 500000)), ((mkRat (98177) 500000), (mkRat (124727) 250000)), ((mkRat (244291) 1000000), (mkRat (10887) 20000)), ((mkRat (54819) 125000), (mkRat (372623) 500000)), ((mkRat (46581) 62500), 1), ((mkRat (503593) 1000000), (mkRat (88191) 100000)), ((mkRat (114911) 200000), (mkRat (880707) 1000000)), ((mkRat (38401) 50000), 1), ((mkRat (11314) 15625), (mkRat (8807) 10000)), ((mkRat (64603) 200000), (mkRat (344993) 500000))]
theorem bittt_node_rpmpmmpmpmmmmpStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0CutBox11 bittt_node_rpmpmmpmpmmmmpStage0CutData12 = some bittt_node_rpmpmmpmpmmmmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage0CutData13 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpmpmmmmpStage0CutBox13 : Box := [((mkRat (788009) 1000000), (mkRat (99801) 100000)), ((mkRat (347) 500), (mkRat (99801) 100000)), ((mkRat (102369) 1000000), (mkRat (201153) 500000)), ((mkRat (3727) 40000), (mkRat (49523) 125000)), ((mkRat (25727) 125000), (mkRat (243463) 500000)), ((mkRat (98177) 500000), (mkRat (248801) 500000)), ((mkRat (244291) 1000000), (mkRat (10887) 20000)), ((mkRat (219561) 500000), (mkRat (372623) 500000)), ((mkRat (46581) 62500), 1), ((mkRat (503593) 1000000), (mkRat (88191) 100000)), ((mkRat (114911) 200000), (mkRat (880707) 1000000)), ((mkRat (38401) 50000), 1), ((mkRat (11314) 15625), (mkRat (8807) 10000)), ((mkRat (64603) 200000), (mkRat (344993) 500000))]
theorem bittt_node_rpmpmmpmpmmmmpStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0CutBox12 bittt_node_rpmpmmpmpmmmmpStage0CutData13 = some bittt_node_rpmpmmpmpmmmmpStage0CutBox13 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0.coordinate.updates = some bittt_node_rpmpmmpmpmmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmmmmpStage0CutData1 ++ (bittt_node_rpmpmmpmpmmmmpStage0CutData2 ++ (bittt_node_rpmpmmpmpmmmmpStage0CutData3 ++ (bittt_node_rpmpmmpmpmmmmpStage0CutData4 ++ (bittt_node_rpmpmmpmpmmmmpStage0CutData5 ++ (bittt_node_rpmpmmpmpmmmmpStage0CutData6 ++ (bittt_node_rpmpmmpmpmmmmpStage0CutData7 ++ (bittt_node_rpmpmmpmpmmmmpStage0CutData8 ++ (bittt_node_rpmpmmpmpmmmmpStage0CutData9 ++ (bittt_node_rpmpmmpmpmmmmpStage0CutData10 ++ (bittt_node_rpmpmmpmpmmmmpStage0CutData11 ++ (bittt_node_rpmpmmpmpmmmmpStage0CutData12 ++ (bittt_node_rpmpmmpmpmmmmpStage0CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpmmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmmmmpStage0CutBox13 = bittt_node_rpmpmmpmpmmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0Input updates = some bittt_node_rpmpmmpmpmmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage0Cut12_checked (bittt_node_rpmpmmpmpmmmmpStage0Cut13_checked))))))))))))))

theorem bittt_node_rpmpmmpmpmmmmpStage0Coordinate_checked :
    bittt_node_rpmpmmpmpmmmmpStage0.coordinate.check .bittt bittt_node_rpmpmmpmpmmmmpStage0Input bittt_node_rpmpmmpmpmmmmpStage0Facts6 bittt_node_rpmpmmpmpmmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmmmmpStage0Factors_checked bittt_node_rpmpmmpmpmmmmpStage0Cuts_checked

theorem bittt_node_rpmpmmpmpmmmmpStage0_checked : bittt_node_rpmpmmpmpmmmmpStage0.check .bittt bittt_node_rpmpmmpmpmmmmpStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmmmmpStage0Signs_checked bittt_node_rpmpmmpmpmmmmpStage0Area_checked (bittt_node_rpmpmmpmpmmmmpStage0Records_eq ▸ bittt_node_rpmpmmpmpmmmmpStage0Coordinate_checked)

def bittt_node_rpmpmmpmpmmmmpStage1Input : Box := [((mkRat (788009) 1000000), (mkRat (99801) 100000)), ((mkRat (347) 500), (mkRat (99801) 100000)), ((mkRat (102369) 1000000), (mkRat (201153) 500000)), ((mkRat (3727) 40000), (mkRat (49523) 125000)), ((mkRat (25727) 125000), (mkRat (243463) 500000)), ((mkRat (98177) 500000), (mkRat (248801) 500000)), ((mkRat (244291) 1000000), (mkRat (10887) 20000)), ((mkRat (219561) 500000), (mkRat (372623) 500000)), ((mkRat (46581) 62500), 1), ((mkRat (503593) 1000000), (mkRat (88191) 100000)), ((mkRat (114911) 200000), (mkRat (880707) 1000000)), ((mkRat (38401) 50000), 1), ((mkRat (11314) 15625), (mkRat (8807) 10000)), ((mkRat (64603) 200000), (mkRat (344993) 500000))]

def bittt_node_rpmpmmpmpmmmmpStage1Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpmpmmmmpStage1SignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmmpStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmmpStage1Facts1 : List SFact := bittt_node_rpmpmmpmpmmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpStage1Facts0
theorem bittt_node_rpmpmmpmpmmmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts0 bittt_node_rpmpmmpmpmmmmpStage1SignData1 = some bittt_node_rpmpmmpmpmmmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1SignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmmpStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmmpStage1Facts2 : List SFact := bittt_node_rpmpmmpmpmmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpStage1Facts1
theorem bittt_node_rpmpmmpmpmmmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts1 bittt_node_rpmpmmpmpmmmmpStage1SignData2 = some bittt_node_rpmpmmpmpmmmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1SignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmmpStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmmpStage1Facts3 : List SFact := bittt_node_rpmpmmpmpmmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpStage1Facts2
theorem bittt_node_rpmpmmpmpmmmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts2 bittt_node_rpmpmmpmpmmmmpStage1SignData3 = some bittt_node_rpmpmmpmpmmmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1SignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmmpStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmmpStage1Facts4 : List SFact := bittt_node_rpmpmmpmpmmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpStage1Facts3
theorem bittt_node_rpmpmmpmpmmmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts3 bittt_node_rpmpmmpmpmmmmpStage1SignData4 = some bittt_node_rpmpmmpmpmmmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1SignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmmpStage1.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmmpStage1Facts5 : List SFact := bittt_node_rpmpmmpmpmmmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpStage1Facts4
theorem bittt_node_rpmpmmpmpmmmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts4 bittt_node_rpmpmmpmpmmmmpStage1SignData5 = some bittt_node_rpmpmmpmpmmmmpStage1Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1SignData6 : List SignStep := (bittt_node_rpmpmmpmpmmmmpStage1.signs.drop 40).take 4
def bittt_node_rpmpmmpmpmmmmpStage1Facts6 : List SFact := bittt_node_rpmpmmpmpmmmmpStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpStage1Facts5
theorem bittt_node_rpmpmmpmpmmmmpStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts5 bittt_node_rpmpmmpmpmmmmpStage1SignData6 = some bittt_node_rpmpmmpmpmmmmpStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts0 bittt_node_rpmpmmpmpmmmmpStage1.signs = some bittt_node_rpmpmmpmpmmmmpStage1Facts6 := by
  let chunks := bittt_node_rpmpmmpmpmmmmpStage1SignData1 ++ (bittt_node_rpmpmmpmpmmmmpStage1SignData2 ++ (bittt_node_rpmpmmpmpmmmmpStage1SignData3 ++ (bittt_node_rpmpmmpmpmmmmpStage1SignData4 ++ (bittt_node_rpmpmmpmpmmmmpStage1SignData5 ++ (bittt_node_rpmpmmpmpmmmmpStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts0 steps = some bittt_node_rpmpmmpmpmmmmpStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmmpStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmpStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmpStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmpStage1Signs4_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmpStage1Signs5_checked (bittt_node_rpmpmmpmpmmmmpStage1Signs6_checked))))))

theorem bittt_node_rpmpmmpmpmmmmpStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Seeds8_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Seeds9_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Seeds10_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.area.seeds (80,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Seeds11_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.area.seeds (88,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Seeds_checked : bittt_node_rpmpmmpmpmmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 8), (88, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmpStage1Seeds0_checked, bittt_node_rpmpmmpmpmmmmpStage1Seeds1_checked, bittt_node_rpmpmmpmpmmmmpStage1Seeds2_checked, bittt_node_rpmpmmpmpmmmmpStage1Seeds3_checked, bittt_node_rpmpmmpmpmmmmpStage1Seeds4_checked, bittt_node_rpmpmmpmpmmmmpStage1Seeds5_checked, bittt_node_rpmpmmpmpmmmmpStage1Seeds6_checked, bittt_node_rpmpmmpmpmmmmpStage1Seeds7_checked, bittt_node_rpmpmmpmpmmmmpStage1Seeds8_checked, bittt_node_rpmpmmpmpmmmmpStage1Seeds9_checked, bittt_node_rpmpmmpmpmmmmpStage1Seeds10_checked, bittt_node_rpmpmmpmpmmmmpStage1Seeds11_checked]

def bittt_node_rpmpmmpmpmmmmpStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (273439123) 500000000))⟩,
    ⟨13, true, ((mkRat (788009) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (20273107543) 125000000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (90550902199) 200000000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (34067419) 250000000))⟩,
    ⟨28, true, ((mkRat (13325147) 25000000))⟩,
    ⟨29, true, ((mkRat (22417241) 100000000))⟩,
    ⟨34, true, ((mkRat (52538299981) 62500000000))⟩,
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
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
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
    ⟨12, false, ((mkRat (9960239601) 10000000000))⟩,
    ⟨13, false, ((mkRat (99801) 100000))⟩,
    ⟨17, false, ((mkRat (99801) 100000))⟩,
    ⟨18, false, ((mkRat (87895439307) 100000000000))⟩,
    ⟨19, false, ((mkRat (878947407) 1000000000))⟩,
    ⟨23, false, ((mkRat (20075270553) 50000000000))⟩,
    ⟨24, false, ((mkRat (99801) 100000))⟩,
    ⟨27, false, ((mkRat (8801549991) 10000000000))⟩,
    ⟨34, false, ((mkRat (39618470737) 40000000000))⟩,
    ⟨38, false, ((mkRat (188236675841) 200000000000))⟩,
    ⟨47, false, ((mkRat (38123108889) 40000000000))⟩,
    ⟨48, false, ((mkRat (1618293473) 2000000000))⟩,
    ⟨49, false, ((mkRat (6804824619) 8000000000))⟩,
    ⟨78, false, ((mkRat (142131624777) 200000000000))⟩,
    ⟨89, false, ((mkRat (27804404667) 40000000000))⟩,
    ⟨123, false, ((mkRat (9134241) 15625000))⟩,
    ⟨124, false, ((mkRat (261882847783) 500000000000))⟩,
    ⟨127, false, ((mkRat (4587183) 5000000))⟩,
    ⟨128, false, ((mkRat (905574180273) 1000000000000))⟩,
    ⟨135, false, ((mkRat (10610165399) 15625000000))⟩,
    ⟨138, false, ((mkRat (20395973687) 25000000000))⟩,
    ⟨158, false, ((mkRat (176748258383) 250000000000))⟩,
    ⟨247, false, ((mkRat (3343494303) 4000000000))⟩,
    ⟨257, false, ((mkRat (17490850963) 25000000000))⟩,
    ⟨347, false, ((mkRat (28276290693) 40000000000))⟩,
    ⟨348, false, ((mkRat (176728284173) 250000000000))⟩,
    ⟨357, false, ((mkRat (77387373693) 125000000000))⟩,
    ⟨458, false, ((mkRat (79112117709) 125000000000))⟩,
    ⟨26, true, ((mkRat (322269) 1000000))⟩,
    ⟨27, true, ((mkRat (102543) 250000))⟩,
    ⟨39, false, ((mkRat (17787) 31250))⟩,
    ⟨36, true, ((mkRat (285891) 1000000))⟩,
    ⟨35, true, ((mkRat (127331) 1000000))⟩,
    ⟨45, true, ((mkRat (130179) 1000000))⟩,
    ⟨16, true, ((mkRat (212361) 1000000))⟩,
    ⟨134, true, ((mkRat (11461) 100000))⟩,
    ⟨167, true, ((mkRat (15479) 100000))⟩,
    ⟨147, true, ((mkRat (24981) 250000))⟩,
    ⟨138, true, ((mkRat (302277) 1000000))⟩,
    ⟨234, true, ((mkRat (4767) 31250))⟩,
    ⟨39, true, ((mkRat (20189) 100000))⟩,
    ⟨134, true, ((mkRat (128683) 1000000))⟩,
    ⟨249, true, ((mkRat (10753) 62500))⟩,
    ⟨178, true, ((mkRat (9697) 100000))⟩,
    ⟨489, true, ((mkRat (7949) 50000))⟩,
    ⟨346, true, ((mkRat (126643) 1000000))⟩,
    ⟨236, true, ((mkRat (79673) 500000))⟩,
    ⟨256, true, ((mkRat (104017) 1000000))⟩,
    ⟨356, true, ((mkRat (31597) 250000))⟩,
    ⟨346, true, ((mkRat (135639) 1000000))⟩,
    ⟨567, true, ((mkRat (99533) 1000000))⟩,
    ⟨46, true, ((mkRat (1147) 8000))⟩,
    ⟨578, true, ((mkRat (66081) 500000))⟩,
    ⟨168, true, ((mkRat (151179) 1000000))⟩,
    ⟨169, true, ((mkRat (104059) 1000000))⟩,
    ⟨259, true, ((mkRat (33707) 250000))⟩,
    ⟨269, true, ((mkRat (160867) 1000000))⟩,
    ⟨39, true, ((mkRat (108189) 500000))⟩,
    ⟨179, true, ((mkRat (167019) 1000000))⟩,
    ⟨479, true, ((mkRat (164719) 1000000))⟩,
    ⟨139, true, ((mkRat (59687) 500000))⟩,
    ⟨189, true, ((mkRat (175219) 1000000))⟩,
    ⟨468, true, ((mkRat (56003) 500000))⟩,
    ⟨156, true, ((mkRat (4897) 50000))⟩,
    ⟨589, true, ((mkRat (64611) 500000))⟩,
    ⟨268, true, ((mkRat (22033) 100000))⟩,
    ⟨689, true, ((mkRat (98389) 1000000))⟩,
    ⟨18, true, ((mkRat (22827) 50000))⟩,
    ⟨26, true, ((mkRat (166643) 500000))⟩,
    ⟨36, true, ((mkRat (346719) 1000000))⟩,
    ⟨37, true, ((mkRat (201189) 500000))⟩,
    ⟨89, false, ((mkRat (315903) 500000))⟩,
    ⟨48, true, ((mkRat (348381) 1000000))⟩,
    ⟨67, true, ((mkRat (285533) 1000000))⟩,
    ⟨78, true, ((mkRat (159081) 500000))⟩,
    ⟨89, true, ((mkRat (157611) 500000))⟩,
    ⟨123, true, ((mkRat (172673) 500000))⟩,
    ⟨128, true, ((mkRat (464509) 1000000))⟩,
    ⟨138, true, ((mkRat (387593) 1000000))⟩,
    ⟨157, true, ((mkRat (352263) 1000000))⟩,
    ⟨158, true, ((mkRat (342119) 1000000))⟩,
    ⟨159, true, ((mkRat (294999) 1000000))⟩,
    ⟨245, true, ((mkRat (290017) 1000000))⟩,
    ⟨247, true, ((mkRat (429767) 1000000))⟩,
    ⟨257, true, ((mkRat (80207) 250000))⟩,
    ⟨345, true, ((mkRat (355027) 1000000))⟩,
    ⟨347, true, ((mkRat (350719) 1000000))⟩,
    ⟨348, true, ((mkRat (17249) 50000))⟩,
    ⟨368, true, ((mkRat (284389) 1000000))⟩,
    ⟨458, true, ((mkRat (149003) 500000))⟩,
    ⟨467, true, ((mkRat (26081) 125000))⟩,
    ⟨468, true, ((mkRat (34083) 200000))⟩,
    ⟨469, true, ((mkRat (37251) 250000))⟩,
    ⟨35, true, ((mkRat (6941) 50000))⟩,
    ⟨235, true, ((mkRat (1197) 10000))⟩,
    ⟨236, true, ((mkRat (1731) 10000))⟩,
    ⟨359, true, ((mkRat (128853) 1000000))⟩,
    ⟨369, true, ((mkRat (104497) 1000000))⟩,
    ⟨578, true, ((mkRat (43427) 250000))⟩,
    ⟨39, false, ((mkRat (266481) 500000))⟩,
    ⟨678, true, ((mkRat (66221) 500000))⟩,
    ⟨358, false, ((mkRat (341339) 500000))⟩,
    ⟨457, false, ((mkRat (34573) 50000))⟩,
    ⟨15, true, ((mkRat (42339) 250000))⟩,
    ⟨45, true, ((mkRat (30687) 200000))⟩,
    ⟨135, false, ((mkRat (314789) 500000))⟩,
    ⟨345, false, ((mkRat (634407) 1000000))⟩,
    ⟨36, false, ((mkRat (332839) 500000))⟩,
    ⟨267, false, ((mkRat (30537) 50000))⟩,
    ⟨19, false, ((mkRat (108353) 125000))⟩,
    ⟨679, true, ((mkRat (6421) 62500))⟩,
    ⟨189, true, ((mkRat (44603) 250000))⟩,
    ⟨149, true, ((mkRat (126111) 1000000))⟩,
    ⟨368, false, ((mkRat (598103) 1000000))⟩,
    ⟨259, true, ((mkRat (84283) 500000))⟩,
    ⟨29, true, ((mkRat (3593) 15625))⟩,
    ⟨49, false, ((mkRat (418153) 500000))⟩,
    ⟨489, true, ((mkRat (161647) 1000000))⟩,
    ⟨689, true, ((mkRat (129959) 1000000))⟩,
    ⟨459, false, ((mkRat (273849) 500000))⟩,
    ⟨89, false, ((mkRat (615939) 1000000))⟩,
    ⟨368, false, ((mkRat (296007) 500000))⟩,
    ⟨679, true, ((mkRat (51769) 500000))⟩,
    ⟨16, true, ((mkRat (215823) 1000000))⟩,
    ⟨46, true, ((mkRat (31917) 200000))⟩,
    ⟨234, true, ((mkRat (102591) 500000))⟩,
    ⟨18, true, ((mkRat (230001) 500000))⟩,
    ⟨27, true, ((mkRat (25997) 62500))⟩,
    ⟨48, true, ((mkRat (423) 1000))⟩,
    ⟨46, false, ((mkRat (204151) 500000))⟩,
    ⟨78, true, ((mkRat (89927) 250000))⟩,
    ⟨123, true, ((mkRat (3591) 10000))⟩,
    ⟨138, true, ((mkRat (195393) 500000))⟩,
    ⟨257, true, ((mkRat (177283) 500000))⟩,
    ⟨348, true, ((mkRat (347647) 1000000))⟩,
    ⟨357, true, ((mkRat (314853) 1000000))⟩,
    ⟨367, true, ((mkRat (60207) 200000))⟩,
    ⟨368, true, ((mkRat (10233) 31250))⟩,
    ⟨458, true, ((mkRat (71283) 200000))⟩,
    ⟨459, true, ((mkRat (83751) 250000))⟩,
    ⟨15, true, ((mkRat (174241) 1000000))⟩,
    ⟨35, true, ((mkRat (36701) 250000))⟩,
    ⟨45, true, ((mkRat (84327) 500000))⟩,
    ⟨134, true, ((mkRat (39319) 250000))⟩,
    ⟨147, true, ((mkRat (101147) 1000000))⟩,
    ⟨249, true, ((mkRat (208931) 1000000))⟩,
    ⟨569, true, ((mkRat (97487) 1000000))⟩,
    ⟨178, true, ((mkRat (52947) 500000))⟩,
    ⟨489, true, ((mkRat (35221) 200000))⟩,
    ⟨236, true, ((mkRat (35799) 200000))⟩,
    ⟨346, true, ((mkRat (147163) 1000000))⟩,
    ⟨589, true, ((mkRat (89199) 500000))⟩,
    ⟨256, true, ((mkRat (105283) 1000000))⟩,
    ⟨356, true, ((mkRat (27497) 200000))⟩,
    ⟨567, true, ((mkRat (113401) 1000000))⟩,
    ⟨46, true, ((mkRat (41137) 250000))⟩,
    ⟨167, true, ((mkRat (179367) 1000000))⟩,
    ⟨168, true, ((mkRat (90317) 500000))⟩,
    ⟨169, true, ((mkRat (21149) 200000))⟩,
    ⟨258, true, ((mkRat (3777) 12500))⟩,
    ⟨39, true, ((mkRat (217021) 1000000))⟩,
    ⟨578, true, ((mkRat (194509) 1000000))⟩,
    ⟨346, true, ((mkRat (77423) 500000))⟩,
    ⟨479, true, ((mkRat (85751) 500000))⟩,
    ⟨139, true, ((mkRat (11951) 100000))⟩,
    ⟨156, true, ((mkRat (102039) 1000000))⟩,
    ⟨189, true, ((mkRat (39779) 200000))⟩,
    ⟨18, true, ((mkRat (489457) 1000000))⟩,
    ⟨26, false, ((mkRat (370231) 500000))⟩,
    ⟨26, true, ((mkRat (41819) 125000))⟩,
    ⟨36, true, ((mkRat (377289) 1000000))⟩,
    ⟨37, true, ((mkRat (403021) 1000000))⟩,
    ⟨457, false, ((mkRat (21607) 31250))⟩,
    ⟨48, true, ((mkRat (427963) 1000000))⟩,
    ⟨67, true, ((mkRat (299401) 1000000))⟩,
    ⟨69, true, ((mkRat (283487) 1000000))⟩,
    ⟨78, true, ((mkRat (380509) 1000000))⟩,
    ⟨89, true, ((mkRat (182199) 500000))⟩,
    ⟨123, true, ((mkRat (72999) 200000))⟩,
    ⟨138, true, ((mkRat (82281) 200000))⟩,
    ⟨159, true, ((mkRat (305271) 1000000))⟩,
    ⟨245, true, ((mkRat (291283) 1000000))⟩,
    ⟨247, true, ((mkRat (473433) 1000000))⟩,
    ⟨345, true, ((mkRat (385331) 1000000))⟩,
    ⟨347, true, ((mkRat (178751) 500000))⟩,
    ⟨348, true, ((mkRat (72421) 200000))⟩,
    ⟨457, true, ((mkRat (415049) 1000000))⟩,
    ⟨459, true, ((mkRat (339491) 1000000))⟩,
    ⟨467, true, ((mkRat (211829) 1000000))⟩,
    ⟨468, true, ((mkRat (22801) 125000))⟩,
    ⟨469, true, ((mkRat (161521) 1000000))⟩,
    ⟨235, true, ((mkRat (122181) 1000000))⟩,
    ⟨236, true, ((mkRat (181953) 1000000))⟩,
    ⟨359, true, ((mkRat (129197) 1000000))⟩,
    ⟨369, true, ((mkRat (26139) 250000))⟩,
    ⟨145, true, ((mkRat (116361) 1000000))⟩,
    ⟨257, false, ((mkRat (42799) 62500))⟩,
    ⟨39, false, ((mkRat (241893) 500000))⟩,
    ⟨189, true, ((mkRat (207647) 1000000))⟩,
    ⟨489, true, ((mkRat (182483) 1000000))⟩,
    ⟨25, true, ((mkRat (5653) 40000))⟩,
    ⟨578, true, ((mkRat (209711) 1000000))⟩,
    ⟨46, false, ((mkRat (195649) 500000))⟩,
    ⟨678, true, ((mkRat (9283) 62500))⟩,
    ⟨15, true, ((mkRat (2792) 15625))⟩,
    ⟨45, true, ((mkRat (42351) 250000))⟩,
    ⟨135, false, ((mkRat (616471) 1000000))⟩,
    ⟨345, false, ((mkRat (622649) 1000000))⟩,
    ⟨19, false, ((mkRat (216701) 250000))⟩,
    ⟨149, true, ((mkRat (127367) 1000000))⟩,
    ⟨259, true, ((mkRat (7) 40))⟩,
    ⟨689, true, ((mkRat (139807) 1000000))⟩,
    ⟨459, false, ((mkRat (544001) 1000000))⟩,
    ⟨89, false, ((mkRat (49) 80))⟩,
    ⟨368, false, ((mkRat (73987) 125000))⟩,
    ⟨679, true, ((mkRat (20907) 200000))⟩,
    ⟨16, true, ((mkRat (110593) 500000))⟩,
    ⟨46, true, ((mkRat (168941) 1000000))⟩,
    ⟨17, true, ((mkRat (349977) 500000))⟩,
    ⟨18, true, ((mkRat (24741) 50000))⟩,
    ⟨28, true, ((mkRat (107297) 200000))⟩,
    ⟨48, true, ((mkRat (444349) 1000000))⟩,
    ⟨78, true, ((mkRat (395711) 1000000))⟩,
    ⟨123, true, ((mkRat (367953) 1000000))⟩,
    ⟨138, true, ((mkRat (420157) 1000000))⟩,
    ⟨257, true, ((mkRat (361) 1000))⟩,
    ⟨348, true, ((mkRat (368483) 1000000))⟩,
    ⟨367, true, ((mkRat (302091) 1000000))⟩,
    ⟨458, true, ((mkRat (46051) 125000))⟩,
    ⟨459, true, ((mkRat (44001) 125000))⟩,
    ⟨15, true, ((mkRat (90253) 500000))⟩,
    ⟨25, true, ((mkRat (35413) 250000))⟩,
    ⟨35, true, ((mkRat (7683) 50000))⟩,
    ⟨45, true, ((mkRat (172843) 1000000))⟩,
    ⟨134, true, ((mkRat (83617) 500000))⟩,
    ⟨147, true, ((mkRat (12987) 125000))⟩,
    ⟨234, true, ((mkRat (2727) 12500))⟩,
    ⟨248, true, ((mkRat (178031) 500000))⟩,
    ⟨249, true, ((mkRat (27253) 125000))⟩,
    ⟨567, true, ((mkRat (3797) 31250))⟩,
    ⟨569, true, ((mkRat (21153) 200000))⟩,
    ⟨178, true, ((mkRat (111437) 1000000))⟩,
    ⟨489, true, ((mkRat (203459) 1000000))⟩,
    ⟨236, true, ((mkRat (186701) 1000000))⟩,
    ⟨258, true, ((mkRat (316467) 1000000))⟩,
    ⟨589, true, ((mkRat (201953) 1000000))⟩,
    ⟨689, true, ((mkRat (18597) 125000))⟩,
    ⟨256, true, ((mkRat (105829) 1000000))⟩,
    ⟨356, true, ((mkRat (141851) 1000000))⟩,
    ⟨46, true, ((mkRat (170181) 1000000))⟩,
    ⟨167, true, ((mkRat (182841) 1000000))⟩,
    ⟨168, true, ((mkRat (94587) 500000))⟩,
    ⟨169, true, ((mkRat (106309) 1000000))⟩,
    ⟨578, true, ((mkRat (111057) 500000))⟩,
    ⟨346, true, ((mkRat (161003) 1000000))⟩,
    ⟨479, true, ((mkRat (173561) 1000000))⟩,
    ⟨139, true, ((mkRat (14977) 125000))⟩,
    ⟨156, true, ((mkRat (1031) 10000))⟩,
    ⟨189, true, ((mkRat (23213) 100000))⟩,
    ⟨18, true, ((mkRat (1573) 3125))⟩,
    ⟨26, false, ((mkRat (734829) 1000000))⟩,
    ⟨28, true, ((mkRat (551119) 1000000))⟩,
    ⟨36, false, ((mkRat (329639) 500000))⟩,
    ⟨36, true, ((mkRat (388511) 1000000))⟩,
    ⟨457, false, ((mkRat (137447) 200000))⟩,
    ⟨48, true, ((mkRat (445589) 1000000))⟩,
    ⟨67, true, ((mkRat (19219) 62500))⟩,
    ⟨69, true, ((mkRat (58353) 200000))⟩,
    ⟨78, true, ((mkRat (204057) 500000))⟩,
    ⟨89, true, ((mkRat (387953) 1000000))⟩,
    ⟨123, true, ((mkRat (372701) 1000000))⟩,
    ⟨138, true, ((mkRat (222473) 500000))⟩,
    ⟨159, true, ((mkRat (157587) 500000))⟩,
    ⟨245, true, ((mkRat (291829) 1000000))⟩,
    ⟨247, true, ((mkRat (96917) 200000))⟩,
    ⟨345, true, ((mkRat (197927) 500000))⟩,
    ⟨347, true, ((mkRat (359561) 1000000))⟩,
    ⟨348, true, ((mkRat (389459) 1000000))⟩,
    ⟨368, true, ((mkRat (86583) 250000))⟩,
    ⟨457, true, ((mkRat (426333) 1000000))⟩,
    ⟨459, true, ((mkRat (180143) 500000))⟩,
    ⟨467, true, ((mkRat (215547) 1000000))⟩,
    ⟨468, true, ((mkRat (191559) 1000000))⟩,
    ⟨469, true, ((mkRat (162383) 1000000))⟩,
    ⟨235, true, ((mkRat (123009) 1000000))⟩,
    ⟨236, true, ((mkRat (93573) 500000))⟩,
    ⟨359, true, ((mkRat (25853) 200000))⟩,
    ⟨145, true, ((mkRat (5827) 50000))⟩,
    ⟨257, false, ((mkRat (340043) 500000))⟩,
    ⟨39, false, ((mkRat (460231) 1000000))⟩,
    ⟨189, true, ((mkRat (233143) 1000000))⟩,
    ⟨489, true, ((mkRat (204563) 1000000))⟩,
    ⟨689, true, ((mkRat (75973) 500000))⟩,
    ⟨25, true, ((mkRat (143153) 1000000))⟩,
    ⟨578, true, ((mkRat (228753) 1000000))⟩,
    ⟨46, false, ((mkRat (191079) 500000))⟩,
    ⟨15, true, ((mkRat (181803) 1000000))⟩,
    ⟨45, true, ((mkRat (173031) 1000000))⟩,
    ⟨135, false, ((mkRat (60919) 100000))⟩,
    ⟨345, false, ((mkRat (61643) 100000))⟩,
    ⟨19, false, ((mkRat (866759) 1000000))⟩,
    ⟨149, true, ((mkRat (12957) 100000))⟩,
    ⟨46, true, ((mkRat (34403) 200000))⟩,
    ⟨259, true, ((mkRat (11033) 62500))⟩,
    ⟨29, true, ((mkRat (46467) 200000))⟩,
    ⟨459, false, ((mkRat (33863) 62500))⟩,
    ⟨89, false, ((mkRat (122487) 200000))⟩,
    ⟨368, false, ((mkRat (73883) 125000))⟩,
    ⟨16, true, ((mkRat (111387) 500000))⟩,
    ⟨17, true, ((mkRat (713119) 1000000))⟩,
    ⟨18, true, ((mkRat (126237) 250000))⟩,
    ⟨27, true, ((mkRat (83667) 200000))⟩,
    ⟨28, true, ((mkRat (27631) 50000))⟩,
    ⟨38, true, ((mkRat (348987) 500000))⟩,
    ⟨47, true, ((mkRat (347533) 500000))⟩,
    ⟨48, true, ((mkRat (228287) 500000))⟩,
    ⟨78, true, ((mkRat (414753) 1000000))⟩,
    ⟨123, true, ((mkRat (186573) 500000))⟩,
    ⟨138, true, ((mkRat (445959) 1000000))⟩,
    ⟨257, true, ((mkRat (11329) 31250))⟩,
    ⟨348, true, ((mkRat (390563) 1000000))⟩,
    ⟨368, true, ((mkRat (174751) 500000))⟩,
    ⟨457, true, ((mkRat (430051) 1000000))⟩,
    ⟨458, true, ((mkRat (377559) 1000000))⟩,
    ⟨459, true, ((mkRat (90287) 250000))⟩,
    ⟨15, true, ((mkRat (182063) 1000000))⟩,
    ⟨25, true, ((mkRat (35917) 250000))⟩,
    ⟨35, true, ((mkRat (77597) 500000))⟩,
    ⟨45, true, ((mkRat (174717) 1000000))⟩,
    ⟨134, true, ((mkRat (175717) 1000000))⟩,
    ⟨147, true, ((mkRat (26401) 250000))⟩,
    ⟨234, true, ((mkRat (1803) 8000))⟩,
    ⟨248, true, ((mkRat (23597) 62500))⟩,
    ⟨249, true, ((mkRat (5577) 25000))⟩,
    ⟨567, true, ((mkRat (63643) 500000))⟩,
    ⟨569, true, ((mkRat (110519) 1000000))⟩,
    ⟨178, true, ((mkRat (115541) 1000000))⟩,
    ⟨489, true, ((mkRat (27329) 125000))⟩,
    ⟨236, true, ((mkRat (191511) 1000000))⟩,
    ⟨258, true, ((mkRat (329559) 1000000))⟩,
    ⟨589, true, ((mkRat (215337) 1000000))⟩,
    ⟨689, true, ((mkRat (19987) 125000))⟩,
    ⟨256, true, ((mkRat (53873) 500000))⟩,
    ⟨356, true, ((mkRat (5769) 40000))⟩,
    ⟨46, true, ((mkRat (43449) 250000))⟩,
    ⟨167, true, ((mkRat (183977) 1000000))⟩,
    ⟨168, true, ((mkRat (49063) 250000))⟩,
    ⟨169, true, ((mkRat (53229) 500000))⟩,
    ⟨39, true, ((mkRat (108643) 500000))⟩,
    ⟨578, true, ((mkRat (59049) 250000))⟩,
    ⟨346, true, ((mkRat (166119) 1000000))⟩,
    ⟨479, true, ((mkRat (21981) 125000))⟩,
    ⟨139, true, ((mkRat (60003) 500000))⟩,
    ⟨156, true, ((mkRat (104031) 1000000))⟩,
    ⟨189, true, ((mkRat (251501) 1000000))⟩,
    ⟨18, true, ((mkRat (256013) 500000))⟩,
    ⟨26, false, ((mkRat (365607) 500000))⟩,
    ⟨26, true, ((mkRat (172207) 500000))⟩,
    ⟨28, true, ((mkRat (566227) 1000000))⟩,
    ⟨36, false, ((mkRat (650547) 1000000))⟩,
    ⟨36, true, ((mkRat (392419) 1000000))⟩,
    ⟨37, true, ((mkRat (201643) 500000))⟩,
    ⟨47, true, ((mkRat (87221) 125000))⟩,
    ⟨457, false, ((mkRat (685361) 1000000))⟩,
    ⟨48, true, ((mkRat (91671) 200000))⟩,
    ⟨67, true, ((mkRat (156643) 500000))⟩,
    ⟨69, true, ((mkRat (296519) 1000000))⟩,
    ⟨78, true, ((mkRat (105549) 250000))⟩,
    ⟨89, true, ((mkRat (401337) 1000000))⟩,
    ⟨123, true, ((mkRat (377511) 1000000))⟩,
    ⟨138, true, ((mkRat (464507) 1000000))⟩,
    ⟨159, true, ((mkRat (20063) 62500))⟩,
    ⟨245, true, ((mkRat (146873) 500000))⟩,
    ⟨247, true, ((mkRat (61491) 125000))⟩,
    ⟨345, true, ((mkRat (25209) 62500))⟩,
    ⟨347, true, ((mkRat (45231) 125000))⟩,
    ⟨348, true, ((mkRat (50579) 125000))⟩,
    ⟨368, true, ((mkRat (89363) 250000))⟩,
    ⟨457, true, ((mkRat (435833) 1000000))⟩,
    ⟨459, true, ((mkRat (182951) 500000))⟩,
    ⟨467, true, ((mkRat (217983) 1000000))⟩,
    ⟨468, true, ((mkRat (196607) 1000000))⟩,
    ⟨469, true, ((mkRat (163383) 1000000))⟩,
    ⟨235, true, ((mkRat (61763) 500000))⟩,
    ⟨359, true, ((mkRat (129581) 1000000))⟩,
    ⟨369, true, ((mkRat (104581) 1000000))⟩,
    ⟨145, true, ((mkRat (7291) 62500))⟩,
    ⟨26, false, ((mkRat (725957) 1000000))⟩,
    ⟨257, false, ((mkRat (135353) 200000))⟩,
    ⟨39, false, ((mkRat (446847) 1000000))⟩,
    ⟨689, true, ((mkRat (161613) 1000000))⟩,
    ⟨25, true, ((mkRat (18051) 125000))⟩,
    ⟨578, true, ((mkRat (23703) 100000))⟩,
    ⟨46, false, ((mkRat (94101) 250000))⟩,
    ⟨15, true, ((mkRat (91569) 500000))⟩,
    ⟨45, true, ((mkRat (43747) 250000))⟩,
    ⟨135, false, ((mkRat (606149) 1000000))⟩,
    ⟨345, false, ((mkRat (614087) 1000000))⟩,
    ⟨149, true, ((mkRat (2619) 20000))⟩,
    ⟨46, true, ((mkRat (87321) 500000))⟩,
    ⟨259, true, ((mkRat (88681) 500000))⟩,
    ⟨29, true, ((mkRat (234323) 1000000))⟩,
    ⟨459, false, ((mkRat (270373) 500000))⟩,
    ⟨89, false, ((mkRat (152983) 250000))⟩,
    ⟨368, false, ((mkRat (590661) 1000000))⟩,
    ⟨16, true, ((mkRat (223597) 1000000))⟩,
    ⟨17, true, ((mkRat (36043) 50000))⟩,
    ⟨27, true, ((mkRat (420323) 1000000))⟩,
    ⟨28, true, ((mkRat (566967) 1000000))⟩,
    ⟨38, true, ((mkRat (711623) 1000000))⟩,
    ⟨47, true, ((mkRat (705911) 1000000))⟩,
    ⟨48, true, ((mkRat (464249) 1000000))⟩,
    ⟨78, true, ((mkRat (42303) 100000))⟩,
    ⟨368, true, ((mkRat (179597) 500000))⟩,
    ⟨457, true, ((mkRat (438269) 1000000))⟩,
    ⟨458, true, ((mkRat (382607) 1000000))⟩,
    ⟨459, true, ((mkRat (183451) 500000))⟩,
    ⟨25, true, ((mkRat (36223) 250000))⟩,
    ⟨35, true, ((mkRat (15607) 100000))⟩,
    ⟨45, true, ((mkRat (176027) 1000000))⟩,
    ⟨134, true, ((mkRat (4547) 25000))⟩,
    ⟨147, true, ((mkRat (106869) 1000000))⟩,
    ⟨234, true, ((mkRat (115351) 500000))⟩,
    ⟨248, true, ((mkRat (391653) 1000000))⟩,
    ⟨249, true, ((mkRat (56703) 250000))⟩,
    ⟨567, true, ((mkRat (131263) 1000000))⟩,
    ⟨569, true, ((mkRat (11363) 100000))⟩,
    ⟨178, true, ((mkRat (4711) 40000))⟩,
    ⟨489, true, ((mkRat (113983) 500000))⟩,
    ⟨236, true, ((mkRat (195253) 1000000))⟩,
    ⟨258, true, ((mkRat (168667) 500000))⟩,
    ⟨589, true, ((mkRat (22243) 100000))⟩,
    ⟨689, true, ((mkRat (166637) 1000000))⟩,
    ⟨256, true, ((mkRat (21923) 200000))⟩,
    ⟨356, true, ((mkRat (73621) 500000))⟩,
    ⟨46, true, ((mkRat (35163) 200000))⟩,
    ⟨167, true, ((mkRat (37167) 200000))⟩,
    ⟨168, true, ((mkRat (100877) 500000))⟩,
    ⟨39, true, ((mkRat (217507) 1000000))⟩,
    ⟨578, true, ((mkRat (122119) 500000))⟩,
    ⟨346, true, ((mkRat (85469) 500000))⟩,
    ⟨479, true, ((mkRat (17831) 100000))⟩,
    ⟨139, true, ((mkRat (120147) 1000000))⟩,
    ⟨189, true, ((mkRat (263799) 1000000))⟩,
    ⟨18, true, ((mkRat (518351) 1000000))⟩,
    ⟨26, true, ((mkRat (347507) 1000000))⟩,
    ⟨28, true, ((mkRat (287613) 500000))⟩,
    ⟨36, false, ((mkRat (643709) 1000000))⟩,
    ⟨36, true, ((mkRat (49539) 125000))⟩,
    ⟨37, true, ((mkRat (403507) 1000000))⟩,
    ⟨47, true, ((mkRat (22103) 31250))⟩,
    ⟨457, false, ((mkRat (684051) 1000000))⟩,
    ⟨48, true, ((mkRat (232711) 500000))⟩,
    ⟨67, true, ((mkRat (317263) 1000000))⟩,
    ⟨69, true, ((mkRat (29963) 100000))⟩,
    ⟨78, true, ((mkRat (215119) 500000))⟩,
    ⟨89, true, ((mkRat (40843) 100000))⟩,
    ⟨123, true, ((mkRat (381253) 1000000))⟩,
    ⟨138, true, ((mkRat (238473) 500000))⟩,
    ⟨245, true, ((mkRat (59123) 200000))⟩,
    ⟨247, true, ((mkRat (249061) 500000))⟩,
    ⟨345, true, ((mkRat (20559) 50000))⟩,
    ⟨347, true, ((mkRat (36431) 100000))⟩,
    ⟨348, true, ((mkRat (206983) 500000))⟩,
    ⟨368, true, ((mkRat (182109) 500000))⟩,
    ⟨457, true, ((mkRat (221123) 500000))⟩,
    ⟨467, true, ((mkRat (220497) 1000000))⟩,
    ⟨468, true, ((mkRat (99807) 500000))⟩,
    ⟨469, true, ((mkRat (82037) 500000))⟩,
    ⟨359, true, ((mkRat (129879) 1000000))⟩,
    ⟨369, true, ((mkRat (52301) 500000))⟩,
    ⟨145, true, ((mkRat (116827) 1000000))⟩,
    ⟨257, false, ((mkRat (337119) 500000))⟩,
    ⟨39, false, ((mkRat (219877) 500000))⟩,
    ⟨689, true, ((mkRat (167243) 1000000))⟩,
    ⟨25, true, ((mkRat (2907) 20000))⟩,
    ⟨46, false, ((mkRat (186301) 500000))⟩,
    ⟨15, true, ((mkRat (737) 4000))⟩,
    ⟨45, true, ((mkRat (88103) 500000))⟩,
    ⟨135, false, ((mkRat (120783) 200000))⟩,
    ⟨345, false, ((mkRat (612359) 1000000))⟩,
    ⟨149, true, ((mkRat (26397) 200000))⟩,
    ⟨46, true, ((mkRat (44213) 250000))⟩,
    ⟨29, true, ((mkRat (117753) 500000))⟩,
    ⟨459, false, ((mkRat (539987) 1000000))⟩,
    ⟨89, false, ((mkRat (305837) 500000))⟩,
    ⟨368, false, ((mkRat (11807) 20000))⟩,
    ⟨16, true, ((mkRat (112117) 500000))⟩,
    ⟨17, true, ((mkRat (181833) 250000))⟩,
    ⟨27, true, ((mkRat (210753) 500000))⟩,
    ⟨28, true, ((mkRat (143921) 250000))⟩,
    ⟨38, true, ((mkRat (718937) 1000000))⟩,
    ⟨47, true, ((mkRat (178653) 250000))⟩,
    ⟨48, true, ((mkRat (234733) 500000))⟩,
    ⟨368, true, ((mkRat (72969) 200000))⟩,
    ⟨458, true, ((mkRat (192807) 500000))⟩,
    ⟨459, true, ((mkRat (23169) 62500))⟩,
    ⟨25, true, ((mkRat (9103) 62500))⟩,
    ⟨35, true, ((mkRat (78313) 500000))⟩,
    ⟨45, true, ((mkRat (35379) 200000))⟩,
    ⟨134, true, ((mkRat (11631) 62500))⟩,
    ⟨147, true, ((mkRat (107557) 1000000))⟩,
    ⟨234, true, ((mkRat (235283) 1000000))⟩,
    ⟨248, true, ((mkRat (20079) 50000))⟩,
    ⟨249, true, ((mkRat (115011) 500000))⟩,
    ⟨567, true, ((mkRat (67111) 500000))⟩,
    ⟨569, true, ((mkRat (57869) 500000))⟩,
    ⟨178, true, ((mkRat (4781) 40000))⟩,
    ⟨489, true, ((mkRat (233143) 1000000))⟩,
    ⟨236, true, ((mkRat (198077) 1000000))⟩,
    ⟨258, true, ((mkRat (85793) 250000))⟩,
    ⟨589, true, ((mkRat (5693) 25000))⟩,
    ⟨689, true, ((mkRat (171153) 1000000))⟩,
    ⟨256, true, ((mkRat (6927) 62500))⟩,
    ⟨356, true, ((mkRat (149537) 1000000))⟩,
    ⟨46, true, ((mkRat (5539) 31250))⟩,
    ⟨167, true, ((mkRat (187463) 1000000))⟩,
    ⟨168, true, ((mkRat (25663) 125000))⟩,
    ⟨39, true, ((mkRat (217639) 1000000))⟩,
    ⟨568, true, ((mkRat (93527) 1000000))⟩,
    ⟨578, true, ((mkRat (50337) 200000))⟩,
    ⟨346, true, ((mkRat (43497) 250000))⟩,
    ⟨479, true, ((mkRat (45023) 250000))⟩,
    ⟨139, true, ((mkRat (120223) 1000000))⟩,
    ⟨189, true, ((mkRat (270959) 1000000))⟩,
    ⟨18, true, ((mkRat (261269) 500000))⟩,
    ⟨26, true, ((mkRat (8737) 25000))⟩,
    ⟨28, true, ((mkRat (29091) 50000))⟩,
    ⟨36, true, ((mkRat (399163) 1000000))⟩,
    ⟨37, true, ((mkRat (403639) 1000000))⟩,
    ⟨457, false, ((mkRat (683183) 1000000))⟩,
    ⟨47, true, ((mkRat (11172) 15625))⟩,
    ⟨48, true, ((mkRat (234931) 500000))⟩,
    ⟨67, true, ((mkRat (160111) 500000))⟩,
    ⟨69, true, ((mkRat (150869) 500000))⟩,
    ⟨78, true, ((mkRat (87537) 200000))⟩,
    ⟨89, true, ((mkRat (10343) 25000))⟩,
    ⟨123, true, ((mkRat (384077) 1000000))⟩,
    ⟨138, true, ((mkRat (242091) 500000))⟩,
    ⟨245, true, ((mkRat (4638) 15625))⟩,
    ⟨247, true, ((mkRat (251557) 500000))⟩,
    ⟨345, true, ((mkRat (16661) 40000))⟩,
    ⟨347, true, ((mkRat (91523) 250000))⟩,
    ⟨348, true, ((mkRat (419143) 1000000))⟩,
    ⟨368, true, ((mkRat (73751) 200000))⟩,
    ⟨457, true, ((mkRat (447719) 1000000))⟩,
    ⟨467, true, ((mkRat (889) 4000))⟩,
    ⟨468, true, ((mkRat (50349) 250000))⟩,
    ⟨469, true, ((mkRat (41149) 250000))⟩,
    ⟨369, true, ((mkRat (52307) 500000))⟩,
    ⟨39, false, ((mkRat (13577) 31250))⟩,
    ⟨149, true, ((mkRat (66961) 500000))⟩,
    ⟨689, true, ((mkRat (42821) 250000))⟩,
    ⟨25, true, ((mkRat (4561) 31250))⟩,
    ⟨46, false, ((mkRat (92493) 250000))⟩,
    ⟨15, true, ((mkRat (46241) 250000))⟩,
    ⟨45, true, ((mkRat (35391) 200000))⟩,
    ⟨345, false, ((mkRat (152853) 250000))⟩,
    ⟨16, true, ((mkRat (44977) 200000))⟩,
    ⟨46, true, ((mkRat (89109) 500000))⟩,
    ⟨29, true, ((mkRat (118187) 500000))⟩,
    ⟨89, false, ((mkRat (611481) 1000000))⟩,
    ⟨368, false, ((mkRat (590139) 1000000))⟩,
    ⟨17, true, ((mkRat (73257) 100000))⟩,
    ⟨26, true, ((mkRat (43723) 125000))⟩,
    ⟨27, true, ((mkRat (211187) 500000))⟩,
    ⟨28, true, ((mkRat (145531) 250000))⟩,
    ⟨38, true, ((mkRat (724359) 1000000))⟩,
    ⟨47, true, ((mkRat (72069) 100000))⟩,
    ⟨48, true, ((mkRat (236307) 500000))⟩,
    ⟨368, true, ((mkRat (184449) 500000))⟩,
    ⟨458, true, ((mkRat (387923) 1000000))⟩,
    ⟨459, true, ((mkRat (186667) 500000))⟩,
    ⟨25, true, ((mkRat (7307) 50000))⟩,
    ⟨35, true, ((mkRat (19621) 125000))⟩,
    ⟨45, true, ((mkRat (17743) 100000))⟩,
    ⟨134, true, ((mkRat (23577) 125000))⟩,
    ⟨147, true, ((mkRat (1689) 15625))⟩,
    ⟨234, true, ((mkRat (119453) 500000))⟩,
    ⟨248, true, ((mkRat (101921) 250000))⟩,
    ⟨249, true, ((mkRat (2907) 12500))⟩,
    ⟨46, true, ((mkRat (178353) 1000000))⟩,
    ⟨567, true, ((mkRat (136361) 1000000))⟩,
    ⟨569, true, ((mkRat (58611) 500000))⟩,
    ⟨178, true, ((mkRat (30281) 250000))⟩,
    ⟨489, true, ((mkRat (47423) 200000))⟩,
    ⟨236, true, ((mkRat (200207) 1000000))⟩,
    ⟨258, true, ((mkRat (348011) 1000000))⟩,
    ⟨589, true, ((mkRat (232437) 1000000))⟩,
    ⟨689, true, ((mkRat (174907) 1000000))⟩,
    ⟨256, true, ((mkRat (3491) 31250))⟩,
    ⟨356, true, ((mkRat (1209) 8000))⟩,
    ⟨167, true, ((mkRat (18869) 100000))⟩,
    ⟨168, true, ((mkRat (207557) 1000000))⟩,
    ⟨269, true, ((mkRat (4839) 25000))⟩,
    ⟨39, true, ((mkRat (27217) 125000))⟩,
    ⟨568, true, ((mkRat (47401) 500000))⟩,
    ⟨578, true, ((mkRat (4028) 15625))⟩,
    ⟨346, true, ((mkRat (176083) 1000000))⟩,
    ⟨479, true, ((mkRat (45301) 250000))⟩,
    ⟨139, true, ((mkRat (120283) 1000000))⟩,
    ⟨189, true, ((mkRat (138083) 500000))⟩,
    ⟨18, true, ((mkRat (262721) 500000))⟩,
    ⟨26, true, ((mkRat (87713) 250000))⟩,
    ⟨28, true, ((mkRat (587151) 1000000))⟩,
    ⟨36, true, ((mkRat (401093) 1000000))⟩,
    ⟨37, true, ((mkRat (50467) 125000))⟩,
    ⟨457, false, ((mkRat (85331) 125000))⟩,
    ⟨47, true, ((mkRat (28833) 40000))⟩,
    ⟨48, true, ((mkRat (472749) 1000000))⟩,
    ⟨67, true, ((mkRat (322361) 1000000))⟩,
    ⟨69, true, ((mkRat (151611) 500000))⟩,
    ⟨78, true, ((mkRat (27737) 62500))⟩,
    ⟨89, true, ((mkRat (418437) 1000000))⟩,
    ⟨123, true, ((mkRat (386207) 1000000))⟩,
    ⟨138, true, ((mkRat (489449) 1000000))⟩,
    ⟨245, true, ((mkRat (18607) 62500))⟩,
    ⟨247, true, ((mkRat (126691) 250000))⟩,
    ⟨345, true, ((mkRat (26263) 62500))⟩,
    ⟨347, true, ((mkRat (91801) 250000))⟩,
    ⟨348, true, ((mkRat (84623) 200000))⟩,
    ⟨457, true, ((mkRat (451611) 1000000))⟩,
    ⟨467, true, ((mkRat (223579) 1000000))⟩,
    ⟨468, true, ((mkRat (202773) 1000000))⟩,
    ⟨469, true, ((mkRat (3309) 20000))⟩,
    ⟨369, true, ((mkRat (104623) 1000000))⟩,
    ⟨39, false, ((mkRat (429747) 1000000))⟩,
    ⟨149, true, ((mkRat (135509) 1000000))⟩,
    ⟨25, true, ((mkRat (2927) 20000))⟩,
    ⟨46, false, ((mkRat (183817) 500000))⟩,
    ⟨15, true, ((mkRat (23183) 125000))⟩,
    ⟨45, true, ((mkRat (3549) 20000))⟩,
    ⟨345, false, ((mkRat (9542) 15625))⟩,
    ⟨16, true, ((mkRat (225501) 1000000))⟩,
    ⟨46, true, ((mkRat (179179) 1000000))⟩,
    ⟨29, true, ((mkRat (9483) 40000))⟩,
    ⟨169, true, ((mkRat (10807) 100000))⟩,
    ⟨89, false, ((mkRat (611349) 1000000))⟩,
    ⟨368, false, ((mkRat (590001) 1000000))⟩,
    ⟨17, true, ((mkRat (92069) 125000))⟩,
    ⟨26, true, ((mkRat (175531) 500000))⟩,
    ⟨27, true, ((mkRat (16923) 40000))⟩,
    ⟨28, true, ((mkRat (587361) 1000000))⟩,
    ⟨38, true, ((mkRat (729173) 1000000))⟩,
    ⟨47, true, ((mkRat (725119) 1000000))⟩,
    ⟨48, true, ((mkRat (59369) 125000))⟩,
    ⟨129, true, ((mkRat (39463) 100000))⟩,
    ⟨368, true, ((mkRat (37253) 100000))⟩,
    ⟨458, true, ((mkRat (15623) 40000))⟩,
    ⟨459, true, ((mkRat (46959) 125000))⟩,
    ⟨25, true, ((mkRat (14649) 100000))⟩,
    ⟨35, true, ((mkRat (31439) 200000))⟩,
    ⟨45, true, ((mkRat (5557) 31250))⟩,
    ⟨134, true, ((mkRat (190457) 1000000))⟩,
    ⟨147, true, ((mkRat (108589) 1000000))⟩,
    ⟨29, true, ((mkRat (237419) 1000000))⟩,
    ⟨234, true, ((mkRat (241611) 1000000))⟩,
    ⟨248, true, ((mkRat (51541) 125000))⟩,
    ⟨249, true, ((mkRat (29307) 125000))⟩,
    ⟨46, true, ((mkRat (179287) 1000000))⟩,
    ⟨567, true, ((mkRat (27621) 200000))⟩,
    ⟨569, true, ((mkRat (118559) 1000000))⟩,
    ⟨178, true, ((mkRat (24487) 200000))⟩,
    ⟨489, true, ((mkRat (120369) 500000))⟩,
    ⟨236, true, ((mkRat (201793) 1000000))⟩,
    ⟨589, true, ((mkRat (23653) 100000))⟩,
    ⟨689, true, ((mkRat (178251) 1000000))⟩,
    ⟨256, true, ((mkRat (22483) 200000))⟩,
    ⟨356, true, ((mkRat (152343) 1000000))⟩,
    ⟨167, true, ((mkRat (47399) 250000))⟩,
    ⟨168, true, ((mkRat (209393) 1000000))⟩,
    ⟨269, true, ((mkRat (487) 2500))⟩,
    ⟨39, true, ((mkRat (217813) 1000000))⟩,
    ⟨568, true, ((mkRat (95717) 1000000))⟩,
    ⟨578, true, ((mkRat (32811) 125000))⟩,
    ⟨346, true, ((mkRat (177841) 1000000))⟩,
    ⟨179, true, ((mkRat (94859) 500000))⟩,
    ⟨479, true, ((mkRat (91017) 500000))⟩,
    ⟨139, true, ((mkRat (60169) 500000))⟩,
    ⟨189, true, ((mkRat (70181) 250000))⟩,
    ⟨18, true, ((mkRat (263947) 500000))⟩,
    ⟨26, true, ((mkRat (70381) 200000))⟩,
    ⟨27, true, ((mkRat (423419) 1000000))⟩,
    ⟨36, true, ((mkRat (201269) 500000))⟩,
    ⟨37, true, ((mkRat (403813) 1000000))⟩,
    ⟨457, false, ((mkRat (341127) 500000))⟩,
    ⟨47, true, ((mkRat (725227) 1000000))⟩,
    ⟨48, true, ((mkRat (23753) 50000))⟩,
    ⟨67, true, ((mkRat (64821) 200000))⟩,
    ⟨69, true, ((mkRat (304559) 1000000))⟩,
    ⟨78, true, ((mkRat (56061) 125000))⟩,
    ⟨89, true, ((mkRat (42253) 100000))⟩,
    ⟨123, true, ((mkRat (387793) 1000000))⟩,
    ⟨129, true, ((mkRat (39587) 100000))⟩,
    ⟨138, true, ((mkRat (247031) 500000))⟩,
    ⟨247, true, ((mkRat (50949) 100000))⟩,
    ⟨345, true, ((mkRat (26449) 62500))⟩,
    ⟨347, true, ((mkRat (184017) 500000))⟩,
    ⟨348, true, ((mkRat (213369) 500000))⟩,
    ⟨457, true, ((mkRat (113671) 250000))⟩,
    ⟨467, true, ((mkRat (7021) 31250))⟩,
    ⟨468, true, ((mkRat (20401) 100000))⟩,
    ⟨469, true, ((mkRat (3323) 20000))⟩,
    ⟨369, true, ((mkRat (10463) 100000))⟩,
    ⟨39, false, ((mkRat (212827) 500000))⟩,
    ⟨149, true, ((mkRat (136751) 1000000))⟩,
    ⟨25, true, ((mkRat (917) 6250))⟩,
    ⟨46, false, ((mkRat (365597) 1000000))⟩,
    ⟨15, true, ((mkRat (185877) 1000000))⟩,
    ⟨45, true, ((mkRat (2223) 12500))⟩,
    ⟨345, false, ((mkRat (122011) 200000))⟩,
    ⟨29, true, ((mkRat (11907) 50000))⟩,
    ⟨16, true, ((mkRat (9041) 40000))⟩,
    ⟨46, true, ((mkRat (17999) 100000))⟩,
    ⟨169, true, ((mkRat (13539) 125000))⟩,
    ⟨89, false, ((mkRat (611261) 1000000))⟩,
    ⟨368, false, ((mkRat (294947) 500000))⟩,
    ⟨17, true, ((mkRat (369863) 500000))⟩,
    ⟨26, true, ((mkRat (70427) 200000))⟩,
    ⟨27, true, ((mkRat (21207) 50000))⟩,
    ⟨38, true, ((mkRat (733343) 1000000))⟩,
    ⟨47, true, ((mkRat (728767) 1000000))⟩,
    ⟨48, true, ((mkRat (477) 1000))⟩,
    ⟨129, true, ((mkRat (24757) 62500))⟩,
    ⟨368, true, ((mkRat (375881) 1000000))⟩,
    ⟨458, true, ((mkRat (392727) 1000000))⟩,
    ⟨459, true, ((mkRat (377709) 1000000))⟩,
    ⟨25, true, ((mkRat (73431) 500000))⟩,
    ⟨35, true, ((mkRat (1259) 8000))⟩,
    ⟨45, true, ((mkRat (178161) 1000000))⟩,
    ⟨134, true, ((mkRat (192041) 1000000))⟩,
    ⟨147, true, ((mkRat (108993) 1000000))⟩,
    ⟨29, true, ((mkRat (238563) 1000000))⟩,
    ⟨234, true, ((mkRat (243639) 1000000))⟩,
    ⟨248, true, ((mkRat (416343) 1000000))⟩,
    ⟨46, true, ((mkRat (45021) 250000))⟩,
    ⟨256, true, ((mkRat (7077) 62500))⟩,
    ⟨567, true, ((mkRat (139597) 1000000))⟩,
    ⟨569, true, ((mkRat (59869) 500000))⟩,
    ⟨178, true, ((mkRat (12347) 100000))⟩,
    ⟨489, true, ((mkRat (243947) 1000000))⟩,
    ⟨236, true, ((mkRat (203089) 1000000))⟩,
    ⟨589, true, ((mkRat (239863) 1000000))⟩,
    ⟨689, true, ((mkRat (22631) 125000))⟩,
    ⟨356, true, ((mkRat (76683) 500000))⟩,
    ⟨168, true, ((mkRat (52757) 250000))⟩,
    ⟨269, true, ((mkRat (24477) 125000))⟩,
    ⟨39, true, ((mkRat (54483) 250000))⟩,
    ⟨568, true, ((mkRat (48251) 500000))⟩,
    ⟨578, true, ((mkRat (133123) 500000))⟩,
    ⟨346, true, ((mkRat (179419) 1000000))⟩,
    ⟨179, true, ((mkRat (23811) 125000))⟩,
    ⟨479, true, ((mkRat (5711) 31250))⟩,
    ⟨139, true, ((mkRat (120383) 1000000))⟩,
    ⟨189, true, ((mkRat (14237) 50000))⟩,
    ⟨18, true, ((mkRat (530053) 1000000))⟩,
    ⟨26, true, ((mkRat (176547) 500000))⟩,
    ⟨27, true, ((mkRat (424563) 1000000))⟩,
    ⟨36, true, ((mkRat (403741) 1000000))⟩,
    ⟨37, true, ((mkRat (100983) 250000))⟩,
    ⟨47, true, ((mkRat (728861) 1000000))⟩,
    ⟨48, true, ((mkRat (238547) 500000))⟩,
    ⟨67, true, ((mkRat (325597) 1000000))⟩,
    ⟨69, true, ((mkRat (152869) 500000))⟩,
    ⟨78, true, ((mkRat (226123) 500000))⟩,
    ⟨89, true, ((mkRat (425863) 1000000))⟩,
    ⟨123, true, ((mkRat (389089) 1000000))⟩,
    ⟨129, true, ((mkRat (49641) 125000))⟩,
    ⟨138, true, ((mkRat (498123) 1000000))⟩,
    ⟨245, true, ((mkRat (9351) 31250))⟩,
    ⟨345, true, ((mkRat (85157) 200000))⟩,
    ⟨347, true, ((mkRat (23047) 62500))⟩,
    ⟨348, true, ((mkRat (429947) 1000000))⟩,
    ⟨467, true, ((mkRat (14099) 62500))⟩,
    ⟨468, true, ((mkRat (102551) 500000))⟩,
    ⟨469, true, ((mkRat (166703) 1000000))⟩,
    ⟨359, true, ((mkRat (65229) 500000))⟩,
    ⟨369, true, ((mkRat (104641) 1000000))⟩,
    ⟨39, false, ((mkRat (422321) 1000000))⟩,
    ⟨46, false, ((mkRat (72773) 200000))⟩,
    ⟨15, true, ((mkRat (23279) 125000))⟩,
    ⟨45, true, ((mkRat (7127) 40000))⟩,
    ⟨345, false, ((mkRat (76189) 125000))⟩,
    ⟨29, true, ((mkRat (14951) 62500))⟩,
    ⟨16, true, ((mkRat (226489) 1000000))⟩,
    ⟨46, true, ((mkRat (18071) 100000))⟩,
    ⟨89, false, ((mkRat (611183) 1000000))⟩,
    ⟨27, true, ((mkRat (6644) 15625))⟩,
    ⟨38, true, ((mkRat (147359) 200000))⟩,
    ⟨47, true, ((mkRat (731891) 1000000))⟩,
    ⟨48, true, ((mkRat (119703) 250000))⟩,
    ⟨458, true, ((mkRat (98651) 250000))⟩,
    ⟨459, true, ((mkRat (379441) 1000000))⟩,
    ⟨35, true, ((mkRat (157539) 1000000))⟩,
    ⟨45, true, ((mkRat (178459) 1000000))⟩,
    ⟨134, true, ((mkRat (96713) 500000))⟩,
    ⟨147, true, ((mkRat (1708) 15625))⟩,
    ⟨46, true, ((mkRat (180793) 1000000))⟩,
    ⟨567, true, ((mkRat (1127) 8000))⟩,
    ⟨569, true, ((mkRat (483) 4000))⟩,
    ⟨489, true, ((mkRat (123303) 500000))⟩,
    ⟨236, true, ((mkRat (204203) 1000000))⟩,
    ⟨589, true, ((mkRat (242617) 1000000))⟩,
    ⟨689, true, ((mkRat (183363) 1000000))⟩,
    ⟨356, true, ((mkRat (154243) 1000000))⟩,
    ⟨39, true, ((mkRat (54513) 250000))⟩,
    ⟨568, true, ((mkRat (24299) 250000))⟩,
    ⟨578, true, ((mkRat (8419) 31250))⟩,
    ⟨479, true, ((mkRat (91689) 500000))⟩,
    ⟨156, true, ((mkRat (21327) 200000))⟩,
    ⟨189, true, ((mkRat (288097) 1000000))⟩,
    ⟨36, true, ((mkRat (202391) 500000))⟩,
    ⟨38, true, ((mkRat (147383) 200000))⟩,
    ⟨47, true, ((mkRat (365987) 500000))⟩,
    ⟨48, true, ((mkRat (95779) 200000))⟩,
    ⟨67, true, ((mkRat (523) 1600))⟩,
    ⟨69, true, ((mkRat (1227) 4000))⟩,
    ⟨78, true, ((mkRat (28463) 62500))⟩,
    ⟨123, true, ((mkRat (390203) 1000000))⟩,
    ⟨135, true, ((mkRat (176939) 500000))⟩,
    ⟨347, true, ((mkRat (184689) 500000))⟩,
    ⟨348, true, ((mkRat (216303) 500000))⟩,
    ⟨358, true, ((mkRat (18643) 40000))⟩,
    ⟨368, true, ((mkRat (95251) 250000))⟩,
    ⟨457, true, ((mkRat (459459) 1000000))⟩,
    ⟨458, true, ((mkRat (197649) 500000))⟩,
    ⟨459, true, ((mkRat (380453) 1000000))⟩,
    ⟨467, true, ((mkRat (113177) 500000))⟩,
    ⟨468, true, ((mkRat (20603) 100000))⟩]
theorem bittt_node_rpmpmmpmpmmmmpStage1Records_eq : bittt_node_rpmpmmpmpmmmmpStage1Records = bittt_node_rpmpmmpmpmmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmmmpStage1Area0_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area1_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area2_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area3_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area4_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area5_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area6_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area7_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area8_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area9_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area10_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area11_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area12_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area13_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area14_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area15_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area16_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area17_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area18_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area19_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area20_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area21_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area22_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area23_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area24_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area25_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area26_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area27_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area28_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area29_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area30_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area31_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area32_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area33_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area34_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area35_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area36_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area37_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area38_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area39_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area40_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area41_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area42_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area43_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area44_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area45_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area46_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area47_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area48_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area49_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (588,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area50_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (600,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area51_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (612,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area52_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (624,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area53_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (636,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area54_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (648,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area55_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (660,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area56_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (672,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area57_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (684,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area58_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (696,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area59_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (708,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area60_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (720,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area61_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (732,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area62_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (744,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area63_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (756,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area64_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (768,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area65_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (780,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area66_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records (792,9) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Area_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.area.check .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 12), (672, 12), (684, 12), (696, 12), (708, 12), (720, 12), (732, 12), (744, 12), (756, 12), (768, 12), (780, 12), (792, 9)] bittt_node_rpmpmmpmpmmmmpStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmpStage1Area0_checked, bittt_node_rpmpmmpmpmmmmpStage1Area1_checked, bittt_node_rpmpmmpmpmmmmpStage1Area2_checked, bittt_node_rpmpmmpmpmmmmpStage1Area3_checked, bittt_node_rpmpmmpmpmmmmpStage1Area4_checked, bittt_node_rpmpmmpmpmmmmpStage1Area5_checked, bittt_node_rpmpmmpmpmmmmpStage1Area6_checked, bittt_node_rpmpmmpmpmmmmpStage1Area7_checked, bittt_node_rpmpmmpmpmmmmpStage1Area8_checked, bittt_node_rpmpmmpmpmmmmpStage1Area9_checked, bittt_node_rpmpmmpmpmmmmpStage1Area10_checked, bittt_node_rpmpmmpmpmmmmpStage1Area11_checked, bittt_node_rpmpmmpmpmmmmpStage1Area12_checked, bittt_node_rpmpmmpmpmmmmpStage1Area13_checked, bittt_node_rpmpmmpmpmmmmpStage1Area14_checked, bittt_node_rpmpmmpmpmmmmpStage1Area15_checked, bittt_node_rpmpmmpmpmmmmpStage1Area16_checked, bittt_node_rpmpmmpmpmmmmpStage1Area17_checked, bittt_node_rpmpmmpmpmmmmpStage1Area18_checked, bittt_node_rpmpmmpmpmmmmpStage1Area19_checked, bittt_node_rpmpmmpmpmmmmpStage1Area20_checked, bittt_node_rpmpmmpmpmmmmpStage1Area21_checked, bittt_node_rpmpmmpmpmmmmpStage1Area22_checked, bittt_node_rpmpmmpmpmmmmpStage1Area23_checked, bittt_node_rpmpmmpmpmmmmpStage1Area24_checked, bittt_node_rpmpmmpmpmmmmpStage1Area25_checked, bittt_node_rpmpmmpmpmmmmpStage1Area26_checked, bittt_node_rpmpmmpmpmmmmpStage1Area27_checked, bittt_node_rpmpmmpmpmmmmpStage1Area28_checked, bittt_node_rpmpmmpmpmmmmpStage1Area29_checked, bittt_node_rpmpmmpmpmmmmpStage1Area30_checked, bittt_node_rpmpmmpmpmmmmpStage1Area31_checked, bittt_node_rpmpmmpmpmmmmpStage1Area32_checked, bittt_node_rpmpmmpmpmmmmpStage1Area33_checked, bittt_node_rpmpmmpmpmmmmpStage1Area34_checked, bittt_node_rpmpmmpmpmmmmpStage1Area35_checked, bittt_node_rpmpmmpmpmmmmpStage1Area36_checked, bittt_node_rpmpmmpmpmmmmpStage1Area37_checked, bittt_node_rpmpmmpmpmmmmpStage1Area38_checked, bittt_node_rpmpmmpmpmmmmpStage1Area39_checked, bittt_node_rpmpmmpmpmmmmpStage1Area40_checked, bittt_node_rpmpmmpmpmmmmpStage1Area41_checked, bittt_node_rpmpmmpmpmmmmpStage1Area42_checked, bittt_node_rpmpmmpmpmmmmpStage1Area43_checked, bittt_node_rpmpmmpmpmmmmpStage1Area44_checked, bittt_node_rpmpmmpmpmmmmpStage1Area45_checked, bittt_node_rpmpmmpmpmmmmpStage1Area46_checked, bittt_node_rpmpmmpmpmmmmpStage1Area47_checked, bittt_node_rpmpmmpmpmmmmpStage1Area48_checked, bittt_node_rpmpmmpmpmmmmpStage1Area49_checked, bittt_node_rpmpmmpmpmmmmpStage1Area50_checked, bittt_node_rpmpmmpmpmmmmpStage1Area51_checked, bittt_node_rpmpmmpmpmmmmpStage1Area52_checked, bittt_node_rpmpmmpmpmmmmpStage1Area53_checked, bittt_node_rpmpmmpmpmmmmpStage1Area54_checked, bittt_node_rpmpmmpmpmmmmpStage1Area55_checked, bittt_node_rpmpmmpmpmmmmpStage1Area56_checked, bittt_node_rpmpmmpmpmmmmpStage1Area57_checked, bittt_node_rpmpmmpmpmmmmpStage1Area58_checked, bittt_node_rpmpmmpmpmmmmpStage1Area59_checked, bittt_node_rpmpmmpmpmmmmpStage1Area60_checked, bittt_node_rpmpmmpmpmmmmpStage1Area61_checked, bittt_node_rpmpmmpmpmmmmpStage1Area62_checked, bittt_node_rpmpmmpmpmmmmpStage1Area63_checked, bittt_node_rpmpmmpmpmmmmpStage1Area64_checked, bittt_node_rpmpmmpmpmmmmpStage1Area65_checked, bittt_node_rpmpmmpmpmmmmpStage1Area66_checked]

theorem bittt_node_rpmpmmpmpmmmmpStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Factors3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Factors4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors (32,5)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Factors_checked : bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmpStage1Factors0_checked, bittt_node_rpmpmmpmpmmmmpStage1Factors1_checked, bittt_node_rpmpmmpmpmmmmpStage1Factors2_checked, bittt_node_rpmpmmpmpmmmmpStage1Factors3_checked, bittt_node_rpmpmmpmpmmmmpStage1Factors4_checked]

def bittt_node_rpmpmmpmpmmmmpStage1CutData1 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox1 : Box := [((mkRat (788009) 1000000), (mkRat (99801) 100000)), ((mkRat (347) 500), (mkRat (991559) 1000000)), ((mkRat (122207) 1000000), (mkRat (201153) 500000)), ((mkRat (18637) 200000), (mkRat (49523) 125000)), ((mkRat (25727) 125000), (mkRat (243463) 500000)), ((mkRat (98177) 500000), (mkRat (248801) 500000)), ((mkRat (244291) 1000000), (mkRat (10887) 20000)), ((mkRat (219561) 500000), (mkRat (372623) 500000)), ((mkRat (48681) 62500), 1), ((mkRat (503593) 1000000), (mkRat (88191) 100000)), ((mkRat (114911) 200000), (mkRat (880707) 1000000)), ((mkRat (795731) 1000000), 1), ((mkRat (11314) 15625), (mkRat (8807) 10000)), ((mkRat (64603) 200000), (mkRat (344993) 500000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1CutData1 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData2 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox2 : Box := [((mkRat (788009) 1000000), (mkRat (99801) 100000)), ((mkRat (347) 500), (mkRat (991559) 1000000)), ((mkRat (122207) 1000000), (mkRat (201153) 500000)), ((mkRat (18637) 200000), (mkRat (384751) 1000000)), ((mkRat (25727) 125000), (mkRat (243463) 500000)), ((mkRat (98177) 500000), (mkRat (248801) 500000)), ((mkRat (244291) 1000000), (mkRat (10887) 20000)), ((mkRat (219561) 500000), (mkRat (372623) 500000)), ((mkRat (48681) 62500), 1), ((mkRat (111991) 200000), (mkRat (440719) 500000)), ((mkRat (293009) 500000), (mkRat (54849) 62500)), ((mkRat (795731) 1000000), 1), ((mkRat (11314) 15625), (mkRat (8807) 10000)), ((mkRat (64603) 200000), (mkRat (344993) 500000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox1 bittt_node_rpmpmmpmpmmmmpStage1CutData2 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData3 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox3 : Box := [((mkRat (788009) 1000000), (mkRat (970767) 1000000)), ((mkRat (347) 500), (mkRat (991559) 1000000)), ((mkRat (122207) 1000000), (mkRat (201153) 500000)), ((mkRat (18637) 200000), (mkRat (384751) 1000000)), ((mkRat (25727) 125000), (mkRat (243463) 500000)), ((mkRat (98177) 500000), (mkRat (9921) 20000)), ((mkRat (244291) 1000000), (mkRat (10887) 20000)), ((mkRat (219561) 500000), (mkRat (737341) 1000000)), ((mkRat (48681) 62500), 1), ((mkRat (111991) 200000), (mkRat (440719) 500000)), ((mkRat (293009) 500000), (mkRat (54849) 62500)), ((mkRat (795731) 1000000), 1), ((mkRat (11314) 15625), (mkRat (219377) 250000)), ((mkRat (64603) 200000), (mkRat (171403) 250000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox2 bittt_node_rpmpmmpmpmmmmpStage1CutData3 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData4 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox4 : Box := [((mkRat (6327) 8000), (mkRat (970767) 1000000)), ((mkRat (347) 500), (mkRat (991559) 1000000)), ((mkRat (122207) 1000000), (mkRat (201153) 500000)), ((mkRat (18637) 200000), (mkRat (384751) 1000000)), ((mkRat (53759) 250000), (mkRat (243463) 500000)), ((mkRat (208247) 1000000), (mkRat (9921) 20000)), ((mkRat (245719) 1000000), (mkRat (10887) 20000)), ((mkRat (219561) 500000), (mkRat (737341) 1000000)), ((mkRat (48681) 62500), 1), ((mkRat (111991) 200000), (mkRat (440719) 500000)), ((mkRat (293009) 500000), (mkRat (54849) 62500)), ((mkRat (795731) 1000000), 1), ((mkRat (11314) 15625), (mkRat (219377) 250000)), ((mkRat (68667) 200000), (mkRat (171403) 250000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox3 bittt_node_rpmpmmpmpmmmmpStage1CutData4 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData5 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox5 : Box := [((mkRat (6327) 8000), (mkRat (970767) 1000000)), ((mkRat (347) 500), (mkRat (991559) 1000000)), ((mkRat (122207) 1000000), (mkRat (201153) 500000)), ((mkRat (18637) 200000), (mkRat (384751) 1000000)), ((mkRat (53759) 250000), (mkRat (457039) 1000000)), ((mkRat (208247) 1000000), (mkRat (9893) 20000)), ((mkRat (245719) 1000000), (mkRat (10887) 20000)), ((mkRat (445709) 1000000), (mkRat (737341) 1000000)), ((mkRat (48681) 62500), 1), ((mkRat (111991) 200000), (mkRat (440719) 500000)), ((mkRat (293009) 500000), (mkRat (54849) 62500)), ((mkRat (795731) 1000000), 1), ((mkRat (725993) 1000000), (mkRat (219377) 250000)), ((mkRat (68667) 200000), (mkRat (335857) 500000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox4 bittt_node_rpmpmmpmpmmmmpStage1CutData5 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData6 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox6 : Box := [((mkRat (6327) 8000), (mkRat (970767) 1000000)), ((mkRat (347) 500), (mkRat (991559) 1000000)), ((mkRat (122207) 1000000), (mkRat (201153) 500000)), ((mkRat (18637) 200000), (mkRat (384751) 1000000)), ((mkRat (53759) 250000), (mkRat (457039) 1000000)), ((mkRat (208247) 1000000), (mkRat (463927) 1000000)), ((mkRat (245719) 1000000), (mkRat (260419) 500000)), ((mkRat (232233) 500000), (mkRat (365767) 500000)), ((mkRat (48681) 62500), 1), ((mkRat (111991) 200000), (mkRat (440719) 500000)), ((mkRat (293009) 500000), (mkRat (54849) 62500)), ((mkRat (795731) 1000000), 1), ((mkRat (725993) 1000000), (mkRat (219377) 250000)), ((mkRat (68667) 200000), (mkRat (335857) 500000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox5 bittt_node_rpmpmmpmpmmmmpStage1CutData6 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData7 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox7 : Box := [((mkRat (6327) 8000), (mkRat (970767) 1000000)), ((mkRat (347) 500), (mkRat (970767) 1000000)), ((mkRat (122207) 1000000), (mkRat (201153) 500000)), ((mkRat (18637) 200000), (mkRat (191269) 500000)), ((mkRat (53759) 250000), (mkRat (457039) 1000000)), ((mkRat (208247) 1000000), (mkRat (463927) 1000000)), ((mkRat (245719) 1000000), (mkRat (260419) 500000)), ((mkRat (232233) 500000), (mkRat (365767) 500000)), ((mkRat (48681) 62500), 1), ((mkRat (111991) 200000), (mkRat (881427) 1000000)), ((mkRat (293009) 500000), (mkRat (219377) 250000)), ((mkRat (80853) 100000), 1), ((mkRat (725993) 1000000), (mkRat (219377) 250000)), ((mkRat (68667) 200000), (mkRat (335857) 500000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox6 bittt_node_rpmpmmpmpmmmmpStage1CutData7 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData8 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox8 : Box := [((mkRat (6327) 8000), (mkRat (970767) 1000000)), ((mkRat (347) 500), (mkRat (970767) 1000000)), ((mkRat (134219) 1000000), (mkRat (201153) 500000)), ((mkRat (479) 5000), (mkRat (191269) 500000)), ((mkRat (53759) 250000), (mkRat (457039) 1000000)), ((mkRat (208247) 1000000), (mkRat (463927) 1000000)), ((mkRat (245719) 1000000), (mkRat (260419) 500000)), ((mkRat (232233) 500000), (mkRat (365767) 500000)), ((mkRat (784153) 1000000), 1), ((mkRat (571967) 1000000), (mkRat (881427) 1000000)), ((mkRat (293009) 500000), (mkRat (219377) 250000)), ((mkRat (80853) 100000), 1), ((mkRat (725993) 1000000), (mkRat (219377) 250000)), ((mkRat (68667) 200000), (mkRat (335857) 500000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox7 bittt_node_rpmpmmpmpmmmmpStage1CutData8 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData9 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox9 : Box := [((mkRat (6327) 8000), (mkRat (970767) 1000000)), ((mkRat (347) 500), (mkRat (970767) 1000000)), ((mkRat (134219) 1000000), (mkRat (201153) 500000)), ((mkRat (96081) 1000000), (mkRat (187933) 500000)), ((mkRat (53759) 250000), (mkRat (457039) 1000000)), ((mkRat (208247) 1000000), (mkRat (463927) 1000000)), ((mkRat (245719) 1000000), (mkRat (260419) 500000)), ((mkRat (232233) 500000), (mkRat (365767) 500000)), ((mkRat (784153) 1000000), 1), ((mkRat (571967) 1000000), (mkRat (880687) 1000000)), ((mkRat (74469) 125000), (mkRat (875537) 1000000)), ((mkRat (80853) 100000), 1), ((mkRat (725993) 1000000), (mkRat (219377) 250000)), ((mkRat (68667) 200000), (mkRat (335857) 500000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox8 bittt_node_rpmpmmpmpmmmmpStage1CutData9 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData10 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox10 : Box := [((mkRat (792767) 1000000), (mkRat (957907) 1000000)), ((mkRat (347) 500), (mkRat (970767) 1000000)), ((mkRat (134219) 1000000), (mkRat (201153) 500000)), ((mkRat (96081) 1000000), (mkRat (187933) 500000)), ((mkRat (53759) 250000), (mkRat (457039) 1000000)), ((mkRat (208247) 1000000), (mkRat (463927) 1000000)), ((mkRat (63469) 250000), (mkRat (260419) 500000)), ((mkRat (232233) 500000), (mkRat (365767) 500000)), ((mkRat (784153) 1000000), 1), ((mkRat (571967) 1000000), (mkRat (880687) 1000000)), ((mkRat (74469) 125000), (mkRat (875537) 1000000)), ((mkRat (80853) 100000), 1), ((mkRat (725993) 1000000), (mkRat (437707) 500000)), ((mkRat (356433) 1000000), (mkRat (335857) 500000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox9 bittt_node_rpmpmmpmpmmmmpStage1CutData10 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData11 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox11 : Box := [((mkRat (792767) 1000000), (mkRat (957907) 1000000)), ((mkRat (347) 500), (mkRat (970767) 1000000)), ((mkRat (134219) 1000000), (mkRat (201153) 500000)), ((mkRat (96081) 1000000), (mkRat (187933) 500000)), ((mkRat (110839) 500000), (mkRat (457039) 1000000)), ((mkRat (215993) 1000000), (mkRat (463927) 1000000)), ((mkRat (63469) 250000), (mkRat (260419) 500000)), ((mkRat (232233) 500000), (mkRat (361927) 500000)), ((mkRat (784153) 1000000), 1), ((mkRat (571967) 1000000), (mkRat (880687) 1000000)), ((mkRat (74469) 125000), (mkRat (875537) 1000000)), ((mkRat (80853) 100000), 1), ((mkRat (364123) 500000), (mkRat (437707) 500000)), ((mkRat (356433) 1000000), (mkRat (670943) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox10 bittt_node_rpmpmmpmpmmmmpStage1CutData11 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData12 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox12 : Box := [((mkRat (792767) 1000000), (mkRat (957907) 1000000)), ((mkRat (347) 500), (mkRat (957907) 1000000)), ((mkRat (134219) 1000000), (mkRat (201153) 500000)), ((mkRat (96081) 1000000), (mkRat (187933) 500000)), ((mkRat (110839) 500000), (mkRat (112479) 250000)), ((mkRat (215993) 1000000), (mkRat (57349) 125000)), ((mkRat (63469) 250000), (mkRat (102491) 200000)), ((mkRat (472083) 1000000), (mkRat (361927) 500000)), ((mkRat (784153) 1000000), 1), ((mkRat (571967) 1000000), (mkRat (880687) 1000000)), ((mkRat (74469) 125000), (mkRat (875537) 1000000)), ((mkRat (80853) 100000), 1), ((mkRat (364123) 500000), (mkRat (437707) 500000)), ((mkRat (356433) 1000000), (mkRat (670943) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox11 bittt_node_rpmpmmpmpmmmmpStage1CutData12 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData13 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox13 : Box := [((mkRat (792767) 1000000), (mkRat (957907) 1000000)), ((mkRat (347) 500), (mkRat (957907) 1000000)), ((mkRat (134219) 1000000), (mkRat (80077) 200000)), ((mkRat (96081) 1000000), (mkRat (93493) 250000)), ((mkRat (110839) 500000), (mkRat (112479) 250000)), ((mkRat (215993) 1000000), (mkRat (57349) 125000)), ((mkRat (63469) 250000), (mkRat (102491) 200000)), ((mkRat (472083) 1000000), (mkRat (361927) 500000)), ((mkRat (784153) 1000000), 1), ((mkRat (571967) 1000000), (mkRat (220167) 250000)), ((mkRat (74469) 125000), (mkRat (437707) 500000)), ((mkRat (204219) 250000), 1), ((mkRat (364123) 500000), (mkRat (437707) 500000)), ((mkRat (356433) 1000000), (mkRat (670943) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut13_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox12 bittt_node_rpmpmmpmpmmmmpStage1CutData13 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData14 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox14 : Box := [((mkRat (792767) 1000000), (mkRat (957907) 1000000)), ((mkRat (347) 500), (mkRat (957907) 1000000)), ((mkRat (139889) 1000000), (mkRat (80077) 200000)), ((mkRat (10153) 100000), (mkRat (93493) 250000)), ((mkRat (110839) 500000), (mkRat (112479) 250000)), ((mkRat (215993) 1000000), (mkRat (57349) 125000)), ((mkRat (63469) 250000), (mkRat (102491) 200000)), ((mkRat (472083) 1000000), (mkRat (361927) 500000)), ((mkRat (398079) 500000), 1), ((mkRat (577637) 1000000), (mkRat (220167) 250000)), ((mkRat (74469) 125000), (mkRat (437707) 500000)), ((mkRat (204219) 250000), 1), ((mkRat (364123) 500000), (mkRat (437707) 500000)), ((mkRat (356433) 1000000), (mkRat (670943) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut14_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox13 bittt_node_rpmpmmpmpmmmmpStage1CutData14 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData15 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox15 : Box := [((mkRat (792767) 1000000), (mkRat (950353) 1000000)), ((mkRat (347) 500), (mkRat (957907) 1000000)), ((mkRat (139889) 1000000), (mkRat (80077) 200000)), ((mkRat (10153) 100000), (mkRat (92873) 250000)), ((mkRat (110839) 500000), (mkRat (112479) 250000)), ((mkRat (215993) 1000000), (mkRat (57349) 125000)), ((mkRat (63469) 250000), (mkRat (102491) 200000)), ((mkRat (472083) 1000000), (mkRat (361927) 500000)), ((mkRat (398079) 500000), 1), ((mkRat (577637) 1000000), (mkRat (879679) 1000000)), ((mkRat (120899) 200000), (mkRat (874457) 1000000)), ((mkRat (204219) 250000), 1), ((mkRat (364123) 500000), (mkRat (437707) 500000)), ((mkRat (356433) 1000000), (mkRat (670943) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut15_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox14 bittt_node_rpmpmmpmpmmmmpStage1CutData15 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData16 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox16 : Box := [((mkRat (793787) 1000000), (mkRat (950353) 1000000)), ((mkRat (347) 500), (mkRat (957907) 1000000)), ((mkRat (139889) 1000000), (mkRat (80077) 200000)), ((mkRat (10153) 100000), (mkRat (92873) 250000)), ((mkRat (110839) 500000), (mkRat (112479) 250000)), ((mkRat (215993) 1000000), (mkRat (57349) 125000)), ((mkRat (63469) 250000), (mkRat (102491) 200000)), ((mkRat (472083) 1000000), (mkRat (361927) 500000)), ((mkRat (398079) 500000), 1), ((mkRat (577637) 1000000), (mkRat (879679) 1000000)), ((mkRat (151433) 250000), (mkRat (874457) 1000000)), ((mkRat (204219) 250000), 1), ((mkRat (365127) 500000), (mkRat (874289) 1000000)), ((mkRat (181871) 500000), (mkRat (670943) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut16_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox15 bittt_node_rpmpmmpmpmmmmpStage1CutData16 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData17 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 80).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox17 : Box := [((mkRat (793787) 1000000), (mkRat (950353) 1000000)), ((mkRat (347) 500), (mkRat (957907) 1000000)), ((mkRat (139889) 1000000), (mkRat (80077) 200000)), ((mkRat (10153) 100000), (mkRat (92873) 250000)), ((mkRat (14181) 62500), (mkRat (112479) 250000)), ((mkRat (221049) 1000000), (mkRat (57349) 125000)), ((mkRat (26247) 100000), (mkRat (102491) 200000)), ((mkRat (472083) 1000000), (mkRat (713003) 1000000)), ((mkRat (398079) 500000), 1), ((mkRat (577637) 1000000), (mkRat (879679) 1000000)), ((mkRat (151433) 250000), (mkRat (874457) 1000000)), ((mkRat (204219) 250000), 1), ((mkRat (365127) 500000), (mkRat (173799) 200000)), ((mkRat (181871) 500000), (mkRat (670943) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut17_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox16 bittt_node_rpmpmmpmpmmmmpStage1CutData17 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox17 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData18 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 85).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox18 : Box := [((mkRat (793787) 1000000), (mkRat (950353) 1000000)), ((mkRat (347) 500), (mkRat (957907) 1000000)), ((mkRat (139889) 1000000), (mkRat (80077) 200000)), ((mkRat (10153) 100000), (mkRat (92873) 250000)), ((mkRat (14181) 62500), (mkRat (446277) 1000000)), ((mkRat (221049) 1000000), (mkRat (225203) 500000)), ((mkRat (26247) 100000), (mkRat (254271) 500000)), ((mkRat (472083) 1000000), (mkRat (713003) 1000000)), ((mkRat (398079) 500000), 1), ((mkRat (577637) 1000000), (mkRat (879679) 1000000)), ((mkRat (151433) 250000), (mkRat (874457) 1000000)), ((mkRat (204219) 250000), 1), ((mkRat (73093) 100000), (mkRat (173799) 200000)), ((mkRat (181871) 500000), (mkRat (83779) 125000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut18_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox17 bittt_node_rpmpmmpmpmmmmpStage1CutData18 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox18 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData19 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 90).take 5
def bittt_node_rpmpmmpmpmmmmpStage1CutBox19 : Box := [((mkRat (793787) 1000000), (mkRat (950353) 1000000)), ((mkRat (347) 500), (mkRat (950353) 1000000)), ((mkRat (139889) 1000000), (mkRat (99187) 250000)), ((mkRat (10153) 100000), (mkRat (73969) 200000)), ((mkRat (14181) 62500), (mkRat (446277) 1000000)), ((mkRat (221049) 1000000), (mkRat (225203) 500000)), ((mkRat (26247) 100000), (mkRat (254271) 500000)), ((mkRat (478487) 1000000), (mkRat (713003) 1000000)), ((mkRat (398079) 500000), 1), ((mkRat (577637) 1000000), (mkRat (879679) 1000000)), ((mkRat (151433) 250000), (mkRat (874289) 1000000)), ((mkRat (204219) 250000), 1), ((mkRat (73093) 100000), (mkRat (173799) 200000)), ((mkRat (181871) 500000), (mkRat (83779) 125000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut19_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox18 bittt_node_rpmpmmpmpmmmmpStage1CutData19 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox19 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpStage1CutData20 : List Cut := (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates.drop 95).take 1
def bittt_node_rpmpmmpmpmmmmpStage1CutBox20 : Box := [((mkRat (793787) 1000000), (mkRat (950353) 1000000)), ((mkRat (347) 500), (mkRat (950353) 1000000)), ((mkRat (139889) 1000000), (mkRat (99187) 250000)), ((mkRat (10153) 100000), (mkRat (73969) 200000)), ((mkRat (14181) 62500), (mkRat (446277) 1000000)), ((mkRat (221049) 1000000), (mkRat (225203) 500000)), ((mkRat (26247) 100000), (mkRat (254271) 500000)), ((mkRat (478487) 1000000), (mkRat (713003) 1000000)), ((mkRat (398079) 500000), 1), ((mkRat (577637) 1000000), (mkRat (879653) 1000000)), ((mkRat (151433) 250000), (mkRat (874289) 1000000)), ((mkRat (204219) 250000), 1), ((mkRat (73093) 100000), (mkRat (173799) 200000)), ((mkRat (181871) 500000), (mkRat (83779) 125000))]
theorem bittt_node_rpmpmmpmpmmmmpStage1Cut20_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1CutBox19 bittt_node_rpmpmmpmpmmmmpStage1CutData20 = some bittt_node_rpmpmmpmpmmmmpStage1CutBox20 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates = some bittt_node_rpmpmmpmpmmmmpStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmmmmpStage1CutData1 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData2 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData3 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData4 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData5 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData6 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData7 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData8 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData9 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData10 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData11 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData12 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData13 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData14 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData15 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData16 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData17 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData18 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData19 ++ (bittt_node_rpmpmmpmpmmmmpStage1CutData20)))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpmmmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmmmmpStage1CutBox20 = bittt_node_rpmpmmpmpmmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1Input updates = some bittt_node_rpmpmmpmpmmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut16_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut17_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut18_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmpStage1Cut19_checked (bittt_node_rpmpmmpmpmmmmpStage1Cut20_checked)))))))))))))))))))))

theorem bittt_node_rpmpmmpmpmmmmpStage1Coordinate_checked :
    bittt_node_rpmpmmpmpmmmmpStage1.coordinate.check .bittt bittt_node_rpmpmmpmpmmmmpStage1Input bittt_node_rpmpmmpmpmmmmpStage1Facts6 bittt_node_rpmpmmpmpmmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmmmmpStage1Factors_checked bittt_node_rpmpmmpmpmmmmpStage1Cuts_checked

theorem bittt_node_rpmpmmpmpmmmmpStage1_checked : bittt_node_rpmpmmpmpmmmmpStage1.check .bittt bittt_node_rpmpmmpmpmmmmpStage1Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmmmmpStage1Signs_checked bittt_node_rpmpmmpmpmmmmpStage1Area_checked (bittt_node_rpmpmmpmpmmmmpStage1Records_eq ▸ bittt_node_rpmpmmpmpmmmmpStage1Coordinate_checked)

def bittt_node_rpmpmmpmpmmmmpEndInput : Box := [((mkRat (793787) 1000000), (mkRat (950353) 1000000)), ((mkRat (347) 500), (mkRat (950353) 1000000)), ((mkRat (139889) 1000000), (mkRat (99187) 250000)), ((mkRat (10153) 100000), (mkRat (73969) 200000)), ((mkRat (14181) 62500), (mkRat (446277) 1000000)), ((mkRat (221049) 1000000), (mkRat (225203) 500000)), ((mkRat (26247) 100000), (mkRat (254271) 500000)), ((mkRat (478487) 1000000), (mkRat (713003) 1000000)), ((mkRat (398079) 500000), 1), ((mkRat (577637) 1000000), (mkRat (879653) 1000000)), ((mkRat (151433) 250000), (mkRat (874289) 1000000)), ((mkRat (204219) 250000), 1), ((mkRat (73093) 100000), (mkRat (173799) 200000)), ((mkRat (181871) 500000), (mkRat (83779) 125000))]

def bittt_node_rpmpmmpmpmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpmpmmmmpEndSignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmmpEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmmpEndFacts1 : List SFact := bittt_node_rpmpmmpmpmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpEndFacts0
theorem bittt_node_rpmpmmpmpmmmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts0 bittt_node_rpmpmmpmpmmmmpEndSignData1 = some bittt_node_rpmpmmpmpmmmmpEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpEndSignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmmpEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmmpEndFacts2 : List SFact := bittt_node_rpmpmmpmpmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpEndFacts1
theorem bittt_node_rpmpmmpmpmmmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts1 bittt_node_rpmpmmpmpmmmmpEndSignData2 = some bittt_node_rpmpmmpmpmmmmpEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpEndSignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmmpEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmmpEndFacts3 : List SFact := bittt_node_rpmpmmpmpmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpEndFacts2
theorem bittt_node_rpmpmmpmpmmmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts2 bittt_node_rpmpmmpmpmmmmpEndSignData3 = some bittt_node_rpmpmmpmpmmmmpEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpEndSignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmmpEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmmpEndFacts4 : List SFact := bittt_node_rpmpmmpmpmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpEndFacts3
theorem bittt_node_rpmpmmpmpmmmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts3 bittt_node_rpmpmmpmpmmmmpEndSignData4 = some bittt_node_rpmpmmpmpmmmmpEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpEndSignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmmpEnd.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmmpEndFacts5 : List SFact := bittt_node_rpmpmmpmpmmmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpEndFacts4
theorem bittt_node_rpmpmmpmpmmmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts4 bittt_node_rpmpmmpmpmmmmpEndSignData5 = some bittt_node_rpmpmmpmpmmmmpEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmpEndSignData6 : List SignStep := (bittt_node_rpmpmmpmpmmmmpEnd.signs.drop 40).take 4
def bittt_node_rpmpmmpmpmmmmpEndFacts6 : List SFact := bittt_node_rpmpmmpmpmmmmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmpEndFacts5
theorem bittt_node_rpmpmmpmpmmmmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts5 bittt_node_rpmpmmpmpmmmmpEndSignData6 = some bittt_node_rpmpmmpmpmmmmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts0 bittt_node_rpmpmmpmpmmmmpEnd.signs = some bittt_node_rpmpmmpmpmmmmpEndFacts6 := by
  let chunks := bittt_node_rpmpmmpmpmmmmpEndSignData1 ++ (bittt_node_rpmpmmpmpmmmmpEndSignData2 ++ (bittt_node_rpmpmmpmpmmmmpEndSignData3 ++ (bittt_node_rpmpmmpmpmmmmpEndSignData4 ++ (bittt_node_rpmpmmpmpmmmmpEndSignData5 ++ (bittt_node_rpmpmmpmpmmmmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts0 steps = some bittt_node_rpmpmmpmpmmmmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmmpEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmpEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmpEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmpEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmpEndSigns5_checked (bittt_node_rpmpmmpmpmmmmpEndSigns6_checked))))))

theorem bittt_node_rpmpmmpmpmmmmpEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndSeeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndSeeds8_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndSeeds9_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpEnd.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndSeeds10_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpEnd.area.seeds (80,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndSeeds11_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmpEnd.area.seeds (88,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndSeeds_checked : bittt_node_rpmpmmpmpmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 8), (88, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmpEndSeeds0_checked, bittt_node_rpmpmmpmpmmmmpEndSeeds1_checked, bittt_node_rpmpmmpmpmmmmpEndSeeds2_checked, bittt_node_rpmpmmpmpmmmmpEndSeeds3_checked, bittt_node_rpmpmmpmpmmmmpEndSeeds4_checked, bittt_node_rpmpmmpmpmmmmpEndSeeds5_checked, bittt_node_rpmpmmpmpmmmmpEndSeeds6_checked, bittt_node_rpmpmmpmpmmmmpEndSeeds7_checked, bittt_node_rpmpmmpmpmmmmpEndSeeds8_checked, bittt_node_rpmpmmpmpmmmmpEndSeeds9_checked, bittt_node_rpmpmmpmpmmmmpEndSeeds10_checked, bittt_node_rpmpmmpmpmmmmpEndSeeds11_checked]

def bittt_node_rpmpmmpmpmmmmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (275444089) 500000000))⟩,
    ⟨13, true, ((mkRat (793787) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (11256693447) 62500000000))⟩,
    ⟨16, true, ((mkRat (20834527389) 100000000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (120205546771) 250000000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (48541483) 500000000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (76704003) 500000000))⟩,
    ⟨28, true, ((mkRat (70863993) 125000000))⟩,
    ⟨29, true, ((mkRat (63109237) 250000000))⟩,
    ⟨34, true, ((mkRat (42663236797) 50000000000))⟩,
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
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨128, true, ((mkRat (89761791203) 200000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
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
    ⟨12, false, ((mkRat (903170824609) 1000000000000))⟩,
    ⟨13, false, ((mkRat (950353) 1000000))⟩,
    ⟨17, false, ((mkRat (950353) 1000000))⟩,
    ⟨18, false, ((mkRat (830883174017) 1000000000000))⟩,
    ⟨19, false, ((mkRat (165170401047) 200000000000))⟩,
    ⟨23, false, ((mkRat (94262663011) 250000000000))⟩,
    ⟨24, false, ((mkRat (950353) 1000000))⟩,
    ⟨26, false, ((mkRat (677604540059) 1000000000000))⟩,
    ⟨27, false, ((mkRat (835980867509) 1000000000000))⟩,
    ⟨34, false, ((mkRat (98579706983) 100000000000))⟩,
    ⟨38, false, ((mkRat (228816189063) 250000000000))⟩,
    ⟨47, false, ((mkRat (94135251539) 100000000000))⟩,
    ⟨48, false, ((mkRat (19783789493) 25000000000))⟩,
    ⟨49, false, ((mkRat (41603213737) 50000000000))⟩,
    ⟨78, false, ((mkRat (162526696179) 250000000000))⟩,
    ⟨123, false, ((mkRat (56615113) 100000000))⟩,
    ⟨124, false, ((mkRat (122388324051) 250000000000))⟩,
    ⟨127, false, ((mkRat (1126609) 1250000))⟩,
    ⟨128, false, ((mkRat (27811699551) 31250000000))⟩,
    ⟨135, false, ((mkRat (7546165499) 12500000000))⟩,
    ⟨137, false, ((mkRat (184941) 250000))⟩,
    ⟨138, false, ((mkRat (388954414261) 500000000000))⟩,
    ⟨178, false, ((mkRat (7903811347) 20000000000))⟩,
    ⟨247, false, ((mkRat (82716801291) 100000000000))⟩,
    ⟨248, false, ((mkRat (772759) 1000000))⟩,
    ⟨278, false, ((mkRat (95911302751) 250000000000))⟩,
    ⟨347, false, ((mkRat (16616394027) 25000000000))⟩,
    ⟨348, false, ((mkRat (664658516249) 1000000000000))⟩,
    ⟨357, false, ((mkRat (8936164179) 15625000000))⟩,
    ⟨458, false, ((mkRat (601941395809) 1000000000000))⟩,
    ⟨36, false, ((mkRat (40563) 62500))⟩,
    ⟨26, true, ((mkRat (21213) 62500))⟩,
    ⟨27, true, ((mkRat (109609) 250000))⟩,
    ⟨39, false, ((mkRat (108653) 200000))⟩,
    ⟨35, true, ((mkRat (130553) 1000000))⟩,
    ⟨45, true, ((mkRat (8811) 62500))⟩,
    ⟨36, true, ((mkRat (296503) 1000000))⟩,
    ⟨35, true, ((mkRat (13919) 100000))⟩,
    ⟨16, true, ((mkRat (44177) 200000))⟩,
    ⟨134, true, ((mkRat (30019) 250000))⟩,
    ⟨167, true, ((mkRat (159831) 1000000))⟩,
    ⟨147, true, ((mkRat (4067) 40000))⟩,
    ⟨138, true, ((mkRat (30919) 100000))⟩,
    ⟨234, true, ((mkRat (162687) 1000000))⟩,
    ⟨39, true, ((mkRat (43299) 200000))⟩,
    ⟨134, true, ((mkRat (16633) 125000))⟩,
    ⟨249, true, ((mkRat (180003) 1000000))⟩,
    ⟨178, true, ((mkRat (98697) 1000000))⟩,
    ⟨139, true, ((mkRat (50883) 500000))⟩,
    ⟨489, true, ((mkRat (33313) 200000))⟩,
    ⟨346, true, ((mkRat (3357) 25000))⟩,
    ⟨236, true, ((mkRat (4309) 25000))⟩,
    ⟨256, true, ((mkRat (110341) 1000000))⟩,
    ⟨356, true, ((mkRat (8133) 62500))⟩,
    ⟨346, true, ((mkRat (29497) 200000))⟩,
    ⟨567, true, ((mkRat (54883) 500000))⟩,
    ⟨578, true, ((mkRat (36601) 250000))⟩,
    ⟨46, true, ((mkRat (329) 2000))⟩,
    ⟨469, true, ((mkRat (124593) 1000000))⟩,
    ⟨169, true, ((mkRat (53367) 500000))⟩,
    ⟨259, true, ((mkRat (4413) 31250))⟩,
    ⟨269, true, ((mkRat (34757) 200000))⟩,
    ⟨39, true, ((mkRat (44651) 200000))⟩,
    ⟨179, true, ((mkRat (172451) 1000000))⟩,
    ⟨479, true, ((mkRat (169383) 1000000))⟩,
    ⟨139, true, ((mkRat (120827) 1000000))⟩,
    ⟨189, true, ((mkRat (92607) 500000))⟩,
    ⟨468, true, ((mkRat (30291) 250000))⟩,
    ⟨156, true, ((mkRat (19943) 200000))⟩,
    ⟨589, true, ((mkRat (69309) 500000))⟩,
    ⟨689, true, ((mkRat (107361) 1000000))⟩,
    ⟨36, false, ((mkRat (159117) 250000))⟩,
    ⟨26, true, ((mkRat (356749) 1000000))⟩,
    ⟨36, true, ((mkRat (181159) 500000))⟩,
    ⟨37, true, ((mkRat (81851) 200000))⟩,
    ⟨89, false, ((mkRat (59901) 100000))⟩,
    ⟨48, true, ((mkRat (47333) 125000))⟩,
    ⟨67, true, ((mkRat (147883) 500000))⟩,
    ⟨78, true, ((mkRat (83101) 250000))⟩,
    ⟨89, true, ((mkRat (162309) 500000))⟩,
    ⟨123, true, ((mkRat (8959) 25000))⟩,
    ⟨129, true, ((mkRat (373519) 1000000))⟩,
    ⟨137, true, ((mkRat (193139) 500000))⟩,
    ⟨138, true, ((mkRat (399041) 1000000))⟩,
    ⟨157, true, ((mkRat (11541) 31250))⟩,
    ⟨159, true, ((mkRat (299449) 1000000))⟩,
    ⟨245, true, ((mkRat (296341) 1000000))⟩,
    ⟨247, true, ((mkRat (221193) 500000))⟩,
    ⟨257, true, ((mkRat (20451) 62500))⟩,
    ⟨345, true, ((mkRat (370613) 1000000))⟩,
    ⟨347, true, ((mkRat (355383) 1000000))⟩,
    ⟨348, true, ((mkRat (70513) 200000))⟩,
    ⟨368, true, ((mkRat (293361) 1000000))⟩,
    ⟨458, true, ((mkRat (76791) 250000))⟩,
    ⟨459, true, ((mkRat (310593) 1000000))⟩,
    ⟨467, true, ((mkRat (109303) 500000))⟩,
    ⟨468, true, ((mkRat (181283) 1000000))⟩,
    ⟨469, true, ((mkRat (37953) 250000))⟩,
    ⟨35, true, ((mkRat (155239) 1000000))⟩,
    ⟨235, true, ((mkRat (62181) 500000))⟩,
    ⟨236, true, ((mkRat (7327) 40000))⟩,
    ⟨359, true, ((mkRat (8351) 62500))⟩,
    ⟨369, true, ((mkRat (52873) 500000))⟩,
    ⟨145, true, ((mkRat (1852) 15625))⟩,
    ⟨578, true, ((mkRat (45751) 250000))⟩,
    ⟨45, true, ((mkRat (103) 625))⟩,
    ⟨39, false, ((mkRat (497647) 1000000))⟩,
    ⟨189, true, ((mkRat (11899) 62500))⟩,
    ⟨589, true, ((mkRat (13979) 100000))⟩,
    ⟨678, true, ((mkRat (136679) 1000000))⟩,
    ⟨35, true, ((mkRat (2466) 15625))⟩,
    ⟨135, false, ((mkRat (141527) 250000))⟩,
    ⟨257, false, ((mkRat (651683) 1000000))⟩,
    ⟨345, false, ((mkRat (7531) 12500))⟩,
    ⟨358, false, ((mkRat (320049) 500000))⟩,
    ⟨457, false, ((mkRat (329361) 500000))⟩,
    ⟨15, true, ((mkRat (91199) 500000))⟩,
    ⟨45, true, ((mkRat (166537) 1000000))⟩,
    ⟨26, false, ((mkRat (334193) 500000))⟩,
    ⟨36, false, ((mkRat (622183) 1000000))⟩,
    ⟨167, true, ((mkRat (88727) 500000))⟩,
    ⟨267, false, ((mkRat (589907) 1000000))⟩,
    ⟨259, true, ((mkRat (145203) 1000000))⟩,
    ⟨19, false, ((mkRat (818181) 1000000))⟩,
    ⟨149, true, ((mkRat (25877) 200000))⟩,
    ⟨368, false, ((mkRat (556049) 1000000))⟩,
    ⟨259, true, ((mkRat (176809) 1000000))⟩,
    ⟨49, false, ((mkRat (51291) 62500))⟩,
    ⟨489, true, ((mkRat (170033) 1000000))⟩,
    ⟨689, true, ((mkRat (27157) 200000))⟩,
    ⟨459, false, ((mkRat (257417) 500000))⟩,
    ⟨89, false, ((mkRat (143143) 250000))⟩,
    ⟨368, false, ((mkRat (27477) 50000))⟩,
    ⟨679, true, ((mkRat (104801) 1000000))⟩,
    ⟨16, true, ((mkRat (113963) 500000))⟩,
    ⟨46, true, ((mkRat (21809) 125000))⟩,
    ⟨234, true, ((mkRat (44483) 200000))⟩,
    ⟨17, true, ((mkRat (350573) 500000))⟩,
    ⟨48, true, ((mkRat (89751) 200000))⟩,
    ⟨46, false, ((mkRat (97461) 250000))⟩,
    ⟨78, true, ((mkRat (92251) 250000))⟩,
    ⟨89, true, ((mkRat (32579) 100000))⟩,
    ⟨123, true, ((mkRat (14767) 40000))⟩,
    ⟨138, true, ((mkRat (404211) 1000000))⟩,
    ⟨257, true, ((mkRat (362809) 1000000))⟩,
    ⟨348, true, ((mkRat (356033) 1000000))⟩,
    ⟨367, true, ((mkRat (303547) 1000000))⟩,
    ⟨458, true, ((mkRat (367283) 1000000))⟩,
    ⟨459, true, ((mkRat (84453) 250000))⟩,
    ⟨15, true, ((mkRat (9541) 50000))⟩,
    ⟨45, true, ((mkRat (171797) 1000000))⟩,
    ⟨35, true, ((mkRat (79493) 500000))⟩,
    ⟨45, true, ((mkRat (185611) 1000000))⟩,
    ⟨134, true, ((mkRat (82647) 500000))⟩,
    ⟨147, true, ((mkRat (103461) 1000000))⟩,
    ⟨249, true, ((mkRat (222051) 1000000))⟩,
    ⟨567, true, ((mkRat (122707) 1000000))⟩,
    ⟨569, true, ((mkRat (102773) 1000000))⟩,
    ⟨178, true, ((mkRat (4393) 40000))⟩,
    ⟨489, true, ((mkRat (190577) 1000000))⟩,
    ⟨236, true, ((mkRat (197847) 1000000))⟩,
    ⟨346, true, ((mkRat (31881) 200000))⟩,
    ⟨589, true, ((mkRat (187533) 1000000))⟩,
    ⟨689, true, ((mkRat (8581) 62500))⟩,
    ⟨256, true, ((mkRat (112379) 1000000))⟩,
    ⟨356, true, ((mkRat (143847) 1000000))⟩,
    ⟨46, true, ((mkRat (188049) 1000000))⟩,
    ⟨167, true, ((mkRat (186249) 1000000))⟩,
    ⟨168, true, ((mkRat (1521) 8000))⟩,
    ⟨169, true, ((mkRat (27009) 250000))⟩,
    ⟨578, true, ((mkRat (102921) 500000))⟩,
    ⟨346, true, ((mkRat (40581) 250000))⟩,
    ⟨479, true, ((mkRat (177211) 1000000))⟩,
    ⟨139, true, ((mkRat (30257) 250000))⟩,
    ⟨16, true, ((mkRat (228547) 1000000))⟩,
    ⟨156, true, ((mkRat (20991) 200000))⟩,
    ⟨189, true, ((mkRat (216857) 1000000))⟩,
    ⟨18, true, ((mkRat (63959) 125000))⟩,
    ⟨36, true, ((mkRat (395833) 1000000))⟩,
    ⟨47, true, ((mkRat (702421) 1000000))⟩,
    ⟨48, true, ((mkRat (115583) 250000))⟩,
    ⟨67, true, ((mkRat (308707) 1000000))⟩,
    ⟨69, true, ((mkRat (288773) 1000000))⟩,
    ⟨78, true, ((mkRat (195921) 500000))⟩,
    ⟨89, true, ((mkRat (373533) 1000000))⟩,
    ⟨123, true, ((mkRat (383847) 1000000))⟩,
    ⟨138, true, ((mkRat (86177) 200000))⟩,
    ⟨157, true, ((mkRat (413911) 1000000))⟩,
    ⟨159, true, ((mkRat (78941) 250000))⟩,
    ⟨245, true, ((mkRat (298379) 1000000))⟩,
    ⟨247, true, ((mkRat (246131) 500000))⟩,
    ⟨345, true, ((mkRat (399171) 1000000))⟩,
    ⟨347, true, ((mkRat (363211) 1000000))⟩,
    ⟨348, true, ((mkRat (376577) 1000000))⟩,
    ⟨368, true, ((mkRat (168021) 500000))⟩,
    ⟨457, true, ((mkRat (434313) 1000000))⟩,
    ⟨459, true, ((mkRat (69517) 200000))⟩,
    ⟨467, true, ((mkRat (11227) 50000))⟩,
    ⟨468, true, ((mkRat (98669) 500000))⟩,
    ⟨469, true, ((mkRat (166967) 1000000))⟩,
    ⟨35, true, ((mkRat (39963) 250000))⟩,
    ⟨235, true, ((mkRat (25527) 200000))⟩,
    ⟨359, true, ((mkRat (26779) 200000))⟩,
    ⟨145, true, ((mkRat (743) 6250))⟩,
    ⟨257, false, ((mkRat (316951) 500000))⟩,
    ⟨39, false, ((mkRat (112183) 250000))⟩,
    ⟨189, true, ((mkRat (227841) 1000000))⟩,
    ⟨489, true, ((mkRat (25083) 125000))⟩,
    ⟨25, true, ((mkRat (155011) 1000000))⟩,
    ⟨35, true, ((mkRat (2578) 15625))⟩,
    ⟨578, true, ((mkRat (219573) 1000000))⟩,
    ⟨46, false, ((mkRat (91229) 250000))⟩,
    ⟨678, true, ((mkRat (153801) 1000000))⟩,
    ⟨15, true, ((mkRat (195831) 1000000))⟩,
    ⟨45, true, ((mkRat (187817) 1000000))⟩,
    ⟨135, false, ((mkRat (551987) 1000000))⟩,
    ⟨345, false, ((mkRat (58929) 100000))⟩,
    ⟨19, false, ((mkRat (16363) 20000))⟩,
    ⟨149, true, ((mkRat (32869) 250000))⟩,
    ⟨259, true, ((mkRat (184431) 1000000))⟩,
    ⟨689, true, ((mkRat (36689) 250000))⟩,
    ⟨459, false, ((mkRat (510779) 1000000))⟩,
    ⟨89, false, ((mkRat (568513) 1000000))⟩,
    ⟨368, false, ((mkRat (549319) 1000000))⟩,
    ⟨16, true, ((mkRat (236041) 1000000))⟩,
    ⟨17, true, ((mkRat (730997) 1000000))⟩,
    ⟨18, true, ((mkRat (259583) 500000))⟩,
    ⟨26, true, ((mkRat (36039) 100000))⟩,
    ⟨36, true, ((mkRat (401839) 1000000))⟩,
    ⟨47, true, ((mkRat (45081) 62500))⟩,
    ⟨48, true, ((mkRat (478387) 1000000))⟩,
    ⟨78, true, ((mkRat (405573) 1000000))⟩,
    ⟨138, true, ((mkRat (441869) 1000000))⟩,
    ⟨257, true, ((mkRat (370431) 1000000))⟩,
    ⟨348, true, ((mkRat (48333) 125000))⟩,
    ⟨368, true, ((mkRat (172751) 500000))⟩,
    ⟨458, true, ((mkRat (191669) 500000))⟩,
    ⟨459, true, ((mkRat (18137) 50000))⟩,
    ⟨15, true, ((mkRat (39691) 200000))⟩,
    ⟨25, true, ((mkRat (156039) 1000000))⟩,
    ⟨35, true, ((mkRat (165951) 1000000))⟩,
    ⟨45, true, ((mkRat (23973) 125000))⟩,
    ⟨134, true, ((mkRat (178633) 1000000))⟩,
    ⟨147, true, ((mkRat (2139) 20000))⟩,
    ⟨234, true, ((mkRat (238437) 1000000))⟩,
    ⟨248, true, ((mkRat (387919) 1000000))⟩,
    ⟨249, true, ((mkRat (233331) 1000000))⟩,
    ⟨256, true, ((mkRat (115547) 1000000))⟩,
    ⟨567, true, ((mkRat (135899) 1000000))⟩,
    ⟨569, true, ((mkRat (58073) 500000))⟩,
    ⟨178, true, ((mkRat (14787) 125000))⟩,
    ⟨489, true, ((mkRat (110623) 500000))⟩,
    ⟨236, true, ((mkRat (5191) 25000))⟩,
    ⟨346, true, ((mkRat (168659) 1000000))⟩,
    ⟨258, true, ((mkRat (172709) 500000))⟩,
    ⟨589, true, ((mkRat (54003) 250000))⟩,
    ⟨689, true, ((mkRat (163987) 1000000))⟩,
    ⟨356, true, ((mkRat (14829) 100000))⟩,
    ⟨46, true, ((mkRat (196147) 1000000))⟩,
    ⟨167, true, ((mkRat (193623) 1000000))⟩,
    ⟨168, true, ((mkRat (101593) 500000))⟩,
    ⟨169, true, ((mkRat (108801) 1000000))⟩,
    ⟨269, true, ((mkRat (201239) 1000000))⟩,
    ⟨578, true, ((mkRat (29371) 125000))⟩,
    ⟨346, true, ((mkRat (85273) 500000))⟩,
    ⟨179, true, ((mkRat (47423) 250000))⟩,
    ⟨479, true, ((mkRat (183097) 1000000))⟩,
    ⟨139, true, ((mkRat (6071) 50000))⟩,
    ⟨16, true, ((mkRat (59151) 250000))⟩,
    ⟨156, true, ((mkRat (26677) 250000))⟩,
    ⟨189, true, ((mkRat (63653) 250000))⟩,
    ⟨18, true, ((mkRat (53279) 100000))⟩,
    ⟨26, false, ((mkRat (330603) 500000))⟩,
    ⟨36, false, ((mkRat (123821) 200000))⟩,
    ⟨36, true, ((mkRat (407241) 1000000))⟩,
    ⟨457, false, ((mkRat (656569) 1000000))⟩,
    ⟨47, true, ((mkRat (364697) 500000))⟩,
    ⟨48, true, ((mkRat (97297) 200000))⟩,
    ⟨67, true, ((mkRat (321899) 1000000))⟩,
    ⟨69, true, ((mkRat (151073) 500000))⟩,
    ⟨78, true, ((mkRat (52621) 125000))⟩,
    ⟨89, true, ((mkRat (100503) 250000))⟩,
    ⟨123, true, ((mkRat (9841) 25000))⟩,
    ⟨129, true, ((mkRat (2519) 6250))⟩,
    ⟨137, true, ((mkRat (25257) 62500))⟩,
    ⟨138, true, ((mkRat (58629) 125000))⟩,
    ⟨159, true, ((mkRat (66331) 200000))⟩,
    ⟨245, true, ((mkRat (301547) 1000000))⟩,
    ⟨247, true, ((mkRat (127357) 250000))⟩,
    ⟨345, true, ((mkRat (102959) 250000))⟩,
    ⟨347, true, ((mkRat (369097) 1000000))⟩,
    ⟨348, true, ((mkRat (203623) 500000))⟩,
    ⟨368, true, ((mkRat (362733) 1000000))⟩,
    ⟨457, true, ((mkRat (453439) 1000000))⟩,
    ⟨459, true, ((mkRat (376113) 1000000))⟩,
    ⟨467, true, ((mkRat (116563) 500000))⟩,
    ⟨468, true, ((mkRat (209741) 1000000))⟩,
    ⟨469, true, ((mkRat (1683) 10000))⟩,
    ⟨235, true, ((mkRat (128829) 1000000))⟩,
    ⟨359, true, ((mkRat (134329) 1000000))⟩,
    ⟨145, true, ((mkRat (119161) 1000000))⟩,
    ⟨257, false, ((mkRat (630473) 1000000))⟩,
    ⟨39, false, ((mkRat (420253) 1000000))⟩,
    ⟨189, true, ((mkRat (260149) 1000000))⟩,
    ⟨489, true, ((mkRat (114153) 500000))⟩,
    ⟨689, true, ((mkRat (168773) 1000000))⟩,
    ⟨25, true, ((mkRat (78943) 500000))⟩,
    ⟨35, true, ((mkRat (6707) 40000))⟩,
    ⟨578, true, ((mkRat (24331) 100000))⟩,
    ⟨46, false, ((mkRat (35021) 100000))⟩,
    ⟨15, true, ((mkRat (50171) 250000))⟩,
    ⟨45, true, ((mkRat (193109) 1000000))⟩,
    ⟨135, false, ((mkRat (271419) 500000))⟩,
    ⟨345, false, ((mkRat (290721) 500000))⟩,
    ⟨29, true, ((mkRat (31613) 125000))⟩,
    ⟨19, false, ((mkRat (81809) 100000))⟩,
    ⟨149, true, ((mkRat (13413) 100000))⟩,
    ⟨259, true, ((mkRat (186801) 1000000))⟩,
    ⟨459, false, ((mkRat (31723) 62500))⟩,
    ⟨89, false, ((mkRat (284187) 500000))⟩,
    ⟨368, false, ((mkRat (27431) 50000))⟩,
    ⟨679, true, ((mkRat (106919) 1000000))⟩,
    ⟨16, true, ((mkRat (9553) 40000))⟩,
    ⟨17, true, ((mkRat (754347) 1000000))⟩,
    ⟨18, true, ((mkRat (535011) 1000000))⟩,
    ⟨26, true, ((mkRat (366433) 1000000))⟩,
    ⟨27, true, ((mkRat (54863) 125000))⟩,
    ⟨28, true, ((mkRat (37269) 62500))⟩,
    ⟨36, true, ((mkRat (81793) 200000))⟩,
    ⟨38, true, ((mkRat (718267) 1000000))⟩,
    ⟨47, true, ((mkRat (187793) 250000))⟩,
    ⟨48, true, ((mkRat (62361) 125000))⟩,
    ⟨78, true, ((mkRat (42931) 100000))⟩,
    ⟨138, true, ((mkRat (474569) 1000000))⟩,
    ⟨257, true, ((mkRat (372801) 1000000))⟩,
    ⟨348, true, ((mkRat (207153) 500000))⟩,
    ⟨367, true, ((mkRat (61133) 200000))⟩,
    ⟨368, true, ((mkRat (367519) 1000000))⟩,
    ⟨457, true, ((mkRat (18481) 40000))⟩,
    ⟨458, true, ((mkRat (395741) 1000000))⟩,
    ⟨459, true, ((mkRat (188723) 500000))⟩,
    ⟨15, true, ((mkRat (25137) 125000))⟩,
    ⟨25, true, ((mkRat (158599) 1000000))⟩,
    ⟨35, true, ((mkRat (42063) 250000))⟩,
    ⟨45, true, ((mkRat (39037) 200000))⟩,
    ⟨134, true, ((mkRat (47477) 250000))⟩,
    ⟨147, true, ((mkRat (54803) 500000))⟩,
    ⟨29, true, ((mkRat (126557) 500000))⟩,
    ⟨234, true, ((mkRat (251283) 1000000))⟩,
    ⟨238, true, ((mkRat (109147) 1000000))⟩,
    ⟨248, true, ((mkRat (418839) 1000000))⟩,
    ⟨249, true, ((mkRat (121187) 500000))⟩,
    ⟨256, true, ((mkRat (30501) 250000))⟩,
    ⟨356, true, ((mkRat (38473) 250000))⟩,
    ⟨567, true, ((mkRat (147389) 1000000))⟩,
    ⟨569, true, ((mkRat (124929) 1000000))⟩,
    ⟨178, true, ((mkRat (124511) 1000000))⟩,
    ⟨278, true, ((mkRat (55893) 500000))⟩,
    ⟨489, true, ((mkRat (121271) 500000))⟩,
    ⟨236, true, ((mkRat (216331) 1000000))⟩,
    ⟨346, true, ((mkRat (88941) 500000))⟩,
    ⟨258, true, ((mkRat (181707) 500000))⟩,
    ⟨589, true, ((mkRat (47039) 200000))⟩,
    ⟨689, true, ((mkRat (180413) 1000000))⟩,
    ⟨46, true, ((mkRat (201967) 1000000))⟩,
    ⟨168, true, ((mkRat (107599) 500000))⟩,
    ⟨169, true, ((mkRat (13633) 125000))⟩,
    ⟨268, true, ((mkRat (331243) 1000000))⟩,
    ⟨269, true, ((mkRat (207927) 1000000))⟩,
    ⟨39, true, ((mkRat (55827) 250000))⟩,
    ⟨568, true, ((mkRat (94719) 1000000))⟩,
    ⟨578, true, ((mkRat (126629) 500000))⟩,
    ⟨346, true, ((mkRat (181587) 1000000))⟩,
    ⟨179, true, ((mkRat (195387) 1000000))⟩,
    ⟨479, true, ((mkRat (188941) 1000000))⟩,
    ⟨139, true, ((mkRat (121719) 1000000))⟩,
    ⟨16, true, ((mkRat (60499) 250000))⟩,
    ⟨167, true, ((mkRat (201179) 1000000))⟩,
    ⟨156, true, ((mkRat (27001) 250000))⟩,
    ⟨189, true, ((mkRat (281519) 1000000))⟩,
    ⟨18, true, ((mkRat (275097) 500000))⟩,
    ⟨26, false, ((mkRat (327693) 500000))⟩,
    ⟨26, true, ((mkRat (373603) 1000000))⟩,
    ⟨27, true, ((mkRat (219557) 500000))⟩,
    ⟨36, true, ((mkRat (51893) 125000))⟩,
    ⟨37, true, ((mkRat (102327) 250000))⟩,
    ⟨457, false, ((mkRat (40823) 62500))⟩,
    ⟨47, true, ((mkRat (11828) 15625))⟩,
    ⟨48, true, ((mkRat (126177) 250000))⟩,
    ⟨67, true, ((mkRat (333389) 1000000))⟩,
    ⟨69, true, ((mkRat (310929) 1000000))⟩,
    ⟨78, true, ((mkRat (219629) 500000))⟩,
    ⟨89, true, ((mkRat (84239) 200000))⟩,
    ⟨123, true, ((mkRat (402331) 1000000))⟩,
    ⟨128, true, ((mkRat (639441) 1000000))⟩,
    ⟨129, true, ((mkRat (409991) 1000000))⟩,
    ⟨137, true, ((mkRat (205053) 500000))⟩,
    ⟨138, true, ((mkRat (248119) 500000))⟩,
    ⟨159, true, ((mkRat (341997) 1000000))⟩,
    ⟨245, true, ((mkRat (77001) 250000))⟩,
    ⟨247, true, ((mkRat (104863) 200000))⟩,
    ⟨267, true, ((mkRat (203923) 500000))⟩,
    ⟨345, true, ((mkRat (428479) 1000000))⟩,
    ⟨347, true, ((mkRat (374941) 1000000))⟩,
    ⟨348, true, ((mkRat (214271) 500000))⟩,
    ⟨368, true, ((mkRat (379159) 1000000))⟩,
    ⟨457, true, ((mkRat (94703) 200000))⟩,
    ⟨459, true, ((mkRat (386229) 1000000))⟩,
    ⟨467, true, ((mkRat (120261) 500000))⟩,
    ⟨468, true, ((mkRat (21873) 100000))⟩,
    ⟨469, true, ((mkRat (169779) 1000000))⟩,
    ⟨235, true, ((mkRat (129871) 1000000))⟩,
    ⟨359, true, ((mkRat (2113) 15625))⟩,
    ⟨369, true, ((mkRat (105751) 1000000))⟩,
    ⟨145, true, ((mkRat (119393) 1000000))⟩,
    ⟨39, false, ((mkRat (40107) 100000))⟩,
    ⟨149, true, ((mkRat (34399) 250000))⟩,
    ⟨189, true, ((mkRat (71067) 250000))⟩,
    ⟨489, true, ((mkRat (248493) 1000000))⟩,
    ⟨689, true, ((mkRat (91967) 500000))⟩,
    ⟨25, true, ((mkRat (159611) 1000000))⟩,
    ⟨35, true, ((mkRat (33833) 200000))⟩,
    ⟨467, false, ((mkRat (405997) 1000000))⟩,
    ⟨578, true, ((mkRat (6399) 25000))⟩,
    ⟨46, false, ((mkRat (84987) 250000))⟩,
    ⟨45, true, ((mkRat (98069) 500000))⟩,
    ⟨135, false, ((mkRat (269119) 500000))⟩,
    ⟨345, false, ((mkRat (577859) 1000000))⟩,
    ⟨29, true, ((mkRat (128297) 500000))⟩,
    ⟨19, false, ((mkRat (204511) 250000))⟩,
    ⟨259, true, ((mkRat (188787) 1000000))⟩,
    ⟨169, true, ((mkRat (55049) 500000))⟩,
    ⟨89, false, ((mkRat (567923) 1000000))⟩,
    ⟨256, true, ((mkRat (61291) 500000))⟩,
    ⟨368, false, ((mkRat (547737) 1000000))⟩,
    ⟨679, true, ((mkRat (1689) 15625))⟩,
    ⟨17, true, ((mkRat (194141) 250000))⟩,
    ⟨26, true, ((mkRat (375193) 1000000))⟩,
    ⟨27, true, ((mkRat (221297) 500000))⟩,
    ⟨28, true, ((mkRat (24641) 40000))⟩,
    ⟨36, true, ((mkRat (416057) 1000000))⟩,
    ⟨38, true, ((mkRat (737503) 1000000))⟩,
    ⟨47, true, ((mkRat (387939) 500000))⟩,
    ⟨48, true, ((mkRat (513697) 1000000))⟩,
    ⟨78, true, ((mkRat (11049) 25000))⟩,
    ⟨127, true, ((mkRat (28081) 40000))⟩,
    ⟨129, true, ((mkRat (16441) 40000))⟩,
    ⟨138, true, ((mkRat (498987) 1000000))⟩,
    ⟨245, true, ((mkRat (154291) 500000))⟩,
    ⟨257, true, ((mkRat (374787) 1000000))⟩,
    ⟨267, true, ((mkRat (409023) 1000000))⟩,
    ⟨348, true, ((mkRat (434493) 1000000))⟩,
    ⟨357, true, ((mkRat (20077) 62500))⟩,
    ⟨367, true, ((mkRat (306847) 1000000))⟩,
    ⟨368, true, ((mkRat (76537) 200000))⟩,
    ⟨457, true, ((mkRat (480911) 1000000))⟩,
    ⟨458, true, ((mkRat (406449) 1000000))⟩,
    ⟨459, true, ((mkRat (96927) 250000))⟩,
    ⟨15, true, ((mkRat (101871) 500000))⟩,
    ⟨25, true, ((mkRat (8039) 50000))⟩,
    ⟨35, true, ((mkRat (169579) 1000000))⟩,
    ⟨45, true, ((mkRat (39553) 200000))⟩,
    ⟨134, true, ((mkRat (198471) 1000000))⟩,
    ⟨147, true, ((mkRat (112393) 1000000))⟩,
    ⟨29, true, ((mkRat (51737) 200000))⟩,
    ⟨234, true, ((mkRat (6571) 25000))⟩,
    ⟨238, true, ((mkRat (57941) 500000))⟩,
    ⟨248, true, ((mkRat (13839) 31250))⟩,
    ⟨249, true, ((mkRat (25051) 100000))⟩,
    ⟨356, true, ((mkRat (81749) 500000))⟩,
    ⟨567, true, ((mkRat (31401) 200000))⟩,
    ⟨569, true, ((mkRat (131507) 1000000))⟩,
    ⟨256, true, ((mkRat (129657) 1000000))⟩,
    ⟨178, true, ((mkRat (129487) 1000000))⟩,
    ⟨278, true, ((mkRat (2371) 20000))⟩,
    ⟨489, true, ((mkRat (258591) 1000000))⟩,
    ⟨236, true, ((mkRat (44901) 200000))⟩,
    ⟨346, true, ((mkRat (37121) 200000))⟩,
    ⟨258, true, ((mkRat (379727) 1000000))⟩,
    ⟨589, true, ((mkRat (15483) 62500))⟩,
    ⟨689, true, ((mkRat (96451) 500000))⟩,
    ⟨128, true, ((mkRat (661187) 1000000))⟩,
    ⟨46, true, ((mkRat (205619) 1000000))⟩,
    ⟨268, true, ((mkRat (87983) 250000))⟩,
    ⟨269, true, ((mkRat (214513) 1000000))⟩,
    ⟨39, true, ((mkRat (223723) 1000000))⟩,
    ⟨568, true, ((mkRat (49461) 500000))⟩,
    ⟨578, true, ((mkRat (13423) 50000))⟩,
    ⟨346, true, ((mkRat (37941) 200000))⟩,
    ⟨179, true, ((mkRat (1601) 8000))⟩,
    ⟨479, true, ((mkRat (193503) 1000000))⟩,
    ⟨139, true, ((mkRat (124341) 1000000))⟩,
    ⟨16, true, ((mkRat (245541) 1000000))⟩,
    ⟨167, true, ((mkRat (206797) 1000000))⟩,
    ⟨168, true, ((mkRat (224787) 1000000))⟩,
    ⟨156, true, ((mkRat (54571) 500000))⟩,
    ⟨189, true, ((mkRat (75449) 250000))⟩,
    ⟨18, true, ((mkRat (8802) 15625))⟩,
    ⟨26, false, ((mkRat (325867) 500000))⟩,
    ⟨26, true, ((mkRat (383437) 1000000))⟩,
    ⟨27, true, ((mkRat (88937) 200000))⟩,
    ⟨36, true, ((mkRat (426077) 1000000))⟩,
    ⟨37, true, ((mkRat (409723) 1000000))⟩,
    ⟨457, false, ((mkRat (162647) 250000))⟩,
    ⟨47, true, ((mkRat (77953) 100000))⟩,
    ⟨48, true, ((mkRat (517349) 1000000))⟩,
    ⟨67, true, ((mkRat (68601) 200000))⟩,
    ⟨69, true, ((mkRat (317507) 1000000))⟩,
    ⟨78, true, ((mkRat (22723) 50000))⟩,
    ⟨89, true, ((mkRat (6777) 15625))⟩,
    ⟨123, true, ((mkRat (82101) 200000))⟩,
    ⟨128, true, ((mkRat (669719) 1000000))⟩,
    ⟨129, true, ((mkRat (417611) 1000000))⟩,
    ⟨137, true, ((mkRat (208733) 500000))⟩,
    ⟨138, true, ((mkRat (519137) 1000000))⟩,
    ⟨159, true, ((mkRat (350747) 1000000))⟩,
    ⟨245, true, ((mkRat (315657) 1000000))⟩,
    ⟨247, true, ((mkRat (537013) 1000000))⟩,
    ⟨267, true, ((mkRat (415609) 1000000))⟩,
    ⟨345, true, ((mkRat (446203) 1000000))⟩,
    ⟨347, true, ((mkRat (379503) 1000000))⟩,
    ⟨348, true, ((mkRat (444591) 1000000))⟩,
    ⟨368, true, ((mkRat (391653) 1000000))⟩,
    ⟨457, true, ((mkRat (490527) 1000000))⟩,
    ⟨459, true, ((mkRat (197143) 500000))⟩,
    ⟨467, true, ((mkRat (24669) 100000))⟩,
    ⟨468, true, ((mkRat (112683) 500000))⟩,
    ⟨469, true, ((mkRat (85903) 500000))⟩,
    ⟨235, true, ((mkRat (65423) 500000))⟩,
    ⟨369, true, ((mkRat (1653) 15625))⟩,
    ⟨145, true, ((mkRat (119541) 1000000))⟩,
    ⟨26, false, ((mkRat (647889) 1000000))⟩,
    ⟨39, false, ((mkRat (388537) 1000000))⟩,
    ⟨149, true, ((mkRat (7149) 50000))⟩,
    ⟨189, true, ((mkRat (303249) 1000000))⟩,
    ⟨489, true, ((mkRat (263251) 1000000))⟩,
    ⟨689, true, ((mkRat (195047) 1000000))⟩,
    ⟨25, true, ((mkRat (32397) 200000))⟩,
    ⟨35, true, ((mkRat (85187) 500000))⟩,
    ⟨467, false, ((mkRat (392729) 1000000))⟩,
    ⟨45, false, ((mkRat (33337) 100000))⟩,
    ⟨46, false, ((mkRat (331343) 1000000))⟩,
    ⟨45, true, ((mkRat (198363) 1000000))⟩,
    ⟨135, false, ((mkRat (133433) 250000))⟩,
    ⟨345, false, ((mkRat (574907) 1000000))⟩,
    ⟨136, false, ((mkRat (50897) 250000))⟩,
    ⟨29, true, ((mkRat (32861) 125000))⟩,
    ⟨19, false, ((mkRat (408821) 500000))⟩,
    ⟨567, false, ((mkRat (17419) 62500))⟩,
    ⟨169, true, ((mkRat (111439) 1000000))⟩,
    ⟨259, true, ((mkRat (23941) 125000))⟩,
    ⟨89, false, ((mkRat (113459) 200000))⟩,
    ⟨256, true, ((mkRat (129751) 1000000))⟩,
    ⟨679, true, ((mkRat (27379) 250000))⟩,
    ⟨17, true, ((mkRat (795343) 1000000))⟩,
    ⟨26, true, ((mkRat (12023) 31250))⟩,
    ⟨27, true, ((mkRat (56111) 125000))⟩,
    ⟨28, true, ((mkRat (79339) 125000))⟩,
    ⟨36, true, ((mkRat (53359) 125000))⟩,
    ⟨38, true, ((mkRat (750451) 1000000))⟩,
    ⟨47, true, ((mkRat (397657) 500000))⟩,
    ⟨48, true, ((mkRat (104797) 200000))⟩,
    ⟨49, true, ((mkRat (173733) 250000))⟩,
    ⟨127, true, ((mkRat (357703) 500000))⟩,
    ⟨129, true, ((mkRat (52369) 125000))⟩,
    ⟨138, true, ((mkRat (52059) 100000))⟩,
    ⟨245, true, ((mkRat (315751) 1000000))⟩,
    ⟨257, true, ((mkRat (47191) 125000))⟩,
    ⟨267, true, ((mkRat (417029) 1000000))⟩,
    ⟨348, true, ((mkRat (449251) 1000000))⟩,
    ⟨367, true, ((mkRat (77077) 250000))⟩,
    ⟨368, true, ((mkRat (393839) 1000000))⟩,
    ⟨457, true, ((mkRat (99339) 200000))⟩,
    ⟨458, true, ((mkRat (52161) 125000))⟩,
    ⟨459, true, ((mkRat (396313) 1000000))⟩,
    ⟨15, true, ((mkRat (206121) 1000000))⟩,
    ⟨25, true, ((mkRat (163153) 1000000))⟩,
    ⟨35, true, ((mkRat (85317) 500000))⟩,
    ⟨45, true, ((mkRat (12489) 62500))⟩,
    ⟨134, true, ((mkRat (206097) 1000000))⟩,
    ⟨147, true, ((mkRat (115351) 1000000))⟩,
    ⟨29, true, ((mkRat (265503) 1000000))⟩,
    ⟨234, true, ((mkRat (273379) 1000000))⟩,
    ⟨238, true, ((mkRat (1231) 10000))⟩,
    ⟨39, true, ((mkRat (112197) 500000))⟩,
    ⟨248, true, ((mkRat (230791) 500000))⟩,
    ⟨256, true, ((mkRat (133599) 1000000))⟩,
    ⟨25, true, ((mkRat (42639) 250000))⟩,
    ⟨356, true, ((mkRat (86529) 500000))⟩,
    ⟨567, true, ((mkRat (165513) 1000000))⟩,
    ⟨569, true, ((mkRat (68669) 500000))⟩,
    ⟨256, true, ((mkRat (34487) 250000))⟩,
    ⟨178, true, ((mkRat (134263) 1000000))⟩,
    ⟨278, true, ((mkRat (7851) 62500))⟩,
    ⟨489, true, ((mkRat (54031) 200000))⟩,
    ⟨236, true, ((mkRat (232183) 1000000))⟩,
    ⟨346, true, ((mkRat (48077) 250000))⟩,
    ⟨258, true, ((mkRat (397023) 1000000))⟩,
    ⟨589, true, ((mkRat (64811) 250000))⟩,
    ⟨689, true, ((mkRat (40729) 200000))⟩,
    ⟨128, true, ((mkRat (340821) 500000))⟩,
    ⟨46, true, ((mkRat (104521) 500000))⟩,
    ⟨268, true, ((mkRat (369543) 1000000))⟩,
    ⟨269, true, ((mkRat (221141) 1000000))⟩,
    ⟨39, true, ((mkRat (44907) 200000))⟩,
    ⟨359, true, ((mkRat (137171) 1000000))⟩,
    ⟨568, true, ((mkRat (102619) 1000000))⟩,
    ⟨578, true, ((mkRat (283887) 1000000))⟩,
    ⟨346, true, ((mkRat (97981) 500000))⟩,
    ⟨179, true, ((mkRat (204229) 1000000))⟩,
    ⟨479, true, ((mkRat (12317) 62500))⟩,
    ⟨139, true, ((mkRat (126803) 1000000))⟩,
    ⟨16, true, ((mkRat (249491) 1000000))⟩,
    ⟨167, true, ((mkRat (105993) 500000))⟩,
    ⟨168, true, ((mkRat (233607) 1000000))⟩,
    ⟨156, true, ((mkRat (22131) 200000))⟩,
    ⟨189, true, ((mkRat (158493) 500000))⟩,
    ⟨18, true, ((mkRat (288049) 500000))⟩,
    ⟨26, true, ((mkRat (12547) 31250))⟩,
    ⟨28, true, ((mkRat (660579) 1000000))⟩,
    ⟨27, true, ((mkRat (451503) 1000000))⟩,
    ⟨36, false, ((mkRat (290397) 500000))⟩,
    ⟨36, true, ((mkRat (109173) 250000))⟩,
    ⟨37, true, ((mkRat (82107) 200000))⟩,
    ⟨47, true, ((mkRat (798737) 1000000))⟩,
    ⟨48, true, ((mkRat (32963) 62500))⟩,
    ⟨49, true, ((mkRat (139671) 200000))⟩,
    ⟨67, true, ((mkRat (351513) 1000000))⟩,
    ⟨69, true, ((mkRat (161669) 500000))⟩,
    ⟨78, true, ((mkRat (469887) 1000000))⟩,
    ⟨89, true, ((mkRat (111311) 250000))⟩,
    ⟨123, true, ((mkRat (418183) 1000000))⟩,
    ⟨128, true, ((mkRat (13923) 20000))⟩,
    ⟨129, true, ((mkRat (21279) 50000))⟩,
    ⟨137, true, ((mkRat (13251) 31250))⟩,
    ⟨138, true, ((mkRat (536789) 1000000))⟩,
    ⟨159, true, ((mkRat (44929) 125000))⟩,
    ⟨245, true, ((mkRat (80987) 250000))⟩,
    ⟨267, true, ((mkRat (423657) 1000000))⟩,
    ⟨345, true, ((mkRat (23101) 50000))⟩,
    ⟨347, true, ((mkRat (11971) 31250))⟩,
    ⟨348, true, ((mkRat (91231) 200000))⟩,
    ⟨357, true, ((mkRat (323171) 1000000))⟩,
    ⟨368, true, ((mkRat (402437) 1000000))⟩,
    ⟨457, true, ((mkRat (505203) 1000000))⟩,
    ⟨459, true, ((mkRat (12567) 31250))⟩,
    ⟨467, true, ((mkRat (252509) 1000000))⟩,
    ⟨468, true, ((mkRat (230847) 1000000))⟩,
    ⟨469, true, ((mkRat (35041) 200000))⟩,
    ⟨235, true, ((mkRat (131781) 1000000))⟩,
    ⟨359, true, ((mkRat (34459) 250000))⟩,
    ⟨369, true, ((mkRat (105871) 1000000))⟩,
    ⟨145, true, ((mkRat (119699) 1000000))⟩,
    ⟨67, false, ((mkRat (467553) 1000000))⟩,
    ⟨57, false, ((mkRat (187633) 1000000))⟩,
    ⟨39, false, ((mkRat (377021) 1000000))⟩,
    ⟨149, true, ((mkRat (148017) 1000000))⟩,
    ⟨189, true, ((mkRat (159833) 500000))⟩,
    ⟨489, true, ((mkRat (275493) 1000000))⟩,
    ⟨689, true, ((mkRat (205221) 1000000))⟩,
    ⟨35, true, ((mkRat (171443) 1000000))⟩,
    ⟨467, false, ((mkRat (190399) 500000))⟩,
    ⟨45, false, ((mkRat (40689) 125000))⟩,
    ⟨46, false, ((mkRat (322113) 1000000))⟩,
    ⟨135, false, ((mkRat (13211) 25000))⟩,
    ⟨457, false, ((mkRat (160653) 250000))⟩,
    ⟨45, true, ((mkRat (100473) 500000))⟩,
    ⟨345, false, ((mkRat (143139) 250000))⟩,
    ⟨29, true, ((mkRat (270039) 1000000))⟩,
    ⟨67, false, ((mkRat (2319) 5000))⟩,
    ⟨567, false, ((mkRat (132901) 500000))⟩,
    ⟨169, true, ((mkRat (112673) 1000000))⟩,
    ⟨259, true, ((mkRat (97891) 500000))⟩,
    ⟨256, true, ((mkRat (138073) 1000000))⟩,
    ⟨346, false, ((mkRat (286787) 1000000))⟩,
    ⟨679, true, ((mkRat (55371) 500000))⟩,
    ⟨17, true, ((mkRat (81299) 100000))⟩,
    ⟨24, true, ((mkRat (351773) 500000))⟩,
    ⟨26, true, ((mkRat (401629) 1000000))⟩,
    ⟨27, true, ((mkRat (456039) 1000000))⟩,
    ⟨36, true, ((mkRat (437501) 1000000))⟩,
    ⟨38, true, ((mkRat (762779) 1000000))⟩,
    ⟨47, true, ((mkRat (101633) 125000))⟩,
    ⟨48, true, ((mkRat (532889) 1000000))⟩,
    ⟨49, true, ((mkRat (141517) 200000))⟩,
    ⟨127, true, ((mkRat (728643) 1000000))⟩,
    ⟨129, true, ((mkRat (213407) 500000))⟩,
    ⟨138, true, ((mkRat (539469) 1000000))⟩,
    ⟨245, true, ((mkRat (324073) 1000000))⟩,
    ⟨257, true, ((mkRat (190891) 500000))⟩,
    ⟨267, true, ((mkRat (424883) 1000000))⟩,
    ⟨348, true, ((mkRat (461493) 1000000))⟩,
    ⟨357, true, ((mkRat (80959) 250000))⟩,
    ⟨368, true, ((mkRat (101023) 250000))⟩,
    ⟨457, true, ((mkRat (255511) 500000))⟩,
    ⟨458, true, ((mkRat (213233) 500000))⟩,
    ⟨459, true, ((mkRat (405543) 1000000))⟩,
    ⟨25, true, ((mkRat (171977) 1000000))⟩,
    ⟨35, true, ((mkRat (42983) 250000))⟩,
    ⟨134, true, ((mkRat (106409) 500000))⟩,
    ⟨147, true, ((mkRat (118231) 1000000))⟩,
    ⟨29, true, ((mkRat (54561) 200000))⟩,
    ⟨238, true, ((mkRat (32529) 250000))⟩,
    ⟨39, true, ((mkRat (226119) 1000000))⟩,
    ⟨234, true, ((mkRat (283683) 1000000))⟩,
    ⟨248, true, ((mkRat (120677) 250000))⟩,
    ⟨256, true, ((mkRat (141723) 1000000))⟩,
    ⟨25, true, ((mkRat (91583) 500000))⟩,
    ⟨356, true, ((mkRat (90561) 500000))⟩,
    ⟨35, true, ((mkRat (44169) 250000))⟩,
    ⟨45, true, ((mkRat (211337) 1000000))⟩,
    ⟨356, true, ((mkRat (45723) 250000))⟩,
    ⟨567, true, ((mkRat (21799) 125000))⟩,
    ⟨569, true, ((mkRat (71969) 500000))⟩,
    ⟨256, true, ((mkRat (146357) 1000000))⟩,
    ⟨278, true, ((mkRat (133921) 1000000))⟩,
    ⟨489, true, ((mkRat (284369) 1000000))⟩,
    ⟨236, true, ((mkRat (239477) 1000000))⟩,
    ⟨346, true, ((mkRat (39691) 200000))⟩,
    ⟨138, true, ((mkRat (68169) 125000))⟩,
    ⟨258, true, ((mkRat (83211) 200000))⟩,
    ⟨589, true, ((mkRat (272657) 1000000))⟩,
    ⟨689, true, ((mkRat (3382) 15625))⟩,
    ⟨128, true, ((mkRat (699831) 1000000))⟩,
    ⟨46, true, ((mkRat (42869) 200000))⟩,
    ⟨467, true, ((mkRat (126959) 500000))⟩,
    ⟨268, true, ((mkRat (389433) 1000000))⟩,
    ⟨269, true, ((mkRat (231113) 1000000))⟩,
    ⟨359, true, ((mkRat (70233) 500000))⟩,
    ⟨568, true, ((mkRat (52923) 500000))⟩,
    ⟨578, true, ((mkRat (299901) 1000000))⟩,
    ⟨346, true, ((mkRat (101073) 500000))⟩,
    ⟨179, true, ((mkRat (104269) 500000))⟩,
    ⟨479, true, ((mkRat (40281) 200000))⟩,
    ⟨39, true, ((mkRat (228301) 1000000))⟩,
    ⟨139, true, ((mkRat (4031) 31250))⟩,
    ⟨16, true, ((mkRat (127363) 500000))⟩,
    ⟨168, true, ((mkRat (242331) 1000000))⟩,
    ⟨156, true, ((mkRat (112217) 1000000))⟩,
    ⟨189, true, ((mkRat (2671) 8000))⟩,
    ⟨18, true, ((mkRat (590057) 1000000))⟩,
    ⟨26, true, ((mkRat (422523) 1000000))⟩,
    ⟨28, true, ((mkRat (692221) 1000000))⟩,
    ⟨27, true, ((mkRat (91761) 200000))⟩,
    ⟨34, true, ((mkRat (106749) 125000))⟩,
    ⟨36, false, ((mkRat (569307) 1000000))⟩,
    ⟨36, true, ((mkRat (56571) 125000))⟩,
    ⟨37, true, ((mkRat (414301) 1000000))⟩,
    ⟨47, true, ((mkRat (12809) 15625))⟩,
    ⟨48, true, ((mkRat (33637) 62500))⟩,
    ⟨49, true, ((mkRat (89111) 125000))⟩,
    ⟨67, true, ((mkRat (45049) 125000))⟩,
    ⟨69, true, ((mkRat (164969) 500000))⟩,
    ⟨78, true, ((mkRat (485901) 1000000))⟩,
    ⟨89, true, ((mkRat (458657) 1000000))⟩,
    ⟨123, true, ((mkRat (425477) 1000000))⟩,
    ⟨128, true, ((mkRat (181191) 250000))⟩,
    ⟨129, true, ((mkRat (218393) 500000))⟩,
    ⟨137, true, ((mkRat (43053) 100000))⟩,
    ⟨138, true, ((mkRat (555867) 1000000))⟩,
    ⟨345, true, ((mkRat (239019) 500000))⟩,
    ⟨347, true, ((mkRat (77481) 200000))⟩,
    ⟨348, true, ((mkRat (470369) 1000000))⟩,
    ⟨357, true, ((mkRat (163233) 500000))⟩,
    ⟨368, true, ((mkRat (415319) 1000000))⟩,
    ⟨457, true, ((mkRat (52131) 100000))⟩,
    ⟨459, true, ((mkRat (412143) 1000000))⟩,
    ⟨467, true, ((mkRat (25903) 100000))⟩,
    ⟨468, true, ((mkRat (237713) 1000000))⟩,
    ⟨469, true, ((mkRat (8993) 50000))⟩,
    ⟨369, true, ((mkRat (332) 3125))⟩,
    ⟨67, false, ((mkRat (453557) 1000000))⟩,
    ⟨57, false, ((mkRat (519) 3125))⟩,
    ⟨39, false, ((mkRat (45451) 125000))⟩,
    ⟨189, true, ((mkRat (338511) 1000000))⟩,
    ⟨489, true, ((mkRat (72599) 250000))⟩,
    ⟨689, true, ((mkRat (108787) 500000))⟩,
    ⟨789, true, ((mkRat (11997) 125000))⟩,
    ⟨158, false, ((mkRat (128359) 200000))⟩,
    ⟨467, false, ((mkRat (45827) 125000))⟩,
    ⟨45, false, ((mkRat (315513) 1000000))⟩,
    ⟨46, false, ((mkRat (155429) 500000))⟩,
    ⟨35, true, ((mkRat (177747) 1000000))⟩,
    ⟨45, true, ((mkRat (106021) 500000))⟩,
    ⟨345, false, ((mkRat (560899) 1000000))⟩,
    ⟨457, false, ((mkRat (126097) 200000))⟩,
    ⟨29, true, ((mkRat (34899) 125000))⟩,
    ⟨679, true, ((mkRat (4503) 40000))⟩,
    ⟨46, true, ((mkRat (43603) 200000))⟩,
    ⟨67, false, ((mkRat (437173) 1000000))⟩,
    ⟨567, false, ((mkRat (244593) 1000000))⟩,
    ⟨24, true, ((mkRat (366769) 500000))⟩,
    ⟨27, true, ((mkRat (58149) 125000))⟩,
    ⟨34, true, ((mkRat (872729) 1000000))⟩,
    ⟨36, true, ((mkRat (453639) 1000000))⟩,
    ⟨47, true, ((mkRat (837437) 1000000))⟩,
    ⟨48, true, ((mkRat (68591) 125000))⟩,
    ⟨49, true, ((mkRat (727813) 1000000))⟩,
    ⟨138, true, ((mkRat (560503) 1000000))⟩,
    ⟨348, true, ((mkRat (119099) 250000))⟩,
    ⟨367, true, ((mkRat (62363) 200000))⟩,
    ⟨368, true, ((mkRat (208407) 500000))⟩,
    ⟨457, true, ((mkRat (263211) 500000))⟩,
    ⟨35, true, ((mkRat (184637) 1000000))⟩,
    ⟨45, true, ((mkRat (112263) 500000))⟩,
    ⟨134, true, ((mkRat (110087) 500000))⟩,
    ⟨238, true, ((mkRat (69003) 500000))⟩,
    ⟨234, true, ((mkRat (37453) 125000))⟩,
    ⟨248, true, ((mkRat (52127) 100000))⟩,
    ⟨46, true, ((mkRat (225621) 1000000))⟩,
    ⟨467, true, ((mkRat (260389) 1000000))⟩,
    ⟨356, true, ((mkRat (3052) 15625))⟩,
    ⟨35, true, ((mkRat (99199) 500000))⟩,
    ⟨45, true, ((mkRat (117759) 500000))⟩,
    ⟨356, true, ((mkRat (6131) 31250))⟩,
    ⟨46, true, ((mkRat (47207) 200000))⟩,
    ⟨567, true, ((mkRat (4643) 25000))⟩,
    ⟨479, true, ((mkRat (209939) 1000000))⟩,
    ⟨236, true, ((mkRat (123707) 500000))⟩,
    ⟨467, true, ((mkRat (272373) 1000000))⟩,
    ⟨346, true, ((mkRat (210993) 1000000))⟩,
    ⟨39, true, ((mkRat (1901) 8000))⟩,
    ⟨36, false, ((mkRat (53877) 100000))⟩,
    ⟨36, true, ((mkRat (48759) 100000))⟩,
    ⟨37, true, ((mkRat (3389) 8000))⟩,
    ⟨47, true, ((mkRat (543) 625))⟩,
    ⟨67, true, ((mkRat (9293) 25000))⟩,
    ⟨345, true, ((mkRat (100037) 200000))⟩,
    ⟨347, true, ((mkRat (395939) 1000000))⟩,
    ⟨45, false, ((mkRat (57443) 200000))⟩,
    ⟨67, false, ((mkRat (51631) 125000))⟩,
    ⟨467, true, ((mkRat (280753) 1000000))⟩,
    ⟨567, true, ((mkRat (37837) 200000))⟩,
    ⟨346, false, ((mkRat (25007) 100000))⟩,
    ⟨35, true, ((mkRat (41033) 200000))⟩,
    ⟨345, false, ((mkRat (509039) 1000000))⟩,
    ⟨56, false, ((mkRat (78211) 1000000))⟩]
theorem bittt_node_rpmpmmpmpmmmmpEndRecords_eq : bittt_node_rpmpmmpmpmmmmpEndRecords = bittt_node_rpmpmmpmpmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmmmpEndArea0_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea1_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea2_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea3_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea4_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea5_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea6_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea7_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea8_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea9_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea10_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea11_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea12_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea13_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea14_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea15_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea16_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea17_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea18_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea19_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea20_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea21_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea22_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea23_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea24_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea25_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea26_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea27_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea28_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea29_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea30_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea31_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea32_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea33_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea34_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea35_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea36_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea37_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea38_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea39_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea40_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea41_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea42_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea43_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea44_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea45_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (540,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea46_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (552,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea47_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (564,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea48_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (576,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea49_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (588,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea50_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (600,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea51_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (612,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea52_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (624,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea53_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (636,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea54_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (648,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea55_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (660,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea56_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (672,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea57_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (684,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea58_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (696,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea59_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (708,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea60_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (720,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea61_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (732,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea62_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (744,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea63_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (756,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea64_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (768,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea65_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (780,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea66_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (792,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea67_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 bittt_node_rpmpmmpmpmmmmpEndRecords (804,3) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmpEndArea_checked :
    bittt_node_rpmpmmpmpmmmmpEnd.area.check .bittt bittt_node_rpmpmmpmpmmmmpEndInput bittt_node_rpmpmmpmpmmmmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 12), (672, 12), (684, 12), (696, 12), (708, 12), (720, 12), (732, 12), (744, 12), (756, 12), (768, 12), (780, 12), (792, 12), (804, 3)] bittt_node_rpmpmmpmpmmmmpEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpmpmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmpEndArea0_checked, bittt_node_rpmpmmpmpmmmmpEndArea1_checked, bittt_node_rpmpmmpmpmmmmpEndArea2_checked, bittt_node_rpmpmmpmpmmmmpEndArea3_checked, bittt_node_rpmpmmpmpmmmmpEndArea4_checked, bittt_node_rpmpmmpmpmmmmpEndArea5_checked, bittt_node_rpmpmmpmpmmmmpEndArea6_checked, bittt_node_rpmpmmpmpmmmmpEndArea7_checked, bittt_node_rpmpmmpmpmmmmpEndArea8_checked, bittt_node_rpmpmmpmpmmmmpEndArea9_checked, bittt_node_rpmpmmpmpmmmmpEndArea10_checked, bittt_node_rpmpmmpmpmmmmpEndArea11_checked, bittt_node_rpmpmmpmpmmmmpEndArea12_checked, bittt_node_rpmpmmpmpmmmmpEndArea13_checked, bittt_node_rpmpmmpmpmmmmpEndArea14_checked, bittt_node_rpmpmmpmpmmmmpEndArea15_checked, bittt_node_rpmpmmpmpmmmmpEndArea16_checked, bittt_node_rpmpmmpmpmmmmpEndArea17_checked, bittt_node_rpmpmmpmpmmmmpEndArea18_checked, bittt_node_rpmpmmpmpmmmmpEndArea19_checked, bittt_node_rpmpmmpmpmmmmpEndArea20_checked, bittt_node_rpmpmmpmpmmmmpEndArea21_checked, bittt_node_rpmpmmpmpmmmmpEndArea22_checked, bittt_node_rpmpmmpmpmmmmpEndArea23_checked, bittt_node_rpmpmmpmpmmmmpEndArea24_checked, bittt_node_rpmpmmpmpmmmmpEndArea25_checked, bittt_node_rpmpmmpmpmmmmpEndArea26_checked, bittt_node_rpmpmmpmpmmmmpEndArea27_checked, bittt_node_rpmpmmpmpmmmmpEndArea28_checked, bittt_node_rpmpmmpmpmmmmpEndArea29_checked, bittt_node_rpmpmmpmpmmmmpEndArea30_checked, bittt_node_rpmpmmpmpmmmmpEndArea31_checked, bittt_node_rpmpmmpmpmmmmpEndArea32_checked, bittt_node_rpmpmmpmpmmmmpEndArea33_checked, bittt_node_rpmpmmpmpmmmmpEndArea34_checked, bittt_node_rpmpmmpmpmmmmpEndArea35_checked, bittt_node_rpmpmmpmpmmmmpEndArea36_checked, bittt_node_rpmpmmpmpmmmmpEndArea37_checked, bittt_node_rpmpmmpmpmmmmpEndArea38_checked, bittt_node_rpmpmmpmpmmmmpEndArea39_checked, bittt_node_rpmpmmpmpmmmmpEndArea40_checked, bittt_node_rpmpmmpmpmmmmpEndArea41_checked, bittt_node_rpmpmmpmpmmmmpEndArea42_checked, bittt_node_rpmpmmpmpmmmmpEndArea43_checked, bittt_node_rpmpmmpmpmmmmpEndArea44_checked, bittt_node_rpmpmmpmpmmmmpEndArea45_checked, bittt_node_rpmpmmpmpmmmmpEndArea46_checked, bittt_node_rpmpmmpmpmmmmpEndArea47_checked, bittt_node_rpmpmmpmpmmmmpEndArea48_checked, bittt_node_rpmpmmpmpmmmmpEndArea49_checked, bittt_node_rpmpmmpmpmmmmpEndArea50_checked, bittt_node_rpmpmmpmpmmmmpEndArea51_checked, bittt_node_rpmpmmpmpmmmmpEndArea52_checked, bittt_node_rpmpmmpmpmmmmpEndArea53_checked, bittt_node_rpmpmmpmpmmmmpEndArea54_checked, bittt_node_rpmpmmpmpmmmmpEndArea55_checked, bittt_node_rpmpmmpmpmmmmpEndArea56_checked, bittt_node_rpmpmmpmpmmmmpEndArea57_checked, bittt_node_rpmpmmpmpmmmmpEndArea58_checked, bittt_node_rpmpmmpmpmmmmpEndArea59_checked, bittt_node_rpmpmmpmpmmmmpEndArea60_checked, bittt_node_rpmpmmpmpmmmmpEndArea61_checked, bittt_node_rpmpmmpmpmmmmpEndArea62_checked, bittt_node_rpmpmmpmpmmmmpEndArea63_checked, bittt_node_rpmpmmpmpmmmmpEndArea64_checked, bittt_node_rpmpmmpmpmmmmpEndArea65_checked, bittt_node_rpmpmmpmpmmmmpEndArea66_checked, bittt_node_rpmpmmpmpmmmmpEndArea67_checked]

theorem bittt_node_rpmpmmpmpmmmmpEnd_checked : bittt_node_rpmpmmpmpmmmmpEnd.check .bittt bittt_node_rpmpmmpmpmmmmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpmmpmpmmmmpEndSigns_checked bittt_node_rpmpmmpmpmmmmpEndArea_checked
  rw [← bittt_node_rpmpmmpmpmmmmpEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpmpmmmmp : Branch :=
  .refine bittt_node_rpmpmmpmpmmmmpStage0 (.refine bittt_node_rpmpmmpmpmmmmpStage1 (.area bittt_node_rpmpmmpmpmmmmpEnd))

theorem bittt_node_rpmpmmpmpmmmmp_checked : bittt_node_rpmpmmpmpmmmmp.check .bittt [((mkRat (78671) 100000), 1), ((mkRat (185479) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (201649) 1000000), (mkRat (530291) 1000000)), ((mkRat (48059) 250000), (mkRat (516551) 1000000)), ((mkRat (241381) 1000000), (mkRat (71833) 125000)), ((mkRat (13391) 31250), (mkRat (376053) 500000)), ((mkRat (23119) 31250), 1), ((mkRat (61571) 125000), (mkRat (11027) 12500)), ((mkRat (565189) 1000000), (mkRat (441077) 500000)), ((mkRat (186633) 250000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (715851) 1000000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rpmpmmpmpmmmmpStage0.check .bittt bittt_node_rpmpmmpmpmmmmpStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) && (bittt_node_rpmpmmpmpmmmmpStage1.check .bittt bittt_node_rpmpmmpmpmmmmpStage1Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) && (bittt_node_rpmpmmpmpmmmmpEnd.check .bittt bittt_node_rpmpmmpmpmmmmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true
  rw [bittt_node_rpmpmmpmpmmmmpStage0_checked, bittt_node_rpmpmmpmpmmmmpStage1_checked, bittt_node_rpmpmmpmpmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
