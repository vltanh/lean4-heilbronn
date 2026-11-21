module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-27896092923) 226750000000)),
    .box (0, 3, 9) true ((mkRat (-26816331823) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-5190870397) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-259738433) 100000000000)),
    .box (1, 5, 8) true ((mkRat (41293305523) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-8895648083) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (4211253991) 250000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 1, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (67287479187) 100000000000)),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 0, 5, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (19052323451) 22675000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (7463981957) 50000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (39701) 100000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 4) true .box, ((mkRat (918801) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (49529699) 50000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (239969857) 250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (410923647) 500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (67287479187) 100000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [35, 19, 5], ⟨areaIndex (0, 3, 5), false, ((mkRat (309297) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [36, 28, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (14697) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [5, 2, 1, 9, 36], ⟨areaIndex (0, 1, 5), true, ((mkRat (94271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [30, 1, 14, 6, 37], ⟨areaIndex (1, 4, 7), true, ((mkRat (51827) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [12, 5, 17, 1, 13, 4, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (10957) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 7), [1, 31, 42, 8, 6, 16, 33], ⟨areaIndex (4, 5, 6), true, ((mkRat (94827) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 5), [0, 31, 43, 11, 41, 24, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (67491) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [45, 33, 11], ⟨areaIndex (0, 1, 6), false, ((mkRat (386009) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [44, 5, 8], ⟨areaIndex (0, 4, 6), true, ((mkRat (280827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [46, 16, 8, 41, 7, 15, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (57703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 6, false⟩, [36, 27, 9, 5, 40, 28], ⟨areaIndex (4, 5, 6), false, ((mkRat (333017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [36, 28, 11, 47, 32, 33], ⟨areaIndex (0, 1, 6), false, ((mkRat (650917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [38, 31, 24, 22, 4, 5, 6], ⟨areaIndex (0, 4, 6), true, ((mkRat (74293) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [48, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (150703) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [20, 31, 22, 28, 49], ⟨areaIndex (3, 6, 7), true, ((mkRat (51943) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 53, 31], ⟨areaIndex (3, 5, 7), true, ((mkRat (144943) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [50, 16, 8, 41, 52, 15, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (15347) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [55, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (38597) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [50, 16, 8, 41, 56, 15, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (123829) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [57, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (309829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [50, 16, 8, 41, 58, 15, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (123979) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [59, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (309979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [50, 16, 8, 41, 60, 15, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (31) 250))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [61, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (31) 100))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [50, 16, 8, 41, 62, 15, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (124003) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [63, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (310003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [50, 16, 8, 41, 64, 15, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (31001) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [65, 5, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (77501) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 6 (0, 4, 7) false, [((mkRat (-823) 1000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 18 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 25 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 21 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 13 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 54 (3, 5, 7) false, [((mkRat (-144943) 500000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 26 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 22 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 9 (0, 5, 7) false, [((mkRat (-279) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 51 (0, 4, 6) false, [((mkRat (-74293) 250000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 40 (0, 4, 6) false, [((mkRat (14697) 25000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 66 (0, 4, 9) false, [((mkRat (-77501) 250000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 28 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 23 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 5 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩],
    [⟨0, 2, true, ((mkRat (50609) 500000))⟩,
    ⟨1, 8, true, ((mkRat (10789) 12500))⟩,
    ⟨2, 1, false, ((mkRat (918767) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (878901) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (20171) 50000))⟩,
    ⟨5, 1, true, ((mkRat (40617) 125000))⟩,
    ⟨5, 4, false, ((mkRat (520319) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (54013) 125000))⟩,
    ⟨7, 12, false, ((mkRat (424117) 500000))⟩,
    ⟨8, 7, true, ((mkRat (246383) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (166271) 500000))⟩,
    ⟨10, 6, true, ((mkRat (64017) 200000))⟩,
    ⟨11, 6, false, ((mkRat (850107) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (352751) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (16491) 25000))⟩,
    ⟨14, 13, true, ((mkRat (1839) 4000))⟩,
    ⟨15, 3, false, ((mkRat (198479) 500000))⟩,
    ⟨16, 5, false, ((mkRat (706063) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (306861) 500000))⟩,
    ⟨1, 8, true, ((mkRat (172637) 200000))⟩,
    ⟨2, 1, false, ((mkRat (918711) 1000000))⟩,
    ⟨5, 1, true, ((mkRat (324979) 1000000))⟩,
    ⟨5, 4, false, ((mkRat (260101) 500000))⟩,
    ⟨7, 12, false, ((mkRat (42411) 50000))⟩,
    ⟨8, 7, true, ((mkRat (246949) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (61963) 500000))⟩,
    ⟨10, 6, true, ((mkRat (160069) 500000))⟩,
    ⟨11, 6, false, ((mkRat (84973) 100000))⟩,
    ⟨14, 13, true, ((mkRat (459761) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (25307) 250000))⟩,
    ⟨5, 1, true, ((mkRat (325003) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (10803) 25000))⟩,
    ⟨8, 7, true, ((mkRat (247059) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (80037) 250000))⟩,
    ⟨12, 12, true, ((mkRat (352761) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (14121) 20000))⟩,
    ⟨17, 11, true, ((mkRat (153433) 250000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (325003) 1000000), (mkRat (918711) 1000000)), ((mkRat (25307) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (61963) 500000), (mkRat (260101) 500000)), ((mkRat (166271) 500000), (mkRat (14121) 20000)), ((mkRat (80037) 250000), (mkRat (84973) 100000)), ((mkRat (247059) 1000000), (mkRat (16491) 25000)), ((mkRat (172637) 200000), 1), ((mkRat (10803) 25000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (153433) 250000), 1), ((mkRat (352761) 1000000), (mkRat (42411) 50000)), ((mkRat (459761) 1000000), (mkRat (881667) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-13967993101) 113375000000)),
    .box (0, 3, 9) true ((mkRat (-2685157997) 22675000000)),
    .box (0, 4, 6) false ((mkRat (-728732811) 12500000000)),
    .box (0, 4, 9) false ((mkRat (-1388115507) 500000000000)),
    .box (1, 5, 8) true ((mkRat (5147004821) 62500000000)),
    .box (2, 5, 7) false ((mkRat (-9304466227) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (1620359101) 100000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 1, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (67278540867) 100000000000)),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 0, 5, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true)],
   ⟨[(.floor (0, 3, 4) true, ((mkRat (95263989729) 113375000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cap (0, 4, 7) false .box, ((mkRat (23995321) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (67278540867) 100000000000)))], #[⟨.relation (.fan (0, 4, 7) 6), [13, 11, 4], ⟨areaIndex (0, 4, 6), false, ((mkRat (587813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 6, false⟩, [13, 10, 3, 1, 15, 11], ⟨areaIndex (4, 5, 6), false, ((mkRat (166479) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [14, 12, 9, 7, 0, 1, 2], ⟨areaIndex (0, 4, 6), true, ((mkRat (148601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [6, 12, 7, 11, 16], ⟨areaIndex (3, 6, 7), true, ((mkRat (3247) 31250))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [7, 18, 12], ⟨areaIndex (3, 5, 7), true, ((mkRat (18119) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 19 (3, 5, 7) false, [((mkRat (-18119) 62500), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 3 (0, 5, 7) false, [((mkRat (-279) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 17 (0, 4, 6) false, [((mkRat (-148601) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 15 (0, 4, 6) false, [((mkRat (587813) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 11 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 8 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 5 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 7 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩],
    [⟨0, 9, true, ((mkRat (21607) 50000))⟩,
    ⟨1, 5, true, ((mkRat (332553) 1000000))⟩,
    ⟨2, 6, true, ((mkRat (160089) 500000))⟩,
    ⟨3, 6, false, ((mkRat (849663) 1000000))⟩,
    ⟨4, 7, false, ((mkRat (659627) 1000000))⟩,
    ⟨5, 13, true, ((mkRat (459771) 1000000))⟩,
    ⟨6, 4, false, ((mkRat (520191) 1000000))⟩,
    ⟨7, 7, true, ((mkRat (247079) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (325003) 1000000), (mkRat (918711) 1000000)), ((mkRat (25307) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (61963) 500000), (mkRat (520191) 1000000)), ((mkRat (332553) 1000000), (mkRat (14121) 20000)), ((mkRat (160089) 500000), (mkRat (849663) 1000000)), ((mkRat (247079) 1000000), (mkRat (659627) 1000000)), ((mkRat (172637) 200000), 1), ((mkRat (21607) 50000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (153433) 250000), 1), ((mkRat (352761) 1000000), (mkRat (42411) 50000)), ((mkRat (459771) 1000000), (mkRat (881667) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmmpStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (324749) 1000000), (mkRat (918801) 1000000)), ((mkRat (5057) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39701) 100000)), ((mkRat (12391) 100000), (mkRat (520423) 1000000)), ((mkRat (66491) 200000), (mkRat (176571) 250000)), ((mkRat (62827) 200000), (mkRat (170439) 200000)), ((mkRat (245049) 1000000), (mkRat (660503) 1000000)), ((mkRat (215771) 250000), 1), ((mkRat (107851) 250000), (mkRat (869183) 1000000)), ((mkRat (403393) 1000000), (mkRat (219729) 250000)), ((mkRat (306821) 500000), 1), ((mkRat (88157) 250000), (mkRat (848323) 1000000)), ((mkRat (459647) 1000000), (mkRat (881667) 1000000))]

def bittt_node_rmmppppmmmmmpStage0Facts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmmppppmmmmmpStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmmpStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmmpStage0Facts1 : List SFact := bittt_node_rmmppppmmmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpStage0Facts0
theorem bittt_node_rmmppppmmmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts0 bittt_node_rmmppppmmmmmpStage0SignData1 = some bittt_node_rmmppppmmmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmmpStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmmpStage0Facts2 : List SFact := bittt_node_rmmppppmmmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpStage0Facts1
theorem bittt_node_rmmppppmmmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts1 bittt_node_rmmppppmmmmmpStage0SignData2 = some bittt_node_rmmppppmmmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmmpStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmmpStage0Facts3 : List SFact := bittt_node_rmmppppmmmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpStage0Facts2
theorem bittt_node_rmmppppmmmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts2 bittt_node_rmmppppmmmmmpStage0SignData3 = some bittt_node_rmmppppmmmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmmpStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmmpStage0Facts4 : List SFact := bittt_node_rmmppppmmmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpStage0Facts3
theorem bittt_node_rmmppppmmmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts3 bittt_node_rmmppppmmmmmpStage0SignData4 = some bittt_node_rmmppppmmmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmmpStage0.signs.drop 32).take 3
def bittt_node_rmmppppmmmmmpStage0Facts5 : List SFact := bittt_node_rmmppppmmmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpStage0Facts4
theorem bittt_node_rmmppppmmmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts4 bittt_node_rmmppppmmmmmpStage0SignData5 = some bittt_node_rmmppppmmmmmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts0 bittt_node_rmmppppmmmmmpStage0.signs = some bittt_node_rmmppppmmmmmpStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmmpStage0SignData1 ++ (bittt_node_rmmppppmmmmmpStage0SignData2 ++ (bittt_node_rmmppppmmmmmpStage0SignData3 ++ (bittt_node_rmmppppmmmmmpStage0SignData4 ++ (bittt_node_rmmppppmmmmmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts0 steps = some bittt_node_rmmppppmmmmmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmmpStage0Signs4_checked (bittt_node_rmmppppmmmmmpStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmmpStage0.area.seeds (32,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage0Seeds_checked : bittt_node_rmmppppmmmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmpStage0Seeds0_checked, bittt_node_rmmppppmmmmmpStage0Seeds1_checked, bittt_node_rmmppppmmmmmpStage0Seeds2_checked, bittt_node_rmmppppmmmmmpStage0Seeds3_checked, bittt_node_rmmppppmmmmmpStage0Seeds4_checked]

def bittt_node_rmmppppmmmmmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (19052323451) 22675000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (823) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (7463981957) 50000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (39701) 100000))⟩,
    ⟨17, false, (1)⟩,
    ⟨24, false, ((mkRat (918801) 1000000))⟩,
    ⟨34, false, ((mkRat (49529699) 50000000))⟩,
    ⟨47, false, ((mkRat (239969857) 250000000))⟩,
    ⟨48, false, ((mkRat (410923647) 500000000))⟩,
    ⟨357, false, ((mkRat (67287479187) 100000000000))⟩,
    ⟨35, false, ((mkRat (309297) 500000))⟩,
    ⟨46, false, ((mkRat (14697) 25000))⟩,
    ⟨15, true, ((mkRat (94271) 1000000))⟩,
    ⟨147, true, ((mkRat (51827) 500000))⟩,
    ⟨135, true, ((mkRat (10957) 100000))⟩,
    ⟨456, true, ((mkRat (94827) 1000000))⟩,
    ⟨167, true, ((mkRat (67491) 500000))⟩,
    ⟨16, false, ((mkRat (386009) 500000))⟩,
    ⟨46, true, ((mkRat (280827) 1000000))⟩,
    ⟨459, true, ((mkRat (57703) 500000))⟩,
    ⟨456, false, ((mkRat (333017) 1000000))⟩,
    ⟨16, false, ((mkRat (650917) 1000000))⟩,
    ⟨46, true, ((mkRat (74293) 250000))⟩,
    ⟨49, true, ((mkRat (150703) 500000))⟩,
    ⟨367, true, ((mkRat (51943) 500000))⟩,
    ⟨357, true, ((mkRat (144943) 500000))⟩,
    ⟨459, true, ((mkRat (15347) 125000))⟩,
    ⟨49, true, ((mkRat (38597) 125000))⟩,
    ⟨459, true, ((mkRat (123829) 1000000))⟩,
    ⟨49, true, ((mkRat (309829) 1000000))⟩,
    ⟨459, true, ((mkRat (123979) 1000000))⟩,
    ⟨49, true, ((mkRat (309979) 1000000))⟩,
    ⟨459, true, ((mkRat (31) 250))⟩,
    ⟨49, true, ((mkRat (31) 100))⟩,
    ⟨459, true, ((mkRat (124003) 1000000))⟩,
    ⟨49, true, ((mkRat (310003) 1000000))⟩,
    ⟨459, true, ((mkRat (31001) 250000))⟩,
    ⟨49, true, ((mkRat (77501) 250000))⟩]
theorem bittt_node_rmmppppmmmmmpStage0Records_eq : bittt_node_rmmppppmmmmmpStage0Records = bittt_node_rmmppppmmmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmmpStage0Area0_checked :
    bittt_node_rmmppppmmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts5 bittt_node_rmmppppmmmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage0Area1_checked :
    bittt_node_rmmppppmmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts5 bittt_node_rmmppppmmmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage0Area2_checked :
    bittt_node_rmmppppmmmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts5 bittt_node_rmmppppmmmmmpStage0Records (24,4) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage0Area_checked :
    bittt_node_rmmppppmmmmmpStage0.area.check .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmmpStage0Records [(0, 12), (12, 12), (24, 4)] bittt_node_rmmppppmmmmmpStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmpStage0Area0_checked, bittt_node_rmmppppmmmmmpStage0Area1_checked, bittt_node_rmmppppmmmmmpStage0Area2_checked]

theorem bittt_node_rmmppppmmmmmpStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts5 bittt_node_rmmppppmmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts5 bittt_node_rmmppppmmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmmpStage0.coordinate.factors (16,3)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts5 bittt_node_rmmppppmmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage0Factors_checked : bittt_node_rmmppppmmmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts5 bittt_node_rmmppppmmmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmpStage0Factors0_checked, bittt_node_rmmppppmmmmmpStage0Factors1_checked, bittt_node_rmmppppmmmmmpStage0Factors2_checked]

def bittt_node_rmmppppmmmmmpStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmmpStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (324749) 1000000), (mkRat (918767) 1000000)), ((mkRat (50609) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39701) 100000)), ((mkRat (12391) 100000), (mkRat (520423) 1000000)), ((mkRat (66491) 200000), (mkRat (176571) 250000)), ((mkRat (62827) 200000), (mkRat (170439) 200000)), ((mkRat (245049) 1000000), (mkRat (660503) 1000000)), ((mkRat (10789) 12500), 1), ((mkRat (107851) 250000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (306821) 500000), 1), ((mkRat (88157) 250000), (mkRat (848323) 1000000)), ((mkRat (459647) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0CutData1 = some bittt_node_rmmppppmmmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmmpStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (40617) 125000), (mkRat (918767) 1000000)), ((mkRat (50609) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39701) 100000)), ((mkRat (12391) 100000), (mkRat (520319) 1000000)), ((mkRat (66491) 200000), (mkRat (176571) 250000)), ((mkRat (62827) 200000), (mkRat (170439) 200000)), ((mkRat (246383) 1000000), (mkRat (660503) 1000000)), ((mkRat (10789) 12500), 1), ((mkRat (54013) 125000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (306821) 500000), 1), ((mkRat (88157) 250000), (mkRat (424117) 500000)), ((mkRat (459647) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage0CutBox1 bittt_node_rmmppppmmmmmpStage0CutData2 = some bittt_node_rmmppppmmmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmmpStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (40617) 125000), (mkRat (918767) 1000000)), ((mkRat (50609) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39701) 100000)), ((mkRat (12391) 100000), (mkRat (520319) 1000000)), ((mkRat (166271) 500000), (mkRat (176571) 250000)), ((mkRat (64017) 200000), (mkRat (850107) 1000000)), ((mkRat (246383) 1000000), (mkRat (16491) 25000)), ((mkRat (10789) 12500), 1), ((mkRat (54013) 125000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (306821) 500000), 1), ((mkRat (352751) 1000000), (mkRat (424117) 500000)), ((mkRat (459647) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage0CutBox2 bittt_node_rmmppppmmmmmpStage0CutData3 = some bittt_node_rmmppppmmmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmmpStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (40617) 125000), (mkRat (918767) 1000000)), ((mkRat (50609) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (12391) 100000), (mkRat (520319) 1000000)), ((mkRat (166271) 500000), (mkRat (706063) 1000000)), ((mkRat (64017) 200000), (mkRat (850107) 1000000)), ((mkRat (246383) 1000000), (mkRat (16491) 25000)), ((mkRat (172637) 200000), 1), ((mkRat (54013) 125000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (306861) 500000), 1), ((mkRat (352751) 1000000), (mkRat (424117) 500000)), ((mkRat (1839) 4000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage0CutBox3 bittt_node_rmmppppmmmmmpStage0CutData4 = some bittt_node_rmmppppmmmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmmpStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (324979) 1000000), (mkRat (918711) 1000000)), ((mkRat (50609) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (12391) 100000), (mkRat (260101) 500000)), ((mkRat (166271) 500000), (mkRat (706063) 1000000)), ((mkRat (64017) 200000), (mkRat (850107) 1000000)), ((mkRat (246949) 1000000), (mkRat (16491) 25000)), ((mkRat (172637) 200000), 1), ((mkRat (54013) 125000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (306861) 500000), 1), ((mkRat (352751) 1000000), (mkRat (42411) 50000)), ((mkRat (1839) 4000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage0CutBox4 bittt_node_rmmppppmmmmmpStage0CutData5 = some bittt_node_rmmppppmmmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmmpStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (324979) 1000000), (mkRat (918711) 1000000)), ((mkRat (25307) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (61963) 500000), (mkRat (260101) 500000)), ((mkRat (166271) 500000), (mkRat (706063) 1000000)), ((mkRat (160069) 500000), (mkRat (84973) 100000)), ((mkRat (246949) 1000000), (mkRat (16491) 25000)), ((mkRat (172637) 200000), 1), ((mkRat (54013) 125000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (306861) 500000), 1), ((mkRat (352751) 1000000), (mkRat (42411) 50000)), ((mkRat (459761) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage0CutBox5 bittt_node_rmmppppmmmmmpStage0CutData6 = some bittt_node_rmmppppmmmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmmpStage0CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (325003) 1000000), (mkRat (918711) 1000000)), ((mkRat (25307) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (61963) 500000), (mkRat (260101) 500000)), ((mkRat (166271) 500000), (mkRat (706063) 1000000)), ((mkRat (80037) 250000), (mkRat (84973) 100000)), ((mkRat (247059) 1000000), (mkRat (16491) 25000)), ((mkRat (172637) 200000), 1), ((mkRat (10803) 25000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (306861) 500000), 1), ((mkRat (352761) 1000000), (mkRat (42411) 50000)), ((mkRat (459761) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage0CutBox6 bittt_node_rmmppppmmmmmpStage0CutData7 = some bittt_node_rmmppppmmmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmmpStage0.coordinate.updates.drop 35).take 2
def bittt_node_rmmppppmmmmmpStage0CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (325003) 1000000), (mkRat (918711) 1000000)), ((mkRat (25307) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (61963) 500000), (mkRat (260101) 500000)), ((mkRat (166271) 500000), (mkRat (14121) 20000)), ((mkRat (80037) 250000), (mkRat (84973) 100000)), ((mkRat (247059) 1000000), (mkRat (16491) 25000)), ((mkRat (172637) 200000), 1), ((mkRat (10803) 25000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (153433) 250000), 1), ((mkRat (352761) 1000000), (mkRat (42411) 50000)), ((mkRat (459761) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage0CutBox7 bittt_node_rmmppppmmmmmpStage0CutData8 = some bittt_node_rmmppppmmmmmpStage0CutBox8 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0.coordinate.updates = some bittt_node_rmmppppmmmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmmpStage0CutData1 ++ (bittt_node_rmmppppmmmmmpStage0CutData2 ++ (bittt_node_rmmppppmmmmmpStage0CutData3 ++ (bittt_node_rmmppppmmmmmpStage0CutData4 ++ (bittt_node_rmmppppmmmmmpStage0CutData5 ++ (bittt_node_rmmppppmmmmmpStage0CutData6 ++ (bittt_node_rmmppppmmmmmpStage0CutData7 ++ (bittt_node_rmmppppmmmmmpStage0CutData8)))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmmpStage0CutBox8 = bittt_node_rmmppppmmmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage0Input updates = some bittt_node_rmmppppmmmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpStage0Cut7_checked (bittt_node_rmmppppmmmmmpStage0Cut8_checked)))))))))

theorem bittt_node_rmmppppmmmmmpStage0Coordinate_checked :
    bittt_node_rmmppppmmmmmpStage0.coordinate.check .bittt bittt_node_rmmppppmmmmmpStage0Input bittt_node_rmmppppmmmmmpStage0Facts5 bittt_node_rmmppppmmmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmmpStage0Factors_checked bittt_node_rmmppppmmmmmpStage0Cuts_checked

theorem bittt_node_rmmppppmmmmmpStage0_checked : bittt_node_rmmppppmmmmmpStage0.check .bittt bittt_node_rmmppppmmmmmpStage0Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmmpStage0Signs_checked bittt_node_rmmppppmmmmmpStage0Area_checked (bittt_node_rmmppppmmmmmpStage0Records_eq ▸ bittt_node_rmmppppmmmmmpStage0Coordinate_checked)

def bittt_node_rmmppppmmmmmpStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (325003) 1000000), (mkRat (918711) 1000000)), ((mkRat (25307) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (61963) 500000), (mkRat (260101) 500000)), ((mkRat (166271) 500000), (mkRat (14121) 20000)), ((mkRat (80037) 250000), (mkRat (84973) 100000)), ((mkRat (247059) 1000000), (mkRat (16491) 25000)), ((mkRat (172637) 200000), 1), ((mkRat (10803) 25000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (153433) 250000), 1), ((mkRat (352761) 1000000), (mkRat (42411) 50000)), ((mkRat (459761) 1000000), (mkRat (881667) 1000000))]

def bittt_node_rmmppppmmmmmpStage1Facts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmmppppmmmmmpStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmmpStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmmpStage1Facts1 : List SFact := bittt_node_rmmppppmmmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpStage1Facts0
theorem bittt_node_rmmppppmmmmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1Facts0 bittt_node_rmmppppmmmmmpStage1SignData1 = some bittt_node_rmmppppmmmmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmmpStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmmpStage1Facts2 : List SFact := bittt_node_rmmppppmmmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpStage1Facts1
theorem bittt_node_rmmppppmmmmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1Facts1 bittt_node_rmmppppmmmmmpStage1SignData2 = some bittt_node_rmmppppmmmmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmmpStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmmpStage1Facts3 : List SFact := bittt_node_rmmppppmmmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpStage1Facts2
theorem bittt_node_rmmppppmmmmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1Facts2 bittt_node_rmmppppmmmmmpStage1SignData3 = some bittt_node_rmmppppmmmmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmmpStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmmpStage1Facts4 : List SFact := bittt_node_rmmppppmmmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpStage1Facts3
theorem bittt_node_rmmppppmmmmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1Facts3 bittt_node_rmmppppmmmmmpStage1SignData4 = some bittt_node_rmmppppmmmmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmmpStage1.signs.drop 32).take 3
def bittt_node_rmmppppmmmmmpStage1Facts5 : List SFact := bittt_node_rmmppppmmmmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpStage1Facts4
theorem bittt_node_rmmppppmmmmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1Facts4 bittt_node_rmmppppmmmmmpStage1SignData5 = some bittt_node_rmmppppmmmmmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1Facts0 bittt_node_rmmppppmmmmmpStage1.signs = some bittt_node_rmmppppmmmmmpStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmmpStage1SignData1 ++ (bittt_node_rmmppppmmmmmpStage1SignData2 ++ (bittt_node_rmmppppmmmmmpStage1SignData3 ++ (bittt_node_rmmppppmmmmmpStage1SignData4 ++ (bittt_node_rmmppppmmmmmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1Facts0 steps = some bittt_node_rmmppppmmmmmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmmpStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmmpStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmmpStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmmpStage1Signs4_checked (bittt_node_rmmppppmmmmmpStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmmpStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmmpStage1.area.seeds (8,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage1Seeds_checked : bittt_node_rmmppppmmmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmpStage1Seeds0_checked, bittt_node_rmmppppmmmmmpStage1Seeds1_checked]

def bittt_node_rmmppppmmmmmpStage1Records : Array Endpoint := #[⟨34, true, ((mkRat (95263989729) 113375000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (823) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨47, false, ((mkRat (23995321) 25000000))⟩,
    ⟨357, false, ((mkRat (67278540867) 100000000000))⟩,
    ⟨46, false, ((mkRat (587813) 1000000))⟩,
    ⟨456, false, ((mkRat (166479) 500000))⟩,
    ⟨46, true, ((mkRat (148601) 500000))⟩,
    ⟨367, true, ((mkRat (3247) 31250))⟩,
    ⟨357, true, ((mkRat (18119) 62500))⟩]
theorem bittt_node_rmmppppmmmmmpStage1Records_eq : bittt_node_rmmppppmmmmmpStage1Records = bittt_node_rmmppppmmmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmmpStage1Area0_checked :
    bittt_node_rmmppppmmmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1Facts5 bittt_node_rmmppppmmmmmpStage1Records (0,5) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage1Area_checked :
    bittt_node_rmmppppmmmmmpStage1.area.check .bittt bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmmpStage1Records [(0, 5)] bittt_node_rmmppppmmmmmpStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmpStage1Area0_checked]

theorem bittt_node_rmmppppmmmmmpStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1Facts5 bittt_node_rmmppppmmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage1Factors_checked : bittt_node_rmmppppmmmmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1Facts5 bittt_node_rmmppppmmmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmpStage1Factors0_checked]

def bittt_node_rmmppppmmmmmpStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmmpStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (325003) 1000000), (mkRat (918711) 1000000)), ((mkRat (25307) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (61963) 500000), (mkRat (260101) 500000)), ((mkRat (332553) 1000000), (mkRat (14121) 20000)), ((mkRat (160089) 500000), (mkRat (849663) 1000000)), ((mkRat (247059) 1000000), (mkRat (659627) 1000000)), ((mkRat (172637) 200000), 1), ((mkRat (21607) 50000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (153433) 250000), 1), ((mkRat (352761) 1000000), (mkRat (42411) 50000)), ((mkRat (459761) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmpStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1CutData1 = some bittt_node_rmmppppmmmmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmmpStage1.coordinate.updates.drop 5).take 3
def bittt_node_rmmppppmmmmmpStage1CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (325003) 1000000), (mkRat (918711) 1000000)), ((mkRat (25307) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198479) 500000)), ((mkRat (61963) 500000), (mkRat (520191) 1000000)), ((mkRat (332553) 1000000), (mkRat (14121) 20000)), ((mkRat (160089) 500000), (mkRat (849663) 1000000)), ((mkRat (247079) 1000000), (mkRat (659627) 1000000)), ((mkRat (172637) 200000), 1), ((mkRat (21607) 50000), (mkRat (869183) 1000000)), ((mkRat (20171) 50000), (mkRat (878901) 1000000)), ((mkRat (153433) 250000), 1), ((mkRat (352761) 1000000), (mkRat (42411) 50000)), ((mkRat (459771) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmpStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage1CutBox1 bittt_node_rmmppppmmmmmpStage1CutData2 = some bittt_node_rmmppppmmmmmpStage1CutBox2 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1.coordinate.updates = some bittt_node_rmmppppmmmmmpStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmmpStage1CutData1 ++ (bittt_node_rmmppppmmmmmpStage1CutData2)
  have hUpdates : chunks = bittt_node_rmmppppmmmmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmmpStage1CutBox2 = bittt_node_rmmppppmmmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage1Input updates = some bittt_node_rmmppppmmmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmmpStage1Cut1_checked (bittt_node_rmmppppmmmmmpStage1Cut2_checked)))

theorem bittt_node_rmmppppmmmmmpStage1Coordinate_checked :
    bittt_node_rmmppppmmmmmpStage1.coordinate.check .bittt bittt_node_rmmppppmmmmmpStage1Input bittt_node_rmmppppmmmmmpStage1Facts5 bittt_node_rmmppppmmmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmmpStage1Factors_checked bittt_node_rmmppppmmmmmpStage1Cuts_checked

theorem bittt_node_rmmppppmmmmmpStage1_checked : bittt_node_rmmppppmmmmmpStage1.check .bittt bittt_node_rmmppppmmmmmpStage1Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmmpStage1Signs_checked bittt_node_rmmppppmmmmmpStage1Area_checked (bittt_node_rmmppppmmmmmpStage1Records_eq ▸ bittt_node_rmmppppmmmmmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
