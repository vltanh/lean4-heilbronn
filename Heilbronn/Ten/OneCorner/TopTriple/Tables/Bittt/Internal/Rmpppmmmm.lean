module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1028421991) 113375000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 8⟩ ((1, 6, 8), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (387929837) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000)))], #[⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [13, 4, 14, 3, 23], ⟨areaIndex (3, 4, 5), true, ((mkRat (51943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [22, 0, 14, 5, 26], ⟨areaIndex (1, 3, 6), true, ((mkRat (18867) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 5, 22, 3, 26], ⟨areaIndex (3, 4, 6), true, ((mkRat (112907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [20, 1, 15, 3, 27], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [10, 6, 18, 1, 11, 3, 24], ⟨areaIndex (1, 3, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [29, 5, 23], ⟨areaIndex (0, 1, 6), false, ((mkRat (162533) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [23, 32, 4, 2, 7, 16, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [33, 17, 8, 2, 3, 31, 30], ⟨areaIndex (3, 4, 5), true, ((mkRat (197363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [25, 35, 6, 4, 25], ⟨areaIndex (0, 3, 5), false, ((mkRat (175247) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [36, 22, 8, 5, 0, 32], ⟨areaIndex (1, 3, 6), true, ((mkRat (109297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [36, 22, 8, 5, 3, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (137369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [36, 22, 8, 5, 7, 21, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (1511) 12500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [23, 37, 5], ⟨areaIndex (0, 1, 6), false, ((mkRat (797703) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [34, 6, 9], ⟨areaIndex (0, 4, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [19, 12, 37], ⟨areaIndex (1, 2, 3), true, ((mkRat (295297) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [42, 6, 18, 1, 11, 3, 24], ⟨areaIndex (1, 3, 5), true, ((mkRat (32837) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [40, 17, 8, 2, 3, 31, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (105079) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [40, 17, 8, 2, 41, 16, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (483) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [25, 44, 6, 4, 25], ⟨areaIndex (0, 3, 5), false, ((mkRat (688193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [46, 22, 8, 5, 0, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (55767) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [46, 22, 8, 5, 3, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (35413) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [46, 22, 8, 5, 41, 21, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (31287) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [23, 47, 5], ⟨areaIndex (0, 1, 6), false, ((mkRat (397733) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [45, 6, 9], ⟨areaIndex (0, 4, 9), true, ((mkRat (1227) 4000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [19, 12, 47], ⟨areaIndex (1, 2, 3), true, ((mkRat (148767) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [52, 6, 18, 1, 11, 3, 24], ⟨areaIndex (1, 3, 5), true, ((mkRat (32889) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [50, 17, 8, 2, 3, 31, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (13181) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [50, 17, 8, 2, 51, 16, 49], ⟨areaIndex (4, 5, 9), true, ((mkRat (30437) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [25, 54, 6, 4, 25], ⟨areaIndex (0, 3, 5), false, ((mkRat (137491) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [56, 22, 8, 5, 0, 53], ⟨areaIndex (1, 3, 6), true, ((mkRat (55841) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [56, 22, 8, 5, 3, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (8869) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [56, 22, 8, 5, 51, 21, 55], ⟨areaIndex (4, 6, 9), true, ((mkRat (25161) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [23, 57, 5], ⟨areaIndex (0, 1, 6), false, ((mkRat (397659) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [55, 6, 9], ⟨areaIndex (0, 4, 9), true, ((mkRat (76937) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [19, 12, 57], ⟨areaIndex (1, 2, 3), true, ((mkRat (148841) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [62, 6, 18, 1, 11, 3, 24], ⟨areaIndex (1, 3, 5), true, ((mkRat (13157) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [60, 17, 8, 2, 3, 31, 58], ⟨areaIndex (3, 4, 5), true, ((mkRat (105471) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [60, 17, 8, 2, 61, 16, 59], ⟨areaIndex (4, 5, 9), true, ((mkRat (121947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [25, 64, 6, 4, 25], ⟨areaIndex (0, 3, 5), false, ((mkRat (687409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [66, 22, 8, 5, 0, 63], ⟨areaIndex (1, 3, 6), true, ((mkRat (111691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [66, 22, 8, 5, 3, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (141919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [66, 22, 8, 5, 61, 21, 65], ⟨areaIndex (4, 6, 9), true, ((mkRat (125969) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [23, 67, 5], ⟨areaIndex (0, 1, 6), false, ((mkRat (795309) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [65, 6, 9], ⟨areaIndex (0, 4, 9), true, ((mkRat (307947) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [19, 12, 67], ⟨areaIndex (1, 2, 3), true, ((mkRat (297691) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [72, 6, 18, 1, 11, 3, 24], ⟨areaIndex (1, 3, 5), true, ((mkRat (131571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [70, 17, 8, 2, 3, 31, 68], ⟨areaIndex (3, 4, 5), true, ((mkRat (3296) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [70, 17, 8, 2, 71, 16, 69], ⟨areaIndex (4, 5, 9), true, ((mkRat (12199) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [25, 74, 6, 4, 25], ⟨areaIndex (0, 3, 5), false, ((mkRat (687407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [76, 22, 8, 5, 0, 73], ⟨areaIndex (1, 3, 6), true, ((mkRat (27923) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [76, 22, 8, 5, 3, 74], ⟨areaIndex (3, 4, 6), true, ((mkRat (887) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [76, 22, 8, 5, 71, 21, 75], ⟨areaIndex (4, 6, 9), true, ((mkRat (63001) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [23, 77, 5], ⟨areaIndex (0, 1, 6), false, ((mkRat (198827) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [75, 6, 9], ⟨areaIndex (0, 4, 9), true, ((mkRat (30799) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [80, 17, 8, 2, 3, 31, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (42189) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [80, 17, 8, 2, 81, 16, 79], ⟨areaIndex (4, 5, 9), true, ((mkRat (121999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [25, 82, 6, 4, 25], ⟨areaIndex (0, 3, 5), false, ((mkRat (343703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [84, 22, 8, 5, 81, 21, 83], ⟨areaIndex (4, 6, 9), true, ((mkRat (126009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [83, 6, 9], ⟨areaIndex (0, 4, 9), true, ((mkRat (307999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [80, 17, 8, 2, 86, 16, 85], ⟨areaIndex (4, 5, 9), true, ((mkRat (122001) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [87, 6, 9], ⟨areaIndex (0, 4, 9), true, ((mkRat (308001) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 88 (0, 4, 9) false, [((mkRat (-308001) 1000000), []), (-1, [3, 13]), (1, [12])]⟩],
    [⟨0, 12, true, ((mkRat (67429) 200000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmpppmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1028421991) 113375000000)),
    .box (0, 4, 9) false ((mkRat (4047950347) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 8⟩ ((1, 6, 8), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[], #[]⟩,
   ⟨[],
    [],
    [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmpppmmmmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmmStage0Facts0 : List SFact := (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmpppmmmmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmStage0Facts1 : List SFact := bittt_node_rmpppmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmStage0Facts0
theorem bittt_node_rmpppmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts0 bittt_node_rmpppmmmmStage0SignData1 = some bittt_node_rmpppmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmStage0Facts2 : List SFact := bittt_node_rmpppmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmStage0Facts1
theorem bittt_node_rmpppmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts1 bittt_node_rmpppmmmmStage0SignData2 = some bittt_node_rmpppmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmStage0Facts3 : List SFact := bittt_node_rmpppmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmStage0Facts2
theorem bittt_node_rmpppmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts2 bittt_node_rmpppmmmmStage0SignData3 = some bittt_node_rmpppmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmStage0Facts4 : List SFact := bittt_node_rmpppmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmStage0Facts3
theorem bittt_node_rmpppmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts3 bittt_node_rmpppmmmmStage0SignData4 = some bittt_node_rmpppmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmStage0.signs.drop 32).take 1
def bittt_node_rmpppmmmmStage0Facts5 : List SFact := bittt_node_rmpppmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmStage0Facts4
theorem bittt_node_rmpppmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts4 bittt_node_rmpppmmmmStage0SignData5 = some bittt_node_rmpppmmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts0 bittt_node_rmpppmmmmStage0.signs = some bittt_node_rmpppmmmmStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmStage0SignData1 ++ (bittt_node_rmpppmmmmStage0SignData2 ++ (bittt_node_rmpppmmmmStage0SignData3 ++ (bittt_node_rmpppmmmmStage0SignData4 ++ (bittt_node_rmpppmmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts0 steps = some bittt_node_rmpppmmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmStage0Signs4_checked (bittt_node_rmpppmmmmStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmStage0.area.seeds (24,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage0Seeds_checked : bittt_node_rmpppmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmStage0Seeds0_checked, bittt_node_rmpppmmmmStage0Seeds1_checked, bittt_node_rmpppmmmmStage0Seeds2_checked, bittt_node_rmpppmmmmStage0Seeds3_checked]

def bittt_node_rmpppmmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (387929837) 500000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨345, true, ((mkRat (51943) 500000))⟩,
    ⟨136, true, ((mkRat (18867) 200000))⟩,
    ⟨346, true, ((mkRat (112907) 1000000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨135, true, ((mkRat (129833) 1000000))⟩,
    ⟨16, false, ((mkRat (162533) 200000))⟩,
    ⟨459, true, ((mkRat (29287) 250000))⟩,
    ⟨345, true, ((mkRat (197363) 1000000))⟩,
    ⟨35, false, ((mkRat (175247) 250000))⟩,
    ⟨136, true, ((mkRat (109297) 1000000))⟩,
    ⟨346, true, ((mkRat (137369) 1000000))⟩,
    ⟨469, true, ((mkRat (1511) 12500))⟩,
    ⟨16, false, ((mkRat (797703) 1000000))⟩,
    ⟨49, true, ((mkRat (75787) 250000))⟩,
    ⟨123, true, ((mkRat (295297) 1000000))⟩,
    ⟨135, true, ((mkRat (32837) 250000))⟩,
    ⟨345, true, ((mkRat (105079) 500000))⟩,
    ⟨459, true, ((mkRat (483) 4000))⟩,
    ⟨35, false, ((mkRat (688193) 1000000))⟩,
    ⟨136, true, ((mkRat (55767) 500000))⟩,
    ⟨346, true, ((mkRat (35413) 250000))⟩,
    ⟨469, true, ((mkRat (31287) 250000))⟩,
    ⟨16, false, ((mkRat (397733) 500000))⟩,
    ⟨49, true, ((mkRat (1227) 4000))⟩,
    ⟨123, true, ((mkRat (148767) 500000))⟩,
    ⟨135, true, ((mkRat (32889) 250000))⟩,
    ⟨345, true, ((mkRat (13181) 62500))⟩,
    ⟨459, true, ((mkRat (30437) 250000))⟩,
    ⟨35, false, ((mkRat (137491) 200000))⟩,
    ⟨136, true, ((mkRat (55841) 500000))⟩,
    ⟨346, true, ((mkRat (8869) 62500))⟩,
    ⟨469, true, ((mkRat (25161) 200000))⟩,
    ⟨16, false, ((mkRat (397659) 500000))⟩,
    ⟨49, true, ((mkRat (76937) 250000))⟩,
    ⟨123, true, ((mkRat (148841) 500000))⟩,
    ⟨135, true, ((mkRat (13157) 100000))⟩,
    ⟨345, true, ((mkRat (105471) 500000))⟩,
    ⟨459, true, ((mkRat (121947) 1000000))⟩,
    ⟨35, false, ((mkRat (687409) 1000000))⟩,
    ⟨136, true, ((mkRat (111691) 1000000))⟩,
    ⟨346, true, ((mkRat (141919) 1000000))⟩,
    ⟨469, true, ((mkRat (125969) 1000000))⟩,
    ⟨16, false, ((mkRat (795309) 1000000))⟩,
    ⟨49, true, ((mkRat (307947) 1000000))⟩,
    ⟨123, true, ((mkRat (297691) 1000000))⟩,
    ⟨135, true, ((mkRat (131571) 1000000))⟩,
    ⟨345, true, ((mkRat (3296) 15625))⟩,
    ⟨459, true, ((mkRat (12199) 100000))⟩,
    ⟨35, false, ((mkRat (687407) 1000000))⟩,
    ⟨136, true, ((mkRat (27923) 250000))⟩,
    ⟨346, true, ((mkRat (887) 6250))⟩,
    ⟨469, true, ((mkRat (63001) 500000))⟩,
    ⟨16, false, ((mkRat (198827) 250000))⟩,
    ⟨49, true, ((mkRat (30799) 100000))⟩,
    ⟨345, true, ((mkRat (42189) 200000))⟩,
    ⟨459, true, ((mkRat (121999) 1000000))⟩,
    ⟨35, false, ((mkRat (343703) 500000))⟩,
    ⟨469, true, ((mkRat (126009) 1000000))⟩,
    ⟨49, true, ((mkRat (307999) 1000000))⟩,
    ⟨459, true, ((mkRat (122001) 1000000))⟩,
    ⟨49, true, ((mkRat (308001) 1000000))⟩]
theorem bittt_node_rmpppmmmmStage0Records_eq : bittt_node_rmpppmmmmStage0Records = bittt_node_rmpppmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmStage0Area0_checked :
    bittt_node_rmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts5 bittt_node_rmpppmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage0Area1_checked :
    bittt_node_rmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts5 bittt_node_rmpppmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage0Area2_checked :
    bittt_node_rmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts5 bittt_node_rmpppmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage0Area3_checked :
    bittt_node_rmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts5 bittt_node_rmpppmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage0Area4_checked :
    bittt_node_rmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts5 bittt_node_rmpppmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage0Area5_checked :
    bittt_node_rmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts5 bittt_node_rmpppmmmmStage0Records (60,1) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage0Area_checked :
    bittt_node_rmpppmmmmStage0.area.check .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 1)] bittt_node_rmpppmmmmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmStage0Area0_checked, bittt_node_rmpppmmmmStage0Area1_checked, bittt_node_rmpppmmmmStage0Area2_checked, bittt_node_rmpppmmmmStage0Area3_checked, bittt_node_rmpppmmmmStage0Area4_checked, bittt_node_rmpppmmmmStage0Area5_checked]

theorem bittt_node_rmpppmmmmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmStage0.coordinate.factors (0,1)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts5 bittt_node_rmpppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage0Factors_checked : bittt_node_rmpppmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts5 bittt_node_rmpppmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmStage0Factors0_checked]

def bittt_node_rmpppmmmmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmStage0.coordinate.updates.drop 0).take 1
def bittt_node_rmpppmmmmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0CutData1 = some bittt_node_rmpppmmmmStage0CutBox1 := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0.coordinate.updates = some bittt_node_rmpppmmmmStage0.coordinate.final := by
  exact bittt_node_rmpppmmmmStage0Cut1_checked

theorem bittt_node_rmpppmmmmStage0Coordinate_checked :
    bittt_node_rmpppmmmmStage0.coordinate.check .bittt bittt_node_rmpppmmmmStage0Input bittt_node_rmpppmmmmStage0Facts5 bittt_node_rmpppmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmStage0Factors_checked bittt_node_rmpppmmmmStage0Cuts_checked

theorem bittt_node_rmpppmmmmStage0_checked : bittt_node_rmpppmmmmStage0.check .bittt bittt_node_rmpppmmmmStage0Input (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmStage0Signs_checked bittt_node_rmpppmmmmStage0Area_checked (bittt_node_rmpppmmmmStage0Records_eq ▸ bittt_node_rmpppmmmmStage0Coordinate_checked)

def bittt_node_rmpppmmmmStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmmStage1Facts0 : List SFact := (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmpppmmmmStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmStage1Facts1 : List SFact := bittt_node_rmpppmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmStage1Facts0
theorem bittt_node_rmpppmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmStage1Input bittt_node_rmpppmmmmStage1Facts0 bittt_node_rmpppmmmmStage1SignData1 = some bittt_node_rmpppmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmStage1Facts2 : List SFact := bittt_node_rmpppmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmStage1Facts1
theorem bittt_node_rmpppmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmStage1Input bittt_node_rmpppmmmmStage1Facts1 bittt_node_rmpppmmmmStage1SignData2 = some bittt_node_rmpppmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmStage1Facts3 : List SFact := bittt_node_rmpppmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmStage1Facts2
theorem bittt_node_rmpppmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmStage1Input bittt_node_rmpppmmmmStage1Facts2 bittt_node_rmpppmmmmStage1SignData3 = some bittt_node_rmpppmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmStage1Facts4 : List SFact := bittt_node_rmpppmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmStage1Facts3
theorem bittt_node_rmpppmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmStage1Input bittt_node_rmpppmmmmStage1Facts3 bittt_node_rmpppmmmmStage1SignData4 = some bittt_node_rmpppmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmStage1.signs.drop 32).take 1
def bittt_node_rmpppmmmmStage1Facts5 : List SFact := bittt_node_rmpppmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmStage1Facts4
theorem bittt_node_rmpppmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmStage1Input bittt_node_rmpppmmmmStage1Facts4 bittt_node_rmpppmmmmStage1SignData5 = some bittt_node_rmpppmmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmStage1Input bittt_node_rmpppmmmmStage1Facts0 bittt_node_rmpppmmmmStage1.signs = some bittt_node_rmpppmmmmStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmStage1SignData1 ++ (bittt_node_rmpppmmmmStage1SignData2 ++ (bittt_node_rmpppmmmmStage1SignData3 ++ (bittt_node_rmpppmmmmStage1SignData4 ++ (bittt_node_rmpppmmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmStage1Input bittt_node_rmpppmmmmStage1Facts0 steps = some bittt_node_rmpppmmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmStage1Signs4_checked (bittt_node_rmpppmmmmStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmStage1Area_checked : bittt_node_rmpppmmmmStage1.area.check .bittt bittt_node_rmpppmmmmStage1Input bittt_node_rmpppmmmmStage1Facts5 = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage1Factors_checked : bittt_node_rmpppmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmStage1Input bittt_node_rmpppmmmmStage1Facts5 bittt_node_rmpppmmmmStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmStage1Input bittt_node_rmpppmmmmStage1.coordinate.updates = some bittt_node_rmpppmmmmStage1.coordinate.final := by
  rfl

theorem bittt_node_rmpppmmmmStage1Coordinate_checked :
    bittt_node_rmpppmmmmStage1.coordinate.check .bittt bittt_node_rmpppmmmmStage1Input bittt_node_rmpppmmmmStage1Facts5 bittt_node_rmpppmmmmStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmStage1Factors_checked bittt_node_rmpppmmmmStage1Cuts_checked

theorem bittt_node_rmpppmmmmStage1_checked : bittt_node_rmpppmmmmStage1.check .bittt bittt_node_rmpppmmmmStage1Input (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmStage1Signs_checked bittt_node_rmpppmmmmStage1Area_checked (bittt_node_rmpppmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
