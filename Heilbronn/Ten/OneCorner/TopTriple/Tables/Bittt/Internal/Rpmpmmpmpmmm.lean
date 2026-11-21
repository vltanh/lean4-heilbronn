module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpmpmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmpmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-31501772971) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 5) false ((mkRat (18698762183) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-2929021619) 7085937500)),
    .box (1, 2, 9) true ((mkRat (-1461) 40000)),
    .box (2, 4, 9) false ((mkRat (20313659119) 226750000000)),
    .box (3, 5, 8) false ((mkRat (28755109817) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (71603116589) 1000000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [9], 6, ((5, 6, 7), false)⟩ false ((mkRat (649301119) 1000000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (327890724961) 500000000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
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
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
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
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 6) true .box, ((mkRat (906013) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (813908323) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (190730597) 200000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (480055499) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (813301729) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (78624856353) 100000000000))),
    (.cap (0, 8, 9) false .box, ((mkRat (145195802349) 200000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (637965273557) 907000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (649301119) 1000000000))),
    (.cap (3, 8, 9) true .box, ((mkRat (112568686337) 500000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (327890724961) 500000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [52, 35, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (581653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [5, 12, 6, 11, 56], ⟨areaIndex (0, 3, 5), true, ((mkRat (115089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [8, 13, 9, 12, 57], ⟨areaIndex (0, 4, 5), true, ((mkRat (31161) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 63], ⟨areaIndex (2, 3, 4), true, ((mkRat (29773) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 6, 35, 4, 59], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 65, 36, 4, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (127287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 19, 35, 9, 63], ⟨areaIndex (4, 8, 9), true, ((mkRat (38893) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [31, 18, 35, 14, 32, 17, 51], ⟨areaIndex (6, 8, 9), true, ((mkRat (47819) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [37, 18, 69, 11, 38, 17, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (123169) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [26, 15, 36, 6, 27, 12, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (24379) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 29, 17, 26, 12, 28, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 29, 9, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (32513) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [72, 64, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (5156) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [34, 67, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (192531) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 52, 67], ⟨areaIndex (0, 8, 9), false, ((mkRat (661591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [39, 68, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (313287) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 73], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 71], ⟨areaIndex (0, 8, 9), true, ((mkRat (309169) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 72, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (61579) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 74], ⟨areaIndex (3, 4, 7), true, ((mkRat (69713) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 69], ⟨areaIndex (3, 4, 8), true, ((mkRat (85393) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 32, 70], ⟨areaIndex (3, 6, 8), true, ((mkRat (140819) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [49, 25, 10, 2, 67, 24, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (103887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [50, 27, 68, 75, 47, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (829461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 1, false⟩, [52, 35, 80, 67, 45, 46], ⟨areaIndex (0, 1, 9), false, ((mkRat (438941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 35, 80, 67, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (137871) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [55, 38, 13, 65, 1, 66, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (9909) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [55, 38, 13, 65, 79, 41, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [55, 40, 16, 68, 79, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (117407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [56, 90, 12, 11, 52, 33], ⟨areaIndex (3, 5, 8), false, ((mkRat (717051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [77, 71, 13, 12, 78, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (70797) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [77, 71, 13, 12, 50, 83, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (130311) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [94, 36, 72, 27, 4, 93], ⟨areaIndex (0, 4, 6), true, ((mkRat (13983) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [94, 36, 72, 27, 59, 92], ⟨areaIndex (3, 6, 8), false, ((mkRat (307231) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [59, 69, 35, 30, 50, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (83941) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [60, 43, 34, 85, 84, 42, 91], ⟨areaIndex (6, 8, 9), true, ((mkRat (123923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [96, 98, 35, 32, 52, 15], ⟨areaIndex (0, 8, 9), false, ((mkRat (650903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [62, 42, 39, 36, 74, 43, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (20573) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [50, 27, 95], ⟨areaIndex (0, 3, 6), false, ((mkRat (758521) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [39, 95, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (32583) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 90], ⟨areaIndex (0, 7, 8), true, ((mkRat (352221) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [34, 85, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (289887) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [34, 32, 100], ⟨areaIndex (3, 6, 7), true, ((mkRat (57773) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 98], ⟨areaIndex (3, 6, 8), true, ((mkRat (309923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 11, 76, 93, 53], ⟨areaIndex (0, 3, 5), true, ((mkRat (27593) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [102, 13, 9, 12, 99], ⟨areaIndex (0, 4, 5), true, ((mkRat (145711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 88], ⟨areaIndex (2, 3, 4), true, ((mkRat (157009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [83, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (134889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 108, 36, 4, 94], ⟨areaIndex (0, 4, 6), true, ((mkRat (70209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 80, 35, 9, 88], ⟨areaIndex (4, 8, 9), true, ((mkRat (16917) 100000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [37, 18, 112, 11, 38, 103, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (145763) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [81, 15, 36, 6, 27, 12, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (125199) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [114, 103, 105, 12, 104, 15, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (2567) 25000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [106, 2, 15, 89, 6, 25, 101], ⟨areaIndex (2, 5, 8), true, ((mkRat (135237) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 83, 103, 81, 12, 82, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (34827) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 83, 9, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (168667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [116, 2, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (321237) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 50, 111], ⟨areaIndex (0, 3, 6), false, ((mkRat (757933) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [114, 107, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (89041) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [53, 108, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (3607) 5000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [39, 111, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (163209) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 117], ⟨areaIndex (0, 7, 8), true, ((mkRat (72027) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 113], ⟨areaIndex (0, 8, 9), true, ((mkRat (331763) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 114, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (311199) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 118], ⟨areaIndex (3, 4, 7), true, ((mkRat (354667) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 112], ⟨areaIndex (3, 4, 8), true, ((mkRat (35517) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [86, 25, 10, 2, 67, 24, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (104891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [50, 27, 111, 121, 47, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (410773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [50, 27, 111, 121, 7, 127], ⟨areaIndex (4, 6, 7), true, ((mkRat (115341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [120, 114, 10, 107, 0, 110, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (98139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 35, 125, 67, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (52889) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [97, 38, 13, 108, 1, 109, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (100091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [97, 38, 13, 108, 124, 41, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (181789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [97, 40, 16, 111, 124, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (30649) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [99, 113, 13, 12, 123, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (29159) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [99, 113, 13, 12, 50, 128, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (10063) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [99, 113, 13, 12, 52, 61], ⟨areaIndex (3, 5, 8), false, ((mkRat (178327) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [138, 36, 114, 27, 4, 137], ⟨areaIndex (0, 4, 6), true, ((mkRat (14207) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [138, 36, 114, 27, 59, 139], ⟨areaIndex (3, 6, 8), false, ((mkRat (612051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [60, 43, 34, 129, 106, 42, 136], ⟨areaIndex (6, 8, 9), true, ((mkRat (128851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [141, 142, 35, 32, 1, 3, 119], ⟨areaIndex (0, 2, 9), true, ((mkRat (77971) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [141, 142, 35, 32, 52, 15], ⟨areaIndex (0, 8, 9), false, ((mkRat (649711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [122, 115, 131, 36, 59, 139, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (152777) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [62, 42, 39, 36, 118, 43, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (10373) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [39, 140, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (32807) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 135], ⟨areaIndex (0, 7, 8), true, ((mkRat (367789) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [34, 129, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (290891) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [34, 32, 146], ⟨areaIndex (3, 6, 7), true, ((mkRat (28973) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 142], ⟨areaIndex (3, 6, 8), true, ((mkRat (314851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 11, 76, 137, 53], ⟨areaIndex (0, 3, 5), true, ((mkRat (139649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [147, 13, 9, 12, 144], ⟨areaIndex (0, 4, 5), true, ((mkRat (146299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 133], ⟨areaIndex (2, 3, 4), true, ((mkRat (163717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [128, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (136443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 153, 36, 4, 138], ⟨areaIndex (0, 4, 6), true, ((mkRat (142143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 125, 35, 9, 133], ⟨areaIndex (4, 8, 9), true, ((mkRat (18037) 100000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [37, 18, 157, 11, 38, 148, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (37843) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [126, 15, 36, 6, 27, 12, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (125577) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [159, 148, 150, 12, 149, 15, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (26263) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 13, 132, 143, 21, 9, 87], ⟨areaIndex (2, 4, 5), true, ((mkRat (20161) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [128, 2, 147, 134, 6, 161, 50], ⟨areaIndex (2, 5, 8), true, ((mkRat (137011) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 128, 148, 126, 12, 127, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (45511) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 128, 9, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (169993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [162, 2, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (323011) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 50, 156], ⟨areaIndex (0, 3, 6), false, ((mkRat (47263) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [159, 152, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (179113) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [53, 153, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (180203) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [39, 156, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (328143) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 163], ⟨areaIndex (0, 7, 8), true, ((mkRat (92011) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 158], ⟨areaIndex (0, 8, 9), true, ((mkRat (84343) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 159, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (311577) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 164], ⟨areaIndex (3, 4, 7), true, ((mkRat (355993) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 157], ⟨areaIndex (3, 4, 8), true, ((mkRat (36637) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [130, 25, 10, 2, 67, 24, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (52503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [50, 27, 156, 167, 47, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (410253) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [50, 27, 156, 167, 7, 173], ⟨areaIndex (4, 6, 7), true, ((mkRat (29037) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [166, 159, 10, 152, 0, 155, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (49171) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 35, 171, 67, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (523281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [97, 38, 13, 153, 1, 154, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (50417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [97, 38, 13, 153, 170, 41, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (92209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [97, 40, 16, 156, 170, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (7717) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [144, 158, 13, 12, 169, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (14631) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [144, 158, 13, 12, 50, 174, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (10028) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [144, 158, 13, 12, 52, 61], ⟨areaIndex (3, 5, 8), false, ((mkRat (712867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [184, 36, 159, 27, 4, 183], ⟨areaIndex (0, 4, 6), true, ((mkRat (142641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [184, 36, 159, 27, 174, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (46759) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [60, 43, 34, 175, 151, 42, 182], ⟨areaIndex (6, 8, 9), true, ((mkRat (129703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [145, 188, 35, 32, 1, 3, 165], ⟨areaIndex (0, 2, 9), true, ((mkRat (156309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [145, 188, 35, 32, 52, 15], ⟨areaIndex (0, 8, 9), false, ((mkRat (324621) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [168, 160, 177, 36, 59, 185, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (610949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [62, 42, 187, 36, 164, 43, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (51959) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [187, 186, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (329159) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 181], ⟨areaIndex (0, 7, 8), true, ((mkRat (185209) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [34, 175, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (145503) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [34, 32, 192], ⟨areaIndex (3, 6, 7), true, ((mkRat (144959) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 188], ⟨areaIndex (3, 6, 8), true, ((mkRat (315703) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 187, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (139759) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 11, 76, 183, 53], ⟨areaIndex (0, 3, 5), true, ((mkRat (8741) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [193, 13, 9, 12, 190], ⟨areaIndex (0, 4, 5), true, ((mkRat (146561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 179], ⟨areaIndex (2, 3, 4), true, ((mkRat (165471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [174, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (34431) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 200, 36, 4, 184], ⟨areaIndex (0, 4, 6), true, ((mkRat (142677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [174, 36, 27, 198, 184], ⟨areaIndex (4, 6, 8), true, ((mkRat (93593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 171, 35, 9, 179], ⟨areaIndex (4, 8, 9), true, ((mkRat (1833) 10000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [198, 18, 205, 11, 38, 194, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (15247) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [172, 15, 36, 6, 27, 12, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (6281) 50000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [207, 194, 196, 12, 195, 15, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (26361) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 13, 178, 189, 21, 9, 87], ⟨areaIndex (2, 4, 5), true, ((mkRat (50441) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [174, 2, 193, 180, 6, 209, 50], ⟨areaIndex (2, 5, 8), true, ((mkRat (17309) 125000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 174, 9, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (34217) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [210, 2, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (40559) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 50, 203], ⟨areaIndex (0, 3, 6), false, ((mkRat (377837) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [207, 199, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (89619) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [53, 200, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (14411) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [204, 203, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (32927) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 206], ⟨areaIndex (0, 8, 9), true, ((mkRat (33847) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 207, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (15581) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 211], ⟨areaIndex (3, 4, 7), true, ((mkRat (71417) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 205], ⟨areaIndex (3, 4, 8), true, ((mkRat (3693) 10000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 204, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (279593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [176, 25, 10, 2, 67, 24, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (105021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [50, 27, 203, 214, 47, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (164037) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [50, 27, 203, 214, 7, 219], ⟨areaIndex (4, 6, 7), true, ((mkRat (116497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [213, 207, 10, 199, 0, 202, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (12313) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 35, 217, 67, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (522183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [97, 38, 13, 200, 1, 201, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (101029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [97, 38, 13, 200, 194, 41, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (185207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [97, 40, 16, 203, 194, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (24747) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [190, 206, 13, 12, 216, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (146577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [190, 206, 13, 12, 50, 220, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (4007) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [190, 206, 13, 12, 52, 61], ⟨areaIndex (3, 5, 8), false, ((mkRat (712693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [231, 36, 207, 27, 4, 230], ⟨areaIndex (0, 4, 6), true, ((mkRat (142829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [231, 36, 207, 27, 220, 221], ⟨areaIndex (4, 6, 8), true, ((mkRat (94127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [60, 43, 34, 222, 197, 42, 229], ⟨areaIndex (6, 8, 9), true, ((mkRat (129869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [191, 235, 35, 32, 1, 3, 212], ⟨areaIndex (0, 2, 9), true, ((mkRat (39137) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [191, 235, 35, 32, 52, 15], ⟨areaIndex (0, 8, 9), false, ((mkRat (649163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [215, 208, 224, 36, 59, 232, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (610881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [62, 42, 234, 36, 211, 43, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (104073) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [234, 233, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (82489) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 228], ⟨areaIndex (0, 7, 8), true, ((mkRat (371207) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [34, 222, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (291021) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [34, 32, 239], ⟨areaIndex (3, 6, 7), true, ((mkRat (290073) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 235], ⟨areaIndex (3, 6, 8), true, ((mkRat (315869) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 234, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (280127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 11, 76, 230, 53], ⟨areaIndex (0, 3, 5), true, ((mkRat (139963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [240, 13, 9, 12, 237], ⟨areaIndex (0, 4, 5), true, ((mkRat (146693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 226], ⟨areaIndex (2, 3, 4), true, ((mkRat (165819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [220, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (138059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 247, 36, 4, 231], ⟨areaIndex (0, 4, 6), true, ((mkRat (71423) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [220, 36, 27, 245, 231], ⟨areaIndex (4, 6, 8), true, ((mkRat (18841) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 217, 35, 9, 226], ⟨areaIndex (4, 8, 9), true, ((mkRat (183881) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [245, 18, 252, 11, 38, 241, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (30563) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [218, 15, 36, 6, 27, 12, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (201) 1600))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [254, 241, 243, 12, 242, 15, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (105567) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 13, 225, 236, 21, 9, 87], ⟨areaIndex (2, 4, 5), true, ((mkRat (100937) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [220, 2, 240, 227, 6, 256, 50], ⟨areaIndex (2, 5, 8), true, ((mkRat (138931) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 220, 9, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (171371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [257, 2, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (324931) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 50, 250], ⟨areaIndex (0, 3, 6), false, ((mkRat (151101) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [254, 246, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (89647) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [53, 247, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (360209) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [251, 250, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (330051) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 253], ⟨areaIndex (0, 8, 9), true, ((mkRat (67763) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 254, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (2493) 8000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 258], ⟨areaIndex (3, 4, 7), true, ((mkRat (357371) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 252], ⟨areaIndex (3, 4, 8), true, ((mkRat (369881) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 251, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (56041) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [223, 25, 10, 2, 67, 24, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (52513) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [50, 27, 250, 261, 47, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (820083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [50, 27, 250, 261, 7, 266], ⟨areaIndex (4, 6, 7), true, ((mkRat (116599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [260, 254, 10, 246, 0, 249, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (49273) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 35, 264, 67, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (260919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [97, 38, 13, 247, 1, 248, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (101067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [97, 38, 13, 247, 241, 41, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (185469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [97, 40, 16, 250, 241, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (123823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [237, 253, 13, 12, 263, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (73353) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [237, 253, 13, 12, 50, 267, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (320497) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [237, 253, 13, 12, 52, 61], ⟨areaIndex (3, 5, 8), false, ((mkRat (89083) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [278, 36, 254, 27, 4, 277], ⟨areaIndex (0, 4, 6), true, ((mkRat (35719) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [278, 36, 254, 27, 267, 268], ⟨areaIndex (4, 6, 8), true, ((mkRat (94319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [60, 43, 34, 269, 244, 42, 276], ⟨areaIndex (6, 8, 9), true, ((mkRat (129907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [238, 282, 35, 32, 1, 3, 259], ⟨areaIndex (0, 2, 9), true, ((mkRat (1253) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [238, 282, 35, 32, 52, 15], ⟨areaIndex (0, 8, 9), false, ((mkRat (649129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [262, 255, 271, 36, 59, 279, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (610857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [62, 42, 281, 36, 258, 43, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (52057) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [281, 280, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (66039) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 275], ⟨areaIndex (0, 7, 8), true, ((mkRat (371469) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [34, 269, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (145513) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [34, 32, 286], ⟨areaIndex (3, 6, 7), true, ((mkRat (145057) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 282], ⟨areaIndex (3, 6, 8), true, ((mkRat (315907) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 281, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (280319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 11, 76, 277, 53], ⟨areaIndex (0, 3, 5), true, ((mkRat (28003) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [287, 13, 9, 12, 284], ⟨areaIndex (0, 4, 5), true, ((mkRat (29347) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 273], ⟨areaIndex (2, 3, 4), true, ((mkRat (165929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [267, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (69063) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 294, 36, 4, 278], ⟨areaIndex (0, 4, 6), true, ((mkRat (893) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [267, 36, 27, 292, 278], ⟨areaIndex (4, 6, 8), true, ((mkRat (18867) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 264, 35, 9, 273], ⟨areaIndex (4, 8, 9), true, ((mkRat (2876) 15625))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [292, 18, 299, 11, 38, 288, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (152927) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [265, 15, 36, 6, 27, 12, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (62813) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [301, 288, 290, 12, 289, 15, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (52803) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 13, 272, 283, 21, 9, 87], ⟨areaIndex (2, 4, 5), true, ((mkRat (50477) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [267, 2, 287, 274, 6, 303, 50], ⟨areaIndex (2, 5, 8), true, ((mkRat (27807) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 267, 9, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (42857) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [304, 2, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (65007) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 50, 297], ⟨areaIndex (0, 3, 6), false, ((mkRat (755471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [301, 293, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (358641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [53, 294, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (90047) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [298, 297, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (66043) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 300], ⟨areaIndex (0, 8, 9), true, ((mkRat (338927) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 305], ⟨areaIndex (3, 4, 7), true, ((mkRat (89357) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 299], ⟨areaIndex (3, 4, 8), true, ((mkRat (23129) 62500))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 298, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (56067) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [270, 25, 10, 2, 67, 24, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (105027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [50, 27, 297, 308, 47, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (410031) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [50, 27, 297, 308, 7, 312], ⟨areaIndex (4, 6, 7), true, ((mkRat (116619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [307, 301, 10, 293, 0, 296, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (19711) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 35, 311, 67, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (260863) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [97, 38, 13, 294, 1, 295, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (101079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [97, 38, 13, 294, 288, 41, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (46389) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [97, 40, 16, 297, 288, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (30963) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [284, 300, 13, 12, 310, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (73369) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [284, 300, 13, 12, 50, 313, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (640949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [284, 300, 13, 12, 52, 61], ⟨areaIndex (3, 5, 8), false, ((mkRat (712651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [324, 36, 301, 27, 4, 323], ⟨areaIndex (0, 4, 6), true, ((mkRat (142891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [324, 36, 301, 27, 313, 314], ⟨areaIndex (4, 6, 8), true, ((mkRat (94371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [60, 43, 34, 315, 291, 42, 322], ⟨areaIndex (6, 8, 9), true, ((mkRat (129917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [285, 328, 35, 32, 1, 3, 306], ⟨areaIndex (0, 2, 9), true, ((mkRat (156643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [285, 328, 35, 32, 52, 15], ⟨areaIndex (0, 8, 9), false, ((mkRat (649117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [309, 302, 317, 36, 59, 325, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (610849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [62, 42, 327, 36, 305, 43, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (52061) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [327, 326, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (165131) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 321], ⟨areaIndex (0, 7, 8), true, ((mkRat (92889) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [34, 315, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (291027) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [34, 32, 332], ⟨areaIndex (3, 6, 7), true, ((mkRat (145061) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 328], ⟨areaIndex (3, 6, 8), true, ((mkRat (315917) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 327, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (280371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 11, 76, 323, 53], ⟨areaIndex (0, 3, 5), true, ((mkRat (35007) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [333, 13, 9, 12, 330], ⟨areaIndex (0, 4, 5), true, ((mkRat (146747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 319], ⟨areaIndex (2, 3, 4), true, ((mkRat (33193) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [313, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (138147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 340, 36, 4, 324], ⟨areaIndex (0, 4, 6), true, ((mkRat (35723) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [313, 36, 27, 338, 324], ⟨areaIndex (4, 6, 8), true, ((mkRat (11797) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 311, 35, 9, 319], ⟨areaIndex (4, 8, 9), true, ((mkRat (184123) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [338, 18, 345, 11, 38, 334, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (152963) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [301, 334, 336, 12, 335, 15, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (105619) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 13, 318, 329, 21, 9, 87], ⟨areaIndex (2, 4, 5), true, ((mkRat (100957) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [313, 2, 333, 320, 6, 348, 50], ⟨areaIndex (2, 5, 8), true, ((mkRat (27813) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 313, 9, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (34289) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [349, 2, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (65013) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 50, 343], ⟨areaIndex (0, 3, 6), false, ((mkRat (755459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [301, 339, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (179327) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [53, 340, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (180091) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [344, 343, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (82567) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 346], ⟨areaIndex (0, 8, 9), true, ((mkRat (338963) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 350], ⟨areaIndex (3, 4, 7), true, ((mkRat (71489) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 345], ⟨areaIndex (3, 4, 8), true, ((mkRat (370123) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 344, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (35047) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [316, 25, 10, 2, 67, 24, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (26257) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [50, 27, 343, 353, 7, 357], ⟨areaIndex (4, 6, 7), true, ((mkRat (58313) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [352, 301, 10, 339, 0, 342, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (98557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 35, 356, 67, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (52169) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [97, 38, 13, 340, 1, 341, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (101083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [97, 38, 13, 340, 334, 41, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (37117) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [97, 40, 16, 343, 334, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (123861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [330, 346, 13, 12, 355, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (36687) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [330, 346, 13, 12, 50, 358, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (320467) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 8, true⟩, [330, 346, 13, 12, 52, 61], ⟨areaIndex (3, 5, 8), false, ((mkRat (712647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [368, 36, 301, 27, 4, 367], ⟨areaIndex (0, 4, 6), true, ((mkRat (28579) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [368, 36, 301, 27, 358, 359], ⟨areaIndex (4, 6, 8), true, ((mkRat (94387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [60, 43, 34, 360, 337, 42, 366], ⟨areaIndex (6, 8, 9), true, ((mkRat (406) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [331, 372, 35, 32, 1, 3, 351], ⟨areaIndex (0, 2, 9), true, ((mkRat (156649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [331, 372, 35, 32, 52, 15], ⟨areaIndex (0, 8, 9), false, ((mkRat (649113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [354, 347, 361, 36, 59, 369, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (305423) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [371, 370, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (165141) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 365], ⟨areaIndex (0, 7, 8), true, ((mkRat (74317) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [34, 360, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (72757) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 372], ⟨areaIndex (3, 6, 8), true, ((mkRat (3949) 12500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 371, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (280387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 11, 76, 367, 53], ⟨areaIndex (0, 3, 5), true, ((mkRat (2188) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [376, 13, 9, 12, 374], ⟨areaIndex (0, 4, 5), true, ((mkRat (146751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [358, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (138153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 382, 36, 4, 368], ⟨areaIndex (0, 4, 6), true, ((mkRat (8931) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [358, 36, 27, 380, 368], ⟨areaIndex (4, 6, 8), true, ((mkRat (94389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 356, 35, 9, 363], ⟨areaIndex (4, 8, 9), true, ((mkRat (92071) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [380, 18, 386, 11, 38, 377, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (6119) 40000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 13, 362, 373, 21, 9, 87], ⟨areaIndex (2, 4, 5), true, ((mkRat (50479) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [358, 2, 376, 364, 6, 388, 50], ⟨areaIndex (2, 5, 8), true, ((mkRat (5563) 40000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 358, 9, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (171451) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [389, 2, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (13003) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 50, 384], ⟨areaIndex (0, 3, 6), false, ((mkRat (151091) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 387], ⟨areaIndex (0, 8, 9), true, ((mkRat (13559) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 386], ⟨areaIndex (3, 4, 8), true, ((mkRat (185071) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 385, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (280389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [392, 301, 10, 381, 0, 383, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (49279) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 35, 393, 67, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (260839) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [97, 38, 13, 382, 377, 41, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (37119) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [97, 40, 16, 384, 377, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (24773) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [374, 387, 13, 12, 50, 394, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (640929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [400, 36, 301, 27, 4, 382], ⟨areaIndex (0, 4, 6), true, ((mkRat (142897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [400, 36, 301, 27, 394, 395], ⟨areaIndex (4, 6, 8), true, ((mkRat (94393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [60, 43, 34, 360, 379, 42, 399], ⟨areaIndex (6, 8, 9), true, ((mkRat (129921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [375, 403, 35, 32, 1, 3, 391], ⟨areaIndex (0, 2, 9), true, ((mkRat (156651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [375, 403, 35, 32, 52, 15], ⟨areaIndex (0, 8, 9), false, ((mkRat (649111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [62, 42, 402, 36, 390, 43, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (833) 8000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [402, 401, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (33029) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 398], ⟨areaIndex (0, 7, 8), true, ((mkRat (74319) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [34, 32, 406], ⟨areaIndex (3, 6, 7), true, ((mkRat (2321) 8000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 403], ⟨areaIndex (3, 6, 8), true, ((mkRat (315921) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 402, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (280393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [407, 13, 9, 12, 405], ⟨areaIndex (0, 4, 5), true, ((mkRat (2293) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 393, 35, 9, 397], ⟨areaIndex (4, 8, 9), true, ((mkRat (184149) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [411, 18, 413, 11, 38, 408, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (152979) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 13, 396, 404, 21, 9, 87], ⟨areaIndex (2, 4, 5), true, ((mkRat (100959) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 414], ⟨areaIndex (0, 8, 9), true, ((mkRat (338979) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 413], ⟨areaIndex (3, 4, 8), true, ((mkRat (370149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 35, 416, 67, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (260837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [97, 38, 13, 412, 408, 41, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (92799) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [405, 414, 13, 12, 50, 417, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (640927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [420, 36, 301, 27, 4, 412], ⟨areaIndex (0, 4, 6), true, ((mkRat (71449) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [420, 36, 301, 27, 417, 411], ⟨areaIndex (4, 6, 8), true, ((mkRat (18879) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [422, 421, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (330293) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 419], ⟨areaIndex (0, 7, 8), true, ((mkRat (185799) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 422, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (56079) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [423, 13, 9, 12, 405], ⟨areaIndex (0, 4, 5), true, ((mkRat (146753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 416, 35, 9, 418], ⟨areaIndex (4, 8, 9), true, ((mkRat (184151) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [425, 18, 427, 11, 38, 424, 53], ⟨areaIndex (5, 8, 9), true, ((mkRat (7649) 50000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [301, 424, 409, 12, 378, 15, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (169) 1600))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 417, 9, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (85727) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [415, 2, 426], ⟨areaIndex (0, 2, 4), true, ((mkRat (42589) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [11, 10, 429], ⟨areaIndex (0, 6, 7), true, ((mkRat (2333) 8000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 430], ⟨areaIndex (3, 4, 7), true, ((mkRat (178727) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 427], ⟨areaIndex (3, 4, 8), true, ((mkRat (370151) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 360, 428], ⟨areaIndex (3, 5, 8), true, ((mkRat (10969) 31250))⟩⟩,
    ⟨.relation (.contact 0), [431], ⟨areaIndex (0, 1, 3), true, ((mkRat (42589) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 431 (0, 2, 4) true, [((mkRat (-42589) 125000), []), (1, [1])]⟩,
    ⟨.endpoint 76 (0, 3, 7) true, [((mkRat (-192531) 500000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 436 (0, 1, 3) false, [((mkRat (-42589) 125000), []), (1, [0])]⟩,
    ⟨.endpoint 7 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 433 (3, 4, 7) false, [((mkRat (-678727) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 434 (3, 4, 8) false, [((mkRat (-1370151) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 425 (4, 5, 8) true, [((mkRat (-56079) 200000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 422 (4, 6, 8) true, [((mkRat (-18879) 200000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 427 (4, 8, 9) false, [((mkRat (-184151) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 430 (4, 7, 9) false, [((mkRat (-85727) 500000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 36 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 11 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 12 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 435 (3, 5, 8) false, [((mkRat (-10969) 31250), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 410 (3, 6, 8) false, [((mkRat (-315921) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 432 (0, 6, 7) false, [((mkRat (-2333) 8000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 6 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩],
    [⟨0, 1, true, ((mkRat (42589) 125000))⟩,
    ⟨1, 9, true, ((mkRat (453313) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (42589) 125000))⟩,
    ⟨3, 8, true, ((mkRat (368079) 500000))⟩,
    ⟨4, 9, true, ((mkRat (97421) 200000))⟩,
    ⟨5, 10, true, ((mkRat (31319) 62500))⟩,
    ⟨6, 5, false, ((mkRat (64469) 100000))⟩,
    ⟨7, 7, false, ((mkRat (452491) 500000))⟩,
    ⟨8, 13, false, ((mkRat (95831) 125000))⟩,
    ⟨9, 13, false, ((mkRat (91137) 125000))⟩,
    ⟨10, 6, true, ((mkRat (13409) 62500))⟩,
    ⟨11, 5, true, ((mkRat (179327) 1000000))⟩,
    ⟨12, 4, true, ((mkRat (182861) 1000000))⟩,
    ⟨13, 4, false, ((mkRat (120357) 200000))⟩,
    ⟨14, 6, false, ((mkRat (30639) 50000))⟩,
    ⟨15, 7, true, ((mkRat (39613) 100000))⟩,
    ⟨16, 11, true, ((mkRat (370301) 500000))⟩,
    ⟨3, 8, true, ((mkRat (7393) 10000))⟩,
    ⟨7, 7, false, ((mkRat (452411) 500000))⟩,
    ⟨10, 6, true, ((mkRat (216743) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (22759) 125000))⟩,
    ⟨12, 4, true, ((mkRat (184237) 1000000))⟩,
    ⟨13, 4, false, ((mkRat (601429) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (612301) 1000000))⟩,
    ⟨15, 7, true, ((mkRat (397201) 1000000))⟩,
    ⟨7, 7, false, ((mkRat (903633) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (217451) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (91371) 500000))⟩,
    ⟨12, 4, true, ((mkRat (46143) 250000))⟩,
    ⟨13, 4, false, ((mkRat (601341) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (306081) 500000))⟩,
    ⟨15, 7, true, ((mkRat (198773) 500000))⟩],
    [((mkRat (42589) 125000), 1), ((mkRat (42589) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (46143) 250000), (mkRat (601341) 1000000)), ((mkRat (91371) 500000), (mkRat (64469) 100000)), ((mkRat (217451) 1000000), (mkRat (306081) 500000)), ((mkRat (198773) 500000), (mkRat (903633) 1000000)), ((mkRat (7393) 10000), 1), ((mkRat (97421) 200000), (mkRat (11027) 12500)), ((mkRat (31319) 62500), (mkRat (441077) 500000)), ((mkRat (370301) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (91137) 125000))]⟩⟩

def bittt_node_rpmpmmpmpmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-17142192581) 113375000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 5) false ((mkRat (1697561681) 22675000000)),
    .box (0, 4, 9) false ((mkRat (-12180452637) 28343750000)),
    .box (1, 2, 9) true ((mkRat (-1461) 40000)),
    .box (2, 4, 9) false ((mkRat (20313659119) 226750000000)),
    .box (2, 6, 7) false ((mkRat (10125658369) 125000000000)),
    .box (3, 5, 8) false ((mkRat (8531784261) 500000000000)),
    .box (4, 5, 7) true ((mkRat (6217740839) 200000000000)),
    .box (5, 8, 9) false ((mkRat (42737142111) 500000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(5, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [9], 6, ((5, 6, 7), false)⟩ false ((mkRat (4021894753) 6250000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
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
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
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
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 6) true .box, ((mkRat (903633) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (8134051) 10000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59587333) 62500000))),
    (.cap (0, 4, 7) false .box, ((mkRat (190939847) 200000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (406639007) 500000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (9448871701) 12500000000))),
    (.cap (0, 8, 9) false .box, ((mkRat (45319845461) 62500000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (311342043077) 453500000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (4021894753) 6250000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (161235604933) 250000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [53, 35, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (290699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [5, 12, 6, 11, 57], ⟨areaIndex (0, 3, 5), true, ((mkRat (29927) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [8, 13, 9, 12, 58], ⟨areaIndex (0, 4, 5), true, ((mkRat (15599) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 63], ⟨areaIndex (2, 3, 4), true, ((mkRat (148931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 6, 35, 4, 60], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 65, 36, 4, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (13043) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 19, 35, 9, 63], ⟨areaIndex (4, 8, 9), true, ((mkRat (3891) 25000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [31, 18, 35, 14, 32, 17, 52], ⟨areaIndex (6, 8, 9), true, ((mkRat (95697) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [37, 18, 69, 11, 38, 17, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (61937) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [26, 15, 36, 6, 27, 12, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (121899) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 29, 17, 26, 12, 28, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 29, 9, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (162609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [72, 64, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (334607) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [34, 67, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (192531) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 53, 67], ⟨areaIndex (0, 8, 9), false, ((mkRat (82667) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [39, 68, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (31643) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 73], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 71], ⟨areaIndex (0, 8, 9), true, ((mkRat (154937) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 72, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (307899) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 74], ⟨areaIndex (3, 4, 7), true, ((mkRat (348609) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 69], ⟨areaIndex (3, 4, 8), true, ((mkRat (8541) 25000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [35, 32, 70], ⟨areaIndex (3, 6, 8), true, ((mkRat (281697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [50, 25, 10, 2, 67, 24, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (20783) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [51, 27, 68, 75, 48, 49], ⟨areaIndex (0, 2, 6), false, ((mkRat (827567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [51, 27, 68, 75, 7, 82], ⟨areaIndex (4, 6, 7), true, ((mkRat (11097) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 1, false⟩, [53, 35, 80, 67, 46, 47], ⟨areaIndex (0, 1, 9), false, ((mkRat (877849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [53, 35, 80, 67, 53], ⟨areaIndex (0, 3, 9), false, ((mkRat (137631) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [56, 38, 13, 65, 1, 66, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (99097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [56, 38, 13, 65, 79, 41, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [56, 40, 16, 68, 79, 41, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (117407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [57, 91, 12, 11, 53, 33], ⟨areaIndex (3, 5, 8), false, ((mkRat (353681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [57, 91, 12, 11, 54, 41], ⟨areaIndex (4, 5, 7), false, ((mkRat (88543) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [77, 71, 13, 12, 78, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (142091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [77, 71, 13, 12, 51, 83, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (325707) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [96, 36, 72, 27, 4, 95], ⟨areaIndex (0, 4, 6), true, ((mkRat (34983) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [96, 36, 72, 27, 60, 93], ⟨areaIndex (3, 6, 8), false, ((mkRat (612377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [60, 69, 35, 30, 51, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (839407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [61, 44, 34, 85, 83, 37, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (77907) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [61, 44, 34, 85, 84, 43, 92], ⟨areaIndex (6, 8, 9), true, ((mkRat (31053) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [98, 101, 35, 32, 53, 15], ⟨areaIndex (0, 8, 9), false, ((mkRat (129939) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [94, 42, 87, 36, 60, 93, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (608263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [62, 43, 39, 36, 74, 44, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (103037) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [51, 27, 97], ⟨areaIndex (0, 3, 6), false, ((mkRat (758419) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [39, 97, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (81483) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 91], ⟨areaIndex (0, 7, 8), true, ((mkRat (352221) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 35, 100], ⟨areaIndex (3, 4, 8), true, ((mkRat (170907) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [34, 85, 44], ⟨areaIndex (3, 5, 7), true, ((mkRat (57983) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [34, 32, 104], ⟨areaIndex (3, 6, 7), true, ((mkRat (289037) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 101], ⟨areaIndex (3, 6, 8), true, ((mkRat (77553) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 11, 76, 95, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (138947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [106, 13, 9, 12, 102], ⟨areaIndex (0, 4, 5), true, ((mkRat (145997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 89], ⟨areaIndex (2, 3, 4), true, ((mkRat (157283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [108, 0, 23, 4, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (3373) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 113, 36, 4, 96], ⟨areaIndex (0, 4, 6), true, ((mkRat (140489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 80, 35, 9, 89], ⟨areaIndex (4, 8, 9), true, ((mkRat (10599) 62500))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [37, 18, 117, 11, 38, 107, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (14663) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [81, 15, 36, 6, 27, 12, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (125203) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [119, 107, 110, 12, 109, 15, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (102729) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [111, 2, 15, 90, 6, 25, 105], ⟨areaIndex (2, 5, 8), true, ((mkRat (135291) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 108, 107, 81, 12, 82, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (43541) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 108, 9, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (5273) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [121, 2, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (321291) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 51, 116], ⟨areaIndex (0, 3, 6), false, ((mkRat (378931) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [119, 112, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (7143) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [39, 116, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (326489) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 122], ⟨areaIndex (0, 7, 8), true, ((mkRat (90041) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 118], ⟨areaIndex (0, 8, 9), true, ((mkRat (33263) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 119, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (311203) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 123], ⟨areaIndex (3, 4, 7), true, ((mkRat (22171) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 117], ⟨areaIndex (3, 4, 8), true, ((mkRat (5556) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [86, 25, 10, 2, 67, 24, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (52459) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [51, 27, 116, 126, 48, 49], ⟨areaIndex (0, 2, 6), false, ((mkRat (821503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [51, 27, 116, 126, 7, 131], ⟨areaIndex (4, 6, 7), true, ((mkRat (7211) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [125, 119, 10, 112, 0, 115, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (3067) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [53, 35, 129, 67, 53], ⟨areaIndex (0, 3, 9), false, ((mkRat (65971) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [99, 38, 13, 113, 1, 114, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (50061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [99, 38, 13, 113, 128, 41, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (181799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [99, 40, 16, 116, 128, 41, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (122599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [102, 118, 13, 12, 127, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (36519) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [102, 118, 13, 12, 51, 132, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (643327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [142, 36, 119, 27, 4, 141], ⟨areaIndex (0, 4, 6), true, ((mkRat (142267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [61, 44, 34, 133, 111, 43, 140], ⟨areaIndex (6, 8, 9), true, ((mkRat (129217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [103, 144, 35, 32, 1, 3, 124], ⟨areaIndex (0, 2, 9), true, ((mkRat (78171) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [103, 144, 35, 32, 53, 15], ⟨areaIndex (0, 8, 9), false, ((mkRat (16191) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [94, 120, 135, 36, 60, 93, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (608211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [62, 43, 39, 36, 123, 44, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (103921) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [39, 143, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (328267) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 139], ⟨areaIndex (0, 7, 8), true, ((mkRat (367799) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [34, 133, 44], ⟨areaIndex (3, 5, 7), true, ((mkRat (145459) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [34, 32, 148], ⟨areaIndex (3, 6, 7), true, ((mkRat (289921) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 144], ⟨areaIndex (3, 6, 8), true, ((mkRat (315217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 11, 76, 141, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (70277) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [149, 13, 9, 12, 146], ⟨areaIndex (0, 4, 5), true, ((mkRat (29359) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 137], ⟨areaIndex (2, 3, 4), true, ((mkRat (32813) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [132, 0, 23, 4, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (27299) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 155, 36, 4, 142], ⟨areaIndex (0, 4, 6), true, ((mkRat (142371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 129, 35, 9, 137], ⟨areaIndex (4, 8, 9), true, ((mkRat (90453) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [37, 18, 159, 11, 38, 150, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (30457) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [130, 15, 36, 6, 27, 12, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (125581) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [161, 150, 152, 12, 151, 15, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (6569) 62500))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 13, 136, 145, 21, 9, 88], ⟨areaIndex (2, 4, 5), true, ((mkRat (50427) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [132, 2, 149, 138, 6, 163, 51], ⟨areaIndex (2, 5, 8), true, ((mkRat (68557) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 132, 150, 130, 12, 131, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (91047) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 132, 9, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (170079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [164, 2, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (161557) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 51, 158], ⟨areaIndex (0, 3, 6), false, ((mkRat (37799) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [161, 154, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (71827) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [39, 158, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (328371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 165], ⟨areaIndex (0, 7, 8), true, ((mkRat (184047) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 160], ⟨areaIndex (0, 8, 9), true, ((mkRat (67657) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 161, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (311581) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 166], ⟨areaIndex (3, 4, 7), true, ((mkRat (356079) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 159], ⟨areaIndex (3, 4, 8), true, ((mkRat (183453) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [134, 25, 10, 2, 67, 24, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (52503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [51, 27, 158, 169, 48, 49], ⟨areaIndex (0, 2, 6), false, ((mkRat (820369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [51, 27, 158, 169, 7, 174], ⟨areaIndex (4, 6, 7), true, ((mkRat (58121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [168, 161, 10, 154, 0, 157, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (1967) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [53, 35, 172, 67, 53], ⟨areaIndex (0, 3, 9), false, ((mkRat (522113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [99, 38, 13, 155, 1, 156, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (100873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [99, 38, 13, 155, 171, 41, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (36887) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [99, 40, 16, 158, 171, 41, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (61739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [146, 160, 13, 12, 170, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (14681) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [146, 160, 13, 12, 51, 175, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (640597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [185, 36, 161, 27, 4, 184], ⟨areaIndex (0, 4, 6), true, ((mkRat (7149) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [185, 36, 161, 27, 175, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (9377) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [61, 44, 34, 176, 153, 43, 183], ⟨areaIndex (6, 8, 9), true, ((mkRat (16261) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [147, 188, 35, 32, 1, 3, 167], ⟨areaIndex (0, 2, 9), true, ((mkRat (78313) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [147, 188, 35, 32, 53, 15], ⟨areaIndex (0, 8, 9), false, ((mkRat (323807) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [94, 162, 178, 36, 60, 93, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (3041) 5000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [62, 43, 187, 36, 166, 44, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (52057) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [187, 186, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (1319) 4000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 182], ⟨areaIndex (0, 7, 8), true, ((mkRat (74087) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [34, 176, 44], ⟨areaIndex (3, 5, 7), true, ((mkRat (145503) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [34, 32, 192], ⟨areaIndex (3, 6, 7), true, ((mkRat (145057) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 188], ⟨areaIndex (3, 6, 8), true, ((mkRat (39511) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 187, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (27977) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 11, 76, 184, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (2817) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [193, 13, 9, 12, 190], ⟨areaIndex (0, 4, 5), true, ((mkRat (73507) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 180], ⟨areaIndex (2, 3, 4), true, ((mkRat (82921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [175, 0, 23, 4, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (13779) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 200, 36, 4, 185], ⟨areaIndex (0, 4, 6), true, ((mkRat (143009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [175, 36, 27, 198, 185], ⟨areaIndex (4, 6, 8), true, ((mkRat (46941) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 172, 35, 9, 180], ⟨areaIndex (4, 8, 9), true, ((mkRat (183873) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [198, 18, 205, 11, 38, 194, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (7671) 50000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [173, 15, 36, 6, 27, 12, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (15703) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [207, 194, 196, 12, 195, 15, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (13187) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 13, 179, 189, 21, 9, 88], ⟨areaIndex (2, 4, 5), true, ((mkRat (100923) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [175, 2, 193, 181, 6, 209, 51], ⟨areaIndex (2, 5, 8), true, ((mkRat (2166) 15625))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 175, 9, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (171183) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [210, 2, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (20289) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 51, 203], ⟨areaIndex (0, 3, 6), false, ((mkRat (377671) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [207, 199, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (179737) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [204, 203, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (329891) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 206], ⟨areaIndex (0, 8, 9), true, ((mkRat (16971) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 207, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (38953) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 211], ⟨areaIndex (3, 4, 7), true, ((mkRat (357183) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 205], ⟨areaIndex (3, 4, 8), true, ((mkRat (369873) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 204, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (139941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [177, 25, 10, 2, 67, 24, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (105023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [51, 27, 203, 214, 48, 49], ⟨areaIndex (0, 2, 6), false, ((mkRat (51249) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [51, 27, 203, 214, 7, 218], ⟨areaIndex (4, 6, 7), true, ((mkRat (116631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [213, 207, 10, 199, 0, 202, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (49257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [53, 35, 216, 67, 53], ⟨areaIndex (0, 3, 9), false, ((mkRat (260489) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [99, 38, 13, 200, 1, 201, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (10107) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [99, 38, 13, 200, 194, 41, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (185213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [99, 40, 16, 203, 194, 41, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (123737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [190, 206, 13, 12, 215, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (73517) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [190, 206, 13, 12, 51, 219, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (640157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [230, 36, 207, 27, 4, 229], ⟨areaIndex (0, 4, 6), true, ((mkRat (14311) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [230, 36, 207, 27, 219, 220], ⟨areaIndex (4, 6, 8), true, ((mkRat (47197) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [61, 44, 34, 221, 197, 43, 228], ⟨areaIndex (6, 8, 9), true, ((mkRat (130257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [191, 233, 35, 32, 1, 3, 212], ⟨areaIndex (0, 2, 9), true, ((mkRat (78429) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [191, 233, 35, 32, 53, 15], ⟨areaIndex (0, 8, 9), false, ((mkRat (647609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [94, 208, 223, 36, 60, 93, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (152049) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [62, 43, 232, 36, 211, 44, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (104273) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [232, 231, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (41313) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 227], ⟨areaIndex (0, 7, 8), true, ((mkRat (371213) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [34, 221, 44], ⟨areaIndex (3, 5, 7), true, ((mkRat (291023) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [34, 32, 237], ⟨areaIndex (3, 6, 7), true, ((mkRat (290273) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 233], ⟨areaIndex (3, 6, 8), true, ((mkRat (316257) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 232, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (140197) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 11, 76, 229, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (140941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [238, 13, 9, 12, 235], ⟨areaIndex (0, 4, 5), true, ((mkRat (36781) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 225], ⟨areaIndex (2, 3, 4), true, ((mkRat (166203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [219, 0, 23, 4, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (138129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 245, 36, 4, 230], ⟨areaIndex (0, 4, 6), true, ((mkRat (35781) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [219, 36, 27, 243, 230], ⟨areaIndex (4, 6, 8), true, ((mkRat (23617) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 216, 35, 9, 225], ⟨areaIndex (4, 8, 9), true, ((mkRat (46119) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [243, 18, 250, 11, 38, 239, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (153767) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [217, 15, 36, 6, 27, 12, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (125629) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [252, 239, 241, 12, 240, 15, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (105617) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 13, 224, 234, 21, 9, 88], ⟨areaIndex (2, 4, 5), true, ((mkRat (50489) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [219, 2, 238, 226, 6, 254, 51], ⟨areaIndex (2, 5, 8), true, ((mkRat (139083) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 219, 9, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (171473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [255, 2, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (325083) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 51, 248], ⟨areaIndex (0, 3, 6), false, ((mkRat (755227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [252, 244, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (35957) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [249, 248, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (10331) 31250))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 251], ⟨areaIndex (0, 8, 9), true, ((mkRat (339767) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 252, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (311629) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 256], ⟨areaIndex (3, 4, 7), true, ((mkRat (357473) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 250], ⟨areaIndex (3, 4, 8), true, ((mkRat (92619) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 249, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (70117) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [222, 25, 10, 2, 67, 24, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (105029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [51, 27, 248, 259, 48, 49], ⟨areaIndex (0, 2, 6), false, ((mkRat (163983) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [51, 27, 248, 259, 7, 263], ⟨areaIndex (4, 6, 7), true, ((mkRat (58357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [258, 252, 10, 244, 0, 247, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (98557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [53, 35, 261, 67, 53], ⟨areaIndex (0, 3, 9), false, ((mkRat (520631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [99, 38, 13, 245, 1, 246, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (10111) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [99, 38, 13, 245, 239, 41, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (185471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [99, 40, 16, 248, 239, 41, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (123823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [235, 251, 13, 12, 260, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (2299) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [235, 251, 13, 12, 51, 264, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (160017) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [275, 36, 252, 27, 4, 274], ⟨areaIndex (0, 4, 6), true, ((mkRat (28629) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [275, 36, 252, 27, 264, 265], ⟨areaIndex (4, 6, 8), true, ((mkRat (4729) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [61, 44, 34, 266, 242, 43, 273], ⟨areaIndex (6, 8, 9), true, ((mkRat (16287) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [236, 278, 35, 32, 1, 3, 257], ⟨areaIndex (0, 2, 9), true, ((mkRat (156929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [236, 278, 35, 32, 53, 15], ⟨areaIndex (0, 8, 9), false, ((mkRat (647607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [94, 253, 268, 36, 60, 93, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (121639) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [277, 276, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (13229) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 272], ⟨areaIndex (0, 7, 8), true, ((mkRat (371471) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 278], ⟨areaIndex (3, 6, 8), true, ((mkRat (39537) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 277, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (14029) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 11, 76, 274, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (70491) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [282, 13, 9, 12, 280], ⟨areaIndex (0, 4, 5), true, ((mkRat (36789) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 30, 1, 270], ⟨areaIndex (2, 3, 4), true, ((mkRat (83157) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [264, 0, 23, 4, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (69099) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 287, 36, 4, 275], ⟨areaIndex (0, 4, 6), true, ((mkRat (35787) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [264, 36, 27, 285, 275], ⟨areaIndex (4, 6, 8), true, ((mkRat (23649) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 261, 35, 9, 270], ⟨areaIndex (4, 8, 9), true, ((mkRat (184661) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [285, 18, 292, 11, 38, 283, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (76939) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [262, 15, 36, 6, 27, 12, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (12563) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 13, 269, 279, 21, 9, 88], ⟨areaIndex (2, 4, 5), true, ((mkRat (100993) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [264, 2, 282, 271, 6, 295, 51], ⟨areaIndex (2, 5, 8), true, ((mkRat (69593) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [296, 2, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (162593) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 51, 290], ⟨areaIndex (0, 3, 6), false, ((mkRat (755203) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [291, 290, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (41343) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 293], ⟨areaIndex (0, 8, 9), true, ((mkRat (169939) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 292], ⟨areaIndex (3, 4, 8), true, ((mkRat (370661) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 291, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (70149) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [267, 25, 10, 2, 67, 24, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (10503) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [298, 294, 10, 286, 0, 289, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (19713) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [53, 35, 300, 67, 53], ⟨areaIndex (0, 3, 9), false, ((mkRat (13013) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [99, 38, 13, 287, 1, 288, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (50561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [99, 38, 13, 287, 283, 41, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (185557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [99, 40, 16, 290, 283, 41, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (30963) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [280, 293, 13, 12, 299, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (73579) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [280, 293, 13, 12, 51, 301, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (16001) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [310, 36, 294, 27, 4, 309], ⟨areaIndex (0, 4, 6), true, ((mkRat (28631) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [310, 36, 294, 27, 301, 302], ⟨areaIndex (4, 6, 8), true, ((mkRat (94629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [61, 44, 34, 303, 284, 43, 308], ⟨areaIndex (6, 8, 9), true, ((mkRat (65153) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [281, 313, 35, 32, 1, 3, 297], ⟨areaIndex (0, 2, 9), true, ((mkRat (31389) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [281, 313, 35, 32, 53, 15], ⟨areaIndex (0, 8, 9), false, ((mkRat (323803) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [312, 311, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (10337) 31250))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 307], ⟨areaIndex (0, 7, 8), true, ((mkRat (371557) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [34, 303, 44], ⟨areaIndex (3, 5, 7), true, ((mkRat (29103) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 313], ⟨areaIndex (3, 6, 8), true, ((mkRat (158153) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 312, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (280629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 11, 76, 309, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (140991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [316, 13, 9, 12, 315], ⟨areaIndex (0, 4, 5), true, ((mkRat (36791) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [301, 0, 23, 4, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (138219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 322, 36, 4, 310], ⟨areaIndex (0, 4, 6), true, ((mkRat (35789) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [301, 36, 27, 320, 310], ⟨areaIndex (4, 6, 8), true, ((mkRat (47317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 300, 35, 9, 305], ⟨areaIndex (4, 8, 9), true, ((mkRat (2309) 12500))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [320, 18, 326, 11, 38, 317, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (76957) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 13, 304, 314, 21, 9, 88], ⟨areaIndex (2, 4, 5), true, ((mkRat (100997) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [301, 2, 316, 306, 6, 328, 51], ⟨areaIndex (2, 5, 8), true, ((mkRat (139217) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [329, 2, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (325217) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 51, 324], ⟨areaIndex (0, 3, 6), false, ((mkRat (151039) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [325, 324, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (33079) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 327], ⟨areaIndex (0, 8, 9), true, ((mkRat (169957) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 326], ⟨areaIndex (3, 4, 8), true, ((mkRat (2317) 6250))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 325, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (140317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [331, 294, 10, 321, 0, 323, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (12321) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [53, 35, 333, 67, 53], ⟨areaIndex (0, 3, 9), false, ((mkRat (130121) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [99, 38, 13, 322, 317, 41, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (92793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [99, 40, 16, 324, 317, 41, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (61931) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [315, 327, 13, 12, 332, 9], ⟨areaIndex (0, 4, 5), true, ((mkRat (29433) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [315, 327, 13, 12, 51, 334, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (640031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [341, 36, 294, 27, 4, 340], ⟨areaIndex (0, 4, 6), true, ((mkRat (71579) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [341, 36, 294, 27, 334, 335], ⟨areaIndex (4, 6, 8), true, ((mkRat (18929) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [61, 44, 34, 303, 319, 43, 339], ⟨areaIndex (6, 8, 9), true, ((mkRat (130309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 2, false⟩, [281, 344, 35, 32, 1, 3, 330], ⟨areaIndex (0, 2, 9), true, ((mkRat (3139) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [343, 342, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (330803) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 338], ⟨areaIndex (0, 7, 8), true, ((mkRat (185793) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 344], ⟨areaIndex (3, 6, 8), true, ((mkRat (316309) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 343, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (56129) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [346, 13, 9, 12, 315], ⟨areaIndex (0, 4, 5), true, ((mkRat (147167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [334, 36, 27, 349, 341], ⟨areaIndex (4, 6, 8), true, ((mkRat (47323) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 333, 35, 9, 337], ⟨areaIndex (4, 8, 9), true, ((mkRat (184739) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [349, 18, 352, 11, 38, 347, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (76963) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [20, 13, 336, 345, 21, 9, 88], ⟨areaIndex (2, 4, 5), true, ((mkRat (50499) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 334, 9, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (34311) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 353], ⟨areaIndex (0, 8, 9), true, ((mkRat (169963) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 352], ⟨areaIndex (3, 4, 8), true, ((mkRat (370739) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [36, 351, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (140323) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [53, 35, 356, 67, 53], ⟨areaIndex (0, 3, 9), false, ((mkRat (65059) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [99, 38, 13, 350, 347, 41, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (37119) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [99, 40, 16, 342, 347, 41, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (24773) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [315, 353, 13, 12, 51, 357, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (160007) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [362, 36, 294, 27, 4, 350], ⟨areaIndex (0, 4, 6), true, ((mkRat (143159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [362, 36, 294, 27, 357, 358], ⟨areaIndex (4, 6, 8), true, ((mkRat (1893) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [61, 44, 34, 303, 348, 43, 361], ⟨areaIndex (6, 8, 9), true, ((mkRat (13031) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [62, 43, 364, 36, 355, 44, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (104327) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [364, 363, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (330809) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 360], ⟨areaIndex (0, 7, 8), true, ((mkRat (74319) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [34, 32, 366], ⟨areaIndex (3, 6, 7), true, ((mkRat (290327) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 32, 365], ⟨areaIndex (3, 6, 8), true, ((mkRat (31631) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 364, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (5613) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [367, 13, 9, 12, 315], ⟨areaIndex (0, 4, 5), true, ((mkRat (4599) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 356, 35, 9, 359], ⟨areaIndex (4, 8, 9), true, ((mkRat (36949) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [371, 18, 373, 11, 38, 368, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (153929) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [294, 368, 369, 12, 318, 15, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (52837) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [354, 2, 372], ⟨areaIndex (0, 2, 4), true, ((mkRat (170583) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [11, 10, 375], ⟨areaIndex (0, 6, 7), true, ((mkRat (145837) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 374], ⟨areaIndex (0, 8, 9), true, ((mkRat (339929) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 373], ⟨areaIndex (3, 4, 8), true, ((mkRat (74149) 200000))⟩⟩,
    ⟨.relation (.contact 0), [376], ⟨areaIndex (0, 1, 3), true, ((mkRat (170583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [53, 35, 378, 67, 53], ⟨areaIndex (0, 3, 9), false, ((mkRat (520469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [99, 38, 13, 372, 368, 41, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (92799) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [315, 374, 13, 12, 51, 379, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (640027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [383, 36, 294, 27, 379, 371], ⟨areaIndex (4, 6, 8), true, ((mkRat (94651) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 382], ⟨areaIndex (0, 7, 8), true, ((mkRat (185799) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [36, 384, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (280651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 378, 35, 9, 381], ⟨areaIndex (4, 8, 9), true, ((mkRat (184747) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [386, 18, 387, 11, 38, 385, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (153931) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [7, 35, 18, 379, 9, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (85779) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 34, 389], ⟨areaIndex (3, 4, 7), true, ((mkRat (178779) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 35, 387], ⟨areaIndex (3, 4, 8), true, ((mkRat (370747) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [35, 303, 388], ⟨areaIndex (3, 5, 8), true, ((mkRat (351961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [383, 36, 294, 27, 391, 386], ⟨areaIndex (4, 6, 8), true, ((mkRat (23663) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 376 (0, 2, 4) true, [((mkRat (-170583) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 380 (0, 1, 3) false, [((mkRat (-170583) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 390 (3, 4, 7) false, [((mkRat (-678779) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 391 (3, 4, 8) false, [((mkRat (-1370747) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 386 (4, 5, 8) true, [((mkRat (-280651) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 393 (4, 6, 8) true, [((mkRat (-23663) 250000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 389 (4, 7, 9) false, [((mkRat (-85779) 500000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 36 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 11 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 12 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 392 (3, 5, 8) false, [((mkRat (-351961) 1000000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 370 (3, 6, 8) false, [((mkRat (-31631) 100000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 377 (0, 6, 7) false, [((mkRat (-145837) 500000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 6 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 7 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩],
    [⟨0, 1, true, ((mkRat (170583) 500000))⟩,
    ⟨1, 0, true, ((mkRat (170583) 500000))⟩,
    ⟨2, 9, true, ((mkRat (24361) 50000))⟩,
    ⟨3, 10, true, ((mkRat (501761) 1000000))⟩,
    ⟨4, 5, false, ((mkRat (128873) 200000))⟩,
    ⟨5, 7, false, ((mkRat (180543) 200000))⟩,
    ⟨6, 13, false, ((mkRat (364491) 500000))⟩,
    ⟨7, 6, true, ((mkRat (43539) 200000))⟩,
    ⟨8, 5, true, ((mkRat (182927) 1000000))⟩,
    ⟨9, 4, true, ((mkRat (36957) 200000))⟩,
    ⟨10, 4, false, ((mkRat (600267) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (76461) 125000))⟩,
    ⟨12, 7, true, ((mkRat (397739) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (740663) 1000000))⟩,
    ⟨14, 8, true, ((mkRat (739311) 1000000))⟩,
    ⟨5, 7, false, ((mkRat (902559) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (108883) 500000))⟩,
    ⟨8, 5, true, ((mkRat (18303) 100000))⟩,
    ⟨9, 4, true, ((mkRat (184837) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (600253) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (611663) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (397773) 1000000))⟩,
    ⟨5, 7, false, ((mkRat (902521) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (217793) 1000000))⟩,
    ⟨8, 5, true, ((mkRat (11441) 62500))⟩,
    ⟨9, 4, true, ((mkRat (3697) 20000))⟩,
    ⟨12, 7, true, ((mkRat (397787) 1000000))⟩],
    [((mkRat (170583) 500000), 1), ((mkRat (170583) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (600253) 1000000)), ((mkRat (11441) 62500), (mkRat (128873) 200000)), ((mkRat (217793) 1000000), (mkRat (611663) 1000000)), ((mkRat (397787) 1000000), (mkRat (902521) 1000000)), ((mkRat (739311) 1000000), 1), ((mkRat (24361) 50000), (mkRat (11027) 12500)), ((mkRat (501761) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (364491) 500000))]⟩⟩

def bittt_node_rpmpmmpmpmmmStage0Input : Box := [((mkRat (170299) 500000), 1), ((mkRat (170299) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (7089) 40000), (mkRat (19263) 31250)), ((mkRat (169007) 1000000), (mkRat (645317) 1000000)), ((mkRat (214433) 1000000), (mkRat (629971) 1000000)), ((mkRat (392441) 1000000), (mkRat (906013) 1000000)), ((mkRat (733889) 1000000), 1), ((mkRat (214457) 500000), (mkRat (11027) 12500)), ((mkRat (99671) 200000), (mkRat (441077) 500000)), ((mkRat (740347) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (48113) 62500))]

def bittt_node_rpmpmmpmpmmmStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmpmmpmpmmmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmStage0Facts1 : List SFact := bittt_node_rpmpmmpmpmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmStage0Facts0
theorem bittt_node_rpmpmmpmpmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts0 bittt_node_rpmpmmpmpmmmStage0SignData1 = some bittt_node_rpmpmmpmpmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmStage0Facts2 : List SFact := bittt_node_rpmpmmpmpmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmStage0Facts1
theorem bittt_node_rpmpmmpmpmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts1 bittt_node_rpmpmmpmpmmmStage0SignData2 = some bittt_node_rpmpmmpmpmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmStage0Facts3 : List SFact := bittt_node_rpmpmmpmpmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmStage0Facts2
theorem bittt_node_rpmpmmpmpmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts2 bittt_node_rpmpmmpmpmmmStage0SignData3 = some bittt_node_rpmpmmpmpmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmStage0Facts4 : List SFact := bittt_node_rpmpmmpmpmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmStage0Facts3
theorem bittt_node_rpmpmmpmpmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts3 bittt_node_rpmpmmpmpmmmStage0SignData4 = some bittt_node_rpmpmmpmpmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmStage0Facts5 : List SFact := bittt_node_rpmpmmpmpmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmStage0Facts4
theorem bittt_node_rpmpmmpmpmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts4 bittt_node_rpmpmmpmpmmmStage0SignData5 = some bittt_node_rpmpmmpmpmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts0 bittt_node_rpmpmmpmpmmmStage0.signs = some bittt_node_rpmpmmpmpmmmStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpmpmmmStage0SignData1 ++ (bittt_node_rpmpmmpmpmmmStage0SignData2 ++ (bittt_node_rpmpmmpmpmmmStage0SignData3 ++ (bittt_node_rpmpmmpmpmmmStage0SignData4 ++ (bittt_node_rpmpmmpmpmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts0 steps = some bittt_node_rpmpmmpmpmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmStage0Signs4_checked (bittt_node_rpmpmmpmpmmmStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpmpmmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage0.area.seeds (56,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Seeds_checked : bittt_node_rpmpmmpmpmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmStage0Seeds0_checked, bittt_node_rpmpmmpmpmmmStage0Seeds1_checked, bittt_node_rpmpmmpmpmmmStage0Seeds2_checked, bittt_node_rpmpmmpmpmmmStage0Seeds3_checked, bittt_node_rpmpmmpmpmmmStage0Seeds4_checked, bittt_node_rpmpmmpmpmmmStage0Seeds5_checked, bittt_node_rpmpmmpmpmmmStage0Seeds6_checked, bittt_node_rpmpmmpmpmmmStage0Seeds7_checked]

def bittt_node_rpmpmmpmpmmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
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
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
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
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨26, false, ((mkRat (906013) 1000000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (813908323) 1000000000))⟩,
    ⟨38, false, ((mkRat (190730597) 200000000))⟩,
    ⟨47, false, ((mkRat (480055499) 500000000))⟩,
    ⟨48, false, ((mkRat (813301729) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨78, false, ((mkRat (78624856353) 100000000000))⟩,
    ⟨89, false, ((mkRat (145195802349) 200000000000))⟩,
    ⟨345, false, ((mkRat (637965273557) 907000000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨357, false, ((mkRat (649301119) 1000000000))⟩,
    ⟨389, false, ((mkRat (112568686337) 500000000000))⟩,
    ⟨458, false, ((mkRat (327890724961) 500000000000))⟩,
    ⟨39, false, ((mkRat (581653) 1000000))⟩,
    ⟨35, true, ((mkRat (115089) 1000000))⟩,
    ⟨45, true, ((mkRat (31161) 250000))⟩,
    ⟨234, true, ((mkRat (29773) 200000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨46, true, ((mkRat (127287) 1000000))⟩,
    ⟨489, true, ((mkRat (38893) 250000))⟩,
    ⟨689, true, ((mkRat (47819) 500000))⟩,
    ⟨589, true, ((mkRat (123169) 1000000))⟩,
    ⟨356, true, ((mkRat (24379) 200000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨479, true, ((mkRat (32513) 200000))⟩,
    ⟨36, true, ((mkRat (5156) 15625))⟩,
    ⟨37, true, ((mkRat (192531) 500000))⟩,
    ⟨89, false, ((mkRat (661591) 1000000))⟩,
    ⟨48, true, ((mkRat (313287) 1000000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨89, true, ((mkRat (309169) 1000000))⟩,
    ⟨345, true, ((mkRat (61579) 200000))⟩,
    ⟨347, true, ((mkRat (69713) 200000))⟩,
    ⟨348, true, ((mkRat (85393) 250000))⟩,
    ⟨368, true, ((mkRat (140819) 500000))⟩,
    ⟨359, true, ((mkRat (103887) 1000000))⟩,
    ⟨26, false, ((mkRat (829461) 1000000))⟩,
    ⟨19, false, ((mkRat (438941) 500000))⟩,
    ⟨39, false, ((mkRat (137871) 250000))⟩,
    ⟨235, true, ((mkRat (9909) 100000))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨678, true, ((mkRat (117407) 1000000))⟩,
    ⟨358, false, ((mkRat (717051) 1000000))⟩,
    ⟨45, true, ((mkRat (70797) 500000))⟩,
    ⟨345, false, ((mkRat (130311) 200000))⟩,
    ⟨46, true, ((mkRat (13983) 100000))⟩,
    ⟨368, false, ((mkRat (307231) 500000))⟩,
    ⟨49, false, ((mkRat (83941) 100000))⟩,
    ⟨689, true, ((mkRat (123923) 1000000))⟩,
    ⟨89, false, ((mkRat (650903) 1000000))⟩,
    ⟨679, true, ((mkRat (20573) 200000))⟩,
    ⟨36, false, ((mkRat (758521) 1000000))⟩,
    ⟨48, true, ((mkRat (32583) 100000))⟩,
    ⟨78, true, ((mkRat (352221) 1000000))⟩,
    ⟨357, true, ((mkRat (289887) 1000000))⟩,
    ⟨367, true, ((mkRat (57773) 200000))⟩,
    ⟨368, true, ((mkRat (309923) 1000000))⟩,
    ⟨35, true, ((mkRat (27593) 200000))⟩,
    ⟨45, true, ((mkRat (145711) 1000000))⟩,
    ⟨234, true, ((mkRat (157009) 1000000))⟩,
    ⟨134, true, ((mkRat (134889) 1000000))⟩,
    ⟨46, true, ((mkRat (70209) 500000))⟩,
    ⟨489, true, ((mkRat (16917) 100000))⟩,
    ⟨589, true, ((mkRat (145763) 1000000))⟩,
    ⟨356, true, ((mkRat (125199) 1000000))⟩,
    ⟨567, true, ((mkRat (2567) 25000))⟩,
    ⟨258, true, ((mkRat (135237) 1000000))⟩,
    ⟨578, true, ((mkRat (34827) 200000))⟩,
    ⟨479, true, ((mkRat (168667) 1000000))⟩,
    ⟨28, true, ((mkRat (321237) 1000000))⟩,
    ⟨36, false, ((mkRat (757933) 1000000))⟩,
    ⟨36, true, ((mkRat (89041) 250000))⟩,
    ⟨457, false, ((mkRat (3607) 5000))⟩,
    ⟨48, true, ((mkRat (163209) 500000))⟩,
    ⟨78, true, ((mkRat (72027) 200000))⟩,
    ⟨89, true, ((mkRat (331763) 1000000))⟩,
    ⟨345, true, ((mkRat (311199) 1000000))⟩,
    ⟨347, true, ((mkRat (354667) 1000000))⟩,
    ⟨348, true, ((mkRat (35517) 100000))⟩,
    ⟨359, true, ((mkRat (104891) 1000000))⟩,
    ⟨26, false, ((mkRat (410773) 500000))⟩,
    ⟨467, true, ((mkRat (115341) 1000000))⟩,
    ⟨145, true, ((mkRat (98139) 1000000))⟩,
    ⟨39, false, ((mkRat (52889) 100000))⟩,
    ⟨235, true, ((mkRat (100091) 1000000))⟩,
    ⟨578, true, ((mkRat (181789) 1000000))⟩,
    ⟨678, true, ((mkRat (30649) 250000))⟩,
    ⟨45, true, ((mkRat (29159) 200000))⟩,
    ⟨345, false, ((mkRat (10063) 15625))⟩,
    ⟨358, false, ((mkRat (178327) 250000))⟩,
    ⟨46, true, ((mkRat (14207) 100000))⟩,
    ⟨368, false, ((mkRat (612051) 1000000))⟩,
    ⟨689, true, ((mkRat (128851) 1000000))⟩,
    ⟨29, true, ((mkRat (77971) 500000))⟩,
    ⟨89, false, ((mkRat (649711) 1000000))⟩,
    ⟨368, false, ((mkRat (152777) 250000))⟩,
    ⟨679, true, ((mkRat (10373) 100000))⟩,
    ⟨48, true, ((mkRat (32807) 100000))⟩,
    ⟨78, true, ((mkRat (367789) 1000000))⟩,
    ⟨357, true, ((mkRat (290891) 1000000))⟩,
    ⟨367, true, ((mkRat (28973) 100000))⟩,
    ⟨368, true, ((mkRat (314851) 1000000))⟩,
    ⟨35, true, ((mkRat (139649) 1000000))⟩,
    ⟨45, true, ((mkRat (146299) 1000000))⟩,
    ⟨234, true, ((mkRat (163717) 1000000))⟩,
    ⟨134, true, ((mkRat (136443) 1000000))⟩,
    ⟨46, true, ((mkRat (142143) 1000000))⟩,
    ⟨489, true, ((mkRat (18037) 100000))⟩,
    ⟨589, true, ((mkRat (37843) 250000))⟩,
    ⟨356, true, ((mkRat (125577) 1000000))⟩,
    ⟨567, true, ((mkRat (26263) 250000))⟩,
    ⟨245, true, ((mkRat (20161) 200000))⟩,
    ⟨258, true, ((mkRat (137011) 1000000))⟩,
    ⟨578, true, ((mkRat (45511) 250000))⟩,
    ⟨479, true, ((mkRat (169993) 1000000))⟩,
    ⟨28, true, ((mkRat (323011) 1000000))⟩,
    ⟨36, false, ((mkRat (47263) 62500))⟩,
    ⟨36, true, ((mkRat (179113) 500000))⟩,
    ⟨457, false, ((mkRat (180203) 250000))⟩,
    ⟨48, true, ((mkRat (328143) 1000000))⟩,
    ⟨78, true, ((mkRat (92011) 250000))⟩,
    ⟨89, true, ((mkRat (84343) 250000))⟩,
    ⟨345, true, ((mkRat (311577) 1000000))⟩,
    ⟨347, true, ((mkRat (355993) 1000000))⟩,
    ⟨348, true, ((mkRat (36637) 100000))⟩,
    ⟨359, true, ((mkRat (52503) 500000))⟩,
    ⟨26, false, ((mkRat (410253) 500000))⟩,
    ⟨467, true, ((mkRat (29037) 250000))⟩,
    ⟨145, true, ((mkRat (49171) 500000))⟩,
    ⟨39, false, ((mkRat (523281) 1000000))⟩,
    ⟨235, true, ((mkRat (50417) 500000))⟩,
    ⟨578, true, ((mkRat (92209) 500000))⟩,
    ⟨678, true, ((mkRat (7717) 62500))⟩,
    ⟨45, true, ((mkRat (14631) 100000))⟩,
    ⟨345, false, ((mkRat (10028) 15625))⟩,
    ⟨358, false, ((mkRat (712867) 1000000))⟩,
    ⟨46, true, ((mkRat (142641) 1000000))⟩,
    ⟨468, true, ((mkRat (46759) 500000))⟩,
    ⟨689, true, ((mkRat (129703) 1000000))⟩,
    ⟨29, true, ((mkRat (156309) 1000000))⟩,
    ⟨89, false, ((mkRat (324621) 500000))⟩,
    ⟨368, false, ((mkRat (610949) 1000000))⟩,
    ⟨679, true, ((mkRat (51959) 500000))⟩,
    ⟨48, true, ((mkRat (329159) 1000000))⟩,
    ⟨78, true, ((mkRat (185209) 500000))⟩,
    ⟨357, true, ((mkRat (145503) 500000))⟩,
    ⟨367, true, ((mkRat (144959) 500000))⟩,
    ⟨368, true, ((mkRat (315703) 1000000))⟩,
    ⟨458, true, ((mkRat (139759) 500000))⟩,
    ⟨35, true, ((mkRat (8741) 62500))⟩,
    ⟨45, true, ((mkRat (146561) 1000000))⟩,
    ⟨234, true, ((mkRat (165471) 1000000))⟩,
    ⟨134, true, ((mkRat (34431) 250000))⟩,
    ⟨46, true, ((mkRat (142677) 1000000))⟩,
    ⟨468, true, ((mkRat (93593) 1000000))⟩,
    ⟨489, true, ((mkRat (1833) 10000))⟩,
    ⟨589, true, ((mkRat (15247) 100000))⟩,
    ⟨356, true, ((mkRat (6281) 50000))⟩,
    ⟨567, true, ((mkRat (26361) 250000))⟩,
    ⟨245, true, ((mkRat (50441) 500000))⟩,
    ⟨258, true, ((mkRat (17309) 125000))⟩,
    ⟨479, true, ((mkRat (34217) 200000))⟩,
    ⟨28, true, ((mkRat (40559) 125000))⟩,
    ⟨36, false, ((mkRat (377837) 500000))⟩,
    ⟨36, true, ((mkRat (89619) 250000))⟩,
    ⟨457, false, ((mkRat (14411) 20000))⟩,
    ⟨48, true, ((mkRat (32927) 100000))⟩,
    ⟨89, true, ((mkRat (33847) 100000))⟩,
    ⟨345, true, ((mkRat (15581) 50000))⟩,
    ⟨347, true, ((mkRat (71417) 200000))⟩,
    ⟨348, true, ((mkRat (3693) 10000))⟩,
    ⟨458, true, ((mkRat (279593) 1000000))⟩,
    ⟨359, true, ((mkRat (105021) 1000000))⟩,
    ⟨26, false, ((mkRat (164037) 200000))⟩,
    ⟨467, true, ((mkRat (116497) 1000000))⟩,
    ⟨145, true, ((mkRat (12313) 125000))⟩,
    ⟨39, false, ((mkRat (522183) 1000000))⟩,
    ⟨235, true, ((mkRat (101029) 1000000))⟩,
    ⟨578, true, ((mkRat (185207) 1000000))⟩,
    ⟨678, true, ((mkRat (24747) 200000))⟩,
    ⟨45, true, ((mkRat (146577) 1000000))⟩,
    ⟨345, false, ((mkRat (4007) 6250))⟩,
    ⟨358, false, ((mkRat (712693) 1000000))⟩,
    ⟨46, true, ((mkRat (142829) 1000000))⟩,
    ⟨468, true, ((mkRat (94127) 1000000))⟩,
    ⟨689, true, ((mkRat (129869) 1000000))⟩,
    ⟨29, true, ((mkRat (39137) 250000))⟩,
    ⟨89, false, ((mkRat (649163) 1000000))⟩,
    ⟨368, false, ((mkRat (610881) 1000000))⟩,
    ⟨679, true, ((mkRat (104073) 1000000))⟩,
    ⟨48, true, ((mkRat (82489) 250000))⟩,
    ⟨78, true, ((mkRat (371207) 1000000))⟩,
    ⟨357, true, ((mkRat (291021) 1000000))⟩,
    ⟨367, true, ((mkRat (290073) 1000000))⟩,
    ⟨368, true, ((mkRat (315869) 1000000))⟩,
    ⟨458, true, ((mkRat (280127) 1000000))⟩,
    ⟨35, true, ((mkRat (139963) 1000000))⟩,
    ⟨45, true, ((mkRat (146693) 1000000))⟩,
    ⟨234, true, ((mkRat (165819) 1000000))⟩,
    ⟨134, true, ((mkRat (138059) 1000000))⟩,
    ⟨46, true, ((mkRat (71423) 500000))⟩,
    ⟨468, true, ((mkRat (18841) 200000))⟩,
    ⟨489, true, ((mkRat (183881) 1000000))⟩,
    ⟨589, true, ((mkRat (30563) 200000))⟩,
    ⟨356, true, ((mkRat (201) 1600))⟩,
    ⟨567, true, ((mkRat (105567) 1000000))⟩,
    ⟨245, true, ((mkRat (100937) 1000000))⟩,
    ⟨258, true, ((mkRat (138931) 1000000))⟩,
    ⟨479, true, ((mkRat (171371) 1000000))⟩,
    ⟨28, true, ((mkRat (324931) 1000000))⟩,
    ⟨36, false, ((mkRat (151101) 200000))⟩,
    ⟨36, true, ((mkRat (89647) 250000))⟩,
    ⟨457, false, ((mkRat (360209) 500000))⟩,
    ⟨48, true, ((mkRat (330051) 1000000))⟩,
    ⟨89, true, ((mkRat (67763) 200000))⟩,
    ⟨345, true, ((mkRat (2493) 8000))⟩,
    ⟨347, true, ((mkRat (357371) 1000000))⟩,
    ⟨348, true, ((mkRat (369881) 1000000))⟩,
    ⟨458, true, ((mkRat (56041) 200000))⟩,
    ⟨359, true, ((mkRat (52513) 500000))⟩,
    ⟨26, false, ((mkRat (820083) 1000000))⟩,
    ⟨467, true, ((mkRat (116599) 1000000))⟩,
    ⟨145, true, ((mkRat (49273) 500000))⟩,
    ⟨39, false, ((mkRat (260919) 500000))⟩,
    ⟨235, true, ((mkRat (101067) 1000000))⟩,
    ⟨578, true, ((mkRat (185469) 1000000))⟩,
    ⟨678, true, ((mkRat (123823) 1000000))⟩,
    ⟨45, true, ((mkRat (73353) 500000))⟩,
    ⟨345, false, ((mkRat (320497) 500000))⟩,
    ⟨358, false, ((mkRat (89083) 125000))⟩,
    ⟨46, true, ((mkRat (35719) 250000))⟩,
    ⟨468, true, ((mkRat (94319) 1000000))⟩,
    ⟨689, true, ((mkRat (129907) 1000000))⟩,
    ⟨29, true, ((mkRat (1253) 8000))⟩,
    ⟨89, false, ((mkRat (649129) 1000000))⟩,
    ⟨368, false, ((mkRat (610857) 1000000))⟩,
    ⟨679, true, ((mkRat (52057) 500000))⟩,
    ⟨48, true, ((mkRat (66039) 200000))⟩,
    ⟨78, true, ((mkRat (371469) 1000000))⟩,
    ⟨357, true, ((mkRat (145513) 500000))⟩,
    ⟨367, true, ((mkRat (145057) 500000))⟩,
    ⟨368, true, ((mkRat (315907) 1000000))⟩,
    ⟨458, true, ((mkRat (280319) 1000000))⟩,
    ⟨35, true, ((mkRat (28003) 200000))⟩,
    ⟨45, true, ((mkRat (29347) 200000))⟩,
    ⟨234, true, ((mkRat (165929) 1000000))⟩,
    ⟨134, true, ((mkRat (69063) 500000))⟩,
    ⟨46, true, ((mkRat (893) 6250))⟩,
    ⟨468, true, ((mkRat (18867) 200000))⟩,
    ⟨489, true, ((mkRat (2876) 15625))⟩,
    ⟨589, true, ((mkRat (152927) 1000000))⟩,
    ⟨356, true, ((mkRat (62813) 500000))⟩,
    ⟨567, true, ((mkRat (52803) 500000))⟩,
    ⟨245, true, ((mkRat (50477) 500000))⟩,
    ⟨258, true, ((mkRat (27807) 200000))⟩,
    ⟨479, true, ((mkRat (42857) 250000))⟩,
    ⟨28, true, ((mkRat (65007) 200000))⟩,
    ⟨36, false, ((mkRat (755471) 1000000))⟩,
    ⟨36, true, ((mkRat (358641) 1000000))⟩,
    ⟨457, false, ((mkRat (90047) 125000))⟩,
    ⟨48, true, ((mkRat (66043) 200000))⟩,
    ⟨89, true, ((mkRat (338927) 1000000))⟩,
    ⟨347, true, ((mkRat (89357) 250000))⟩,
    ⟨348, true, ((mkRat (23129) 62500))⟩,
    ⟨458, true, ((mkRat (56067) 200000))⟩,
    ⟨359, true, ((mkRat (105027) 1000000))⟩,
    ⟨26, false, ((mkRat (410031) 500000))⟩,
    ⟨467, true, ((mkRat (116619) 1000000))⟩,
    ⟨145, true, ((mkRat (19711) 200000))⟩,
    ⟨39, false, ((mkRat (260863) 500000))⟩,
    ⟨235, true, ((mkRat (101079) 1000000))⟩,
    ⟨578, true, ((mkRat (46389) 250000))⟩,
    ⟨678, true, ((mkRat (30963) 250000))⟩,
    ⟨45, true, ((mkRat (73369) 500000))⟩,
    ⟨345, false, ((mkRat (640949) 1000000))⟩,
    ⟨358, false, ((mkRat (712651) 1000000))⟩,
    ⟨46, true, ((mkRat (142891) 1000000))⟩,
    ⟨468, true, ((mkRat (94371) 1000000))⟩,
    ⟨689, true, ((mkRat (129917) 1000000))⟩,
    ⟨29, true, ((mkRat (156643) 1000000))⟩,
    ⟨89, false, ((mkRat (649117) 1000000))⟩,
    ⟨368, false, ((mkRat (610849) 1000000))⟩,
    ⟨679, true, ((mkRat (52061) 500000))⟩,
    ⟨48, true, ((mkRat (165131) 500000))⟩,
    ⟨78, true, ((mkRat (92889) 250000))⟩,
    ⟨357, true, ((mkRat (291027) 1000000))⟩,
    ⟨367, true, ((mkRat (145061) 500000))⟩,
    ⟨368, true, ((mkRat (315917) 1000000))⟩,
    ⟨458, true, ((mkRat (280371) 1000000))⟩,
    ⟨35, true, ((mkRat (35007) 250000))⟩,
    ⟨45, true, ((mkRat (146747) 1000000))⟩,
    ⟨234, true, ((mkRat (33193) 200000))⟩,
    ⟨134, true, ((mkRat (138147) 1000000))⟩,
    ⟨46, true, ((mkRat (35723) 250000))⟩,
    ⟨468, true, ((mkRat (11797) 125000))⟩,
    ⟨489, true, ((mkRat (184123) 1000000))⟩,
    ⟨589, true, ((mkRat (152963) 1000000))⟩,
    ⟨567, true, ((mkRat (105619) 1000000))⟩,
    ⟨245, true, ((mkRat (100957) 1000000))⟩,
    ⟨258, true, ((mkRat (27813) 200000))⟩,
    ⟨479, true, ((mkRat (34289) 200000))⟩,
    ⟨28, true, ((mkRat (65013) 200000))⟩,
    ⟨36, false, ((mkRat (755459) 1000000))⟩,
    ⟨36, true, ((mkRat (179327) 500000))⟩,
    ⟨457, false, ((mkRat (180091) 250000))⟩,
    ⟨48, true, ((mkRat (82567) 250000))⟩,
    ⟨89, true, ((mkRat (338963) 1000000))⟩,
    ⟨347, true, ((mkRat (71489) 200000))⟩,
    ⟨348, true, ((mkRat (370123) 1000000))⟩,
    ⟨458, true, ((mkRat (35047) 125000))⟩,
    ⟨359, true, ((mkRat (26257) 250000))⟩,
    ⟨467, true, ((mkRat (58313) 500000))⟩,
    ⟨145, true, ((mkRat (98557) 1000000))⟩,
    ⟨39, false, ((mkRat (52169) 100000))⟩,
    ⟨235, true, ((mkRat (101083) 1000000))⟩,
    ⟨578, true, ((mkRat (37117) 200000))⟩,
    ⟨678, true, ((mkRat (123861) 1000000))⟩,
    ⟨45, true, ((mkRat (36687) 250000))⟩,
    ⟨345, false, ((mkRat (320467) 500000))⟩,
    ⟨358, false, ((mkRat (712647) 1000000))⟩,
    ⟨46, true, ((mkRat (28579) 200000))⟩,
    ⟨468, true, ((mkRat (94387) 1000000))⟩,
    ⟨689, true, ((mkRat (406) 3125))⟩,
    ⟨29, true, ((mkRat (156649) 1000000))⟩,
    ⟨89, false, ((mkRat (649113) 1000000))⟩,
    ⟨368, false, ((mkRat (305423) 500000))⟩,
    ⟨48, true, ((mkRat (165141) 500000))⟩,
    ⟨78, true, ((mkRat (74317) 200000))⟩,
    ⟨357, true, ((mkRat (72757) 250000))⟩,
    ⟨368, true, ((mkRat (3949) 12500))⟩,
    ⟨458, true, ((mkRat (280387) 1000000))⟩,
    ⟨35, true, ((mkRat (2188) 15625))⟩,
    ⟨45, true, ((mkRat (146751) 1000000))⟩,
    ⟨134, true, ((mkRat (138153) 1000000))⟩,
    ⟨46, true, ((mkRat (8931) 62500))⟩,
    ⟨468, true, ((mkRat (94389) 1000000))⟩,
    ⟨489, true, ((mkRat (92071) 500000))⟩,
    ⟨589, true, ((mkRat (6119) 40000))⟩,
    ⟨245, true, ((mkRat (50479) 500000))⟩,
    ⟨258, true, ((mkRat (5563) 40000))⟩,
    ⟨479, true, ((mkRat (171451) 1000000))⟩,
    ⟨28, true, ((mkRat (13003) 40000))⟩,
    ⟨36, false, ((mkRat (151091) 200000))⟩,
    ⟨89, true, ((mkRat (13559) 40000))⟩,
    ⟨348, true, ((mkRat (185071) 500000))⟩,
    ⟨458, true, ((mkRat (280389) 1000000))⟩,
    ⟨145, true, ((mkRat (49279) 500000))⟩,
    ⟨39, false, ((mkRat (260839) 500000))⟩,
    ⟨578, true, ((mkRat (37119) 200000))⟩,
    ⟨678, true, ((mkRat (24773) 200000))⟩,
    ⟨345, false, ((mkRat (640929) 1000000))⟩,
    ⟨46, true, ((mkRat (142897) 1000000))⟩,
    ⟨468, true, ((mkRat (94393) 1000000))⟩,
    ⟨689, true, ((mkRat (129921) 1000000))⟩,
    ⟨29, true, ((mkRat (156651) 1000000))⟩,
    ⟨89, false, ((mkRat (649111) 1000000))⟩,
    ⟨679, true, ((mkRat (833) 8000))⟩,
    ⟨48, true, ((mkRat (33029) 100000))⟩,
    ⟨78, true, ((mkRat (74319) 200000))⟩,
    ⟨367, true, ((mkRat (2321) 8000))⟩,
    ⟨368, true, ((mkRat (315921) 1000000))⟩,
    ⟨458, true, ((mkRat (280393) 1000000))⟩,
    ⟨45, true, ((mkRat (2293) 15625))⟩,
    ⟨489, true, ((mkRat (184149) 1000000))⟩,
    ⟨589, true, ((mkRat (152979) 1000000))⟩,
    ⟨245, true, ((mkRat (100959) 1000000))⟩,
    ⟨89, true, ((mkRat (338979) 1000000))⟩,
    ⟨348, true, ((mkRat (370149) 1000000))⟩,
    ⟨39, false, ((mkRat (260837) 500000))⟩,
    ⟨578, true, ((mkRat (92799) 500000))⟩,
    ⟨345, false, ((mkRat (640927) 1000000))⟩,
    ⟨46, true, ((mkRat (71449) 500000))⟩,
    ⟨468, true, ((mkRat (18879) 200000))⟩,
    ⟨48, true, ((mkRat (330293) 1000000))⟩,
    ⟨78, true, ((mkRat (185799) 500000))⟩,
    ⟨458, true, ((mkRat (56079) 200000))⟩,
    ⟨45, true, ((mkRat (146753) 1000000))⟩,
    ⟨489, true, ((mkRat (184151) 1000000))⟩,
    ⟨589, true, ((mkRat (7649) 50000))⟩,
    ⟨567, true, ((mkRat (169) 1600))⟩,
    ⟨479, true, ((mkRat (85727) 500000))⟩,
    ⟨24, true, ((mkRat (42589) 125000))⟩,
    ⟨67, true, ((mkRat (2333) 8000))⟩,
    ⟨347, true, ((mkRat (178727) 500000))⟩,
    ⟨348, true, ((mkRat (370151) 1000000))⟩,
    ⟨358, true, ((mkRat (10969) 31250))⟩,
    ⟨13, true, ((mkRat (42589) 125000))⟩]
theorem bittt_node_rpmpmmpmpmmmStage0Records_eq : bittt_node_rpmpmmpmpmmmStage0Records = bittt_node_rpmpmmpmpmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmmStage0Area0_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area1_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area2_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area3_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area4_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area5_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area6_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area7_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area8_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area9_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area10_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area11_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area12_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area13_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area14_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area15_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area16_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area17_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area18_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area19_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area20_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area21_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area22_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area23_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area24_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area25_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area26_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area27_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area28_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area29_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area30_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area31_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records (372,2) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Area_checked :
    bittt_node_rpmpmmpmpmmmStage0.area.check .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 2)] bittt_node_rpmpmmpmpmmmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmStage0Area0_checked, bittt_node_rpmpmmpmpmmmStage0Area1_checked, bittt_node_rpmpmmpmpmmmStage0Area2_checked, bittt_node_rpmpmmpmpmmmStage0Area3_checked, bittt_node_rpmpmmpmpmmmStage0Area4_checked, bittt_node_rpmpmmpmpmmmStage0Area5_checked, bittt_node_rpmpmmpmpmmmStage0Area6_checked, bittt_node_rpmpmmpmpmmmStage0Area7_checked, bittt_node_rpmpmmpmpmmmStage0Area8_checked, bittt_node_rpmpmmpmpmmmStage0Area9_checked, bittt_node_rpmpmmpmpmmmStage0Area10_checked, bittt_node_rpmpmmpmpmmmStage0Area11_checked, bittt_node_rpmpmmpmpmmmStage0Area12_checked, bittt_node_rpmpmmpmpmmmStage0Area13_checked, bittt_node_rpmpmmpmpmmmStage0Area14_checked, bittt_node_rpmpmmpmpmmmStage0Area15_checked, bittt_node_rpmpmmpmpmmmStage0Area16_checked, bittt_node_rpmpmmpmpmmmStage0Area17_checked, bittt_node_rpmpmmpmpmmmStage0Area18_checked, bittt_node_rpmpmmpmpmmmStage0Area19_checked, bittt_node_rpmpmmpmpmmmStage0Area20_checked, bittt_node_rpmpmmpmpmmmStage0Area21_checked, bittt_node_rpmpmmpmpmmmStage0Area22_checked, bittt_node_rpmpmmpmpmmmStage0Area23_checked, bittt_node_rpmpmmpmpmmmStage0Area24_checked, bittt_node_rpmpmmpmpmmmStage0Area25_checked, bittt_node_rpmpmmpmpmmmStage0Area26_checked, bittt_node_rpmpmmpmpmmmStage0Area27_checked, bittt_node_rpmpmmpmpmmmStage0Area28_checked, bittt_node_rpmpmmpmpmmmStage0Area29_checked, bittt_node_rpmpmmpmpmmmStage0Area30_checked, bittt_node_rpmpmmpmpmmmStage0Area31_checked]

theorem bittt_node_rpmpmmpmpmmmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage0.coordinate.factors (16,1)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Factors_checked : bittt_node_rpmpmmpmpmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmStage0Factors0_checked, bittt_node_rpmpmmpmpmmmStage0Factors1_checked, bittt_node_rpmpmmpmpmmmStage0Factors2_checked]

def bittt_node_rpmpmmpmpmmmStage0CutData1 : List Cut := (bittt_node_rpmpmmpmpmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmmmStage0CutBox1 : Box := [((mkRat (42589) 125000), 1), ((mkRat (42589) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (7089) 40000), (mkRat (19263) 31250)), ((mkRat (169007) 1000000), (mkRat (645317) 1000000)), ((mkRat (214433) 1000000), (mkRat (629971) 1000000)), ((mkRat (392441) 1000000), (mkRat (906013) 1000000)), ((mkRat (368079) 500000), 1), ((mkRat (97421) 200000), (mkRat (11027) 12500)), ((mkRat (99671) 200000), (mkRat (441077) 500000)), ((mkRat (740347) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (48113) 62500))]
theorem bittt_node_rpmpmmpmpmmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0CutData1 = some bittt_node_rpmpmmpmpmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage0CutData2 : List Cut := (bittt_node_rpmpmmpmpmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmmmStage0CutBox2 : Box := [((mkRat (42589) 125000), 1), ((mkRat (42589) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (7089) 40000), (mkRat (19263) 31250)), ((mkRat (169007) 1000000), (mkRat (64469) 100000)), ((mkRat (214433) 1000000), (mkRat (629971) 1000000)), ((mkRat (392441) 1000000), (mkRat (452491) 500000)), ((mkRat (368079) 500000), 1), ((mkRat (97421) 200000), (mkRat (11027) 12500)), ((mkRat (31319) 62500), (mkRat (441077) 500000)), ((mkRat (740347) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (91137) 125000))]
theorem bittt_node_rpmpmmpmpmmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage0CutBox1 bittt_node_rpmpmmpmpmmmStage0CutData2 = some bittt_node_rpmpmmpmpmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage0CutData3 : List Cut := (bittt_node_rpmpmmpmpmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpmmmStage0CutBox3 : Box := [((mkRat (42589) 125000), 1), ((mkRat (42589) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (182861) 1000000), (mkRat (120357) 200000)), ((mkRat (179327) 1000000), (mkRat (64469) 100000)), ((mkRat (13409) 62500), (mkRat (30639) 50000)), ((mkRat (392441) 1000000), (mkRat (452491) 500000)), ((mkRat (368079) 500000), 1), ((mkRat (97421) 200000), (mkRat (11027) 12500)), ((mkRat (31319) 62500), (mkRat (441077) 500000)), ((mkRat (740347) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (91137) 125000))]
theorem bittt_node_rpmpmmpmpmmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage0CutBox2 bittt_node_rpmpmmpmpmmmStage0CutData3 = some bittt_node_rpmpmmpmpmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage0CutData4 : List Cut := (bittt_node_rpmpmmpmpmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpmmmStage0CutBox4 : Box := [((mkRat (42589) 125000), 1), ((mkRat (42589) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (182861) 1000000), (mkRat (120357) 200000)), ((mkRat (179327) 1000000), (mkRat (64469) 100000)), ((mkRat (216743) 1000000), (mkRat (30639) 50000)), ((mkRat (39613) 100000), (mkRat (452411) 500000)), ((mkRat (7393) 10000), 1), ((mkRat (97421) 200000), (mkRat (11027) 12500)), ((mkRat (31319) 62500), (mkRat (441077) 500000)), ((mkRat (370301) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (91137) 125000))]
theorem bittt_node_rpmpmmpmpmmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage0CutBox3 bittt_node_rpmpmmpmpmmmStage0CutData4 = some bittt_node_rpmpmmpmpmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage0CutData5 : List Cut := (bittt_node_rpmpmmpmpmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmpmmmStage0CutBox5 : Box := [((mkRat (42589) 125000), 1), ((mkRat (42589) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (184237) 1000000), (mkRat (601429) 1000000)), ((mkRat (22759) 125000), (mkRat (64469) 100000)), ((mkRat (216743) 1000000), (mkRat (612301) 1000000)), ((mkRat (397201) 1000000), (mkRat (452411) 500000)), ((mkRat (7393) 10000), 1), ((mkRat (97421) 200000), (mkRat (11027) 12500)), ((mkRat (31319) 62500), (mkRat (441077) 500000)), ((mkRat (370301) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (91137) 125000))]
theorem bittt_node_rpmpmmpmpmmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage0CutBox4 bittt_node_rpmpmmpmpmmmStage0CutData5 = some bittt_node_rpmpmmpmpmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage0CutData6 : List Cut := (bittt_node_rpmpmmpmpmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmpmmmStage0CutBox6 : Box := [((mkRat (42589) 125000), 1), ((mkRat (42589) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (46143) 250000), (mkRat (601341) 1000000)), ((mkRat (91371) 500000), (mkRat (64469) 100000)), ((mkRat (217451) 1000000), (mkRat (612301) 1000000)), ((mkRat (397201) 1000000), (mkRat (903633) 1000000)), ((mkRat (7393) 10000), 1), ((mkRat (97421) 200000), (mkRat (11027) 12500)), ((mkRat (31319) 62500), (mkRat (441077) 500000)), ((mkRat (370301) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (91137) 125000))]
theorem bittt_node_rpmpmmpmpmmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage0CutBox5 bittt_node_rpmpmmpmpmmmStage0CutData6 = some bittt_node_rpmpmmpmpmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage0CutData7 : List Cut := (bittt_node_rpmpmmpmpmmmStage0.coordinate.updates.drop 30).take 2
def bittt_node_rpmpmmpmpmmmStage0CutBox7 : Box := [((mkRat (42589) 125000), 1), ((mkRat (42589) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (46143) 250000), (mkRat (601341) 1000000)), ((mkRat (91371) 500000), (mkRat (64469) 100000)), ((mkRat (217451) 1000000), (mkRat (306081) 500000)), ((mkRat (198773) 500000), (mkRat (903633) 1000000)), ((mkRat (7393) 10000), 1), ((mkRat (97421) 200000), (mkRat (11027) 12500)), ((mkRat (31319) 62500), (mkRat (441077) 500000)), ((mkRat (370301) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (91137) 125000))]
theorem bittt_node_rpmpmmpmpmmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage0CutBox6 bittt_node_rpmpmmpmpmmmStage0CutData7 = some bittt_node_rpmpmmpmpmmmStage0CutBox7 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0.coordinate.updates = some bittt_node_rpmpmmpmpmmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmmmStage0CutData1 ++ (bittt_node_rpmpmmpmpmmmStage0CutData2 ++ (bittt_node_rpmpmmpmpmmmStage0CutData3 ++ (bittt_node_rpmpmmpmpmmmStage0CutData4 ++ (bittt_node_rpmpmmpmpmmmStage0CutData5 ++ (bittt_node_rpmpmmpmpmmmStage0CutData6 ++ (bittt_node_rpmpmmpmpmmmStage0CutData7))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmmmStage0CutBox7 = bittt_node_rpmpmmpmpmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage0Input updates = some bittt_node_rpmpmmpmpmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmStage0Cut6_checked (bittt_node_rpmpmmpmpmmmStage0Cut7_checked))))))))

theorem bittt_node_rpmpmmpmpmmmStage0Coordinate_checked :
    bittt_node_rpmpmmpmpmmmStage0.coordinate.check .bittt bittt_node_rpmpmmpmpmmmStage0Input bittt_node_rpmpmmpmpmmmStage0Facts5 bittt_node_rpmpmmpmpmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmmmStage0Factors_checked bittt_node_rpmpmmpmpmmmStage0Cuts_checked

theorem bittt_node_rpmpmmpmpmmmStage0_checked : bittt_node_rpmpmmpmpmmmStage0.check .bittt bittt_node_rpmpmmpmpmmmStage0Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmmmStage0Signs_checked bittt_node_rpmpmmpmpmmmStage0Area_checked (bittt_node_rpmpmmpmpmmmStage0Records_eq ▸ bittt_node_rpmpmmpmpmmmStage0Coordinate_checked)

def bittt_node_rpmpmmpmpmmmStage1Input : Box := [((mkRat (42589) 125000), 1), ((mkRat (42589) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (46143) 250000), (mkRat (601341) 1000000)), ((mkRat (91371) 500000), (mkRat (64469) 100000)), ((mkRat (217451) 1000000), (mkRat (306081) 500000)), ((mkRat (198773) 500000), (mkRat (903633) 1000000)), ((mkRat (7393) 10000), 1), ((mkRat (97421) 200000), (mkRat (11027) 12500)), ((mkRat (31319) 62500), (mkRat (441077) 500000)), ((mkRat (370301) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (91137) 125000))]

def bittt_node_rpmpmmpmpmmmStage1Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmpmmpmpmmmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmStage1Facts1 : List SFact := bittt_node_rpmpmmpmpmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmStage1Facts0
theorem bittt_node_rpmpmmpmpmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts0 bittt_node_rpmpmmpmpmmmStage1SignData1 = some bittt_node_rpmpmmpmpmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmStage1Facts2 : List SFact := bittt_node_rpmpmmpmpmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmStage1Facts1
theorem bittt_node_rpmpmmpmpmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts1 bittt_node_rpmpmmpmpmmmStage1SignData2 = some bittt_node_rpmpmmpmpmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmStage1Facts3 : List SFact := bittt_node_rpmpmmpmpmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmStage1Facts2
theorem bittt_node_rpmpmmpmpmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts2 bittt_node_rpmpmmpmpmmmStage1SignData3 = some bittt_node_rpmpmmpmpmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmStage1Facts4 : List SFact := bittt_node_rpmpmmpmpmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmStage1Facts3
theorem bittt_node_rpmpmmpmpmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts3 bittt_node_rpmpmmpmpmmmStage1SignData4 = some bittt_node_rpmpmmpmpmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage1SignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmStage1.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmStage1Facts5 : List SFact := bittt_node_rpmpmmpmpmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmStage1Facts4
theorem bittt_node_rpmpmmpmpmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts4 bittt_node_rpmpmmpmpmmmStage1SignData5 = some bittt_node_rpmpmmpmpmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts0 bittt_node_rpmpmmpmpmmmStage1.signs = some bittt_node_rpmpmmpmpmmmStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpmpmmmStage1SignData1 ++ (bittt_node_rpmpmmpmpmmmStage1SignData2 ++ (bittt_node_rpmpmmpmpmmmStage1SignData3 ++ (bittt_node_rpmpmmpmpmmmStage1SignData4 ++ (bittt_node_rpmpmmpmpmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts0 steps = some bittt_node_rpmpmmpmpmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmStage1Signs4_checked (bittt_node_rpmpmmpmpmmmStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpmpmmmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage1.area.seeds (56,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Seeds_checked : bittt_node_rpmpmmpmpmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmStage1Seeds0_checked, bittt_node_rpmpmmpmpmmmStage1Seeds1_checked, bittt_node_rpmpmmpmpmmmStage1Seeds2_checked, bittt_node_rpmpmmpmpmmmStage1Seeds3_checked, bittt_node_rpmpmmpmpmmmStage1Seeds4_checked, bittt_node_rpmpmmpmpmmmStage1Seeds5_checked, bittt_node_rpmpmmpmpmmmStage1Seeds6_checked, bittt_node_rpmpmmpmpmmmStage1Seeds7_checked]

def bittt_node_rpmpmmpmpmmmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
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
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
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
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨26, false, ((mkRat (903633) 1000000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (8134051) 10000000))⟩,
    ⟨38, false, ((mkRat (59587333) 62500000))⟩,
    ⟨47, false, ((mkRat (190939847) 200000000))⟩,
    ⟨48, false, ((mkRat (406639007) 500000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨78, false, ((mkRat (9448871701) 12500000000))⟩,
    ⟨89, false, ((mkRat (45319845461) 62500000000))⟩,
    ⟨345, false, ((mkRat (311342043077) 453500000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨357, false, ((mkRat (4021894753) 6250000000))⟩,
    ⟨458, false, ((mkRat (161235604933) 250000000000))⟩,
    ⟨39, false, ((mkRat (290699) 500000))⟩,
    ⟨35, true, ((mkRat (29927) 250000))⟩,
    ⟨45, true, ((mkRat (15599) 125000))⟩,
    ⟨234, true, ((mkRat (148931) 1000000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨46, true, ((mkRat (13043) 100000))⟩,
    ⟨489, true, ((mkRat (3891) 25000))⟩,
    ⟨689, true, ((mkRat (95697) 1000000))⟩,
    ⟨589, true, ((mkRat (61937) 500000))⟩,
    ⟨356, true, ((mkRat (121899) 1000000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨479, true, ((mkRat (162609) 1000000))⟩,
    ⟨36, true, ((mkRat (334607) 1000000))⟩,
    ⟨37, true, ((mkRat (192531) 500000))⟩,
    ⟨89, false, ((mkRat (82667) 125000))⟩,
    ⟨48, true, ((mkRat (31643) 100000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨89, true, ((mkRat (154937) 500000))⟩,
    ⟨345, true, ((mkRat (307899) 1000000))⟩,
    ⟨347, true, ((mkRat (348609) 1000000))⟩,
    ⟨348, true, ((mkRat (8541) 25000))⟩,
    ⟨368, true, ((mkRat (281697) 1000000))⟩,
    ⟨359, true, ((mkRat (20783) 200000))⟩,
    ⟨26, false, ((mkRat (827567) 1000000))⟩,
    ⟨467, true, ((mkRat (11097) 100000))⟩,
    ⟨19, false, ((mkRat (877849) 1000000))⟩,
    ⟨39, false, ((mkRat (137631) 250000))⟩,
    ⟨235, true, ((mkRat (99097) 1000000))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨678, true, ((mkRat (117407) 1000000))⟩,
    ⟨358, false, ((mkRat (353681) 500000))⟩,
    ⟨457, false, ((mkRat (88543) 125000))⟩,
    ⟨45, true, ((mkRat (142091) 1000000))⟩,
    ⟨345, false, ((mkRat (325707) 500000))⟩,
    ⟨46, true, ((mkRat (34983) 250000))⟩,
    ⟨368, false, ((mkRat (612377) 1000000))⟩,
    ⟨49, false, ((mkRat (839407) 1000000))⟩,
    ⟨489, true, ((mkRat (77907) 500000))⟩,
    ⟨689, true, ((mkRat (31053) 250000))⟩,
    ⟨89, false, ((mkRat (129939) 200000))⟩,
    ⟨368, false, ((mkRat (608263) 1000000))⟩,
    ⟨679, true, ((mkRat (103037) 1000000))⟩,
    ⟨36, false, ((mkRat (758419) 1000000))⟩,
    ⟨48, true, ((mkRat (81483) 250000))⟩,
    ⟨78, true, ((mkRat (352221) 1000000))⟩,
    ⟨348, true, ((mkRat (170907) 500000))⟩,
    ⟨357, true, ((mkRat (57983) 200000))⟩,
    ⟨367, true, ((mkRat (289037) 1000000))⟩,
    ⟨368, true, ((mkRat (77553) 250000))⟩,
    ⟨35, true, ((mkRat (138947) 1000000))⟩,
    ⟨45, true, ((mkRat (145997) 1000000))⟩,
    ⟨234, true, ((mkRat (157283) 1000000))⟩,
    ⟨134, true, ((mkRat (3373) 25000))⟩,
    ⟨46, true, ((mkRat (140489) 1000000))⟩,
    ⟨489, true, ((mkRat (10599) 62500))⟩,
    ⟨589, true, ((mkRat (14663) 100000))⟩,
    ⟨356, true, ((mkRat (125203) 1000000))⟩,
    ⟨567, true, ((mkRat (102729) 1000000))⟩,
    ⟨258, true, ((mkRat (135291) 1000000))⟩,
    ⟨578, true, ((mkRat (43541) 250000))⟩,
    ⟨479, true, ((mkRat (5273) 31250))⟩,
    ⟨28, true, ((mkRat (321291) 1000000))⟩,
    ⟨36, false, ((mkRat (378931) 500000))⟩,
    ⟨36, true, ((mkRat (7143) 20000))⟩,
    ⟨48, true, ((mkRat (326489) 1000000))⟩,
    ⟨78, true, ((mkRat (90041) 250000))⟩,
    ⟨89, true, ((mkRat (33263) 100000))⟩,
    ⟨345, true, ((mkRat (311203) 1000000))⟩,
    ⟨347, true, ((mkRat (22171) 62500))⟩,
    ⟨348, true, ((mkRat (5556) 15625))⟩,
    ⟨359, true, ((mkRat (52459) 500000))⟩,
    ⟨26, false, ((mkRat (821503) 1000000))⟩,
    ⟨467, true, ((mkRat (7211) 62500))⟩,
    ⟨145, true, ((mkRat (3067) 31250))⟩,
    ⟨39, false, ((mkRat (65971) 125000))⟩,
    ⟨235, true, ((mkRat (50061) 500000))⟩,
    ⟨578, true, ((mkRat (181799) 1000000))⟩,
    ⟨678, true, ((mkRat (122599) 1000000))⟩,
    ⟨45, true, ((mkRat (36519) 250000))⟩,
    ⟨345, false, ((mkRat (643327) 1000000))⟩,
    ⟨46, true, ((mkRat (142267) 1000000))⟩,
    ⟨689, true, ((mkRat (129217) 1000000))⟩,
    ⟨29, true, ((mkRat (78171) 500000))⟩,
    ⟨89, false, ((mkRat (16191) 25000))⟩,
    ⟨368, false, ((mkRat (608211) 1000000))⟩,
    ⟨679, true, ((mkRat (103921) 1000000))⟩,
    ⟨48, true, ((mkRat (328267) 1000000))⟩,
    ⟨78, true, ((mkRat (367799) 1000000))⟩,
    ⟨357, true, ((mkRat (145459) 500000))⟩,
    ⟨367, true, ((mkRat (289921) 1000000))⟩,
    ⟨368, true, ((mkRat (315217) 1000000))⟩,
    ⟨35, true, ((mkRat (70277) 500000))⟩,
    ⟨45, true, ((mkRat (29359) 200000))⟩,
    ⟨234, true, ((mkRat (32813) 200000))⟩,
    ⟨134, true, ((mkRat (27299) 200000))⟩,
    ⟨46, true, ((mkRat (142371) 1000000))⟩,
    ⟨489, true, ((mkRat (90453) 500000))⟩,
    ⟨589, true, ((mkRat (30457) 200000))⟩,
    ⟨356, true, ((mkRat (125581) 1000000))⟩,
    ⟨567, true, ((mkRat (6569) 62500))⟩,
    ⟨245, true, ((mkRat (50427) 500000))⟩,
    ⟨258, true, ((mkRat (68557) 500000))⟩,
    ⟨578, true, ((mkRat (91047) 500000))⟩,
    ⟨479, true, ((mkRat (170079) 1000000))⟩,
    ⟨28, true, ((mkRat (161557) 500000))⟩,
    ⟨36, false, ((mkRat (37799) 50000))⟩,
    ⟨36, true, ((mkRat (71827) 200000))⟩,
    ⟨48, true, ((mkRat (328371) 1000000))⟩,
    ⟨78, true, ((mkRat (184047) 500000))⟩,
    ⟨89, true, ((mkRat (67657) 200000))⟩,
    ⟨345, true, ((mkRat (311581) 1000000))⟩,
    ⟨347, true, ((mkRat (356079) 1000000))⟩,
    ⟨348, true, ((mkRat (183453) 500000))⟩,
    ⟨359, true, ((mkRat (52503) 500000))⟩,
    ⟨26, false, ((mkRat (820369) 1000000))⟩,
    ⟨467, true, ((mkRat (58121) 500000))⟩,
    ⟨145, true, ((mkRat (1967) 20000))⟩,
    ⟨39, false, ((mkRat (522113) 1000000))⟩,
    ⟨235, true, ((mkRat (100873) 1000000))⟩,
    ⟨578, true, ((mkRat (36887) 200000))⟩,
    ⟨678, true, ((mkRat (61739) 500000))⟩,
    ⟨45, true, ((mkRat (14681) 100000))⟩,
    ⟨345, false, ((mkRat (640597) 1000000))⟩,
    ⟨46, true, ((mkRat (7149) 50000))⟩,
    ⟨468, true, ((mkRat (9377) 100000))⟩,
    ⟨689, true, ((mkRat (16261) 125000))⟩,
    ⟨29, true, ((mkRat (78313) 500000))⟩,
    ⟨89, false, ((mkRat (323807) 500000))⟩,
    ⟨368, false, ((mkRat (3041) 5000))⟩,
    ⟨679, true, ((mkRat (52057) 500000))⟩,
    ⟨48, true, ((mkRat (1319) 4000))⟩,
    ⟨78, true, ((mkRat (74087) 200000))⟩,
    ⟨357, true, ((mkRat (145503) 500000))⟩,
    ⟨367, true, ((mkRat (145057) 500000))⟩,
    ⟨368, true, ((mkRat (39511) 125000))⟩,
    ⟨458, true, ((mkRat (27977) 100000))⟩,
    ⟨35, true, ((mkRat (2817) 20000))⟩,
    ⟨45, true, ((mkRat (73507) 500000))⟩,
    ⟨234, true, ((mkRat (82921) 500000))⟩,
    ⟨134, true, ((mkRat (13779) 100000))⟩,
    ⟨46, true, ((mkRat (143009) 1000000))⟩,
    ⟨468, true, ((mkRat (46941) 500000))⟩,
    ⟨489, true, ((mkRat (183873) 1000000))⟩,
    ⟨589, true, ((mkRat (7671) 50000))⟩,
    ⟨356, true, ((mkRat (15703) 125000))⟩,
    ⟨567, true, ((mkRat (13187) 125000))⟩,
    ⟨245, true, ((mkRat (100923) 1000000))⟩,
    ⟨258, true, ((mkRat (2166) 15625))⟩,
    ⟨479, true, ((mkRat (171183) 1000000))⟩,
    ⟨28, true, ((mkRat (20289) 62500))⟩,
    ⟨36, false, ((mkRat (377671) 500000))⟩,
    ⟨36, true, ((mkRat (179737) 500000))⟩,
    ⟨48, true, ((mkRat (329891) 1000000))⟩,
    ⟨89, true, ((mkRat (16971) 50000))⟩,
    ⟨345, true, ((mkRat (38953) 125000))⟩,
    ⟨347, true, ((mkRat (357183) 1000000))⟩,
    ⟨348, true, ((mkRat (369873) 1000000))⟩,
    ⟨458, true, ((mkRat (139941) 500000))⟩,
    ⟨359, true, ((mkRat (105023) 1000000))⟩,
    ⟨26, false, ((mkRat (51249) 62500))⟩,
    ⟨467, true, ((mkRat (116631) 1000000))⟩,
    ⟨145, true, ((mkRat (49257) 500000))⟩,
    ⟨39, false, ((mkRat (260489) 500000))⟩,
    ⟨235, true, ((mkRat (10107) 100000))⟩,
    ⟨578, true, ((mkRat (185213) 1000000))⟩,
    ⟨678, true, ((mkRat (123737) 1000000))⟩,
    ⟨45, true, ((mkRat (73517) 500000))⟩,
    ⟨345, false, ((mkRat (640157) 1000000))⟩,
    ⟨46, true, ((mkRat (14311) 100000))⟩,
    ⟨468, true, ((mkRat (47197) 500000))⟩,
    ⟨689, true, ((mkRat (130257) 1000000))⟩,
    ⟨29, true, ((mkRat (78429) 500000))⟩,
    ⟨89, false, ((mkRat (647609) 1000000))⟩,
    ⟨368, false, ((mkRat (152049) 250000))⟩,
    ⟨679, true, ((mkRat (104273) 1000000))⟩,
    ⟨48, true, ((mkRat (41313) 125000))⟩,
    ⟨78, true, ((mkRat (371213) 1000000))⟩,
    ⟨357, true, ((mkRat (291023) 1000000))⟩,
    ⟨367, true, ((mkRat (290273) 1000000))⟩,
    ⟨368, true, ((mkRat (316257) 1000000))⟩,
    ⟨458, true, ((mkRat (140197) 500000))⟩,
    ⟨35, true, ((mkRat (140941) 1000000))⟩,
    ⟨45, true, ((mkRat (36781) 250000))⟩,
    ⟨234, true, ((mkRat (166203) 1000000))⟩,
    ⟨134, true, ((mkRat (138129) 1000000))⟩,
    ⟨46, true, ((mkRat (35781) 250000))⟩,
    ⟨468, true, ((mkRat (23617) 250000))⟩,
    ⟨489, true, ((mkRat (46119) 250000))⟩,
    ⟨589, true, ((mkRat (153767) 1000000))⟩,
    ⟨356, true, ((mkRat (125629) 1000000))⟩,
    ⟨567, true, ((mkRat (105617) 1000000))⟩,
    ⟨245, true, ((mkRat (50489) 500000))⟩,
    ⟨258, true, ((mkRat (139083) 1000000))⟩,
    ⟨479, true, ((mkRat (171473) 1000000))⟩,
    ⟨28, true, ((mkRat (325083) 1000000))⟩,
    ⟨36, false, ((mkRat (755227) 1000000))⟩,
    ⟨36, true, ((mkRat (35957) 100000))⟩,
    ⟨48, true, ((mkRat (10331) 31250))⟩,
    ⟨89, true, ((mkRat (339767) 1000000))⟩,
    ⟨345, true, ((mkRat (311629) 1000000))⟩,
    ⟨347, true, ((mkRat (357473) 1000000))⟩,
    ⟨348, true, ((mkRat (92619) 250000))⟩,
    ⟨458, true, ((mkRat (70117) 250000))⟩,
    ⟨359, true, ((mkRat (105029) 1000000))⟩,
    ⟨26, false, ((mkRat (163983) 200000))⟩,
    ⟨467, true, ((mkRat (58357) 500000))⟩,
    ⟨145, true, ((mkRat (98557) 1000000))⟩,
    ⟨39, false, ((mkRat (520631) 1000000))⟩,
    ⟨235, true, ((mkRat (10111) 100000))⟩,
    ⟨578, true, ((mkRat (185471) 1000000))⟩,
    ⟨678, true, ((mkRat (123823) 1000000))⟩,
    ⟨45, true, ((mkRat (2299) 15625))⟩,
    ⟨345, false, ((mkRat (160017) 250000))⟩,
    ⟨46, true, ((mkRat (28629) 200000))⟩,
    ⟨468, true, ((mkRat (4729) 50000))⟩,
    ⟨689, true, ((mkRat (16287) 125000))⟩,
    ⟨29, true, ((mkRat (156929) 1000000))⟩,
    ⟨89, false, ((mkRat (647607) 1000000))⟩,
    ⟨368, false, ((mkRat (121639) 200000))⟩,
    ⟨48, true, ((mkRat (13229) 40000))⟩,
    ⟨78, true, ((mkRat (371471) 1000000))⟩,
    ⟨368, true, ((mkRat (39537) 125000))⟩,
    ⟨458, true, ((mkRat (14029) 50000))⟩,
    ⟨35, true, ((mkRat (70491) 500000))⟩,
    ⟨45, true, ((mkRat (36789) 250000))⟩,
    ⟨234, true, ((mkRat (83157) 500000))⟩,
    ⟨134, true, ((mkRat (69099) 500000))⟩,
    ⟨46, true, ((mkRat (35787) 250000))⟩,
    ⟨468, true, ((mkRat (23649) 250000))⟩,
    ⟨489, true, ((mkRat (184661) 1000000))⟩,
    ⟨589, true, ((mkRat (76939) 500000))⟩,
    ⟨356, true, ((mkRat (12563) 100000))⟩,
    ⟨245, true, ((mkRat (100993) 1000000))⟩,
    ⟨258, true, ((mkRat (69593) 500000))⟩,
    ⟨28, true, ((mkRat (162593) 500000))⟩,
    ⟨36, false, ((mkRat (755203) 1000000))⟩,
    ⟨48, true, ((mkRat (41343) 125000))⟩,
    ⟨89, true, ((mkRat (169939) 500000))⟩,
    ⟨348, true, ((mkRat (370661) 1000000))⟩,
    ⟨458, true, ((mkRat (70149) 250000))⟩,
    ⟨359, true, ((mkRat (10503) 100000))⟩,
    ⟨145, true, ((mkRat (19713) 200000))⟩,
    ⟨39, false, ((mkRat (13013) 25000))⟩,
    ⟨235, true, ((mkRat (50561) 500000))⟩,
    ⟨578, true, ((mkRat (185557) 1000000))⟩,
    ⟨678, true, ((mkRat (30963) 250000))⟩,
    ⟨45, true, ((mkRat (73579) 500000))⟩,
    ⟨345, false, ((mkRat (16001) 25000))⟩,
    ⟨46, true, ((mkRat (28631) 200000))⟩,
    ⟨468, true, ((mkRat (94629) 1000000))⟩,
    ⟨689, true, ((mkRat (65153) 500000))⟩,
    ⟨29, true, ((mkRat (31389) 200000))⟩,
    ⟨89, false, ((mkRat (323803) 500000))⟩,
    ⟨48, true, ((mkRat (10337) 31250))⟩,
    ⟨78, true, ((mkRat (371557) 1000000))⟩,
    ⟨357, true, ((mkRat (29103) 100000))⟩,
    ⟨368, true, ((mkRat (158153) 500000))⟩,
    ⟨458, true, ((mkRat (280629) 1000000))⟩,
    ⟨35, true, ((mkRat (140991) 1000000))⟩,
    ⟨45, true, ((mkRat (36791) 250000))⟩,
    ⟨134, true, ((mkRat (138219) 1000000))⟩,
    ⟨46, true, ((mkRat (35789) 250000))⟩,
    ⟨468, true, ((mkRat (47317) 500000))⟩,
    ⟨489, true, ((mkRat (2309) 12500))⟩,
    ⟨589, true, ((mkRat (76957) 500000))⟩,
    ⟨245, true, ((mkRat (100997) 1000000))⟩,
    ⟨258, true, ((mkRat (139217) 1000000))⟩,
    ⟨28, true, ((mkRat (325217) 1000000))⟩,
    ⟨36, false, ((mkRat (151039) 200000))⟩,
    ⟨48, true, ((mkRat (33079) 100000))⟩,
    ⟨89, true, ((mkRat (169957) 500000))⟩,
    ⟨348, true, ((mkRat (2317) 6250))⟩,
    ⟨458, true, ((mkRat (140317) 500000))⟩,
    ⟨145, true, ((mkRat (12321) 125000))⟩,
    ⟨39, false, ((mkRat (130121) 250000))⟩,
    ⟨578, true, ((mkRat (92793) 500000))⟩,
    ⟨678, true, ((mkRat (61931) 500000))⟩,
    ⟨45, true, ((mkRat (29433) 200000))⟩,
    ⟨345, false, ((mkRat (640031) 1000000))⟩,
    ⟨46, true, ((mkRat (71579) 500000))⟩,
    ⟨468, true, ((mkRat (18929) 200000))⟩,
    ⟨689, true, ((mkRat (130309) 1000000))⟩,
    ⟨29, true, ((mkRat (3139) 20000))⟩,
    ⟨48, true, ((mkRat (330803) 1000000))⟩,
    ⟨78, true, ((mkRat (185793) 500000))⟩,
    ⟨368, true, ((mkRat (316309) 1000000))⟩,
    ⟨458, true, ((mkRat (56129) 200000))⟩,
    ⟨45, true, ((mkRat (147167) 1000000))⟩,
    ⟨468, true, ((mkRat (47323) 500000))⟩,
    ⟨489, true, ((mkRat (184739) 1000000))⟩,
    ⟨589, true, ((mkRat (76963) 500000))⟩,
    ⟨245, true, ((mkRat (50499) 500000))⟩,
    ⟨479, true, ((mkRat (34311) 200000))⟩,
    ⟨89, true, ((mkRat (169963) 500000))⟩,
    ⟨348, true, ((mkRat (370739) 1000000))⟩,
    ⟨458, true, ((mkRat (140323) 500000))⟩,
    ⟨39, false, ((mkRat (65059) 125000))⟩,
    ⟨578, true, ((mkRat (37119) 200000))⟩,
    ⟨678, true, ((mkRat (24773) 200000))⟩,
    ⟨345, false, ((mkRat (160007) 250000))⟩,
    ⟨46, true, ((mkRat (143159) 1000000))⟩,
    ⟨468, true, ((mkRat (1893) 20000))⟩,
    ⟨689, true, ((mkRat (13031) 100000))⟩,
    ⟨679, true, ((mkRat (104327) 1000000))⟩,
    ⟨48, true, ((mkRat (330809) 1000000))⟩,
    ⟨78, true, ((mkRat (74319) 200000))⟩,
    ⟨367, true, ((mkRat (290327) 1000000))⟩,
    ⟨368, true, ((mkRat (31631) 100000))⟩,
    ⟨458, true, ((mkRat (5613) 20000))⟩,
    ⟨45, true, ((mkRat (4599) 31250))⟩,
    ⟨489, true, ((mkRat (36949) 200000))⟩,
    ⟨589, true, ((mkRat (153929) 1000000))⟩,
    ⟨567, true, ((mkRat (52837) 500000))⟩,
    ⟨24, true, ((mkRat (170583) 500000))⟩,
    ⟨67, true, ((mkRat (145837) 500000))⟩,
    ⟨89, true, ((mkRat (339929) 1000000))⟩,
    ⟨348, true, ((mkRat (74149) 200000))⟩,
    ⟨13, true, ((mkRat (170583) 500000))⟩,
    ⟨39, false, ((mkRat (520469) 1000000))⟩,
    ⟨578, true, ((mkRat (92799) 500000))⟩,
    ⟨345, false, ((mkRat (640027) 1000000))⟩,
    ⟨468, true, ((mkRat (94651) 1000000))⟩,
    ⟨78, true, ((mkRat (185799) 500000))⟩,
    ⟨458, true, ((mkRat (280651) 1000000))⟩,
    ⟨489, true, ((mkRat (184747) 1000000))⟩,
    ⟨589, true, ((mkRat (153931) 1000000))⟩,
    ⟨479, true, ((mkRat (85779) 500000))⟩,
    ⟨347, true, ((mkRat (178779) 500000))⟩,
    ⟨348, true, ((mkRat (370747) 1000000))⟩,
    ⟨358, true, ((mkRat (351961) 1000000))⟩,
    ⟨468, true, ((mkRat (23663) 250000))⟩]
theorem bittt_node_rpmpmmpmpmmmStage1Records_eq : bittt_node_rpmpmmpmpmmmStage1Records = bittt_node_rpmpmmpmpmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmmStage1Area0_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area1_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area2_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area3_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area4_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area5_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area6_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area7_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area8_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area9_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area10_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area11_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area12_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area13_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area14_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area15_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area16_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area17_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area18_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area19_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area20_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area21_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area22_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area23_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area24_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area25_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area26_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area27_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records (324,7) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Area_checked :
    bittt_node_rpmpmmpmpmmmStage1.area.check .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 7)] bittt_node_rpmpmmpmpmmmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmStage1Area0_checked, bittt_node_rpmpmmpmpmmmStage1Area1_checked, bittt_node_rpmpmmpmpmmmStage1Area2_checked, bittt_node_rpmpmmpmpmmmStage1Area3_checked, bittt_node_rpmpmmpmpmmmStage1Area4_checked, bittt_node_rpmpmmpmpmmmStage1Area5_checked, bittt_node_rpmpmmpmpmmmStage1Area6_checked, bittt_node_rpmpmmpmpmmmStage1Area7_checked, bittt_node_rpmpmmpmpmmmStage1Area8_checked, bittt_node_rpmpmmpmpmmmStage1Area9_checked, bittt_node_rpmpmmpmpmmmStage1Area10_checked, bittt_node_rpmpmmpmpmmmStage1Area11_checked, bittt_node_rpmpmmpmpmmmStage1Area12_checked, bittt_node_rpmpmmpmpmmmStage1Area13_checked, bittt_node_rpmpmmpmpmmmStage1Area14_checked, bittt_node_rpmpmmpmpmmmStage1Area15_checked, bittt_node_rpmpmmpmpmmmStage1Area16_checked, bittt_node_rpmpmmpmpmmmStage1Area17_checked, bittt_node_rpmpmmpmpmmmStage1Area18_checked, bittt_node_rpmpmmpmpmmmStage1Area19_checked, bittt_node_rpmpmmpmpmmmStage1Area20_checked, bittt_node_rpmpmmpmpmmmStage1Area21_checked, bittt_node_rpmpmmpmpmmmStage1Area22_checked, bittt_node_rpmpmmpmpmmmStage1Area23_checked, bittt_node_rpmpmmpmpmmmStage1Area24_checked, bittt_node_rpmpmmpmpmmmStage1Area25_checked, bittt_node_rpmpmmpmpmmmStage1Area26_checked, bittt_node_rpmpmmpmpmmmStage1Area27_checked]

theorem bittt_node_rpmpmmpmpmmmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmStage1.coordinate.factors (8,7)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Factors_checked : bittt_node_rpmpmmpmpmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmStage1Factors0_checked, bittt_node_rpmpmmpmpmmmStage1Factors1_checked]

def bittt_node_rpmpmmpmpmmmStage1CutData1 : List Cut := (bittt_node_rpmpmmpmpmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmmmStage1CutBox1 : Box := [((mkRat (170583) 500000), 1), ((mkRat (170583) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (46143) 250000), (mkRat (601341) 1000000)), ((mkRat (91371) 500000), (mkRat (128873) 200000)), ((mkRat (217451) 1000000), (mkRat (306081) 500000)), ((mkRat (198773) 500000), (mkRat (903633) 1000000)), ((mkRat (7393) 10000), 1), ((mkRat (24361) 50000), (mkRat (11027) 12500)), ((mkRat (501761) 1000000), (mkRat (441077) 500000)), ((mkRat (370301) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (91137) 125000))]
theorem bittt_node_rpmpmmpmpmmmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1CutData1 = some bittt_node_rpmpmmpmpmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage1CutData2 : List Cut := (bittt_node_rpmpmmpmpmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmmmStage1CutBox2 : Box := [((mkRat (170583) 500000), 1), ((mkRat (170583) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (36957) 200000), (mkRat (601341) 1000000)), ((mkRat (182927) 1000000), (mkRat (128873) 200000)), ((mkRat (43539) 200000), (mkRat (306081) 500000)), ((mkRat (198773) 500000), (mkRat (180543) 200000)), ((mkRat (7393) 10000), 1), ((mkRat (24361) 50000), (mkRat (11027) 12500)), ((mkRat (501761) 1000000), (mkRat (441077) 500000)), ((mkRat (370301) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (364491) 500000))]
theorem bittt_node_rpmpmmpmpmmmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage1CutBox1 bittt_node_rpmpmmpmpmmmStage1CutData2 = some bittt_node_rpmpmmpmpmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage1CutData3 : List Cut := (bittt_node_rpmpmmpmpmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpmmmStage1CutBox3 : Box := [((mkRat (170583) 500000), 1), ((mkRat (170583) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (36957) 200000), (mkRat (600267) 1000000)), ((mkRat (182927) 1000000), (mkRat (128873) 200000)), ((mkRat (43539) 200000), (mkRat (76461) 125000)), ((mkRat (397739) 1000000), (mkRat (180543) 200000)), ((mkRat (739311) 1000000), 1), ((mkRat (24361) 50000), (mkRat (11027) 12500)), ((mkRat (501761) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (364491) 500000))]
theorem bittt_node_rpmpmmpmpmmmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage1CutBox2 bittt_node_rpmpmmpmpmmmStage1CutData3 = some bittt_node_rpmpmmpmpmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage1CutData4 : List Cut := (bittt_node_rpmpmmpmpmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpmmmStage1CutBox4 : Box := [((mkRat (170583) 500000), 1), ((mkRat (170583) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (184837) 1000000), (mkRat (600253) 1000000)), ((mkRat (18303) 100000), (mkRat (128873) 200000)), ((mkRat (108883) 500000), (mkRat (76461) 125000)), ((mkRat (397739) 1000000), (mkRat (902559) 1000000)), ((mkRat (739311) 1000000), 1), ((mkRat (24361) 50000), (mkRat (11027) 12500)), ((mkRat (501761) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (364491) 500000))]
theorem bittt_node_rpmpmmpmpmmmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage1CutBox3 bittt_node_rpmpmmpmpmmmStage1CutData4 = some bittt_node_rpmpmmpmpmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage1CutData5 : List Cut := (bittt_node_rpmpmmpmpmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmpmmmStage1CutBox5 : Box := [((mkRat (170583) 500000), 1), ((mkRat (170583) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (184837) 1000000), (mkRat (600253) 1000000)), ((mkRat (11441) 62500), (mkRat (128873) 200000)), ((mkRat (217793) 1000000), (mkRat (611663) 1000000)), ((mkRat (397773) 1000000), (mkRat (902521) 1000000)), ((mkRat (739311) 1000000), 1), ((mkRat (24361) 50000), (mkRat (11027) 12500)), ((mkRat (501761) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (364491) 500000))]
theorem bittt_node_rpmpmmpmpmmmStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage1CutBox4 bittt_node_rpmpmmpmpmmmStage1CutData5 = some bittt_node_rpmpmmpmpmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmStage1CutData6 : List Cut := (bittt_node_rpmpmmpmpmmmStage1.coordinate.updates.drop 25).take 2
def bittt_node_rpmpmmpmpmmmStage1CutBox6 : Box := [((mkRat (170583) 500000), 1), ((mkRat (170583) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (600253) 1000000)), ((mkRat (11441) 62500), (mkRat (128873) 200000)), ((mkRat (217793) 1000000), (mkRat (611663) 1000000)), ((mkRat (397787) 1000000), (mkRat (902521) 1000000)), ((mkRat (739311) 1000000), 1), ((mkRat (24361) 50000), (mkRat (11027) 12500)), ((mkRat (501761) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (364491) 500000))]
theorem bittt_node_rpmpmmpmpmmmStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage1CutBox5 bittt_node_rpmpmmpmpmmmStage1CutData6 = some bittt_node_rpmpmmpmpmmmStage1CutBox6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1.coordinate.updates = some bittt_node_rpmpmmpmpmmmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmmmStage1CutData1 ++ (bittt_node_rpmpmmpmpmmmStage1CutData2 ++ (bittt_node_rpmpmmpmpmmmStage1CutData3 ++ (bittt_node_rpmpmmpmpmmmStage1CutData4 ++ (bittt_node_rpmpmmpmpmmmStage1CutData5 ++ (bittt_node_rpmpmmpmpmmmStage1CutData6)))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmmmStage1CutBox6 = bittt_node_rpmpmmpmpmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage1Input updates = some bittt_node_rpmpmmpmpmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmStage1Cut5_checked (bittt_node_rpmpmmpmpmmmStage1Cut6_checked)))))))

theorem bittt_node_rpmpmmpmpmmmStage1Coordinate_checked :
    bittt_node_rpmpmmpmpmmmStage1.coordinate.check .bittt bittt_node_rpmpmmpmpmmmStage1Input bittt_node_rpmpmmpmpmmmStage1Facts5 bittt_node_rpmpmmpmpmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmmmStage1Factors_checked bittt_node_rpmpmmpmpmmmStage1Cuts_checked

theorem bittt_node_rpmpmmpmpmmmStage1_checked : bittt_node_rpmpmmpmpmmmStage1.check .bittt bittt_node_rpmpmmpmpmmmStage1Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmmmStage1Signs_checked bittt_node_rpmpmmpmpmmmStage1Area_checked (bittt_node_rpmpmmpmpmmmStage1Records_eq ▸ bittt_node_rpmpmmpmpmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
