module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmpppp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmppppStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (1869903593) 22675000000)),
    .box (0, 3, 9) true ((mkRat (-9372850931) 22675000000)),
    .box (0, 4, 6) false ((mkRat (-7875590493) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (3, 5, 8) false ((mkRat (17901545357) 250000000000)),
    .box (4, 5, 7) true ((mkRat (14378954723) 500000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(6, 8, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 2, ((2, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (16394660897) 25000000000)),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 7, 8, 9⟩ ((6, 7, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 6) false .box, ((mkRat (226501) 250000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (813307729) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (480055499) 500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (190730597) 200000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (813902323) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (78624856353) 100000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (72597751339) 100000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (637965273557) 907000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (16394660897) 25000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (12985923647) 20000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (1407116107) 6250000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [56, 41, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (581653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 14, 8, 12, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (31161) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [9, 13, 10, 12, 58], ⟨areaIndex (0, 4, 5), true, ((mkRat (115089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 66, 32, 5, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (127287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 5, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (29773) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [31, 9, 41, 5, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (9953) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 19, 41, 8, 65], ⟨areaIndex (3, 7, 9), true, ((mkRat (38893) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [27, 15, 32, 9, 28, 12, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (60947) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [33, 20, 71, 13, 34, 18, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (123169) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [38, 20, 41, 16, 39, 18, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (95639) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [12, 30, 18, 27, 13, 29, 52], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [7, 41, 20, 29, 8, 40, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (32513) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [35, 68, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (313287) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [72, 67, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (329983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [41, 56, 70], ⟨areaIndex (0, 7, 9), false, ((mkRat (661593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [42, 70, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (19253) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [12, 13, 75], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 73], ⟨areaIndex (0, 7, 9), true, ((mkRat (309169) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 32, 72], ⟨areaIndex (3, 4, 5), true, ((mkRat (153947) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 71, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (85393) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 76, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (69713) 200000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [41, 39, 74], ⟨areaIndex (4, 6, 7), true, ((mkRat (281639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [49, 24, 11, 1, 70, 23, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (51943) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [52, 28, 78, 68, 47, 48], ⟨areaIndex (0, 1, 6), false, ((mkRat (829461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [52, 28, 78, 68, 7, 85], ⟨areaIndex (3, 6, 8), true, ((mkRat (109859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [55, 34, 14, 66, 0, 69, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (9909) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [55, 34, 14, 66, 81, 37, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [55, 36, 17, 68, 81, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (117407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [56, 41, 82, 70, 50, 51], ⟨areaIndex (0, 2, 9), false, ((mkRat (219471) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 41, 82, 70, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (137871) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [58, 91, 13, 12, 54, 37], ⟨areaIndex (3, 5, 8), false, ((mkRat (721981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [58, 91, 13, 12, 56, 40], ⟨areaIndex (4, 5, 7), false, ((mkRat (717051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [79, 73, 14, 12, 77, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (70797) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [79, 73, 14, 12, 52, 84, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (162889) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [98, 72, 32, 28, 5, 97], ⟨areaIndex (0, 3, 6), true, ((mkRat (13983) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [61, 41, 71, 31, 52, 53], ⟨areaIndex (0, 3, 9), false, ((mkRat (209853) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 43, 35, 32, 76, 45, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (20573) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 44, 89, 32, 61, 96, 40], ⟨areaIndex (4, 6, 7), false, ((mkRat (306271) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 45, 42, 87, 86, 43, 92], ⟨areaIndex (6, 7, 9), true, ((mkRat (30981) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [102, 103, 41, 39, 56, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (324977) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [52, 28, 99], ⟨areaIndex (0, 4, 6), false, ((mkRat (758521) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 99, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (32583) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [12, 13, 91], ⟨areaIndex (0, 7, 8), true, ((mkRat (352221) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [42, 87, 45], ⟨areaIndex (4, 5, 8), true, ((mkRat (144943) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [41, 39, 103], ⟨areaIndex (4, 6, 7), true, ((mkRat (77481) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 39, 101], ⟨areaIndex (4, 6, 8), true, ((mkRat (57773) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 13, 97, 80, 54], ⟨areaIndex (0, 4, 5), true, ((mkRat (34491) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [106, 14, 8, 12, 104], ⟨areaIndex (0, 3, 5), true, ((mkRat (36481) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 5, 84, 3, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (16861) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 112, 32, 5, 98], ⟨areaIndex (0, 3, 6), true, ((mkRat (4389) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [85, 114, 28, 7, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (114487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 5, 94], ⟨areaIndex (1, 3, 4), true, ((mkRat (157009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 82, 41, 8, 94], ⟨areaIndex (3, 7, 9), true, ((mkRat (16917) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [83, 15, 32, 9, 28, 12, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (62599) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [118, 107, 110, 12, 108, 15, 56], ⟨areaIndex (5, 6, 8), true, ((mkRat (2567) 25000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [33, 20, 117, 13, 34, 107, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (145763) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 4 6 7), [109, 1, 15, 90, 9, 24, 105], ⟨areaIndex (1, 5, 7), true, ((mkRat (135237) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [12, 85, 107, 83, 13, 84, 52], ⟨areaIndex (5, 7, 8), true, ((mkRat (34827) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [7, 41, 20, 84, 8, 40, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (168667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [121, 1, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (321237) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 52, 114], ⟨areaIndex (0, 4, 6), false, ((mkRat (757903) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [54, 112, 13], ⟨areaIndex (3, 5, 8), false, ((mkRat (721187) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [35, 114, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (20403) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [118, 111, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (178081) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [12, 13, 122], ⟨areaIndex (0, 7, 8), true, ((mkRat (72027) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 120], ⟨areaIndex (0, 7, 9), true, ((mkRat (331763) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 32, 118], ⟨areaIndex (3, 4, 5), true, ((mkRat (155599) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 117, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (35517) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 123, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (354667) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [32, 115, 119], ⟨areaIndex (3, 5, 8), true, ((mkRat (310167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [88, 24, 11, 1, 70, 23, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (104891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [52, 28, 128, 114, 47, 48], ⟨areaIndex (0, 1, 6), false, ((mkRat (102691) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [52, 28, 128, 114, 7, 133], ⟨areaIndex (3, 6, 8), true, ((mkRat (115351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [54, 134, 13, 112, 5, 80], ⟨areaIndex (0, 4, 5), true, ((mkRat (139701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [100, 34, 14, 112, 0, 116, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (100091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [100, 34, 14, 112, 129, 37, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (181789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [100, 36, 17, 114, 129, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (30649) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [125, 118, 11, 138, 3, 113, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (98139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 41, 130, 70, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (52889) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [104, 120, 14, 12, 127, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (36503) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [104, 120, 14, 12, 52, 132, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (25741) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [104, 120, 14, 12, 56, 64], ⟨areaIndex (4, 5, 7), false, ((mkRat (712957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [145, 118, 32, 28, 5, 144], ⟨areaIndex (0, 3, 6), true, ((mkRat (71107) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 43, 35, 32, 123, 45, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (10373) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [126, 119, 137, 32, 61, 146, 40], ⟨areaIndex (4, 6, 7), false, ((mkRat (24441) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 45, 42, 135, 109, 43, 141], ⟨areaIndex (6, 7, 9), true, ((mkRat (128851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [149, 150, 41, 39, 0, 2, 124], ⟨areaIndex (0, 1, 9), true, ((mkRat (9753) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [149, 150, 41, 39, 56, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (1623) 2500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 147, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (164107) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [12, 13, 140], ⟨areaIndex (0, 7, 8), true, ((mkRat (367789) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [42, 135, 45], ⟨areaIndex (4, 5, 8), true, ((mkRat (290891) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [41, 39, 150], ⟨areaIndex (4, 6, 7), true, ((mkRat (314851) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 39, 148], ⟨areaIndex (4, 6, 8), true, ((mkRat (28973) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 13, 144, 80, 54], ⟨areaIndex (0, 4, 5), true, ((mkRat (17467) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [153, 14, 8, 12, 152], ⟨areaIndex (0, 3, 5), true, ((mkRat (29287) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 5, 132, 3, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (68221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 159, 32, 5, 145], ⟨areaIndex (0, 3, 6), true, ((mkRat (5691) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [133, 161, 28, 7, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (23201) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 5, 143], ⟨areaIndex (1, 3, 4), true, ((mkRat (163717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 130, 41, 8, 143], ⟨areaIndex (3, 7, 9), true, ((mkRat (18037) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [131, 15, 32, 9, 28, 12, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (15697) 125000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [165, 154, 157, 12, 155, 15, 56], ⟨areaIndex (5, 6, 8), true, ((mkRat (26263) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [33, 20, 164, 13, 34, 154, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (37843) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [21, 14, 142, 151, 22, 8, 93], ⟨areaIndex (1, 3, 5), true, ((mkRat (6301) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [132, 1, 9, 168, 153, 139, 52], ⟨areaIndex (1, 5, 7), true, ((mkRat (137033) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [12, 133, 154, 131, 13, 132, 52], ⟨areaIndex (5, 7, 8), true, ((mkRat (45511) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [7, 41, 20, 132, 8, 40, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (169993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [169, 1, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (323033) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 52, 161], ⟨areaIndex (0, 4, 6), false, ((mkRat (189019) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [54, 159, 13], ⟨areaIndex (3, 5, 8), false, ((mkRat (180169) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [35, 161, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (13131) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [165, 158, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (44789) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [12, 13, 170], ⟨areaIndex (0, 7, 8), true, ((mkRat (92011) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 167], ⟨areaIndex (0, 7, 9), true, ((mkRat (84343) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 32, 165], ⟨areaIndex (3, 4, 5), true, ((mkRat (38947) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 164, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (36637) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 171, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (355993) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [32, 162, 166], ⟨areaIndex (3, 5, 8), true, ((mkRat (314057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [136, 24, 11, 1, 70, 23, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (52503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [52, 28, 176, 161, 47, 48], ⟨areaIndex (0, 1, 6), false, ((mkRat (820427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [52, 28, 176, 161, 7, 181], ⟨areaIndex (3, 6, 8), true, ((mkRat (23239) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [54, 182, 13, 159, 5, 80], ⟨areaIndex (0, 4, 5), true, ((mkRat (69953) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [100, 34, 14, 159, 0, 163, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (50417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [100, 34, 14, 159, 177, 37, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (184417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [100, 36, 17, 161, 177, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (7717) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [173, 165, 11, 186, 3, 160, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (98343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 41, 178, 70, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (523281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [152, 167, 14, 12, 175, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (36611) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [152, 167, 14, 12, 52, 180, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (641517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [152, 167, 14, 12, 56, 64], ⟨areaIndex (4, 5, 7), false, ((mkRat (356339) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [193, 165, 32, 28, 5, 192], ⟨areaIndex (0, 3, 6), true, ((mkRat (71361) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [193, 165, 32, 28, 180, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (46779) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 43, 196, 32, 171, 45, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (51959) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [174, 166, 185, 32, 61, 194, 40], ⟨areaIndex (4, 6, 7), false, ((mkRat (610903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 45, 42, 183, 156, 43, 189], ⟨areaIndex (6, 7, 9), true, ((mkRat (16213) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [198, 199, 41, 39, 0, 2, 172], ⟨areaIndex (0, 1, 9), true, ((mkRat (78167) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [198, 199, 41, 39, 56, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (32457) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [196, 195, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (1029) 3125))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [12, 13, 188], ⟨areaIndex (0, 7, 8), true, ((mkRat (370417) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 196, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (139779) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [42, 183, 45], ⟨areaIndex (4, 5, 8), true, ((mkRat (145503) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [41, 39, 199], ⟨areaIndex (4, 6, 7), true, ((mkRat (39463) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 39, 197], ⟨areaIndex (4, 6, 8), true, ((mkRat (144959) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 13, 192, 80, 54], ⟨areaIndex (0, 4, 5), true, ((mkRat (139909) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [202, 14, 8, 12, 201], ⟨areaIndex (0, 3, 5), true, ((mkRat (146601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 5, 180, 3, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (137723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 209, 32, 5, 193], ⟨areaIndex (0, 3, 6), true, ((mkRat (17843) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [181, 211, 28, 7, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (29091) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [180, 32, 28, 204, 193], ⟨areaIndex (3, 6, 7), true, ((mkRat (93639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 5, 191], ⟨areaIndex (1, 3, 4), true, ((mkRat (165471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 178, 41, 8, 191], ⟨areaIndex (3, 7, 9), true, ((mkRat (1833) 10000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [179, 15, 32, 9, 28, 12, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (125619) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [216, 203, 207, 12, 205, 15, 56], ⟨areaIndex (5, 6, 8), true, ((mkRat (26361) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [204, 20, 215, 13, 34, 203, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (76237) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [21, 14, 190, 200, 22, 8, 93], ⟨areaIndex (1, 3, 5), true, ((mkRat (20177) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [180, 1, 9, 219, 202, 187, 52], ⟨areaIndex (1, 5, 7), true, ((mkRat (69243) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [7, 41, 20, 180, 8, 40, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (34217) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [220, 1, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (162243) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 52, 211], ⟨areaIndex (0, 4, 6), false, ((mkRat (755607) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [54, 209, 13], ⟨areaIndex (3, 5, 8), false, ((mkRat (72051) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [213, 211, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (329383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [216, 208, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (5602) 15625))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 218], ⟨areaIndex (0, 7, 9), true, ((mkRat (169237) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 32, 216], ⟨areaIndex (3, 4, 5), true, ((mkRat (311619) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 215, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (3693) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 221, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (71417) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 213, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (279639) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [32, 212, 217], ⟨areaIndex (3, 5, 8), true, ((mkRat (39351) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [184, 24, 11, 1, 70, 23, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (52511) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [52, 28, 226, 211, 47, 48], ⟨areaIndex (0, 1, 6), false, ((mkRat (51259) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [52, 28, 226, 211, 7, 230], ⟨areaIndex (3, 6, 8), true, ((mkRat (116521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [54, 232, 13, 209, 5, 80], ⟨areaIndex (0, 4, 5), true, ((mkRat (34993) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [100, 34, 14, 209, 0, 214, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (101029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [100, 34, 14, 209, 203, 37, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (92603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [100, 36, 17, 211, 203, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (24747) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [223, 216, 11, 236, 3, 210, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (12313) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 41, 227, 70, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (522179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [201, 218, 14, 12, 225, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (18327) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [201, 218, 14, 12, 52, 229, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (128213) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [201, 218, 14, 12, 56, 64], ⟨areaIndex (4, 5, 7), false, ((mkRat (142531) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [243, 216, 32, 28, 5, 242], ⟨areaIndex (0, 3, 6), true, ((mkRat (142847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [243, 216, 32, 28, 229, 231], ⟨areaIndex (3, 6, 7), true, ((mkRat (47071) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 43, 246, 32, 221, 45, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (104073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [224, 217, 235, 32, 61, 244, 40], ⟨areaIndex (4, 6, 7), false, ((mkRat (610873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 45, 42, 233, 206, 43, 239], ⟨areaIndex (6, 7, 9), true, ((mkRat (129869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [248, 249, 41, 39, 0, 2, 222], ⟨areaIndex (0, 1, 9), true, ((mkRat (78279) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [248, 249, 41, 39, 56, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (5193) 8000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [246, 245, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (329989) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [12, 13, 238], ⟨areaIndex (0, 7, 8), true, ((mkRat (185603) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 246, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (140071) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [42, 233, 45], ⟨areaIndex (4, 5, 8), true, ((mkRat (145511) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [41, 39, 249], ⟨areaIndex (4, 6, 7), true, ((mkRat (315869) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 39, 247], ⟨areaIndex (4, 6, 8), true, ((mkRat (290073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 13, 242, 80, 54], ⟨areaIndex (0, 4, 5), true, ((mkRat (69989) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [252, 14, 8, 12, 251], ⟨areaIndex (0, 3, 5), true, ((mkRat (73353) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 5, 229, 3, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (69029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 259, 32, 5, 243], ⟨areaIndex (0, 3, 6), true, ((mkRat (7143) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [230, 261, 28, 7, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (116563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [229, 32, 28, 254, 243], ⟨areaIndex (3, 6, 7), true, ((mkRat (18843) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 5, 241], ⟨areaIndex (1, 3, 4), true, ((mkRat (165821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 227, 41, 8, 241], ⟨areaIndex (3, 7, 9), true, ((mkRat (183883) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [228, 15, 32, 9, 28, 12, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (15703) 125000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [266, 253, 257, 12, 255, 15, 56], ⟨areaIndex (5, 6, 8), true, ((mkRat (52783) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [254, 20, 265, 13, 34, 253, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (9551) 62500))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [21, 14, 240, 250, 22, 8, 93], ⟨areaIndex (1, 3, 5), true, ((mkRat (50469) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [229, 1, 9, 269, 252, 237, 52], ⟨areaIndex (1, 5, 7), true, ((mkRat (27787) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [7, 41, 20, 229, 8, 40, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (171371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [270, 1, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (64987) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 52, 261], ⟨areaIndex (0, 4, 6), false, ((mkRat (755491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [54, 259, 13], ⟨areaIndex (3, 5, 8), false, ((mkRat (144081) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [263, 261, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (13203) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [266, 258, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (179301) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 268], ⟨areaIndex (0, 7, 9), true, ((mkRat (5294) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 32, 266], ⟨areaIndex (3, 4, 5), true, ((mkRat (38953) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 265, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (369883) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 271, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (357371) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 263, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (56043) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [32, 262, 267], ⟨areaIndex (3, 5, 8), true, ((mkRat (315129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [234, 24, 11, 1, 70, 23, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (52513) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [52, 28, 276, 261, 47, 48], ⟨areaIndex (0, 1, 6), false, ((mkRat (410037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [52, 28, 276, 261, 7, 280], ⟨areaIndex (3, 6, 8), true, ((mkRat (29151) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [54, 282, 13, 259, 5, 80], ⟨areaIndex (0, 4, 5), true, ((mkRat (70007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [100, 34, 14, 259, 0, 264, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (101067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [100, 34, 14, 259, 253, 37, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (46367) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [100, 36, 17, 261, 253, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (61911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [273, 266, 11, 286, 3, 260, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (49273) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 41, 277, 70, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (521837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [251, 268, 14, 12, 275, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (146719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [251, 268, 14, 12, 52, 279, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (640973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [251, 268, 14, 12, 56, 64], ⟨areaIndex (4, 5, 7), false, ((mkRat (14253) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [293, 266, 32, 28, 5, 292], ⟨areaIndex (0, 3, 6), true, ((mkRat (142883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [293, 266, 32, 28, 279, 281], ⟨areaIndex (3, 6, 7), true, ((mkRat (94323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 43, 296, 32, 271, 45, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (52057) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [274, 267, 285, 32, 61, 294, 40], ⟨areaIndex (4, 6, 7), false, ((mkRat (610857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 45, 42, 283, 256, 43, 289], ⟨areaIndex (6, 7, 9), true, ((mkRat (129907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [298, 299, 41, 39, 0, 2, 272], ⟨areaIndex (0, 1, 9), true, ((mkRat (39157) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [298, 299, 41, 39, 56, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (649117) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [296, 295, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (165103) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [12, 13, 288], ⟨areaIndex (0, 7, 8), true, ((mkRat (92867) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 296, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (280323) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [42, 283, 45], ⟨areaIndex (4, 5, 8), true, ((mkRat (145513) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [41, 39, 299], ⟨areaIndex (4, 6, 7), true, ((mkRat (315907) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 39, 297], ⟨areaIndex (4, 6, 8), true, ((mkRat (145057) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 13, 292, 80, 54], ⟨areaIndex (0, 4, 5), true, ((mkRat (7001) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [302, 14, 8, 12, 301], ⟨areaIndex (0, 3, 5), true, ((mkRat (146739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 5, 279, 3, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (221) 1600))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 309, 32, 5, 293], ⟨areaIndex (0, 3, 6), true, ((mkRat (28577) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [280, 311, 28, 7, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (116613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [279, 32, 28, 304, 293], ⟨areaIndex (3, 6, 7), true, ((mkRat (94339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 5, 291], ⟨areaIndex (1, 3, 4), true, ((mkRat (165929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 277, 41, 8, 291], ⟨areaIndex (3, 7, 9), true, ((mkRat (2876) 15625))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [278, 15, 32, 9, 28, 12, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (201) 1600))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [316, 303, 307, 12, 305, 15, 56], ⟨areaIndex (5, 6, 8), true, ((mkRat (52803) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [304, 20, 315, 13, 34, 303, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (152927) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [21, 14, 290, 300, 22, 8, 93], ⟨areaIndex (1, 3, 5), true, ((mkRat (50477) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [279, 1, 9, 319, 302, 287, 52], ⟨areaIndex (1, 5, 7), true, ((mkRat (34759) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [7, 41, 20, 279, 8, 40, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (42857) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [320, 1, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (81259) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 52, 311], ⟨areaIndex (0, 4, 6), false, ((mkRat (377733) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [54, 309, 13], ⟨areaIndex (3, 5, 8), false, ((mkRat (180093) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [313, 311, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (20639) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [316, 308, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (71729) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 318], ⟨areaIndex (0, 7, 9), true, ((mkRat (338927) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 315, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (23129) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 321, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (89357) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 313, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (280339) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [32, 312, 317], ⟨areaIndex (3, 5, 8), true, ((mkRat (315219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [284, 24, 11, 1, 70, 23, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (105027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [52, 28, 326, 311, 7, 329], ⟨areaIndex (3, 6, 8), true, ((mkRat (116621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [54, 331, 13, 309, 5, 80], ⟨areaIndex (0, 4, 5), true, ((mkRat (35007) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [100, 34, 14, 309, 0, 314, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (101079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [100, 34, 14, 309, 303, 37, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (37111) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [100, 36, 17, 311, 303, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (123851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [323, 316, 11, 334, 3, 310, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (19711) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 41, 327, 70, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (260863) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [301, 318, 14, 12, 325, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (73371) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [301, 318, 14, 12, 52, 328, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (640943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [301, 318, 14, 12, 56, 64], ⟨areaIndex (4, 5, 7), false, ((mkRat (712647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [341, 316, 32, 28, 5, 340], ⟨areaIndex (0, 3, 6), true, ((mkRat (142893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [341, 316, 32, 28, 328, 330], ⟨areaIndex (3, 6, 7), true, ((mkRat (23593) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 43, 344, 32, 321, 45, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (52061) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [324, 317, 333, 32, 61, 342, 40], ⟨areaIndex (4, 6, 7), false, ((mkRat (610851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 45, 42, 332, 306, 43, 337], ⟨areaIndex (6, 7, 9), true, ((mkRat (129917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [346, 347, 41, 39, 0, 2, 322], ⟨areaIndex (0, 1, 9), true, ((mkRat (39161) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [346, 347, 41, 39, 56, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (324557) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [52, 28, 343], ⟨areaIndex (0, 4, 6), false, ((mkRat (377729) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [344, 343, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (66053) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [12, 13, 336], ⟨areaIndex (0, 7, 8), true, ((mkRat (74311) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 344, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (70093) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [42, 332, 45], ⟨areaIndex (4, 5, 8), true, ((mkRat (291027) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [41, 39, 347], ⟨areaIndex (4, 6, 7), true, ((mkRat (315917) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 39, 345], ⟨areaIndex (4, 6, 8), true, ((mkRat (145061) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 13, 340, 80, 54], ⟨areaIndex (0, 4, 5), true, ((mkRat (140029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [351, 14, 8, 12, 349], ⟨areaIndex (0, 3, 5), true, ((mkRat (36687) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 5, 328, 3, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (69073) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [329, 343, 28, 7, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (7289) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [328, 32, 28, 353, 341], ⟨areaIndex (3, 6, 7), true, ((mkRat (94377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 327, 41, 8, 339], ⟨areaIndex (3, 7, 9), true, ((mkRat (184123) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [316, 352, 356, 12, 354, 15, 56], ⟨areaIndex (5, 6, 8), true, ((mkRat (52809) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [353, 20, 362, 13, 34, 352, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (152963) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [21, 14, 338, 348, 22, 8, 93], ⟨areaIndex (1, 3, 5), true, ((mkRat (100957) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [328, 1, 9, 365, 351, 335, 52], ⟨areaIndex (1, 5, 7), true, ((mkRat (27813) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [7, 41, 20, 328, 8, 40, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (34289) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [366, 1, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (65013) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [54, 358, 13], ⟨areaIndex (3, 5, 8), false, ((mkRat (720363) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [361, 343, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (33027) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [316, 357, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (179327) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 364], ⟨areaIndex (0, 7, 9), true, ((mkRat (338963) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 362, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (370123) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 367, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (71489) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 361, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (280377) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [32, 360, 363], ⟨areaIndex (3, 5, 8), true, ((mkRat (157621) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [52, 28, 371, 343, 7, 374], ⟨areaIndex (3, 6, 8), true, ((mkRat (116627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [54, 376, 13, 358, 5, 80], ⟨areaIndex (0, 4, 5), true, ((mkRat (140031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [100, 34, 14, 358, 352, 37, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (11599) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [100, 36, 17, 343, 352, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (123861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [350, 316, 11, 378, 3, 359, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (98557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 41, 372, 70, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (52169) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [349, 364, 14, 12, 370, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (146749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [349, 364, 14, 12, 52, 373, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (640933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [349, 364, 14, 12, 56, 64], ⟨areaIndex (4, 5, 7), false, ((mkRat (356323) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [384, 316, 32, 28, 5, 383], ⟨areaIndex (0, 3, 6), true, ((mkRat (8931) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [384, 316, 32, 28, 373, 375], ⟨areaIndex (3, 6, 7), true, ((mkRat (23597) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 43, 387, 32, 367, 45, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (26031) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [369, 363, 377, 32, 61, 385, 40], ⟨areaIndex (4, 6, 7), false, ((mkRat (12217) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 45, 42, 332, 355, 43, 380], ⟨areaIndex (6, 7, 9), true, ((mkRat (406) 3125))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [389, 390, 41, 39, 0, 2, 368], ⟨areaIndex (0, 1, 9), true, ((mkRat (156649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [389, 390, 41, 39, 56, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (649113) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [52, 28, 386], ⟨areaIndex (0, 4, 6), false, ((mkRat (151091) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [387, 386, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (82571) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [12, 13, 379], ⟨areaIndex (0, 7, 8), true, ((mkRat (5806) 15625))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 387, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (70097) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [41, 39, 390], ⟨areaIndex (4, 6, 7), true, ((mkRat (3949) 12500))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 39, 388], ⟨areaIndex (4, 6, 8), true, ((mkRat (72531) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [394, 14, 8, 12, 392], ⟨areaIndex (0, 3, 5), true, ((mkRat (146751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 5, 373, 3, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (17269) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [374, 386, 28, 7, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (29157) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [373, 32, 28, 396, 384], ⟨areaIndex (3, 6, 7), true, ((mkRat (94389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 372, 41, 8, 382], ⟨areaIndex (3, 7, 9), true, ((mkRat (92071) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [316, 395, 398, 12, 354, 15, 56], ⟨areaIndex (5, 6, 8), true, ((mkRat (52811) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [396, 20, 403, 13, 34, 395, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (6119) 40000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [21, 14, 381, 391, 22, 8, 93], ⟨areaIndex (1, 3, 5), true, ((mkRat (50479) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [7, 41, 20, 373, 8, 40, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (171451) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 405], ⟨areaIndex (0, 7, 9), true, ((mkRat (13559) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 403, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (185071) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 407, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (357451) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 402, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (280389) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [32, 401, 404], ⟨areaIndex (3, 5, 8), true, ((mkRat (1261) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [54, 412, 13, 399, 5, 80], ⟨areaIndex (0, 4, 5), true, ((mkRat (140033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [100, 34, 14, 399, 395, 37, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (92797) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [100, 36, 17, 386, 395, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (15483) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [393, 316, 11, 413, 3, 400, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (49279) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 41, 408, 70, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (260839) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [392, 405, 14, 12, 52, 409, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (640929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [418, 316, 32, 28, 5, 399], ⟨areaIndex (0, 3, 6), true, ((mkRat (142897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [418, 316, 32, 28, 409, 411], ⟨areaIndex (3, 6, 7), true, ((mkRat (94393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 43, 420, 32, 407, 45, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (833) 8000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 45, 42, 332, 397, 43, 415], ⟨areaIndex (6, 7, 9), true, ((mkRat (129921) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [420, 419, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (33029) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [12, 13, 414], ⟨areaIndex (0, 7, 8), true, ((mkRat (185797) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 420, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (280393) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [41, 39, 422], ⟨areaIndex (4, 6, 7), true, ((mkRat (315921) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [42, 39, 421], ⟨areaIndex (4, 6, 8), true, ((mkRat (2321) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [423, 14, 8, 12, 392], ⟨areaIndex (0, 3, 5), true, ((mkRat (2293) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 5, 417], ⟨areaIndex (1, 3, 4), true, ((mkRat (8299) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 408, 41, 8, 417], ⟨areaIndex (3, 7, 9), true, ((mkRat (184149) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [425, 20, 430, 13, 34, 424, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (152979) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [429, 4, 5, 22, 0, 416, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (102541) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [410, 4, 80, 416, 7, 432, 52], ⟨areaIndex (2, 5, 8), true, ((mkRat (143599) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [406, 428, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (34071) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [432, 4, 413], ⟨areaIndex (0, 2, 4), true, ((mkRat (167787) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [433, 4, 13], ⟨areaIndex (0, 2, 8), true, ((mkRat (329599) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 431], ⟨areaIndex (0, 7, 9), true, ((mkRat (338979) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 430, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (370149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [100, 34, 14, 428, 424, 37, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (185597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [56, 41, 437, 70, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (260837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [392, 431, 14, 12, 52, 438, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (20029) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [441, 316, 32, 28, 438, 425], ⟨areaIndex (3, 6, 7), true, ((mkRat (18879) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [12, 13, 439], ⟨areaIndex (0, 7, 8), true, ((mkRat (371597) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 442, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (56079) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 437, 41, 8, 440], ⟨areaIndex (3, 7, 9), true, ((mkRat (184151) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [316, 443, 427, 12, 354, 15, 56], ⟨areaIndex (5, 6, 8), true, ((mkRat (13203) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [444, 20, 445, 13, 34, 443, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (7649) 50000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [7, 41, 20, 438, 8, 40, 56], ⟨areaIndex (3, 8, 9), true, ((mkRat (85727) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [13, 11, 446], ⟨areaIndex (0, 6, 8), true, ((mkRat (36453) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 445, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (370151) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 448, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (178727) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [41, 332, 447], ⟨areaIndex (4, 5, 7), true, ((mkRat (351007) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 436 (0, 2, 8) true, [((mkRat (-329599) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 435 (0, 2, 4) true, [((mkRat (-167787) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 434 (0, 1, 3) false, [((mkRat (-34071) 100000), []), (1, [0])]⟩,
    ⟨.endpoint 80 (0, 4, 8) false, [((mkRat (-19253) 50000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 450 (3, 4, 7) false, [((mkRat (-1370151) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 451 (3, 4, 8) false, [((mkRat (-678727) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 444 (3, 5, 7) false, [((mkRat (-56079) 200000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 442 (3, 6, 7) false, [((mkRat (-18879) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 445 (3, 7, 9) true, [((mkRat (-184151) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 448 (3, 8, 9) true, [((mkRat (-85727) 500000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 32 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 12 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 13 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 452 (4, 5, 7) true, [((mkRat (-351007) 1000000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 426 (4, 6, 7) true, [((mkRat (-315921) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 449 (0, 6, 8) true, [((mkRat (-36453) 125000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 7 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 9 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 22 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩],
    [⟨0, 1, true, ((mkRat (329599) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (167787) 500000))⟩,
    ⟨2, 0, true, ((mkRat (34071) 100000))⟩,
    ⟨3, 10, true, ((mkRat (453311) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (31319) 62500))⟩,
    ⟨5, 10, true, ((mkRat (97421) 200000))⟩,
    ⟨6, 4, false, ((mkRat (161173) 250000))⟩,
    ⟨7, 6, false, ((mkRat (904981) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (15333) 20000))⟩,
    ⟨9, 12, false, ((mkRat (182273) 250000))⟩,
    ⟨10, 7, true, ((mkRat (13409) 62500))⟩,
    ⟨11, 5, true, ((mkRat (17769) 100000))⟩,
    ⟨12, 4, true, ((mkRat (179553) 1000000))⟩,
    ⟨13, 5, false, ((mkRat (601757) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (306391) 500000))⟩,
    ⟨15, 6, true, ((mkRat (396129) 1000000))⟩,
    ⟨16, 11, true, ((mkRat (7393) 10000))⟩,
    ⟨17, 8, true, ((mkRat (370301) 500000))⟩,
    ⟨7, 6, false, ((mkRat (113103) 125000))⟩,
    ⟨10, 7, true, ((mkRat (216177) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (91487) 500000))⟩,
    ⟨12, 4, true, ((mkRat (182127) 1000000))⟩,
    ⟨13, 5, false, ((mkRat (601423) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (612303) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (99231) 250000))⟩,
    ⟨18, 1, true, ((mkRat (168371) 500000))⟩,
    ⟨7, 6, false, ((mkRat (903941) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (217277) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (23033) 125000))⟩,
    ⟨12, 4, true, ((mkRat (36551) 200000))⟩,
    ⟨13, 5, false, ((mkRat (601341) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (3061) 5000))⟩,
    ⟨15, 6, true, ((mkRat (19873) 50000))⟩],
    [((mkRat (34071) 100000), 1), ((mkRat (168371) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (36551) 200000), (mkRat (161173) 250000)), ((mkRat (23033) 125000), (mkRat (601341) 1000000)), ((mkRat (19873) 50000), (mkRat (903941) 1000000)), ((mkRat (217277) 1000000), (mkRat (3061) 5000)), ((mkRat (370301) 500000), 1), ((mkRat (31319) 62500), (mkRat (11027) 12500)), ((mkRat (97421) 200000), (mkRat (441077) 500000)), ((mkRat (7393) 10000), 1), ((mkRat (156691) 500000), (mkRat (182273) 250000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmppppStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (4261409577) 56687500000)),
    .box (0, 3, 9) true ((mkRat (-24360996523) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-85653543) 566875000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (1, 6, 8) true ((mkRat (4053620403) 50000000000)),
    .box (3, 5, 8) false ((mkRat (6217999359) 200000000000)),
    .box (4, 5, 7) true ((mkRat (8532283157) 500000000000)),
    .box (5, 7, 9) true ((mkRat (42737185931) 500000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(5, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 8, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 2, ((2, 7, 9), true)⟩ 0 2 true,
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
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 6) false .box, ((mkRat (903941) 1000000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (406642007) 500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (190939847) 200000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (59587333) 62500000))),
    (.cap (0, 4, 8) false .box, ((mkRat (8133991) 10000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (9448871701) 12500000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (22659875821) 31250000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (622840328949) 907000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (3224685321) 5000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (40233832959) 62500000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [55, 40, 18], ⟨areaIndex (0, 4, 9), false, ((mkRat (290699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [5, 13, 7, 11, 58], ⟨areaIndex (0, 3, 5), true, ((mkRat (15599) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [8, 12, 9, 11, 57], ⟨areaIndex (0, 4, 5), true, ((mkRat (29927) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [27, 64, 31, 4, 59], ⟨areaIndex (0, 3, 6), true, ((mkRat (65199) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 0, 22, 4, 63], ⟨areaIndex (1, 3, 4), true, ((mkRat (148931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [30, 8, 40, 4, 60], ⟨areaIndex (0, 4, 9), true, ((mkRat (9953) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 18, 40, 7, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (3891) 25000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [26, 14, 31, 8, 27, 11, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (60949) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [32, 19, 69, 12, 33, 17, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (61937) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [37, 19, 40, 15, 38, 17, 56], ⟨areaIndex (6, 7, 9), true, ((mkRat (47849) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 29, 17, 26, 12, 28, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 28, 7, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (162609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [34, 66, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (158199) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [70, 65, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (167303) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 55, 68], ⟨areaIndex (0, 7, 9), false, ((mkRat (330669) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [41, 68, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (19253) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 73], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 71], ⟨areaIndex (0, 7, 9), true, ((mkRat (154937) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 31, 70], ⟨areaIndex (3, 4, 5), true, ((mkRat (153949) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 69, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (8541) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 74, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (348609) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 72], ⟨areaIndex (4, 6, 7), true, ((mkRat (140849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [48, 23, 10, 1, 68, 22, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (103911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [51, 27, 76, 66, 46, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (413793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [51, 27, 76, 66, 6, 83], ⟨areaIndex (3, 6, 8), true, ((mkRat (110959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [54, 33, 13, 64, 0, 67, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (99097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [54, 33, 13, 64, 79, 36, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [54, 35, 16, 66, 79, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (117407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [55, 40, 80, 68, 49, 50], ⟨areaIndex (0, 2, 9), false, ((mkRat (877851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 80, 68, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (137631) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [57, 89, 12, 11, 53, 36], ⟨areaIndex (3, 5, 8), false, ((mkRat (88543) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [57, 89, 12, 11, 55, 39], ⟨areaIndex (4, 5, 7), false, ((mkRat (353681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [77, 71, 13, 11, 75, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (71043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [77, 71, 13, 11, 51, 82, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (130283) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [96, 70, 31, 27, 4, 95], ⟨areaIndex (0, 3, 6), true, ((mkRat (139931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [60, 40, 69, 30, 51, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (839409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [61, 42, 34, 31, 74, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (103037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [93, 43, 87, 31, 60, 94, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (608267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [62, 44, 41, 85, 82, 32, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (155791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [62, 44, 41, 85, 84, 42, 90], ⟨areaIndex (6, 7, 9), true, ((mkRat (621) 5000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [100, 102, 40, 38, 55, 14], ⟨areaIndex (0, 7, 9), false, ((mkRat (323821) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [51, 27, 97], ⟨areaIndex (0, 4, 6), false, ((mkRat (37921) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [34, 97, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (325931) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 89], ⟨areaIndex (0, 7, 8), true, ((mkRat (352221) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [30, 101, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (341791) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 85, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (289911) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 102], ⟨areaIndex (4, 6, 7), true, ((mkRat (1551) 5000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 38, 99], ⟨areaIndex (4, 6, 8), true, ((mkRat (289037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 12, 95, 78, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (27789) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [105, 13, 7, 11, 103], ⟨areaIndex (0, 3, 5), true, ((mkRat (146459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 4, 107, 3, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (134917) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [27, 112, 31, 4, 96], ⟨areaIndex (0, 3, 6), true, ((mkRat (28111) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [83, 114, 27, 6, 51], ⟨areaIndex (3, 6, 8), true, ((mkRat (114531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 0, 22, 4, 92], ⟨areaIndex (1, 3, 4), true, ((mkRat (157283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 80, 40, 7, 92], ⟨areaIndex (3, 7, 9), true, ((mkRat (10599) 62500))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [81, 14, 31, 8, 27, 11, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (62601) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [118, 106, 110, 11, 108, 14, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (12841) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [32, 19, 117, 12, 33, 106, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (14663) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 4 6 7), [109, 1, 14, 88, 8, 23, 104], ⟨areaIndex (1, 5, 7), true, ((mkRat (135289) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 83, 106, 81, 12, 107, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (174161) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 107, 7, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (84367) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [121, 1, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (321289) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 51, 114], ⟨areaIndex (0, 4, 6), false, ((mkRat (189449) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [34, 114, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (65311) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [118, 111, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (357147) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 122], ⟨areaIndex (0, 7, 8), true, ((mkRat (360161) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 120], ⟨areaIndex (0, 7, 9), true, ((mkRat (33263) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 31, 118], ⟨areaIndex (3, 4, 5), true, ((mkRat (155601) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 117, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (5556) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 123, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (177367) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [31, 115, 119], ⟨areaIndex (3, 5, 8), true, ((mkRat (310259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [86, 23, 10, 1, 68, 22, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (52459) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [51, 27, 127, 114, 46, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (102683) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [51, 27, 127, 114, 6, 132], ⟨areaIndex (3, 6, 8), true, ((mkRat (115399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [53, 133, 12, 112, 4, 78], ⟨areaIndex (0, 4, 5), true, ((mkRat (140709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [98, 33, 13, 112, 0, 116, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (50061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [98, 33, 13, 112, 128, 36, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (90899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [98, 35, 16, 114, 128, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (122599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [125, 118, 10, 137, 3, 113, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (3067) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 129, 68, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (65971) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [103, 120, 13, 11, 126, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (146549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [103, 120, 13, 11, 51, 131, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (40139) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [144, 118, 31, 27, 4, 143], ⟨areaIndex (0, 3, 6), true, ((mkRat (7129) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [61, 42, 34, 31, 123, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (1299) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [93, 119, 136, 31, 60, 94, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (304107) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [62, 44, 41, 134, 109, 42, 140], ⟨areaIndex (6, 7, 9), true, ((mkRat (64601) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [147, 148, 40, 38, 0, 2, 124], ⟨areaIndex (0, 1, 9), true, ((mkRat (156347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [147, 148, 40, 38, 55, 14], ⟨areaIndex (0, 7, 9), false, ((mkRat (10119) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [34, 145, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (16429) 50000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 139], ⟨areaIndex (0, 7, 8), true, ((mkRat (183899) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 134, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (145459) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 148], ⟨areaIndex (4, 6, 7), true, ((mkRat (157601) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 38, 146], ⟨areaIndex (4, 6, 8), true, ((mkRat (906) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 12, 143, 78, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (28149) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [151, 13, 7, 11, 150], ⟨areaIndex (0, 3, 5), true, ((mkRat (73423) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 4, 131, 3, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (68247) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [27, 157, 31, 4, 144], ⟨areaIndex (0, 3, 6), true, ((mkRat (142623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [132, 159, 27, 6, 51], ⟨areaIndex (3, 6, 8), true, ((mkRat (116139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 0, 22, 4, 142], ⟨areaIndex (1, 3, 4), true, ((mkRat (32813) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 129, 40, 7, 142], ⟨areaIndex (3, 7, 9), true, ((mkRat (90453) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [130, 14, 31, 8, 27, 11, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (6279) 50000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [163, 152, 155, 11, 153, 14, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (6569) 62500))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [32, 19, 162, 12, 33, 152, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (30457) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 13, 141, 149, 21, 7, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (50427) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [131, 1, 8, 166, 151, 138, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (68573) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 132, 152, 130, 12, 131, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (182093) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 131, 7, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (170079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [167, 1, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (161573) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 51, 159], ⟨areaIndex (0, 4, 6), false, ((mkRat (47233) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [34, 159, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (328623) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [163, 156, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (14373) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 168], ⟨areaIndex (0, 7, 8), true, ((mkRat (368093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 165], ⟨areaIndex (0, 7, 9), true, ((mkRat (67657) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 31, 163], ⟨areaIndex (3, 4, 5), true, ((mkRat (15579) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 162, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (183453) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 169, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (356079) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [31, 160, 164], ⟨areaIndex (3, 5, 8), true, ((mkRat (314243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [135, 23, 10, 1, 68, 22, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (105007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [51, 27, 173, 159, 46, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (820217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [51, 27, 173, 159, 6, 178], ⟨areaIndex (3, 6, 8), true, ((mkRat (116333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [53, 179, 12, 157, 4, 78], ⟨areaIndex (0, 4, 5), true, ((mkRat (28173) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [98, 33, 13, 157, 0, 161, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (100873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [98, 33, 13, 157, 174, 36, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (92217) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [98, 35, 16, 159, 174, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (61739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [171, 163, 10, 183, 3, 158, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (6147) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 175, 68, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (522113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [150, 165, 13, 11, 172, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (36713) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [150, 165, 13, 11, 51, 177, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (80073) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [190, 163, 31, 27, 4, 189], ⟨areaIndex (0, 3, 6), true, ((mkRat (142989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [190, 163, 31, 27, 177, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (23443) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [61, 42, 192, 31, 169, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (52057) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [93, 164, 182, 31, 60, 94, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (608203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [62, 44, 41, 180, 154, 42, 186], ⟨areaIndex (6, 7, 9), true, ((mkRat (16259) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [194, 195, 40, 38, 0, 2, 170], ⟨areaIndex (0, 1, 9), true, ((mkRat (19579) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [194, 195, 40, 38, 55, 14], ⟨areaIndex (0, 7, 9), false, ((mkRat (64761) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [192, 191, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (329761) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 185], ⟨areaIndex (0, 7, 8), true, ((mkRat (185217) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 192, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (69943) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 180, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (291007) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 195], ⟨areaIndex (4, 6, 7), true, ((mkRat (39509) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 38, 193], ⟨areaIndex (4, 6, 8), true, ((mkRat (145057) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 12, 189, 78, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (140867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [198, 13, 7, 11, 197], ⟨areaIndex (0, 3, 5), true, ((mkRat (147017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 4, 177, 3, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (34447) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [27, 205, 31, 4, 190], ⟨areaIndex (0, 3, 6), true, ((mkRat (143013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [178, 207, 27, 6, 51], ⟨areaIndex (3, 6, 8), true, ((mkRat (116473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [177, 31, 27, 200, 190], ⟨areaIndex (3, 6, 7), true, ((mkRat (23471) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 0, 22, 4, 188], ⟨areaIndex (1, 3, 4), true, ((mkRat (82921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 175, 40, 7, 188], ⟨areaIndex (3, 7, 9), true, ((mkRat (183873) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [176, 14, 31, 8, 27, 11, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (125623) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [212, 199, 203, 11, 201, 14, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (21099) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [200, 19, 211, 12, 33, 199, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (7671) 50000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 13, 187, 196, 21, 7, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (100923) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [177, 1, 8, 215, 198, 184, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (1109) 8000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 177, 7, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (171183) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [216, 1, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (2597) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 51, 207], ⟨areaIndex (0, 4, 6), false, ((mkRat (377669) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [209, 207, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (329897) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [212, 204, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (35949) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 214], ⟨areaIndex (0, 7, 9), true, ((mkRat (16971) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 31, 212], ⟨areaIndex (3, 4, 5), true, ((mkRat (311623) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 211, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (369873) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 217, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (357183) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 209, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (69971) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [31, 208, 213], ⟨areaIndex (3, 5, 8), true, ((mkRat (39371) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [181, 23, 10, 1, 68, 22, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (4201) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [51, 27, 221, 207, 46, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (409991) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [51, 27, 221, 207, 6, 225], ⟨areaIndex (3, 6, 8), true, ((mkRat (14579) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [53, 227, 12, 205, 4, 78], ⟨areaIndex (0, 4, 5), true, ((mkRat (70467) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [98, 33, 13, 205, 0, 210, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (10107) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [98, 33, 13, 205, 199, 36, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (46303) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [98, 35, 16, 207, 199, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (123737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [219, 212, 10, 231, 3, 206, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (49257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 222, 68, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (260489) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [197, 214, 13, 11, 220, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (36759) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [197, 214, 13, 11, 51, 224, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (128031) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [238, 212, 31, 27, 4, 237], ⟨areaIndex (0, 3, 6), true, ((mkRat (143111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [238, 212, 31, 27, 224, 226], ⟨areaIndex (3, 6, 7), true, ((mkRat (47197) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [61, 42, 240, 31, 217, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (104273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [93, 213, 230, 31, 60, 94, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (3041) 5000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [62, 44, 41, 228, 202, 42, 234], ⟨areaIndex (6, 7, 9), true, ((mkRat (130241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [242, 243, 40, 38, 0, 2, 218], ⟨areaIndex (0, 1, 9), true, ((mkRat (156859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [242, 243, 40, 38, 55, 14], ⟨areaIndex (0, 7, 9), false, ((mkRat (647609) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [240, 239, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (66101) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 233], ⟨areaIndex (0, 7, 8), true, ((mkRat (92803) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 240, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (140197) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 228, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (11641) 40000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 243], ⟨areaIndex (4, 6, 7), true, ((mkRat (316241) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 38, 241], ⟨areaIndex (4, 6, 8), true, ((mkRat (290273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 12, 237, 78, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (140941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [246, 13, 7, 11, 245], ⟨areaIndex (0, 3, 5), true, ((mkRat (36781) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 4, 224, 3, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (8633) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [27, 253, 31, 4, 238], ⟨areaIndex (0, 3, 6), true, ((mkRat (35781) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [225, 255, 27, 6, 51], ⟨areaIndex (3, 6, 8), true, ((mkRat (1823) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [224, 31, 27, 248, 238], ⟨areaIndex (3, 6, 7), true, ((mkRat (94469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 0, 22, 4, 236], ⟨areaIndex (1, 3, 4), true, ((mkRat (166203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 222, 40, 7, 236], ⟨areaIndex (3, 7, 9), true, ((mkRat (46119) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [223, 14, 31, 8, 27, 11, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (31407) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [260, 247, 251, 11, 249, 14, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (105617) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [248, 19, 259, 12, 33, 247, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (76883) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 13, 235, 244, 21, 7, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (50489) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [224, 1, 8, 263, 246, 232, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (139083) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 224, 7, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (171473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [264, 1, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (325083) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 51, 255], ⟨areaIndex (0, 4, 6), false, ((mkRat (755227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [257, 255, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (330593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [260, 252, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (359569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 262], ⟨areaIndex (0, 7, 9), true, ((mkRat (169883) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 31, 260], ⟨areaIndex (3, 4, 5), true, ((mkRat (77907) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 259, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (92619) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 265, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (357473) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 257, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (280469) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [31, 256, 261], ⟨areaIndex (3, 5, 8), true, ((mkRat (315289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [229, 23, 10, 1, 68, 22, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (105029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [51, 27, 269, 255, 46, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (163983) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [51, 27, 269, 255, 6, 273], ⟨areaIndex (3, 6, 8), true, ((mkRat (58357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [53, 275, 12, 253, 4, 78], ⟨areaIndex (0, 4, 5), true, ((mkRat (140977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [98, 33, 13, 253, 0, 258, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (10111) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [98, 33, 13, 253, 247, 36, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (185471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [98, 35, 16, 255, 247, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (123823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [267, 260, 10, 279, 3, 254, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (98557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 270, 68, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (65079) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [245, 262, 13, 11, 268, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (2299) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [245, 262, 13, 11, 51, 272, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (160017) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [286, 260, 31, 27, 4, 285], ⟨areaIndex (0, 3, 6), true, ((mkRat (28629) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [286, 260, 31, 27, 272, 274], ⟨areaIndex (3, 6, 7), true, ((mkRat (4729) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [61, 42, 288, 31, 265, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (20863) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [93, 261, 278, 31, 60, 94, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (608199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [62, 44, 41, 276, 250, 42, 282], ⟨areaIndex (6, 7, 9), true, ((mkRat (3257) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [290, 291, 40, 38, 0, 2, 266], ⟨areaIndex (0, 1, 9), true, ((mkRat (156929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [290, 291, 40, 38, 55, 14], ⟨areaIndex (0, 7, 9), false, ((mkRat (80951) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [288, 287, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (13229) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 281], ⟨areaIndex (0, 7, 8), true, ((mkRat (371471) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 288, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (14029) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 276, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (291029) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 291], ⟨areaIndex (4, 6, 7), true, ((mkRat (7907) 25000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 38, 289], ⟨areaIndex (4, 6, 8), true, ((mkRat (58063) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 12, 285, 78, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (70491) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [294, 13, 7, 11, 293], ⟨areaIndex (0, 3, 5), true, ((mkRat (36789) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 4, 272, 3, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (138197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [27, 301, 31, 4, 286], ⟨areaIndex (0, 3, 6), true, ((mkRat (35787) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [273, 303, 27, 6, 51], ⟨areaIndex (3, 6, 8), true, ((mkRat (116723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [272, 31, 27, 296, 286], ⟨areaIndex (3, 6, 7), true, ((mkRat (23649) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 0, 22, 4, 284], ⟨areaIndex (1, 3, 4), true, ((mkRat (166313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 270, 40, 7, 284], ⟨areaIndex (3, 7, 9), true, ((mkRat (9233) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [271, 14, 31, 8, 27, 11, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (125629) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [308, 295, 299, 11, 297, 14, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (13207) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [296, 19, 307, 12, 33, 295, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (76939) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 13, 283, 292, 21, 7, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (100993) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [272, 1, 8, 311, 294, 280, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (69593) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 272, 7, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (42883) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [312, 1, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (162593) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 51, 303], ⟨areaIndex (0, 4, 6), false, ((mkRat (755203) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [305, 303, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (41343) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [308, 300, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (359611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 310], ⟨areaIndex (0, 7, 9), true, ((mkRat (169939) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 307, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (18533) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 313, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (89383) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 305, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (70149) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [31, 304, 309], ⟨areaIndex (3, 5, 8), true, ((mkRat (315379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [277, 23, 10, 1, 68, 22, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (10503) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [51, 27, 317, 303, 6, 320], ⟨areaIndex (3, 6, 8), true, ((mkRat (116731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [53, 322, 12, 301, 4, 78], ⟨areaIndex (0, 4, 5), true, ((mkRat (14099) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [98, 33, 13, 301, 0, 306, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (50561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [98, 33, 13, 301, 295, 36, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (185557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [98, 35, 16, 303, 295, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (30963) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [315, 308, 10, 325, 3, 302, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (19713) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 318, 68, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (13013) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [293, 310, 13, 11, 316, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (73579) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [293, 310, 13, 11, 51, 319, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (640041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [332, 308, 31, 27, 4, 331], ⟨areaIndex (0, 3, 6), true, ((mkRat (71577) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [332, 308, 31, 27, 319, 321], ⟨areaIndex (3, 6, 7), true, ((mkRat (94629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [61, 42, 334, 31, 313, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (26081) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [93, 309, 324, 31, 60, 94, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (304099) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [62, 44, 41, 323, 298, 42, 328], ⟨areaIndex (6, 7, 9), true, ((mkRat (13029) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [336, 337, 40, 38, 0, 2, 314], ⟨areaIndex (0, 1, 9), true, ((mkRat (31389) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [334, 333, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (330783) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 327], ⟨areaIndex (0, 7, 8), true, ((mkRat (371557) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 334, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (280629) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 323, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (29103) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 337], ⟨areaIndex (4, 6, 7), true, ((mkRat (31629) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 38, 335], ⟨areaIndex (4, 6, 8), true, ((mkRat (72581) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [339, 13, 7, 11, 293], ⟨areaIndex (0, 3, 5), true, ((mkRat (36791) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 4, 319, 3, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (69109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [27, 345, 31, 4, 332], ⟨areaIndex (0, 3, 6), true, ((mkRat (28631) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [320, 347, 27, 6, 51], ⟨areaIndex (3, 6, 8), true, ((mkRat (58367) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [319, 31, 27, 341, 332], ⟨areaIndex (3, 6, 7), true, ((mkRat (47317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 0, 22, 4, 330], ⟨areaIndex (1, 3, 4), true, ((mkRat (166349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 318, 40, 7, 330], ⟨areaIndex (3, 7, 9), true, ((mkRat (2309) 12500))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [308, 340, 344, 11, 342, 14, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (26417) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [341, 19, 351, 12, 33, 340, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (76957) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 13, 329, 338, 21, 7, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (25249) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [319, 1, 8, 354, 339, 326, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (8701) 62500))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 319, 7, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (3431) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [355, 1, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (10163) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 51, 347], ⟨areaIndex (0, 4, 6), false, ((mkRat (188799) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [349, 347, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (330789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 353], ⟨areaIndex (0, 7, 9), true, ((mkRat (169957) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 351, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (2317) 6250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 356, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (7151) 20000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 349, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (140317) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [31, 348, 352], ⟨areaIndex (3, 5, 8), true, ((mkRat (157701) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [53, 364, 12, 345, 4, 78], ⟨areaIndex (0, 4, 5), true, ((mkRat (140993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [98, 33, 13, 345, 0, 350, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (50563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [98, 33, 13, 345, 340, 36, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (37117) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [98, 35, 16, 347, 340, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (123861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [358, 308, 10, 365, 3, 346, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (12321) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 360, 68, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (130121) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [293, 353, 13, 11, 359, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (29433) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [293, 353, 13, 11, 51, 361, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (20001) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [372, 308, 31, 27, 4, 371], ⟨areaIndex (0, 3, 6), true, ((mkRat (143157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [372, 308, 31, 27, 361, 363], ⟨areaIndex (3, 6, 7), true, ((mkRat (18929) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [61, 42, 374, 31, 356, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (52163) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [62, 44, 41, 323, 343, 42, 368], ⟨areaIndex (6, 7, 9), true, ((mkRat (130293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [336, 376, 40, 38, 0, 2, 357], ⟨areaIndex (0, 1, 9), true, ((mkRat (156949) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [374, 373, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (165401) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 367], ⟨areaIndex (0, 7, 8), true, ((mkRat (74317) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 374, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (56129) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 376], ⟨areaIndex (4, 6, 7), true, ((mkRat (316293) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 38, 375], ⟨areaIndex (4, 6, 8), true, ((mkRat (145163) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [378, 13, 7, 11, 293], ⟨areaIndex (0, 3, 5), true, ((mkRat (147167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 4, 361, 3, 52], ⟨areaIndex (2, 3, 4), true, ((mkRat (5529) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [27, 383, 31, 4, 372], ⟨areaIndex (0, 3, 6), true, ((mkRat (71579) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [362, 385, 27, 6, 51], ⟨areaIndex (3, 6, 8), true, ((mkRat (116737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [361, 31, 27, 380, 372], ⟨areaIndex (3, 6, 7), true, ((mkRat (47323) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 360, 40, 7, 370], ⟨areaIndex (3, 7, 9), true, ((mkRat (184739) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [308, 379, 382, 11, 342, 14, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (13209) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [380, 19, 388, 12, 33, 379, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (6157) 40000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 13, 369, 377, 21, 7, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (100997) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [361, 1, 8, 391, 378, 366, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (5569) 40000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 361, 7, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (34311) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [392, 1, 11], ⟨areaIndex (0, 1, 7), true, ((mkRat (13009) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 51, 385], ⟨areaIndex (0, 4, 6), false, ((mkRat (755193) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 390], ⟨areaIndex (0, 7, 9), true, ((mkRat (13597) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 388, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (370739) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 387, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (140323) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [31, 386, 389], ⟨areaIndex (3, 5, 8), true, ((mkRat (315409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [53, 399, 12, 383, 4, 78], ⟨areaIndex (0, 4, 5), true, ((mkRat (70497) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [98, 33, 13, 383, 379, 36, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (37119) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [98, 35, 16, 385, 379, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (24773) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [395, 308, 10, 400, 3, 384, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (98569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 396, 68, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (520473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [293, 390, 13, 11, 51, 397, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (640029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [405, 308, 31, 27, 397, 398], ⟨areaIndex (3, 6, 7), true, ((mkRat (1893) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [61, 42, 406, 31, 393, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (104327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [62, 44, 41, 323, 381, 42, 402], ⟨areaIndex (6, 7, 9), true, ((mkRat (65147) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [336, 408, 40, 38, 0, 2, 394], ⟨areaIndex (0, 1, 9), true, ((mkRat (156951) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 401], ⟨areaIndex (0, 7, 8), true, ((mkRat (74319) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 406, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (5613) 20000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 408], ⟨areaIndex (4, 6, 7), true, ((mkRat (158147) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 38, 407], ⟨areaIndex (4, 6, 8), true, ((mkRat (290327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 396, 40, 7, 404], ⟨areaIndex (3, 7, 9), true, ((mkRat (36949) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [308, 410, 413, 11, 342, 14, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (52837) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [411, 19, 414, 12, 33, 410, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (153929) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 13, 403, 409, 21, 7, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (50499) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [12, 10, 415], ⟨areaIndex (0, 6, 8), true, ((mkRat (145837) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 416], ⟨areaIndex (0, 7, 9), true, ((mkRat (339929) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 414, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (74149) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [98, 33, 13, 383, 410, 36, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (92799) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 40, 419, 68, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (520469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [405, 308, 31, 27, 420, 411], ⟨areaIndex (3, 6, 7), true, ((mkRat (94651) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [423, 385, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (330809) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 421], ⟨areaIndex (0, 7, 8), true, ((mkRat (185799) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 423, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (280651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [424, 13, 7, 11, 293], ⟨areaIndex (0, 3, 5), true, ((mkRat (4599) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 419, 40, 7, 422], ⟨areaIndex (3, 7, 9), true, ((mkRat (184747) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [426, 19, 428, 12, 33, 425, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (153931) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 420, 7, 39, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (85779) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [417, 427, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (170583) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 428, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (370747) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 430, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (178779) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [40, 323, 429], ⟨areaIndex (4, 5, 7), true, ((mkRat (351961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [293, 429, 13, 11, 51, 432, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (160007) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [435, 308, 31, 27, 432, 426], ⟨areaIndex (3, 6, 7), true, ((mkRat (23663) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 431 (0, 1, 3) false, [((mkRat (-170583) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 432 (3, 4, 7) false, [((mkRat (-1370747) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 433 (3, 4, 8) false, [((mkRat (-678779) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 21 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 426 (3, 5, 7) false, [((mkRat (-280651) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 436 (3, 6, 7) false, [((mkRat (-23663) 250000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 430 (3, 8, 9) true, [((mkRat (-85779) 500000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 11 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 12 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 434 (4, 5, 7) true, [((mkRat (-351961) 1000000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 412 (4, 6, 7) true, [((mkRat (-158147) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 418 (0, 6, 8) true, [((mkRat (-145837) 500000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 6 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 8 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩],
    [⟨0, 0, true, ((mkRat (170583) 500000))⟩,
    ⟨1, 9, true, ((mkRat (501761) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (24361) 50000))⟩,
    ⟨3, 1, true, ((mkRat (84511) 250000))⟩,
    ⟨4, 4, false, ((mkRat (40273) 62500))⟩,
    ⟨5, 6, false, ((mkRat (90281) 100000))⟩,
    ⟨6, 12, false, ((mkRat (728977) 1000000))⟩,
    ⟨7, 7, true, ((mkRat (4353) 20000))⟩,
    ⟨8, 5, true, ((mkRat (184699) 1000000))⟩,
    ⟨9, 4, true, ((mkRat (182989) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (600259) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (611719) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (397717) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (739311) 1000000))⟩,
    ⟨14, 8, true, ((mkRat (740663) 1000000))⟩,
    ⟨3, 1, true, ((mkRat (338511) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (180517) 200000))⟩,
    ⟨7, 7, true, ((mkRat (217763) 1000000))⟩,
    ⟨8, 5, true, ((mkRat (11551) 62500))⟩,
    ⟨9, 4, true, ((mkRat (91523) 500000))⟩,
    ⟨11, 7, false, ((mkRat (122337) 200000))⟩,
    ⟨12, 6, true, ((mkRat (99443) 250000))⟩,
    ⟨3, 1, true, ((mkRat (33863) 100000))⟩,
    ⟨5, 6, false, ((mkRat (225631) 250000))⟩,
    ⟨7, 7, true, ((mkRat (3403) 15625))⟩,
    ⟨8, 5, true, ((mkRat (36969) 200000))⟩,
    ⟨9, 4, true, ((mkRat (9153) 50000))⟩,
    ⟨12, 6, true, ((mkRat (198893) 500000))⟩],
    [((mkRat (170583) 500000), 1), ((mkRat (33863) 100000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (9153) 50000), (mkRat (40273) 62500)), ((mkRat (36969) 200000), (mkRat (600259) 1000000)), ((mkRat (198893) 500000), (mkRat (225631) 250000)), ((mkRat (3403) 15625), (mkRat (122337) 200000)), ((mkRat (740663) 1000000), 1), ((mkRat (501761) 1000000), (mkRat (11027) 12500)), ((mkRat (24361) 50000), (mkRat (441077) 500000)), ((mkRat (739311) 1000000), 1), ((mkRat (156691) 500000), (mkRat (728977) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmppppStage0Input : Box := [((mkRat (340597) 1000000), 1), ((mkRat (329523) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169007) 1000000), (mkRat (16133) 25000)), ((mkRat (7089) 40000), (mkRat (308209) 500000)), ((mkRat (98111) 250000), (mkRat (226501) 250000)), ((mkRat (107219) 500000), (mkRat (157493) 250000)), ((mkRat (740347) 1000000), 1), ((mkRat (99671) 200000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (76981) 100000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmppppStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmmppppmmppppStage0SignData1 : List SignStep := (bittt_node_rmmppppmmppppStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmppppStage0Facts1 : List SFact := bittt_node_rmmppppmmppppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppStage0Facts0
theorem bittt_node_rmmppppmmppppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts0 bittt_node_rmmppppmmppppStage0SignData1 = some bittt_node_rmmppppmmppppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage0SignData2 : List SignStep := (bittt_node_rmmppppmmppppStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmppppStage0Facts2 : List SFact := bittt_node_rmmppppmmppppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppStage0Facts1
theorem bittt_node_rmmppppmmppppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts1 bittt_node_rmmppppmmppppStage0SignData2 = some bittt_node_rmmppppmmppppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage0SignData3 : List SignStep := (bittt_node_rmmppppmmppppStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmppppStage0Facts3 : List SFact := bittt_node_rmmppppmmppppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppStage0Facts2
theorem bittt_node_rmmppppmmppppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts2 bittt_node_rmmppppmmppppStage0SignData3 = some bittt_node_rmmppppmmppppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage0SignData4 : List SignStep := (bittt_node_rmmppppmmppppStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmppppStage0Facts4 : List SFact := bittt_node_rmmppppmmppppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppStage0Facts3
theorem bittt_node_rmmppppmmppppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts3 bittt_node_rmmppppmmppppStage0SignData4 = some bittt_node_rmmppppmmppppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage0SignData5 : List SignStep := (bittt_node_rmmppppmmppppStage0.signs.drop 32).take 7
def bittt_node_rmmppppmmppppStage0Facts5 : List SFact := bittt_node_rmmppppmmppppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppStage0Facts4
theorem bittt_node_rmmppppmmppppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts4 bittt_node_rmmppppmmppppStage0SignData5 = some bittt_node_rmmppppmmppppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts0 bittt_node_rmmppppmmppppStage0.signs = some bittt_node_rmmppppmmppppStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmppppStage0SignData1 ++ (bittt_node_rmmppppmmppppStage0SignData2 ++ (bittt_node_rmmppppmmppppStage0SignData3 ++ (bittt_node_rmmppppmmppppStage0SignData4 ++ (bittt_node_rmmppppmmppppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts0 steps = some bittt_node_rmmppppmmppppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmppppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmppppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmppppStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmppppStage0Signs4_checked (bittt_node_rmmppppmmppppStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmppppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmppppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmppppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmppppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmppppStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Seeds8_checked :
    (listSlice bittt_node_rmmppppmmppppStage0.area.seeds (64,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Seeds_checked : bittt_node_rmmppppmmppppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppppStage0Seeds0_checked, bittt_node_rmmppppmmppppStage0Seeds1_checked, bittt_node_rmmppppmmppppStage0Seeds2_checked, bittt_node_rmmppppmmppppStage0Seeds3_checked, bittt_node_rmmppppmmppppStage0Seeds4_checked, bittt_node_rmmppppmmppppStage0Seeds5_checked, bittt_node_rmmppppmmppppStage0Seeds6_checked, bittt_node_rmmppppmmppppStage0Seeds7_checked, bittt_node_rmmppppmmppppStage0Seeds8_checked]

def bittt_node_rmmppppmmppppStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨16, false, ((mkRat (226501) 250000))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (813307729) 1000000000))⟩,
    ⟨38, false, ((mkRat (480055499) 500000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (190730597) 200000000))⟩,
    ⟨48, false, ((mkRat (813902323) 1000000000))⟩,
    ⟨78, false, ((mkRat (78624856353) 100000000000))⟩,
    ⟨79, false, ((mkRat (72597751339) 100000000000))⟩,
    ⟨345, false, ((mkRat (637965273557) 907000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (16394660897) 25000000000))⟩,
    ⟨458, false, ((mkRat (12985923647) 20000000000))⟩,
    ⟨479, false, ((mkRat (1407116107) 6250000000))⟩,
    ⟨49, false, ((mkRat (581653) 1000000))⟩,
    ⟨35, true, ((mkRat (31161) 250000))⟩,
    ⟨45, true, ((mkRat (115089) 1000000))⟩,
    ⟨36, true, ((mkRat (127287) 1000000))⟩,
    ⟨134, true, ((mkRat (29773) 200000))⟩,
    ⟨49, true, ((mkRat (9953) 50000))⟩,
    ⟨379, true, ((mkRat (38893) 250000))⟩,
    ⟨456, true, ((mkRat (60947) 500000))⟩,
    ⟨579, true, ((mkRat (123169) 1000000))⟩,
    ⟨679, true, ((mkRat (95639) 1000000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨389, true, ((mkRat (32513) 200000))⟩,
    ⟨37, true, ((mkRat (313287) 1000000))⟩,
    ⟨46, true, ((mkRat (329983) 1000000))⟩,
    ⟨79, false, ((mkRat (661593) 1000000))⟩,
    ⟨48, true, ((mkRat (19253) 50000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨79, true, ((mkRat (309169) 1000000))⟩,
    ⟨345, true, ((mkRat (153947) 500000))⟩,
    ⟨347, true, ((mkRat (85393) 250000))⟩,
    ⟨348, true, ((mkRat (69713) 200000))⟩,
    ⟨467, true, ((mkRat (281639) 1000000))⟩,
    ⟨459, true, ((mkRat (51943) 500000))⟩,
    ⟨16, false, ((mkRat (829461) 1000000))⟩,
    ⟨368, true, ((mkRat (109859) 1000000))⟩,
    ⟨145, true, ((mkRat (9909) 100000))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨678, true, ((mkRat (117407) 1000000))⟩,
    ⟨29, false, ((mkRat (219471) 250000))⟩,
    ⟨49, false, ((mkRat (137871) 250000))⟩,
    ⟨358, false, ((mkRat (721981) 1000000))⟩,
    ⟨457, false, ((mkRat (717051) 1000000))⟩,
    ⟨35, true, ((mkRat (70797) 500000))⟩,
    ⟨345, false, ((mkRat (162889) 250000))⟩,
    ⟨36, true, ((mkRat (13983) 100000))⟩,
    ⟨39, false, ((mkRat (209853) 250000))⟩,
    ⟨689, true, ((mkRat (20573) 200000))⟩,
    ⟨467, false, ((mkRat (306271) 500000))⟩,
    ⟨679, true, ((mkRat (30981) 250000))⟩,
    ⟨79, false, ((mkRat (324977) 500000))⟩,
    ⟨46, false, ((mkRat (758521) 1000000))⟩,
    ⟨37, true, ((mkRat (32583) 100000))⟩,
    ⟨78, true, ((mkRat (352221) 1000000))⟩,
    ⟨458, true, ((mkRat (144943) 500000))⟩,
    ⟨467, true, ((mkRat (77481) 250000))⟩,
    ⟨468, true, ((mkRat (57773) 200000))⟩,
    ⟨45, true, ((mkRat (34491) 250000))⟩,
    ⟨35, true, ((mkRat (36481) 250000))⟩,
    ⟨234, true, ((mkRat (16861) 125000))⟩,
    ⟨36, true, ((mkRat (4389) 31250))⟩,
    ⟨368, true, ((mkRat (114487) 1000000))⟩,
    ⟨134, true, ((mkRat (157009) 1000000))⟩,
    ⟨379, true, ((mkRat (16917) 100000))⟩,
    ⟨456, true, ((mkRat (62599) 500000))⟩,
    ⟨568, true, ((mkRat (2567) 25000))⟩,
    ⟨579, true, ((mkRat (145763) 1000000))⟩,
    ⟨157, true, ((mkRat (135237) 1000000))⟩,
    ⟨578, true, ((mkRat (34827) 200000))⟩,
    ⟨389, true, ((mkRat (168667) 1000000))⟩,
    ⟨17, true, ((mkRat (321237) 1000000))⟩,
    ⟨46, false, ((mkRat (757903) 1000000))⟩,
    ⟨358, false, ((mkRat (721187) 1000000))⟩,
    ⟨37, true, ((mkRat (20403) 62500))⟩,
    ⟨46, true, ((mkRat (178081) 500000))⟩,
    ⟨78, true, ((mkRat (72027) 200000))⟩,
    ⟨79, true, ((mkRat (331763) 1000000))⟩,
    ⟨345, true, ((mkRat (155599) 500000))⟩,
    ⟨347, true, ((mkRat (35517) 100000))⟩,
    ⟨348, true, ((mkRat (354667) 1000000))⟩,
    ⟨358, true, ((mkRat (310167) 1000000))⟩,
    ⟨459, true, ((mkRat (104891) 1000000))⟩,
    ⟨16, false, ((mkRat (102691) 125000))⟩,
    ⟨368, true, ((mkRat (115351) 1000000))⟩,
    ⟨45, true, ((mkRat (139701) 1000000))⟩,
    ⟨145, true, ((mkRat (100091) 1000000))⟩,
    ⟨578, true, ((mkRat (181789) 1000000))⟩,
    ⟨678, true, ((mkRat (30649) 250000))⟩,
    ⟨235, true, ((mkRat (98139) 1000000))⟩,
    ⟨49, false, ((mkRat (52889) 100000))⟩,
    ⟨35, true, ((mkRat (36503) 250000))⟩,
    ⟨345, false, ((mkRat (25741) 40000))⟩,
    ⟨457, false, ((mkRat (712957) 1000000))⟩,
    ⟨36, true, ((mkRat (71107) 500000))⟩,
    ⟨689, true, ((mkRat (10373) 100000))⟩,
    ⟨467, false, ((mkRat (24441) 40000))⟩,
    ⟨679, true, ((mkRat (128851) 1000000))⟩,
    ⟨19, true, ((mkRat (9753) 62500))⟩,
    ⟨79, false, ((mkRat (1623) 2500))⟩,
    ⟨37, true, ((mkRat (164107) 500000))⟩,
    ⟨78, true, ((mkRat (367789) 1000000))⟩,
    ⟨458, true, ((mkRat (290891) 1000000))⟩,
    ⟨467, true, ((mkRat (314851) 1000000))⟩,
    ⟨468, true, ((mkRat (28973) 100000))⟩,
    ⟨45, true, ((mkRat (17467) 125000))⟩,
    ⟨35, true, ((mkRat (29287) 200000))⟩,
    ⟨234, true, ((mkRat (68221) 500000))⟩,
    ⟨36, true, ((mkRat (5691) 40000))⟩,
    ⟨368, true, ((mkRat (23201) 200000))⟩,
    ⟨134, true, ((mkRat (163717) 1000000))⟩,
    ⟨379, true, ((mkRat (18037) 100000))⟩,
    ⟨456, true, ((mkRat (15697) 125000))⟩,
    ⟨568, true, ((mkRat (26263) 250000))⟩,
    ⟨579, true, ((mkRat (37843) 250000))⟩,
    ⟨135, true, ((mkRat (6301) 62500))⟩,
    ⟨157, true, ((mkRat (137033) 1000000))⟩,
    ⟨578, true, ((mkRat (45511) 250000))⟩,
    ⟨389, true, ((mkRat (169993) 1000000))⟩,
    ⟨17, true, ((mkRat (323033) 1000000))⟩,
    ⟨46, false, ((mkRat (189019) 250000))⟩,
    ⟨358, false, ((mkRat (180169) 250000))⟩,
    ⟨37, true, ((mkRat (13131) 40000))⟩,
    ⟨46, true, ((mkRat (44789) 125000))⟩,
    ⟨78, true, ((mkRat (92011) 250000))⟩,
    ⟨79, true, ((mkRat (84343) 250000))⟩,
    ⟨345, true, ((mkRat (38947) 125000))⟩,
    ⟨347, true, ((mkRat (36637) 100000))⟩,
    ⟨348, true, ((mkRat (355993) 1000000))⟩,
    ⟨358, true, ((mkRat (314057) 1000000))⟩,
    ⟨459, true, ((mkRat (52503) 500000))⟩,
    ⟨16, false, ((mkRat (820427) 1000000))⟩,
    ⟨368, true, ((mkRat (23239) 200000))⟩,
    ⟨45, true, ((mkRat (69953) 500000))⟩,
    ⟨145, true, ((mkRat (50417) 500000))⟩,
    ⟨578, true, ((mkRat (184417) 1000000))⟩,
    ⟨678, true, ((mkRat (7717) 62500))⟩,
    ⟨235, true, ((mkRat (98343) 1000000))⟩,
    ⟨49, false, ((mkRat (523281) 1000000))⟩,
    ⟨35, true, ((mkRat (36611) 250000))⟩,
    ⟨345, false, ((mkRat (641517) 1000000))⟩,
    ⟨457, false, ((mkRat (356339) 500000))⟩,
    ⟨36, true, ((mkRat (71361) 500000))⟩,
    ⟨367, true, ((mkRat (46779) 500000))⟩,
    ⟨689, true, ((mkRat (51959) 500000))⟩,
    ⟨467, false, ((mkRat (610903) 1000000))⟩,
    ⟨679, true, ((mkRat (16213) 125000))⟩,
    ⟨19, true, ((mkRat (78167) 500000))⟩,
    ⟨79, false, ((mkRat (32457) 50000))⟩,
    ⟨37, true, ((mkRat (1029) 3125))⟩,
    ⟨78, true, ((mkRat (370417) 1000000))⟩,
    ⟨357, true, ((mkRat (139779) 500000))⟩,
    ⟨458, true, ((mkRat (145503) 500000))⟩,
    ⟨467, true, ((mkRat (39463) 125000))⟩,
    ⟨468, true, ((mkRat (144959) 500000))⟩,
    ⟨45, true, ((mkRat (139909) 1000000))⟩,
    ⟨35, true, ((mkRat (146601) 1000000))⟩,
    ⟨234, true, ((mkRat (137723) 1000000))⟩,
    ⟨36, true, ((mkRat (17843) 125000))⟩,
    ⟨368, true, ((mkRat (29091) 250000))⟩,
    ⟨367, true, ((mkRat (93639) 1000000))⟩,
    ⟨134, true, ((mkRat (165471) 1000000))⟩,
    ⟨379, true, ((mkRat (1833) 10000))⟩,
    ⟨456, true, ((mkRat (125619) 1000000))⟩,
    ⟨568, true, ((mkRat (26361) 250000))⟩,
    ⟨579, true, ((mkRat (76237) 500000))⟩,
    ⟨135, true, ((mkRat (20177) 200000))⟩,
    ⟨157, true, ((mkRat (69243) 500000))⟩,
    ⟨389, true, ((mkRat (34217) 200000))⟩,
    ⟨17, true, ((mkRat (162243) 500000))⟩,
    ⟨46, false, ((mkRat (755607) 1000000))⟩,
    ⟨358, false, ((mkRat (72051) 100000))⟩,
    ⟨37, true, ((mkRat (329383) 1000000))⟩,
    ⟨46, true, ((mkRat (5602) 15625))⟩,
    ⟨79, true, ((mkRat (169237) 500000))⟩,
    ⟨345, true, ((mkRat (311619) 1000000))⟩,
    ⟨347, true, ((mkRat (3693) 10000))⟩,
    ⟨348, true, ((mkRat (71417) 200000))⟩,
    ⟨357, true, ((mkRat (279639) 1000000))⟩,
    ⟨358, true, ((mkRat (39351) 125000))⟩,
    ⟨459, true, ((mkRat (52511) 500000))⟩,
    ⟨16, false, ((mkRat (51259) 62500))⟩,
    ⟨368, true, ((mkRat (116521) 1000000))⟩,
    ⟨45, true, ((mkRat (34993) 250000))⟩,
    ⟨145, true, ((mkRat (101029) 1000000))⟩,
    ⟨578, true, ((mkRat (92603) 500000))⟩,
    ⟨678, true, ((mkRat (24747) 200000))⟩,
    ⟨235, true, ((mkRat (12313) 125000))⟩,
    ⟨49, false, ((mkRat (522179) 1000000))⟩,
    ⟨35, true, ((mkRat (18327) 125000))⟩,
    ⟨345, false, ((mkRat (128213) 200000))⟩,
    ⟨457, false, ((mkRat (142531) 200000))⟩,
    ⟨36, true, ((mkRat (142847) 1000000))⟩,
    ⟨367, true, ((mkRat (47071) 500000))⟩,
    ⟨689, true, ((mkRat (104073) 1000000))⟩,
    ⟨467, false, ((mkRat (610873) 1000000))⟩,
    ⟨679, true, ((mkRat (129869) 1000000))⟩,
    ⟨19, true, ((mkRat (78279) 500000))⟩,
    ⟨79, false, ((mkRat (5193) 8000))⟩,
    ⟨37, true, ((mkRat (329989) 1000000))⟩,
    ⟨78, true, ((mkRat (185603) 500000))⟩,
    ⟨357, true, ((mkRat (140071) 500000))⟩,
    ⟨458, true, ((mkRat (145511) 500000))⟩,
    ⟨467, true, ((mkRat (315869) 1000000))⟩,
    ⟨468, true, ((mkRat (290073) 1000000))⟩,
    ⟨45, true, ((mkRat (69989) 500000))⟩,
    ⟨35, true, ((mkRat (73353) 500000))⟩,
    ⟨234, true, ((mkRat (69029) 500000))⟩,
    ⟨36, true, ((mkRat (7143) 50000))⟩,
    ⟨368, true, ((mkRat (116563) 1000000))⟩,
    ⟨367, true, ((mkRat (18843) 200000))⟩,
    ⟨134, true, ((mkRat (165821) 1000000))⟩,
    ⟨379, true, ((mkRat (183883) 1000000))⟩,
    ⟨456, true, ((mkRat (15703) 125000))⟩,
    ⟨568, true, ((mkRat (52783) 500000))⟩,
    ⟨579, true, ((mkRat (9551) 62500))⟩,
    ⟨135, true, ((mkRat (50469) 500000))⟩,
    ⟨157, true, ((mkRat (27787) 200000))⟩,
    ⟨389, true, ((mkRat (171371) 1000000))⟩,
    ⟨17, true, ((mkRat (64987) 200000))⟩,
    ⟨46, false, ((mkRat (755491) 1000000))⟩,
    ⟨358, false, ((mkRat (144081) 200000))⟩,
    ⟨37, true, ((mkRat (13203) 40000))⟩,
    ⟨46, true, ((mkRat (179301) 500000))⟩,
    ⟨79, true, ((mkRat (5294) 15625))⟩,
    ⟨345, true, ((mkRat (38953) 125000))⟩,
    ⟨347, true, ((mkRat (369883) 1000000))⟩,
    ⟨348, true, ((mkRat (357371) 1000000))⟩,
    ⟨357, true, ((mkRat (56043) 200000))⟩,
    ⟨358, true, ((mkRat (315129) 1000000))⟩,
    ⟨459, true, ((mkRat (52513) 500000))⟩,
    ⟨16, false, ((mkRat (410037) 500000))⟩,
    ⟨368, true, ((mkRat (29151) 250000))⟩,
    ⟨45, true, ((mkRat (70007) 500000))⟩,
    ⟨145, true, ((mkRat (101067) 1000000))⟩,
    ⟨578, true, ((mkRat (46367) 250000))⟩,
    ⟨678, true, ((mkRat (61911) 500000))⟩,
    ⟨235, true, ((mkRat (49273) 500000))⟩,
    ⟨49, false, ((mkRat (521837) 1000000))⟩,
    ⟨35, true, ((mkRat (146719) 1000000))⟩,
    ⟨345, false, ((mkRat (640973) 1000000))⟩,
    ⟨457, false, ((mkRat (14253) 20000))⟩,
    ⟨36, true, ((mkRat (142883) 1000000))⟩,
    ⟨367, true, ((mkRat (94323) 1000000))⟩,
    ⟨689, true, ((mkRat (52057) 500000))⟩,
    ⟨467, false, ((mkRat (610857) 1000000))⟩,
    ⟨679, true, ((mkRat (129907) 1000000))⟩,
    ⟨19, true, ((mkRat (39157) 250000))⟩,
    ⟨79, false, ((mkRat (649117) 1000000))⟩,
    ⟨37, true, ((mkRat (165103) 500000))⟩,
    ⟨78, true, ((mkRat (92867) 250000))⟩,
    ⟨357, true, ((mkRat (280323) 1000000))⟩,
    ⟨458, true, ((mkRat (145513) 500000))⟩,
    ⟨467, true, ((mkRat (315907) 1000000))⟩,
    ⟨468, true, ((mkRat (145057) 500000))⟩,
    ⟨45, true, ((mkRat (7001) 50000))⟩,
    ⟨35, true, ((mkRat (146739) 1000000))⟩,
    ⟨234, true, ((mkRat (221) 1600))⟩,
    ⟨36, true, ((mkRat (28577) 200000))⟩,
    ⟨368, true, ((mkRat (116613) 1000000))⟩,
    ⟨367, true, ((mkRat (94339) 1000000))⟩,
    ⟨134, true, ((mkRat (165929) 1000000))⟩,
    ⟨379, true, ((mkRat (2876) 15625))⟩,
    ⟨456, true, ((mkRat (201) 1600))⟩,
    ⟨568, true, ((mkRat (52803) 500000))⟩,
    ⟨579, true, ((mkRat (152927) 1000000))⟩,
    ⟨135, true, ((mkRat (50477) 500000))⟩,
    ⟨157, true, ((mkRat (34759) 250000))⟩,
    ⟨389, true, ((mkRat (42857) 250000))⟩,
    ⟨17, true, ((mkRat (81259) 250000))⟩,
    ⟨46, false, ((mkRat (377733) 500000))⟩,
    ⟨358, false, ((mkRat (180093) 250000))⟩,
    ⟨37, true, ((mkRat (20639) 62500))⟩,
    ⟨46, true, ((mkRat (71729) 200000))⟩,
    ⟨79, true, ((mkRat (338927) 1000000))⟩,
    ⟨347, true, ((mkRat (23129) 62500))⟩,
    ⟨348, true, ((mkRat (89357) 250000))⟩,
    ⟨357, true, ((mkRat (280339) 1000000))⟩,
    ⟨358, true, ((mkRat (315219) 1000000))⟩,
    ⟨459, true, ((mkRat (105027) 1000000))⟩,
    ⟨368, true, ((mkRat (116621) 1000000))⟩,
    ⟨45, true, ((mkRat (35007) 250000))⟩,
    ⟨145, true, ((mkRat (101079) 1000000))⟩,
    ⟨578, true, ((mkRat (37111) 200000))⟩,
    ⟨678, true, ((mkRat (123851) 1000000))⟩,
    ⟨235, true, ((mkRat (19711) 200000))⟩,
    ⟨49, false, ((mkRat (260863) 500000))⟩,
    ⟨35, true, ((mkRat (73371) 500000))⟩,
    ⟨345, false, ((mkRat (640943) 1000000))⟩,
    ⟨457, false, ((mkRat (712647) 1000000))⟩,
    ⟨36, true, ((mkRat (142893) 1000000))⟩,
    ⟨367, true, ((mkRat (23593) 250000))⟩,
    ⟨689, true, ((mkRat (52061) 500000))⟩,
    ⟨467, false, ((mkRat (610851) 1000000))⟩,
    ⟨679, true, ((mkRat (129917) 1000000))⟩,
    ⟨19, true, ((mkRat (39161) 250000))⟩,
    ⟨79, false, ((mkRat (324557) 500000))⟩,
    ⟨46, false, ((mkRat (377729) 500000))⟩,
    ⟨37, true, ((mkRat (66053) 200000))⟩,
    ⟨78, true, ((mkRat (74311) 200000))⟩,
    ⟨357, true, ((mkRat (70093) 250000))⟩,
    ⟨458, true, ((mkRat (291027) 1000000))⟩,
    ⟨467, true, ((mkRat (315917) 1000000))⟩,
    ⟨468, true, ((mkRat (145061) 500000))⟩,
    ⟨45, true, ((mkRat (140029) 1000000))⟩,
    ⟨35, true, ((mkRat (36687) 250000))⟩,
    ⟨234, true, ((mkRat (69073) 500000))⟩,
    ⟨368, true, ((mkRat (7289) 62500))⟩,
    ⟨367, true, ((mkRat (94377) 1000000))⟩,
    ⟨379, true, ((mkRat (184123) 1000000))⟩,
    ⟨568, true, ((mkRat (52809) 500000))⟩,
    ⟨579, true, ((mkRat (152963) 1000000))⟩,
    ⟨135, true, ((mkRat (100957) 1000000))⟩,
    ⟨157, true, ((mkRat (27813) 200000))⟩,
    ⟨389, true, ((mkRat (34289) 200000))⟩,
    ⟨17, true, ((mkRat (65013) 200000))⟩,
    ⟨358, false, ((mkRat (720363) 1000000))⟩,
    ⟨37, true, ((mkRat (33027) 100000))⟩,
    ⟨46, true, ((mkRat (179327) 500000))⟩,
    ⟨79, true, ((mkRat (338963) 1000000))⟩,
    ⟨347, true, ((mkRat (370123) 1000000))⟩,
    ⟨348, true, ((mkRat (71489) 200000))⟩,
    ⟨357, true, ((mkRat (280377) 1000000))⟩,
    ⟨358, true, ((mkRat (157621) 500000))⟩,
    ⟨368, true, ((mkRat (116627) 1000000))⟩,
    ⟨45, true, ((mkRat (140031) 1000000))⟩,
    ⟨578, true, ((mkRat (11599) 62500))⟩,
    ⟨678, true, ((mkRat (123861) 1000000))⟩,
    ⟨235, true, ((mkRat (98557) 1000000))⟩,
    ⟨49, false, ((mkRat (52169) 100000))⟩,
    ⟨35, true, ((mkRat (146749) 1000000))⟩,
    ⟨345, false, ((mkRat (640933) 1000000))⟩,
    ⟨457, false, ((mkRat (356323) 500000))⟩,
    ⟨36, true, ((mkRat (8931) 62500))⟩,
    ⟨367, true, ((mkRat (23597) 250000))⟩,
    ⟨689, true, ((mkRat (26031) 250000))⟩,
    ⟨467, false, ((mkRat (12217) 20000))⟩,
    ⟨679, true, ((mkRat (406) 3125))⟩,
    ⟨19, true, ((mkRat (156649) 1000000))⟩,
    ⟨79, false, ((mkRat (649113) 1000000))⟩,
    ⟨46, false, ((mkRat (151091) 200000))⟩,
    ⟨37, true, ((mkRat (82571) 250000))⟩,
    ⟨78, true, ((mkRat (5806) 15625))⟩,
    ⟨357, true, ((mkRat (70097) 250000))⟩,
    ⟨467, true, ((mkRat (3949) 12500))⟩,
    ⟨468, true, ((mkRat (72531) 250000))⟩,
    ⟨35, true, ((mkRat (146751) 1000000))⟩,
    ⟨234, true, ((mkRat (17269) 125000))⟩,
    ⟨368, true, ((mkRat (29157) 250000))⟩,
    ⟨367, true, ((mkRat (94389) 1000000))⟩,
    ⟨379, true, ((mkRat (92071) 500000))⟩,
    ⟨568, true, ((mkRat (52811) 500000))⟩,
    ⟨579, true, ((mkRat (6119) 40000))⟩,
    ⟨135, true, ((mkRat (50479) 500000))⟩,
    ⟨389, true, ((mkRat (171451) 1000000))⟩,
    ⟨79, true, ((mkRat (13559) 40000))⟩,
    ⟨347, true, ((mkRat (185071) 500000))⟩,
    ⟨348, true, ((mkRat (357451) 1000000))⟩,
    ⟨357, true, ((mkRat (280389) 1000000))⟩,
    ⟨358, true, ((mkRat (1261) 4000))⟩,
    ⟨45, true, ((mkRat (140033) 1000000))⟩,
    ⟨578, true, ((mkRat (92797) 500000))⟩,
    ⟨678, true, ((mkRat (15483) 125000))⟩,
    ⟨235, true, ((mkRat (49279) 500000))⟩,
    ⟨49, false, ((mkRat (260839) 500000))⟩,
    ⟨345, false, ((mkRat (640929) 1000000))⟩,
    ⟨36, true, ((mkRat (142897) 1000000))⟩,
    ⟨367, true, ((mkRat (94393) 1000000))⟩,
    ⟨689, true, ((mkRat (833) 8000))⟩,
    ⟨679, true, ((mkRat (129921) 1000000))⟩,
    ⟨37, true, ((mkRat (33029) 100000))⟩,
    ⟨78, true, ((mkRat (185797) 500000))⟩,
    ⟨357, true, ((mkRat (280393) 1000000))⟩,
    ⟨467, true, ((mkRat (315921) 1000000))⟩,
    ⟨468, true, ((mkRat (2321) 8000))⟩,
    ⟨35, true, ((mkRat (2293) 15625))⟩,
    ⟨134, true, ((mkRat (8299) 50000))⟩,
    ⟨379, true, ((mkRat (184149) 1000000))⟩,
    ⟨579, true, ((mkRat (152979) 1000000))⟩,
    ⟨245, true, ((mkRat (102541) 1000000))⟩,
    ⟨258, true, ((mkRat (143599) 1000000))⟩,
    ⟨13, true, ((mkRat (34071) 100000))⟩,
    ⟨24, true, ((mkRat (167787) 500000))⟩,
    ⟨28, true, ((mkRat (329599) 1000000))⟩,
    ⟨79, true, ((mkRat (338979) 1000000))⟩,
    ⟨347, true, ((mkRat (370149) 1000000))⟩,
    ⟨578, true, ((mkRat (185597) 1000000))⟩,
    ⟨49, false, ((mkRat (260837) 500000))⟩,
    ⟨345, false, ((mkRat (20029) 31250))⟩,
    ⟨367, true, ((mkRat (18879) 200000))⟩,
    ⟨78, true, ((mkRat (371597) 1000000))⟩,
    ⟨357, true, ((mkRat (56079) 200000))⟩,
    ⟨379, true, ((mkRat (184151) 1000000))⟩,
    ⟨568, true, ((mkRat (13203) 125000))⟩,
    ⟨579, true, ((mkRat (7649) 50000))⟩,
    ⟨389, true, ((mkRat (85727) 500000))⟩,
    ⟨68, true, ((mkRat (36453) 125000))⟩,
    ⟨347, true, ((mkRat (370151) 1000000))⟩,
    ⟨348, true, ((mkRat (178727) 500000))⟩,
    ⟨457, true, ((mkRat (351007) 1000000))⟩]
theorem bittt_node_rmmppppmmppppStage0Records_eq : bittt_node_rmmppppmmppppStage0Records = bittt_node_rmmppppmmppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmppppStage0Area0_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area1_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area2_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area3_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area4_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area5_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area6_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area7_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area8_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area9_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area10_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area11_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area12_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area13_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area14_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area15_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area16_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area17_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area18_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area19_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area20_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area21_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area22_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area23_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area24_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area25_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area26_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area27_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area28_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area29_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area30_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area31_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area32_checked :
    bittt_node_rmmppppmmppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records (384,4) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Area_checked :
    bittt_node_rmmppppmmppppStage0.area.check .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 4)] bittt_node_rmmppppmmppppStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppppStage0Area0_checked, bittt_node_rmmppppmmppppStage0Area1_checked, bittt_node_rmmppppmmppppStage0Area2_checked, bittt_node_rmmppppmmppppStage0Area3_checked, bittt_node_rmmppppmmppppStage0Area4_checked, bittt_node_rmmppppmmppppStage0Area5_checked, bittt_node_rmmppppmmppppStage0Area6_checked, bittt_node_rmmppppmmppppStage0Area7_checked, bittt_node_rmmppppmmppppStage0Area8_checked, bittt_node_rmmppppmmppppStage0Area9_checked, bittt_node_rmmppppmmppppStage0Area10_checked, bittt_node_rmmppppmmppppStage0Area11_checked, bittt_node_rmmppppmmppppStage0Area12_checked, bittt_node_rmmppppmmppppStage0Area13_checked, bittt_node_rmmppppmmppppStage0Area14_checked, bittt_node_rmmppppmmppppStage0Area15_checked, bittt_node_rmmppppmmppppStage0Area16_checked, bittt_node_rmmppppmmppppStage0Area17_checked, bittt_node_rmmppppmmppppStage0Area18_checked, bittt_node_rmmppppmmppppStage0Area19_checked, bittt_node_rmmppppmmppppStage0Area20_checked, bittt_node_rmmppppmmppppStage0Area21_checked, bittt_node_rmmppppmmppppStage0Area22_checked, bittt_node_rmmppppmmppppStage0Area23_checked, bittt_node_rmmppppmmppppStage0Area24_checked, bittt_node_rmmppppmmppppStage0Area25_checked, bittt_node_rmmppppmmppppStage0Area26_checked, bittt_node_rmmppppmmppppStage0Area27_checked, bittt_node_rmmppppmmppppStage0Area28_checked, bittt_node_rmmppppmmppppStage0Area29_checked, bittt_node_rmmppppmmppppStage0Area30_checked, bittt_node_rmmppppmmppppStage0Area31_checked, bittt_node_rmmppppmmppppStage0Area32_checked]

theorem bittt_node_rmmppppmmppppStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmppppStage0.coordinate.factors (16,3)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Factors_checked : bittt_node_rmmppppmmppppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppppStage0Factors0_checked, bittt_node_rmmppppmmppppStage0Factors1_checked, bittt_node_rmmppppmmppppStage0Factors2_checked]

def bittt_node_rmmppppmmppppStage0CutData1 : List Cut := (bittt_node_rmmppppmmppppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmppppStage0CutBox1 : Box := [((mkRat (34071) 100000), 1), ((mkRat (167787) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169007) 1000000), (mkRat (16133) 25000)), ((mkRat (7089) 40000), (mkRat (308209) 500000)), ((mkRat (98111) 250000), (mkRat (226501) 250000)), ((mkRat (107219) 500000), (mkRat (157493) 250000)), ((mkRat (740347) 1000000), 1), ((mkRat (31319) 62500), (mkRat (11027) 12500)), ((mkRat (453311) 1000000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (76981) 100000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0CutData1 = some bittt_node_rmmppppmmppppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage0CutData2 : List Cut := (bittt_node_rmmppppmmppppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmppppStage0CutBox2 : Box := [((mkRat (34071) 100000), 1), ((mkRat (167787) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169007) 1000000), (mkRat (161173) 250000)), ((mkRat (7089) 40000), (mkRat (308209) 500000)), ((mkRat (98111) 250000), (mkRat (904981) 1000000)), ((mkRat (107219) 500000), (mkRat (157493) 250000)), ((mkRat (740347) 1000000), 1), ((mkRat (31319) 62500), (mkRat (11027) 12500)), ((mkRat (97421) 200000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (182273) 250000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage0CutBox1 bittt_node_rmmppppmmppppStage0CutData2 = some bittt_node_rmmppppmmppppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage0CutData3 : List Cut := (bittt_node_rmmppppmmppppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmppppStage0CutBox3 : Box := [((mkRat (34071) 100000), 1), ((mkRat (167787) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (179553) 1000000), (mkRat (161173) 250000)), ((mkRat (17769) 100000), (mkRat (601757) 1000000)), ((mkRat (98111) 250000), (mkRat (904981) 1000000)), ((mkRat (13409) 62500), (mkRat (306391) 500000)), ((mkRat (740347) 1000000), 1), ((mkRat (31319) 62500), (mkRat (11027) 12500)), ((mkRat (97421) 200000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (182273) 250000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage0CutBox2 bittt_node_rmmppppmmppppStage0CutData3 = some bittt_node_rmmppppmmppppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage0CutData4 : List Cut := (bittt_node_rmmppppmmppppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmppppStage0CutBox4 : Box := [((mkRat (34071) 100000), 1), ((mkRat (167787) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (179553) 1000000), (mkRat (161173) 250000)), ((mkRat (17769) 100000), (mkRat (601757) 1000000)), ((mkRat (396129) 1000000), (mkRat (113103) 125000)), ((mkRat (216177) 1000000), (mkRat (306391) 500000)), ((mkRat (370301) 500000), 1), ((mkRat (31319) 62500), (mkRat (11027) 12500)), ((mkRat (97421) 200000), (mkRat (441077) 500000)), ((mkRat (7393) 10000), 1), ((mkRat (156691) 500000), (mkRat (182273) 250000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage0CutBox3 bittt_node_rmmppppmmppppStage0CutData4 = some bittt_node_rmmppppmmppppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage0CutData5 : List Cut := (bittt_node_rmmppppmmppppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmppppStage0CutBox5 : Box := [((mkRat (34071) 100000), 1), ((mkRat (167787) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (182127) 1000000), (mkRat (161173) 250000)), ((mkRat (91487) 500000), (mkRat (601423) 1000000)), ((mkRat (99231) 250000), (mkRat (113103) 125000)), ((mkRat (216177) 1000000), (mkRat (612303) 1000000)), ((mkRat (370301) 500000), 1), ((mkRat (31319) 62500), (mkRat (11027) 12500)), ((mkRat (97421) 200000), (mkRat (441077) 500000)), ((mkRat (7393) 10000), 1), ((mkRat (156691) 500000), (mkRat (182273) 250000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage0CutBox4 bittt_node_rmmppppmmppppStage0CutData5 = some bittt_node_rmmppppmmppppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage0CutData6 : List Cut := (bittt_node_rmmppppmmppppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmppppStage0CutBox6 : Box := [((mkRat (34071) 100000), 1), ((mkRat (168371) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (36551) 200000), (mkRat (161173) 250000)), ((mkRat (23033) 125000), (mkRat (601423) 1000000)), ((mkRat (99231) 250000), (mkRat (903941) 1000000)), ((mkRat (217277) 1000000), (mkRat (612303) 1000000)), ((mkRat (370301) 500000), 1), ((mkRat (31319) 62500), (mkRat (11027) 12500)), ((mkRat (97421) 200000), (mkRat (441077) 500000)), ((mkRat (7393) 10000), 1), ((mkRat (156691) 500000), (mkRat (182273) 250000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage0CutBox5 bittt_node_rmmppppmmppppStage0CutData6 = some bittt_node_rmmppppmmppppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage0CutData7 : List Cut := (bittt_node_rmmppppmmppppStage0.coordinate.updates.drop 30).take 3
def bittt_node_rmmppppmmppppStage0CutBox7 : Box := [((mkRat (34071) 100000), 1), ((mkRat (168371) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (36551) 200000), (mkRat (161173) 250000)), ((mkRat (23033) 125000), (mkRat (601341) 1000000)), ((mkRat (19873) 50000), (mkRat (903941) 1000000)), ((mkRat (217277) 1000000), (mkRat (3061) 5000)), ((mkRat (370301) 500000), 1), ((mkRat (31319) 62500), (mkRat (11027) 12500)), ((mkRat (97421) 200000), (mkRat (441077) 500000)), ((mkRat (7393) 10000), 1), ((mkRat (156691) 500000), (mkRat (182273) 250000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage0CutBox6 bittt_node_rmmppppmmppppStage0CutData7 = some bittt_node_rmmppppmmppppStage0CutBox7 := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0.coordinate.updates = some bittt_node_rmmppppmmppppStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmppppStage0CutData1 ++ (bittt_node_rmmppppmmppppStage0CutData2 ++ (bittt_node_rmmppppmmppppStage0CutData3 ++ (bittt_node_rmmppppmmppppStage0CutData4 ++ (bittt_node_rmmppppmmppppStage0CutData5 ++ (bittt_node_rmmppppmmppppStage0CutData6 ++ (bittt_node_rmmppppmmppppStage0CutData7))))))
  have hUpdates : chunks = bittt_node_rmmppppmmppppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmppppStage0CutBox7 = bittt_node_rmmppppmmppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage0Input updates = some bittt_node_rmmppppmmppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmppppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmppppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmppppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmppppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmppppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmppppStage0Cut6_checked (bittt_node_rmmppppmmppppStage0Cut7_checked))))))))

theorem bittt_node_rmmppppmmppppStage0Coordinate_checked :
    bittt_node_rmmppppmmppppStage0.coordinate.check .bittt bittt_node_rmmppppmmppppStage0Input bittt_node_rmmppppmmppppStage0Facts5 bittt_node_rmmppppmmppppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmppppStage0Factors_checked bittt_node_rmmppppmmppppStage0Cuts_checked

theorem bittt_node_rmmppppmmppppStage0_checked : bittt_node_rmmppppmmppppStage0.check .bittt bittt_node_rmmppppmmppppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmppppStage0Signs_checked bittt_node_rmmppppmmppppStage0Area_checked (bittt_node_rmmppppmmppppStage0Records_eq ▸ bittt_node_rmmppppmmppppStage0Coordinate_checked)

def bittt_node_rmmppppmmppppStage1Input : Box := [((mkRat (34071) 100000), 1), ((mkRat (168371) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (36551) 200000), (mkRat (161173) 250000)), ((mkRat (23033) 125000), (mkRat (601341) 1000000)), ((mkRat (19873) 50000), (mkRat (903941) 1000000)), ((mkRat (217277) 1000000), (mkRat (3061) 5000)), ((mkRat (370301) 500000), 1), ((mkRat (31319) 62500), (mkRat (11027) 12500)), ((mkRat (97421) 200000), (mkRat (441077) 500000)), ((mkRat (7393) 10000), 1), ((mkRat (156691) 500000), (mkRat (182273) 250000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmppppStage1Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmmppppmmppppStage1SignData1 : List SignStep := (bittt_node_rmmppppmmppppStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmppppStage1Facts1 : List SFact := bittt_node_rmmppppmmppppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppStage1Facts0
theorem bittt_node_rmmppppmmppppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts0 bittt_node_rmmppppmmppppStage1SignData1 = some bittt_node_rmmppppmmppppStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage1SignData2 : List SignStep := (bittt_node_rmmppppmmppppStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmppppStage1Facts2 : List SFact := bittt_node_rmmppppmmppppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppStage1Facts1
theorem bittt_node_rmmppppmmppppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts1 bittt_node_rmmppppmmppppStage1SignData2 = some bittt_node_rmmppppmmppppStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage1SignData3 : List SignStep := (bittt_node_rmmppppmmppppStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmppppStage1Facts3 : List SFact := bittt_node_rmmppppmmppppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppStage1Facts2
theorem bittt_node_rmmppppmmppppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts2 bittt_node_rmmppppmmppppStage1SignData3 = some bittt_node_rmmppppmmppppStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage1SignData4 : List SignStep := (bittt_node_rmmppppmmppppStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmppppStage1Facts4 : List SFact := bittt_node_rmmppppmmppppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppStage1Facts3
theorem bittt_node_rmmppppmmppppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts3 bittt_node_rmmppppmmppppStage1SignData4 = some bittt_node_rmmppppmmppppStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage1SignData5 : List SignStep := (bittt_node_rmmppppmmppppStage1.signs.drop 32).take 7
def bittt_node_rmmppppmmppppStage1Facts5 : List SFact := bittt_node_rmmppppmmppppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppStage1Facts4
theorem bittt_node_rmmppppmmppppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts4 bittt_node_rmmppppmmppppStage1SignData5 = some bittt_node_rmmppppmmppppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts0 bittt_node_rmmppppmmppppStage1.signs = some bittt_node_rmmppppmmppppStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmppppStage1SignData1 ++ (bittt_node_rmmppppmmppppStage1SignData2 ++ (bittt_node_rmmppppmmppppStage1SignData3 ++ (bittt_node_rmmppppmmppppStage1SignData4 ++ (bittt_node_rmmppppmmppppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmppppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts0 steps = some bittt_node_rmmppppmmppppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmppppStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmppppStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmppppStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmppppStage1Signs4_checked (bittt_node_rmmppppmmppppStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmppppStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmppppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmppppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmppppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmppppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmppppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmppppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmppppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmppppStage1.area.seeds (56,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Seeds_checked : bittt_node_rmmppppmmppppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppppStage1Seeds0_checked, bittt_node_rmmppppmmppppStage1Seeds1_checked, bittt_node_rmmppppmmppppStage1Seeds2_checked, bittt_node_rmmppppmmppppStage1Seeds3_checked, bittt_node_rmmppppmmppppStage1Seeds4_checked, bittt_node_rmmppppmmppppStage1Seeds5_checked, bittt_node_rmmppppmmppppStage1Seeds6_checked, bittt_node_rmmppppmmppppStage1Seeds7_checked]

def bittt_node_rmmppppmmppppStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨16, false, ((mkRat (903941) 1000000))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (406642007) 500000000))⟩,
    ⟨38, false, ((mkRat (190939847) 200000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (59587333) 62500000))⟩,
    ⟨48, false, ((mkRat (8133991) 10000000))⟩,
    ⟨78, false, ((mkRat (9448871701) 12500000000))⟩,
    ⟨79, false, ((mkRat (22659875821) 31250000000))⟩,
    ⟨345, false, ((mkRat (622840328949) 907000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (3224685321) 5000000000))⟩,
    ⟨458, false, ((mkRat (40233832959) 62500000000))⟩,
    ⟨49, false, ((mkRat (290699) 500000))⟩,
    ⟨35, true, ((mkRat (15599) 125000))⟩,
    ⟨45, true, ((mkRat (29927) 250000))⟩,
    ⟨36, true, ((mkRat (65199) 500000))⟩,
    ⟨134, true, ((mkRat (148931) 1000000))⟩,
    ⟨49, true, ((mkRat (9953) 50000))⟩,
    ⟨379, true, ((mkRat (3891) 25000))⟩,
    ⟨456, true, ((mkRat (60949) 500000))⟩,
    ⟨579, true, ((mkRat (61937) 500000))⟩,
    ⟨679, true, ((mkRat (47849) 500000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨389, true, ((mkRat (162609) 1000000))⟩,
    ⟨37, true, ((mkRat (158199) 500000))⟩,
    ⟨46, true, ((mkRat (167303) 500000))⟩,
    ⟨79, false, ((mkRat (330669) 500000))⟩,
    ⟨48, true, ((mkRat (19253) 50000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨79, true, ((mkRat (154937) 500000))⟩,
    ⟨345, true, ((mkRat (153949) 500000))⟩,
    ⟨347, true, ((mkRat (8541) 25000))⟩,
    ⟨348, true, ((mkRat (348609) 1000000))⟩,
    ⟨467, true, ((mkRat (140849) 500000))⟩,
    ⟨459, true, ((mkRat (103911) 1000000))⟩,
    ⟨16, false, ((mkRat (413793) 500000))⟩,
    ⟨368, true, ((mkRat (110959) 1000000))⟩,
    ⟨145, true, ((mkRat (99097) 1000000))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨678, true, ((mkRat (117407) 1000000))⟩,
    ⟨29, false, ((mkRat (877851) 1000000))⟩,
    ⟨49, false, ((mkRat (137631) 250000))⟩,
    ⟨358, false, ((mkRat (88543) 125000))⟩,
    ⟨457, false, ((mkRat (353681) 500000))⟩,
    ⟨35, true, ((mkRat (71043) 500000))⟩,
    ⟨345, false, ((mkRat (130283) 200000))⟩,
    ⟨36, true, ((mkRat (139931) 1000000))⟩,
    ⟨39, false, ((mkRat (839409) 1000000))⟩,
    ⟨689, true, ((mkRat (103037) 1000000))⟩,
    ⟨467, false, ((mkRat (608267) 1000000))⟩,
    ⟨379, true, ((mkRat (155791) 1000000))⟩,
    ⟨679, true, ((mkRat (621) 5000))⟩,
    ⟨79, false, ((mkRat (323821) 500000))⟩,
    ⟨46, false, ((mkRat (37921) 50000))⟩,
    ⟨37, true, ((mkRat (325931) 1000000))⟩,
    ⟨78, true, ((mkRat (352221) 1000000))⟩,
    ⟨347, true, ((mkRat (341791) 1000000))⟩,
    ⟨458, true, ((mkRat (289911) 1000000))⟩,
    ⟨467, true, ((mkRat (1551) 5000))⟩,
    ⟨468, true, ((mkRat (289037) 1000000))⟩,
    ⟨45, true, ((mkRat (27789) 200000))⟩,
    ⟨35, true, ((mkRat (146459) 1000000))⟩,
    ⟨234, true, ((mkRat (134917) 1000000))⟩,
    ⟨36, true, ((mkRat (28111) 200000))⟩,
    ⟨368, true, ((mkRat (114531) 1000000))⟩,
    ⟨134, true, ((mkRat (157283) 1000000))⟩,
    ⟨379, true, ((mkRat (10599) 62500))⟩,
    ⟨456, true, ((mkRat (62601) 500000))⟩,
    ⟨568, true, ((mkRat (12841) 125000))⟩,
    ⟨579, true, ((mkRat (14663) 100000))⟩,
    ⟨157, true, ((mkRat (135289) 1000000))⟩,
    ⟨578, true, ((mkRat (174161) 1000000))⟩,
    ⟨389, true, ((mkRat (84367) 500000))⟩,
    ⟨17, true, ((mkRat (321289) 1000000))⟩,
    ⟨46, false, ((mkRat (189449) 250000))⟩,
    ⟨37, true, ((mkRat (65311) 200000))⟩,
    ⟨46, true, ((mkRat (357147) 1000000))⟩,
    ⟨78, true, ((mkRat (360161) 1000000))⟩,
    ⟨79, true, ((mkRat (33263) 100000))⟩,
    ⟨345, true, ((mkRat (155601) 500000))⟩,
    ⟨347, true, ((mkRat (5556) 15625))⟩,
    ⟨348, true, ((mkRat (177367) 500000))⟩,
    ⟨358, true, ((mkRat (310259) 1000000))⟩,
    ⟨459, true, ((mkRat (52459) 500000))⟩,
    ⟨16, false, ((mkRat (102683) 125000))⟩,
    ⟨368, true, ((mkRat (115399) 1000000))⟩,
    ⟨45, true, ((mkRat (140709) 1000000))⟩,
    ⟨145, true, ((mkRat (50061) 500000))⟩,
    ⟨578, true, ((mkRat (90899) 500000))⟩,
    ⟨678, true, ((mkRat (122599) 1000000))⟩,
    ⟨235, true, ((mkRat (3067) 31250))⟩,
    ⟨49, false, ((mkRat (65971) 125000))⟩,
    ⟨35, true, ((mkRat (146549) 1000000))⟩,
    ⟨345, false, ((mkRat (40139) 62500))⟩,
    ⟨36, true, ((mkRat (7129) 50000))⟩,
    ⟨689, true, ((mkRat (1299) 12500))⟩,
    ⟨467, false, ((mkRat (304107) 500000))⟩,
    ⟨679, true, ((mkRat (64601) 500000))⟩,
    ⟨19, true, ((mkRat (156347) 1000000))⟩,
    ⟨79, false, ((mkRat (10119) 15625))⟩,
    ⟨37, true, ((mkRat (16429) 50000))⟩,
    ⟨78, true, ((mkRat (183899) 500000))⟩,
    ⟨458, true, ((mkRat (145459) 500000))⟩,
    ⟨467, true, ((mkRat (157601) 500000))⟩,
    ⟨468, true, ((mkRat (906) 3125))⟩,
    ⟨45, true, ((mkRat (28149) 200000))⟩,
    ⟨35, true, ((mkRat (73423) 500000))⟩,
    ⟨234, true, ((mkRat (68247) 500000))⟩,
    ⟨36, true, ((mkRat (142623) 1000000))⟩,
    ⟨368, true, ((mkRat (116139) 1000000))⟩,
    ⟨134, true, ((mkRat (32813) 200000))⟩,
    ⟨379, true, ((mkRat (90453) 500000))⟩,
    ⟨456, true, ((mkRat (6279) 50000))⟩,
    ⟨568, true, ((mkRat (6569) 62500))⟩,
    ⟨579, true, ((mkRat (30457) 200000))⟩,
    ⟨135, true, ((mkRat (50427) 500000))⟩,
    ⟨157, true, ((mkRat (68573) 500000))⟩,
    ⟨578, true, ((mkRat (182093) 1000000))⟩,
    ⟨389, true, ((mkRat (170079) 1000000))⟩,
    ⟨17, true, ((mkRat (161573) 500000))⟩,
    ⟨46, false, ((mkRat (47233) 62500))⟩,
    ⟨37, true, ((mkRat (328623) 1000000))⟩,
    ⟨46, true, ((mkRat (14373) 40000))⟩,
    ⟨78, true, ((mkRat (368093) 1000000))⟩,
    ⟨79, true, ((mkRat (67657) 200000))⟩,
    ⟨345, true, ((mkRat (15579) 50000))⟩,
    ⟨347, true, ((mkRat (183453) 500000))⟩,
    ⟨348, true, ((mkRat (356079) 1000000))⟩,
    ⟨358, true, ((mkRat (314243) 1000000))⟩,
    ⟨459, true, ((mkRat (105007) 1000000))⟩,
    ⟨16, false, ((mkRat (820217) 1000000))⟩,
    ⟨368, true, ((mkRat (116333) 1000000))⟩,
    ⟨45, true, ((mkRat (28173) 200000))⟩,
    ⟨145, true, ((mkRat (100873) 1000000))⟩,
    ⟨578, true, ((mkRat (92217) 500000))⟩,
    ⟨678, true, ((mkRat (61739) 500000))⟩,
    ⟨235, true, ((mkRat (6147) 62500))⟩,
    ⟨49, false, ((mkRat (522113) 1000000))⟩,
    ⟨35, true, ((mkRat (36713) 250000))⟩,
    ⟨345, false, ((mkRat (80073) 125000))⟩,
    ⟨36, true, ((mkRat (142989) 1000000))⟩,
    ⟨367, true, ((mkRat (23443) 250000))⟩,
    ⟨689, true, ((mkRat (52057) 500000))⟩,
    ⟨467, false, ((mkRat (608203) 1000000))⟩,
    ⟨679, true, ((mkRat (16259) 125000))⟩,
    ⟨19, true, ((mkRat (19579) 125000))⟩,
    ⟨79, false, ((mkRat (64761) 100000))⟩,
    ⟨37, true, ((mkRat (329761) 1000000))⟩,
    ⟨78, true, ((mkRat (185217) 500000))⟩,
    ⟨357, true, ((mkRat (69943) 250000))⟩,
    ⟨458, true, ((mkRat (291007) 1000000))⟩,
    ⟨467, true, ((mkRat (39509) 125000))⟩,
    ⟨468, true, ((mkRat (145057) 500000))⟩,
    ⟨45, true, ((mkRat (140867) 1000000))⟩,
    ⟨35, true, ((mkRat (147017) 1000000))⟩,
    ⟨234, true, ((mkRat (34447) 250000))⟩,
    ⟨36, true, ((mkRat (143013) 1000000))⟩,
    ⟨368, true, ((mkRat (116473) 1000000))⟩,
    ⟨367, true, ((mkRat (23471) 250000))⟩,
    ⟨134, true, ((mkRat (82921) 500000))⟩,
    ⟨379, true, ((mkRat (183873) 1000000))⟩,
    ⟨456, true, ((mkRat (125623) 1000000))⟩,
    ⟨568, true, ((mkRat (21099) 200000))⟩,
    ⟨579, true, ((mkRat (7671) 50000))⟩,
    ⟨135, true, ((mkRat (100923) 1000000))⟩,
    ⟨157, true, ((mkRat (1109) 8000))⟩,
    ⟨389, true, ((mkRat (171183) 1000000))⟩,
    ⟨17, true, ((mkRat (2597) 8000))⟩,
    ⟨46, false, ((mkRat (377669) 500000))⟩,
    ⟨37, true, ((mkRat (329897) 1000000))⟩,
    ⟨46, true, ((mkRat (35949) 100000))⟩,
    ⟨79, true, ((mkRat (16971) 50000))⟩,
    ⟨345, true, ((mkRat (311623) 1000000))⟩,
    ⟨347, true, ((mkRat (369873) 1000000))⟩,
    ⟨348, true, ((mkRat (357183) 1000000))⟩,
    ⟨357, true, ((mkRat (69971) 250000))⟩,
    ⟨358, true, ((mkRat (39371) 125000))⟩,
    ⟨459, true, ((mkRat (4201) 40000))⟩,
    ⟨16, false, ((mkRat (409991) 500000))⟩,
    ⟨368, true, ((mkRat (14579) 125000))⟩,
    ⟨45, true, ((mkRat (70467) 500000))⟩,
    ⟨145, true, ((mkRat (10107) 100000))⟩,
    ⟨578, true, ((mkRat (46303) 250000))⟩,
    ⟨678, true, ((mkRat (123737) 1000000))⟩,
    ⟨235, true, ((mkRat (49257) 500000))⟩,
    ⟨49, false, ((mkRat (260489) 500000))⟩,
    ⟨35, true, ((mkRat (36759) 250000))⟩,
    ⟨345, false, ((mkRat (128031) 200000))⟩,
    ⟨36, true, ((mkRat (143111) 1000000))⟩,
    ⟨367, true, ((mkRat (47197) 500000))⟩,
    ⟨689, true, ((mkRat (104273) 1000000))⟩,
    ⟨467, false, ((mkRat (3041) 5000))⟩,
    ⟨679, true, ((mkRat (130241) 1000000))⟩,
    ⟨19, true, ((mkRat (156859) 1000000))⟩,
    ⟨79, false, ((mkRat (647609) 1000000))⟩,
    ⟨37, true, ((mkRat (66101) 200000))⟩,
    ⟨78, true, ((mkRat (92803) 250000))⟩,
    ⟨357, true, ((mkRat (140197) 500000))⟩,
    ⟨458, true, ((mkRat (11641) 40000))⟩,
    ⟨467, true, ((mkRat (316241) 1000000))⟩,
    ⟨468, true, ((mkRat (290273) 1000000))⟩,
    ⟨45, true, ((mkRat (140941) 1000000))⟩,
    ⟨35, true, ((mkRat (36781) 250000))⟩,
    ⟨234, true, ((mkRat (8633) 62500))⟩,
    ⟨36, true, ((mkRat (35781) 250000))⟩,
    ⟨368, true, ((mkRat (1823) 15625))⟩,
    ⟨367, true, ((mkRat (94469) 1000000))⟩,
    ⟨134, true, ((mkRat (166203) 1000000))⟩,
    ⟨379, true, ((mkRat (46119) 250000))⟩,
    ⟨456, true, ((mkRat (31407) 250000))⟩,
    ⟨568, true, ((mkRat (105617) 1000000))⟩,
    ⟨579, true, ((mkRat (76883) 500000))⟩,
    ⟨135, true, ((mkRat (50489) 500000))⟩,
    ⟨157, true, ((mkRat (139083) 1000000))⟩,
    ⟨389, true, ((mkRat (171473) 1000000))⟩,
    ⟨17, true, ((mkRat (325083) 1000000))⟩,
    ⟨46, false, ((mkRat (755227) 1000000))⟩,
    ⟨37, true, ((mkRat (330593) 1000000))⟩,
    ⟨46, true, ((mkRat (359569) 1000000))⟩,
    ⟨79, true, ((mkRat (169883) 500000))⟩,
    ⟨345, true, ((mkRat (77907) 250000))⟩,
    ⟨347, true, ((mkRat (92619) 250000))⟩,
    ⟨348, true, ((mkRat (357473) 1000000))⟩,
    ⟨357, true, ((mkRat (280469) 1000000))⟩,
    ⟨358, true, ((mkRat (315289) 1000000))⟩,
    ⟨459, true, ((mkRat (105029) 1000000))⟩,
    ⟨16, false, ((mkRat (163983) 200000))⟩,
    ⟨368, true, ((mkRat (58357) 500000))⟩,
    ⟨45, true, ((mkRat (140977) 1000000))⟩,
    ⟨145, true, ((mkRat (10111) 100000))⟩,
    ⟨578, true, ((mkRat (185471) 1000000))⟩,
    ⟨678, true, ((mkRat (123823) 1000000))⟩,
    ⟨235, true, ((mkRat (98557) 1000000))⟩,
    ⟨49, false, ((mkRat (65079) 125000))⟩,
    ⟨35, true, ((mkRat (2299) 15625))⟩,
    ⟨345, false, ((mkRat (160017) 250000))⟩,
    ⟨36, true, ((mkRat (28629) 200000))⟩,
    ⟨367, true, ((mkRat (4729) 50000))⟩,
    ⟨689, true, ((mkRat (20863) 200000))⟩,
    ⟨467, false, ((mkRat (608199) 1000000))⟩,
    ⟨679, true, ((mkRat (3257) 25000))⟩,
    ⟨19, true, ((mkRat (156929) 1000000))⟩,
    ⟨79, false, ((mkRat (80951) 125000))⟩,
    ⟨37, true, ((mkRat (13229) 40000))⟩,
    ⟨78, true, ((mkRat (371471) 1000000))⟩,
    ⟨357, true, ((mkRat (14029) 50000))⟩,
    ⟨458, true, ((mkRat (291029) 1000000))⟩,
    ⟨467, true, ((mkRat (7907) 25000))⟩,
    ⟨468, true, ((mkRat (58063) 200000))⟩,
    ⟨45, true, ((mkRat (70491) 500000))⟩,
    ⟨35, true, ((mkRat (36789) 250000))⟩,
    ⟨234, true, ((mkRat (138197) 1000000))⟩,
    ⟨36, true, ((mkRat (35787) 250000))⟩,
    ⟨368, true, ((mkRat (116723) 1000000))⟩,
    ⟨367, true, ((mkRat (23649) 250000))⟩,
    ⟨134, true, ((mkRat (166313) 1000000))⟩,
    ⟨379, true, ((mkRat (9233) 50000))⟩,
    ⟨456, true, ((mkRat (125629) 1000000))⟩,
    ⟨568, true, ((mkRat (13207) 125000))⟩,
    ⟨579, true, ((mkRat (76939) 500000))⟩,
    ⟨135, true, ((mkRat (100993) 1000000))⟩,
    ⟨157, true, ((mkRat (69593) 500000))⟩,
    ⟨389, true, ((mkRat (42883) 250000))⟩,
    ⟨17, true, ((mkRat (162593) 500000))⟩,
    ⟨46, false, ((mkRat (755203) 1000000))⟩,
    ⟨37, true, ((mkRat (41343) 125000))⟩,
    ⟨46, true, ((mkRat (359611) 1000000))⟩,
    ⟨79, true, ((mkRat (169939) 500000))⟩,
    ⟨347, true, ((mkRat (18533) 50000))⟩,
    ⟨348, true, ((mkRat (89383) 250000))⟩,
    ⟨357, true, ((mkRat (70149) 250000))⟩,
    ⟨358, true, ((mkRat (315379) 1000000))⟩,
    ⟨459, true, ((mkRat (10503) 100000))⟩,
    ⟨368, true, ((mkRat (116731) 1000000))⟩,
    ⟨45, true, ((mkRat (14099) 100000))⟩,
    ⟨145, true, ((mkRat (50561) 500000))⟩,
    ⟨578, true, ((mkRat (185557) 1000000))⟩,
    ⟨678, true, ((mkRat (30963) 250000))⟩,
    ⟨235, true, ((mkRat (19713) 200000))⟩,
    ⟨49, false, ((mkRat (13013) 25000))⟩,
    ⟨35, true, ((mkRat (73579) 500000))⟩,
    ⟨345, false, ((mkRat (640041) 1000000))⟩,
    ⟨36, true, ((mkRat (71577) 500000))⟩,
    ⟨367, true, ((mkRat (94629) 1000000))⟩,
    ⟨689, true, ((mkRat (26081) 250000))⟩,
    ⟨467, false, ((mkRat (304099) 500000))⟩,
    ⟨679, true, ((mkRat (13029) 100000))⟩,
    ⟨19, true, ((mkRat (31389) 200000))⟩,
    ⟨37, true, ((mkRat (330783) 1000000))⟩,
    ⟨78, true, ((mkRat (371557) 1000000))⟩,
    ⟨357, true, ((mkRat (280629) 1000000))⟩,
    ⟨458, true, ((mkRat (29103) 100000))⟩,
    ⟨467, true, ((mkRat (31629) 100000))⟩,
    ⟨468, true, ((mkRat (72581) 250000))⟩,
    ⟨35, true, ((mkRat (36791) 250000))⟩,
    ⟨234, true, ((mkRat (69109) 500000))⟩,
    ⟨36, true, ((mkRat (28631) 200000))⟩,
    ⟨368, true, ((mkRat (58367) 500000))⟩,
    ⟨367, true, ((mkRat (47317) 500000))⟩,
    ⟨134, true, ((mkRat (166349) 1000000))⟩,
    ⟨379, true, ((mkRat (2309) 12500))⟩,
    ⟨568, true, ((mkRat (26417) 250000))⟩,
    ⟨579, true, ((mkRat (76957) 500000))⟩,
    ⟨135, true, ((mkRat (25249) 250000))⟩,
    ⟨157, true, ((mkRat (8701) 62500))⟩,
    ⟨389, true, ((mkRat (3431) 20000))⟩,
    ⟨17, true, ((mkRat (10163) 31250))⟩,
    ⟨46, false, ((mkRat (188799) 250000))⟩,
    ⟨37, true, ((mkRat (330789) 1000000))⟩,
    ⟨79, true, ((mkRat (169957) 500000))⟩,
    ⟨347, true, ((mkRat (2317) 6250))⟩,
    ⟨348, true, ((mkRat (7151) 20000))⟩,
    ⟨357, true, ((mkRat (140317) 500000))⟩,
    ⟨358, true, ((mkRat (157701) 500000))⟩,
    ⟨45, true, ((mkRat (140993) 1000000))⟩,
    ⟨145, true, ((mkRat (50563) 500000))⟩,
    ⟨578, true, ((mkRat (37117) 200000))⟩,
    ⟨678, true, ((mkRat (123861) 1000000))⟩,
    ⟨235, true, ((mkRat (12321) 125000))⟩,
    ⟨49, false, ((mkRat (130121) 250000))⟩,
    ⟨35, true, ((mkRat (29433) 200000))⟩,
    ⟨345, false, ((mkRat (20001) 31250))⟩,
    ⟨36, true, ((mkRat (143157) 1000000))⟩,
    ⟨367, true, ((mkRat (18929) 200000))⟩,
    ⟨689, true, ((mkRat (52163) 500000))⟩,
    ⟨679, true, ((mkRat (130293) 1000000))⟩,
    ⟨19, true, ((mkRat (156949) 1000000))⟩,
    ⟨37, true, ((mkRat (165401) 500000))⟩,
    ⟨78, true, ((mkRat (74317) 200000))⟩,
    ⟨357, true, ((mkRat (56129) 200000))⟩,
    ⟨467, true, ((mkRat (316293) 1000000))⟩,
    ⟨468, true, ((mkRat (145163) 500000))⟩,
    ⟨35, true, ((mkRat (147167) 1000000))⟩,
    ⟨234, true, ((mkRat (5529) 40000))⟩,
    ⟨36, true, ((mkRat (71579) 500000))⟩,
    ⟨368, true, ((mkRat (116737) 1000000))⟩,
    ⟨367, true, ((mkRat (47323) 500000))⟩,
    ⟨379, true, ((mkRat (184739) 1000000))⟩,
    ⟨568, true, ((mkRat (13209) 125000))⟩,
    ⟨579, true, ((mkRat (6157) 40000))⟩,
    ⟨135, true, ((mkRat (100997) 1000000))⟩,
    ⟨157, true, ((mkRat (5569) 40000))⟩,
    ⟨389, true, ((mkRat (34311) 200000))⟩,
    ⟨17, true, ((mkRat (13009) 40000))⟩,
    ⟨46, false, ((mkRat (755193) 1000000))⟩,
    ⟨79, true, ((mkRat (13597) 40000))⟩,
    ⟨347, true, ((mkRat (370739) 1000000))⟩,
    ⟨357, true, ((mkRat (140323) 500000))⟩,
    ⟨358, true, ((mkRat (315409) 1000000))⟩,
    ⟨45, true, ((mkRat (70497) 500000))⟩,
    ⟨578, true, ((mkRat (37119) 200000))⟩,
    ⟨678, true, ((mkRat (24773) 200000))⟩,
    ⟨235, true, ((mkRat (98569) 1000000))⟩,
    ⟨49, false, ((mkRat (520473) 1000000))⟩,
    ⟨345, false, ((mkRat (640029) 1000000))⟩,
    ⟨367, true, ((mkRat (1893) 20000))⟩,
    ⟨689, true, ((mkRat (104327) 1000000))⟩,
    ⟨679, true, ((mkRat (65147) 500000))⟩,
    ⟨19, true, ((mkRat (156951) 1000000))⟩,
    ⟨78, true, ((mkRat (74319) 200000))⟩,
    ⟨357, true, ((mkRat (5613) 20000))⟩,
    ⟨467, true, ((mkRat (158147) 500000))⟩,
    ⟨468, true, ((mkRat (290327) 1000000))⟩,
    ⟨379, true, ((mkRat (36949) 200000))⟩,
    ⟨568, true, ((mkRat (52837) 500000))⟩,
    ⟨579, true, ((mkRat (153929) 1000000))⟩,
    ⟨135, true, ((mkRat (50499) 500000))⟩,
    ⟨68, true, ((mkRat (145837) 500000))⟩,
    ⟨79, true, ((mkRat (339929) 1000000))⟩,
    ⟨347, true, ((mkRat (74149) 200000))⟩,
    ⟨578, true, ((mkRat (92799) 500000))⟩,
    ⟨49, false, ((mkRat (520469) 1000000))⟩,
    ⟨367, true, ((mkRat (94651) 1000000))⟩,
    ⟨37, true, ((mkRat (330809) 1000000))⟩,
    ⟨78, true, ((mkRat (185799) 500000))⟩,
    ⟨357, true, ((mkRat (280651) 1000000))⟩,
    ⟨35, true, ((mkRat (4599) 31250))⟩,
    ⟨379, true, ((mkRat (184747) 1000000))⟩,
    ⟨579, true, ((mkRat (153931) 1000000))⟩,
    ⟨389, true, ((mkRat (85779) 500000))⟩,
    ⟨13, true, ((mkRat (170583) 500000))⟩,
    ⟨347, true, ((mkRat (370747) 1000000))⟩,
    ⟨348, true, ((mkRat (178779) 500000))⟩,
    ⟨457, true, ((mkRat (351961) 1000000))⟩,
    ⟨345, false, ((mkRat (160007) 250000))⟩,
    ⟨367, true, ((mkRat (23663) 250000))⟩]
theorem bittt_node_rmmppppmmppppStage1Records_eq : bittt_node_rmmppppmmppppStage1Records = bittt_node_rmmppppmmppppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmppppStage1Area0_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area1_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area2_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area3_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area4_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area5_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area6_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area7_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area8_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area9_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area10_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area11_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area12_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area13_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area14_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area15_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area16_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area17_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area18_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area19_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area20_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area21_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area22_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area23_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area24_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area25_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area26_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area27_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area28_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area29_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area30_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area31_checked :
    bittt_node_rmmppppmmppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records (372,2) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Area_checked :
    bittt_node_rmmppppmmppppStage1.area.check .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmppppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 2)] bittt_node_rmmppppmmppppStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmppppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppppStage1Area0_checked, bittt_node_rmmppppmmppppStage1Area1_checked, bittt_node_rmmppppmmppppStage1Area2_checked, bittt_node_rmmppppmmppppStage1Area3_checked, bittt_node_rmmppppmmppppStage1Area4_checked, bittt_node_rmmppppmmppppStage1Area5_checked, bittt_node_rmmppppmmppppStage1Area6_checked, bittt_node_rmmppppmmppppStage1Area7_checked, bittt_node_rmmppppmmppppStage1Area8_checked, bittt_node_rmmppppmmppppStage1Area9_checked, bittt_node_rmmppppmmppppStage1Area10_checked, bittt_node_rmmppppmmppppStage1Area11_checked, bittt_node_rmmppppmmppppStage1Area12_checked, bittt_node_rmmppppmmppppStage1Area13_checked, bittt_node_rmmppppmmppppStage1Area14_checked, bittt_node_rmmppppmmppppStage1Area15_checked, bittt_node_rmmppppmmppppStage1Area16_checked, bittt_node_rmmppppmmppppStage1Area17_checked, bittt_node_rmmppppmmppppStage1Area18_checked, bittt_node_rmmppppmmppppStage1Area19_checked, bittt_node_rmmppppmmppppStage1Area20_checked, bittt_node_rmmppppmmppppStage1Area21_checked, bittt_node_rmmppppmmppppStage1Area22_checked, bittt_node_rmmppppmmppppStage1Area23_checked, bittt_node_rmmppppmmppppStage1Area24_checked, bittt_node_rmmppppmmppppStage1Area25_checked, bittt_node_rmmppppmmppppStage1Area26_checked, bittt_node_rmmppppmmppppStage1Area27_checked, bittt_node_rmmppppmmppppStage1Area28_checked, bittt_node_rmmppppmmppppStage1Area29_checked, bittt_node_rmmppppmmppppStage1Area30_checked, bittt_node_rmmppppmmppppStage1Area31_checked]

theorem bittt_node_rmmppppmmppppStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmppppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmppppStage1.coordinate.factors (8,7)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Factors_checked : bittt_node_rmmppppmmppppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppppStage1Factors0_checked, bittt_node_rmmppppmmppppStage1Factors1_checked]

def bittt_node_rmmppppmmppppStage1CutData1 : List Cut := (bittt_node_rmmppppmmppppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmppppStage1CutBox1 : Box := [((mkRat (170583) 500000), 1), ((mkRat (84511) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (36551) 200000), (mkRat (40273) 62500)), ((mkRat (23033) 125000), (mkRat (601341) 1000000)), ((mkRat (19873) 50000), (mkRat (903941) 1000000)), ((mkRat (217277) 1000000), (mkRat (3061) 5000)), ((mkRat (370301) 500000), 1), ((mkRat (501761) 1000000), (mkRat (11027) 12500)), ((mkRat (24361) 50000), (mkRat (441077) 500000)), ((mkRat (7393) 10000), 1), ((mkRat (156691) 500000), (mkRat (182273) 250000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1CutData1 = some bittt_node_rmmppppmmppppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage1CutData2 : List Cut := (bittt_node_rmmppppmmppppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmppppStage1CutBox2 : Box := [((mkRat (170583) 500000), 1), ((mkRat (84511) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (182989) 1000000), (mkRat (40273) 62500)), ((mkRat (184699) 1000000), (mkRat (601341) 1000000)), ((mkRat (19873) 50000), (mkRat (90281) 100000)), ((mkRat (4353) 20000), (mkRat (3061) 5000)), ((mkRat (370301) 500000), 1), ((mkRat (501761) 1000000), (mkRat (11027) 12500)), ((mkRat (24361) 50000), (mkRat (441077) 500000)), ((mkRat (7393) 10000), 1), ((mkRat (156691) 500000), (mkRat (728977) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage1CutBox1 bittt_node_rmmppppmmppppStage1CutData2 = some bittt_node_rmmppppmmppppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage1CutData3 : List Cut := (bittt_node_rmmppppmmppppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmppppStage1CutBox3 : Box := [((mkRat (170583) 500000), 1), ((mkRat (84511) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (182989) 1000000), (mkRat (40273) 62500)), ((mkRat (184699) 1000000), (mkRat (600259) 1000000)), ((mkRat (397717) 1000000), (mkRat (90281) 100000)), ((mkRat (4353) 20000), (mkRat (611719) 1000000)), ((mkRat (740663) 1000000), 1), ((mkRat (501761) 1000000), (mkRat (11027) 12500)), ((mkRat (24361) 50000), (mkRat (441077) 500000)), ((mkRat (739311) 1000000), 1), ((mkRat (156691) 500000), (mkRat (728977) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage1CutBox2 bittt_node_rmmppppmmppppStage1CutData3 = some bittt_node_rmmppppmmppppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage1CutData4 : List Cut := (bittt_node_rmmppppmmppppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmppppStage1CutBox4 : Box := [((mkRat (170583) 500000), 1), ((mkRat (338511) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (91523) 500000), (mkRat (40273) 62500)), ((mkRat (11551) 62500), (mkRat (600259) 1000000)), ((mkRat (397717) 1000000), (mkRat (180517) 200000)), ((mkRat (217763) 1000000), (mkRat (611719) 1000000)), ((mkRat (740663) 1000000), 1), ((mkRat (501761) 1000000), (mkRat (11027) 12500)), ((mkRat (24361) 50000), (mkRat (441077) 500000)), ((mkRat (739311) 1000000), 1), ((mkRat (156691) 500000), (mkRat (728977) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage1CutBox3 bittt_node_rmmppppmmppppStage1CutData4 = some bittt_node_rmmppppmmppppStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage1CutData5 : List Cut := (bittt_node_rmmppppmmppppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmppppStage1CutBox5 : Box := [((mkRat (170583) 500000), 1), ((mkRat (33863) 100000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (91523) 500000), (mkRat (40273) 62500)), ((mkRat (11551) 62500), (mkRat (600259) 1000000)), ((mkRat (99443) 250000), (mkRat (225631) 250000)), ((mkRat (3403) 15625), (mkRat (122337) 200000)), ((mkRat (740663) 1000000), 1), ((mkRat (501761) 1000000), (mkRat (11027) 12500)), ((mkRat (24361) 50000), (mkRat (441077) 500000)), ((mkRat (739311) 1000000), 1), ((mkRat (156691) 500000), (mkRat (728977) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage1CutBox4 bittt_node_rmmppppmmppppStage1CutData5 = some bittt_node_rmmppppmmppppStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmppppStage1CutData6 : List Cut := (bittt_node_rmmppppmmppppStage1.coordinate.updates.drop 25).take 3
def bittt_node_rmmppppmmppppStage1CutBox6 : Box := [((mkRat (170583) 500000), 1), ((mkRat (33863) 100000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (9153) 50000), (mkRat (40273) 62500)), ((mkRat (36969) 200000), (mkRat (600259) 1000000)), ((mkRat (198893) 500000), (mkRat (225631) 250000)), ((mkRat (3403) 15625), (mkRat (122337) 200000)), ((mkRat (740663) 1000000), 1), ((mkRat (501761) 1000000), (mkRat (11027) 12500)), ((mkRat (24361) 50000), (mkRat (441077) 500000)), ((mkRat (739311) 1000000), 1), ((mkRat (156691) 500000), (mkRat (728977) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage1CutBox5 bittt_node_rmmppppmmppppStage1CutData6 = some bittt_node_rmmppppmmppppStage1CutBox6 := by
  decide +kernel

theorem bittt_node_rmmppppmmppppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1.coordinate.updates = some bittt_node_rmmppppmmppppStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmppppStage1CutData1 ++ (bittt_node_rmmppppmmppppStage1CutData2 ++ (bittt_node_rmmppppmmppppStage1CutData3 ++ (bittt_node_rmmppppmmppppStage1CutData4 ++ (bittt_node_rmmppppmmppppStage1CutData5 ++ (bittt_node_rmmppppmmppppStage1CutData6)))))
  have hUpdates : chunks = bittt_node_rmmppppmmppppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmppppStage1CutBox6 = bittt_node_rmmppppmmppppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage1Input updates = some bittt_node_rmmppppmmppppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmppppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmppppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmppppStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmppppStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmppppStage1Cut5_checked (bittt_node_rmmppppmmppppStage1Cut6_checked)))))))

theorem bittt_node_rmmppppmmppppStage1Coordinate_checked :
    bittt_node_rmmppppmmppppStage1.coordinate.check .bittt bittt_node_rmmppppmmppppStage1Input bittt_node_rmmppppmmppppStage1Facts5 bittt_node_rmmppppmmppppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmppppStage1Factors_checked bittt_node_rmmppppmmppppStage1Cuts_checked

theorem bittt_node_rmmppppmmppppStage1_checked : bittt_node_rmmppppmmppppStage1.check .bittt bittt_node_rmmppppmmppppStage1Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmppppStage1Signs_checked bittt_node_rmmppppmmppppStage1Area_checked (bittt_node_rmmppppmmppppStage1Records_eq ▸ bittt_node_rmmppppmmppppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
