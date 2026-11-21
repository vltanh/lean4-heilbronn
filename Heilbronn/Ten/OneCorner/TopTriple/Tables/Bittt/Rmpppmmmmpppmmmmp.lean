module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmpppmmmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmpppmmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (8923961193) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-61462359711) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-5604950239) 62500000000)),
    .box (1, 5, 8) true ((mkRat (51826675989) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (4147698051) 62500000000)),
    .box (2, 5, 7) false ((mkRat (19011834021) 250000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 8, ((0, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 8, ((5, 6, 8), true)⟩ 7 8 true,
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
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 6, 8), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(2, 3, 8), [6], 9, ((2, 8, 9), true)⟩ true ((mkRat (26822127447) 40000000000)),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨2, 0, 6, 8, 9⟩ ((2, 6, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 1, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (31849) 100000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 2, 9) true, ((mkRat (5061474929) 50000000000))),
    (.floor (0, 3, 4) true, ((mkRat (438974572361) 500000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (2, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (939520246077) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (978187) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (148843868481) 500000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (978187) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (431148636681) 500000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (385199775963) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (960471) 1000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (960471) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (1238493317) 1250000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (29873243883) 40000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (38328215677) 40000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (1877896309) 1953125000))),
    (.cap (0, 4, 8) false .box, ((mkRat (25361646497) 31250000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (23686827459) 25000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (90568317) 100000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (392463) 500000))),
    (.cap (1, 5, 7) true .box, ((mkRat (168970255439) 250000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (8760017601) 15625000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (385556229577) 500000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (26822127447) 40000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (439254522459) 500000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (393227) 500000))),
    (.cap (2, 7, 8) true .box, ((mkRat (39729025319) 62500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11098461177) 15625000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (14206111829) 20000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (771259954973) 1000000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (638867773763) 1000000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (14619786633) 31250000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [47, 9, 24], ⟨areaIndex (0, 2, 8), true, ((mkRat (287229) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [73, 48, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (160959) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [75, 57, 24], ⟨areaIndex (0, 3, 9), false, ((mkRat (386103) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [85, 46, 60], ⟨areaIndex (2, 4, 9), false, ((mkRat (50651) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 15, 6, 11, 73], ⟨areaIndex (0, 2, 5), true, ((mkRat (98413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [25, 2, 26, 0, 65], ⟨areaIndex (1, 3, 5), true, ((mkRat (48157) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [28, 1, 31, 0, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (104939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [27, 29, 26, 30, 81], ⟨areaIndex (1, 2, 4), true, ((mkRat (108289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 7⟩), [39, 26, 40, 100, 78], ⟨areaIndex (2, 4, 5), true, ((mkRat (100007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [99, 11, 98, 10, 66], ⟨areaIndex (3, 4, 5), true, ((mkRat (931) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [38, 10, 51, 5, 95], ⟨areaIndex (2, 3, 4), true, ((mkRat (65681) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [38, 10, 51, 5, 83], ⟨areaIndex (0, 3, 9), true, ((mkRat (328871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [102, 12, 52, 10, 74], ⟨areaIndex (3, 4, 6), true, ((mkRat (123819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [53, 12, 52, 14, 74], ⟨areaIndex (3, 6, 8), true, ((mkRat (121163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [50, 1, 31, 10, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (132577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 29, 101, 30, 91], ⟨areaIndex (1, 2, 4), true, ((mkRat (115583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 31, 59, 108, 86], ⟨areaIndex (1, 4, 7), true, ((mkRat (19147) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [45, 109, 59, 27, 85], ⟨areaIndex (1, 7, 8), true, ((mkRat (103871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [39, 33, 46, 109, 78], ⟨areaIndex (4, 7, 9), true, ((mkRat (9631) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 4, 7⟩), [38, 111, 46, 51, 96], ⟨areaIndex (3, 7, 9), true, ((mkRat (104277) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [108, 11, 29, 5, 26, 10, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (62639) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [25, 15, 35, 1, 26, 10, 71], ⟨areaIndex (1, 3, 5), true, ((mkRat (139039) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [26, 16, 40, 1, 27, 15, 71], ⟨areaIndex (1, 5, 7), true, ((mkRat (161411) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [50, 2, 17, 114, 14, 29, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (65241) 500000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 4 9), [103, 33, 51, 27, 38, 109, 80], ⟨areaIndex (2, 4, 9), true, ((mkRat (31033) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [51, 97, 18, 35, 104, 113, 73], ⟨areaIndex (2, 5, 9), true, ((mkRat (16173) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [10, 44, 51, 7, 18, 36, 95], ⟨areaIndex (2, 4, 6), true, ((mkRat (18817) 125000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [107, 46, 51, 27, 32, 37, 85], ⟨areaIndex (1, 3, 9), true, ((mkRat (125417) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [11, 43, 52, 93, 12, 41, 84], ⟨areaIndex (0, 5, 6), true, ((mkRat (58613) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [93, 51, 47, 10, 24, 103, 89], ⟨areaIndex (0, 2, 9), true, ((mkRat (97777) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [22, 51, 64, 10, 24, 105, 89], ⟨areaIndex (0, 6, 9), true, ((mkRat (16769) 100000))⟩⟩,
    ⟨.relation (.six 3 4 1 2 7 9), [27, 51, 46, 107, 33, 103, 88], ⟨areaIndex (1, 2, 9), true, ((mkRat (92969) 500000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 50, 45, 105, 43, 49, 83], ⟨areaIndex (6, 7, 8), true, ((mkRat (112097) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 58, 107, 123, 1, 55, 73], ⟨areaIndex (1, 6, 9), true, ((mkRat (96309) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 64, 105, 24, 12, 61, 94], ⟨areaIndex (3, 8, 9), true, ((mkRat (31627) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [47, 122, 24], ⟨areaIndex (0, 2, 8), true, ((mkRat (190777) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [52, 12, 121], ⟨areaIndex (0, 3, 5), true, ((mkRat (151613) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [55, 12, 123], ⟨areaIndex (0, 3, 9), true, ((mkRat (35369) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [127, 75, 24], ⟨areaIndex (0, 3, 9), false, ((mkRat (369349) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [24, 123, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (35369) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 124, 34], ⟨areaIndex (1, 2, 8), true, ((mkRat (185969) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [34, 126, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (282309) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [36, 119, 105], ⟨areaIndex (2, 3, 4), true, ((mkRat (73471) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [36, 43, 106], ⟨areaIndex (2, 3, 8), true, ((mkRat (307163) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [117, 47, 61], ⟨areaIndex (2, 4, 8), true, ((mkRat (68233) 200000))⟩⟩,
    ⟨.relation (.affine (2, 5, 8, 9)), [47, 118, 62], ⟨areaIndex (2, 5, 8), true, ((mkRat (39423) 125000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 125], ⟨areaIndex (2, 7, 8), true, ((mkRat (298097) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [51, 112, 111], ⟨areaIndex (3, 4, 7), true, ((mkRat (293587) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [51, 127, 61], ⟨areaIndex (3, 4, 8), true, ((mkRat (78127) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [65, 26, 97, 2, 10, 107, 135], ⟨areaIndex (3, 4, 5), true, ((mkRat (114799) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 26, 97, 2, 130, 120, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (32643) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [66, 114, 129, 2, 17, 31, 141], ⟨areaIndex (4, 5, 8), true, ((mkRat (140307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [66, 114, 129, 2, 18, 32, 51], ⟨areaIndex (4, 5, 9), true, ((mkRat (119437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [68, 33, 23, 4, 1, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (384909) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [71, 113, 15, 97, 14, 136, 141], ⟨areaIndex (3, 5, 8), true, ((mkRat (358167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [73, 142, 15, 129, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (106201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 142, 15, 129, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (668197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 8, false⟩, [149, 52, 121, 12, 75, 19], ⟨areaIndex (0, 6, 8), false, ((mkRat (135707) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [149, 52, 121, 12, 0, 114], ⟨areaIndex (1, 3, 6), true, ((mkRat (57971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [149, 52, 121, 12, 10, 142], ⟨areaIndex (3, 4, 6), true, ((mkRat (38537) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [149, 52, 121, 12, 14, 147], ⟨areaIndex (3, 6, 8), true, ((mkRat (146441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [149, 52, 121, 12, 18, 51, 145], ⟨areaIndex (4, 6, 9), true, ((mkRat (122567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [75, 153, 132, 12, 1, 107, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (13451) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 2, 3, true⟩, [75, 127, 24, 130, 70, 84], ⟨areaIndex (2, 3, 9), false, ((mkRat (283899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 7, false⟩, [146, 145, 20, 15, 8, 39, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (65827) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 3, 7, false⟩, [150, 64, 24, 123, 13, 54, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (118493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [78, 46, 33, 124, 1, 71, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (650873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [80, 158, 33, 120, 31, 141, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (119007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 7, 8, false⟩, [83, 152, 119, 36, 139, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (133999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 5, false⟩, [84, 153, 43, 36, 113, 142, 144], ⟨areaIndex (4, 5, 6), true, ((mkRat (14183) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 4, true⟩, [156, 55, 44, 36, 6, 10, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (38357) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 5, true⟩, [156, 55, 44, 36, 148, 129, 20], ⟨areaIndex (0, 5, 6), true, ((mkRat (25919) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [87, 161, 43, 42, 8, 128], ⟨areaIndex (0, 2, 6), true, ((mkRat (96641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [87, 161, 43, 42, 27, 133], ⟨areaIndex (1, 2, 6), true, ((mkRat (3119) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [87, 161, 43, 42, 26, 115, 116], ⟨areaIndex (1, 5, 6), true, ((mkRat (27123) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [87, 161, 43, 42, 78, 110], ⟨areaIndex (1, 6, 7), false, ((mkRat (655039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 8, false⟩, [87, 161, 43, 42, 79, 82], ⟨areaIndex (1, 6, 8), false, ((mkRat (361349) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 4, true⟩, [87, 161, 43, 42, 39, 137], ⟨areaIndex (2, 4, 6), true, ((mkRat (18931) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 4, 7, false⟩, [87, 161, 43, 42, 85, 59], ⟨areaIndex (4, 6, 7), false, ((mkRat (121569) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 4, 8, false⟩, [87, 161, 43, 42, 86, 92], ⟨areaIndex (4, 6, 8), false, ((mkRat (312389) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [89, 160, 127, 51, 151, 155, 134], ⟨areaIndex (1, 6, 9), true, ((mkRat (131877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [89, 160, 127, 51, 35, 113, 138], ⟨areaIndex (2, 5, 9), true, ((mkRat (175923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [90, 62, 127, 143, 107, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (24443) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [171, 63, 111, 154, 108, 166, 27], ⟨areaIndex (1, 2, 9), true, ((mkRat (59653) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 5, false⟩, [171, 63, 111, 154, 29, 167, 115], ⟨areaIndex (1, 5, 9), true, ((mkRat (109249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [172, 64, 160, 154, 140, 54, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (122857) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [66, 151, 12], ⟨areaIndex (0, 1, 6), false, ((mkRat (153849) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [113, 148, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (324479) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 165, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (282641) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [73, 152, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (743647) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [52, 12, 164], ⟨areaIndex (0, 3, 5), true, ((mkRat (63119) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [144, 15, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (326307) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [145, 15, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (305437) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 170, 152], ⟨areaIndex (2, 3, 4), true, ((mkRat (99649) 250000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 174, 62], ⟨areaIndex (2, 5, 8), true, ((mkRat (361923) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [42, 43, 161], ⟨areaIndex (2, 7, 8), true, ((mkRat (319999) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [51, 178, 111], ⟨areaIndex (3, 4, 7), true, ((mkRat (312167) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [51, 127, 160], ⟨areaIndex (3, 4, 8), true, ((mkRat (67703) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [160, 154, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (167287) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [183, 1, 15, 0, 73], ⟨areaIndex (0, 1, 5), true, ((mkRat (23691) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 15, 180, 183, 73], ⟨areaIndex (0, 2, 5), true, ((mkRat (28021) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 128, 43, 181, 87], ⟨areaIndex (0, 2, 6), true, ((mkRat (48587) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [157, 43, 187, 42, 87], ⟨areaIndex (2, 5, 6), true, ((mkRat (6319) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [51, 1, 175, 10, 159], ⟨areaIndex (1, 3, 4), true, ((mkRat (14517) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 29, 113, 109, 91], ⟨areaIndex (1, 2, 4), true, ((mkRat (59899) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 31, 59, 197, 86], ⟨areaIndex (1, 4, 7), true, ((mkRat (96233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [188, 198, 59, 27, 85], ⟨areaIndex (1, 7, 8), true, ((mkRat (2713) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [39, 33, 46, 198, 78], ⟨areaIndex (4, 7, 9), true, ((mkRat (96457) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [197, 183, 29, 5, 26, 10, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (65481) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [26, 16, 157, 1, 27, 15, 71], ⟨areaIndex (1, 5, 7), true, ((mkRat (33253) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [52, 1, 167, 10, 151, 15, 182], ⟨areaIndex (1, 3, 5), true, ((mkRat (30843) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [190, 192, 184, 203, 14, 29, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (148307) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [10, 44, 51, 194, 185, 36, 131], ⟨areaIndex (2, 4, 6), true, ((mkRat (80609) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [196, 46, 51, 27, 175, 37, 85], ⟨areaIndex (1, 3, 9), true, ((mkRat (129921) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [183, 43, 52, 128, 12, 187, 84], ⟨areaIndex (0, 5, 6), true, ((mkRat (36721) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [128, 51, 47, 10, 24, 186, 89], ⟨areaIndex (0, 2, 9), true, ((mkRat (108547) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [132, 51, 64, 10, 24, 152, 89], ⟨areaIndex (0, 6, 9), true, ((mkRat (567) 3125))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 190, 188, 152, 43, 189, 83], ⟨areaIndex (6, 7, 8), true, ((mkRat (35611) 250000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 51, 46, 152, 44, 189, 83], ⟨areaIndex (6, 7, 9), true, ((mkRat (52319) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [189, 207, 16, 52, 13, 162, 73], ⟨areaIndex (5, 6, 7), true, ((mkRat (75679) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 160, 196, 24, 1, 127, 73], ⟨areaIndex (1, 8, 9), true, ((mkRat (54429) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 64, 152, 24, 12, 160, 182], ⟨areaIndex (3, 8, 9), true, ((mkRat (35989) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [177, 192, 20], ⟨areaIndex (0, 1, 9), true, ((mkRat (297013) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [201, 193, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (168023) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 194, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (141587) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [47, 208, 24], ⟨areaIndex (0, 2, 8), true, ((mkRat (201547) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [52, 12, 207], ⟨areaIndex (0, 3, 5), true, ((mkRat (83221) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [55, 12, 209], ⟨areaIndex (0, 3, 9), true, ((mkRat (4593) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [214, 75, 24], ⟨areaIndex (0, 3, 9), false, ((mkRat (577) 800))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [24, 209, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (4593) 12500))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 176, 213], ⟨areaIndex (1, 2, 8), true, ((mkRat (44047) 100000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [213, 173, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (66747) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 195, 52], ⟨areaIndex (2, 3, 5), true, ((mkRat (4486) 15625))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 210], ⟨areaIndex (2, 7, 8), true, ((mkRat (82111) 250000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 211], ⟨areaIndex (2, 7, 9), true, ((mkRat (145319) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [51, 178, 200], ⟨areaIndex (3, 4, 7), true, ((mkRat (156157) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [214, 143, 62], ⟨areaIndex (3, 5, 8), true, ((mkRat (400171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 26, 193, 192, 220, 206, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (42117) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [179, 167, 207, 192, 10, 196, 152], ⟨areaIndex (3, 4, 5), true, ((mkRat (31203) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [179, 167, 207, 192, 184, 31, 191], ⟨areaIndex (4, 5, 8), true, ((mkRat (9729) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [179, 167, 207, 192, 185, 175, 154], ⟨areaIndex (4, 5, 9), true, ((mkRat (65057) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [73, 231, 15, 219, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (96387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 231, 15, 219, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (648171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [73, 231, 15, 219, 73], ⟨areaIndex (3, 4, 5), false, ((mkRat (564911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, false⟩, [73, 231, 15, 219, 76, 88], ⟨areaIndex (4, 5, 7), false, ((mkRat (614871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [73, 152, 163, 12, 66, 67], ⟨areaIndex (0, 1, 6), false, ((mkRat (762127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [235, 52, 207, 12, 0, 203], ⟨areaIndex (1, 3, 6), true, ((mkRat (60851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [235, 52, 207, 12, 215, 206, 177], ⟨areaIndex (1, 6, 9), true, ((mkRat (70437) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [235, 52, 207, 12, 10, 231], ⟨areaIndex (3, 4, 6), true, ((mkRat (20223) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [235, 52, 207, 12, 14, 229], ⟨areaIndex (3, 6, 8), true, ((mkRat (2453) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [235, 52, 207, 12, 185, 51, 233], ⟨areaIndex (4, 6, 9), true, ((mkRat (25761) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [75, 242, 222, 12, 1, 196, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (22601) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 2, 3, true⟩, [75, 214, 24, 220, 70, 84], ⟨areaIndex (2, 3, 9), false, ((mkRat (281301) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 6, false⟩, [159, 233, 20, 15, 194, 205, 44], ⟨areaIndex (2, 5, 6), true, ((mkRat (103581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [78, 227, 33, 176, 1, 71, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (637921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 7, true⟩, [78, 227, 33, 176, 198, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (97639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [168, 211, 33, 240, 31, 191, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (127297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 5, false⟩, [84, 242, 43, 36, 201, 231, 232], ⟨areaIndex (4, 5, 6), true, ((mkRat (30169) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 4, true⟩, [245, 55, 44, 36, 216, 10, 185], ⟨areaIndex (0, 4, 6), true, ((mkRat (202567) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [87, 210, 43, 42, 217, 218], ⟨areaIndex (0, 2, 6), true, ((mkRat (100403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [87, 210, 43, 42, 27, 223], ⟨areaIndex (1, 2, 6), true, ((mkRat (165977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [87, 210, 43, 42, 26, 202, 204], ⟨areaIndex (1, 5, 6), true, ((mkRat (11181) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [87, 210, 43, 42, 78, 199], ⟨areaIndex (1, 6, 7), false, ((mkRat (654359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [89, 249, 214, 51, 239, 244, 224], ⟨areaIndex (1, 6, 9), true, ((mkRat (143463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [89, 249, 214, 51, 225, 201, 187], ⟨areaIndex (2, 5, 9), true, ((mkRat (2956) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [90, 62, 214, 230, 196, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (9929) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [171, 211, 248, 243, 197, 253, 27], ⟨areaIndex (1, 2, 9), true, ((mkRat (248891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 5, false⟩, [171, 211, 248, 243, 29, 254, 202], ⟨areaIndex (1, 5, 9), true, ((mkRat (55773) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [172, 64, 249, 243, 228, 54, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (25129) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [260, 234, 20], ⟨areaIndex (0, 1, 9), true, ((mkRat (300933) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 252, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (286403) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [73, 241, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (736011) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [232, 15, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (10677) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [233, 15, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (158057) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 205, 241], ⟨areaIndex (2, 3, 4), true, ((mkRat (208001) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [36, 246, 52], ⟨areaIndex (2, 3, 5), true, ((mkRat (289581) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [246, 42, 212], ⟨areaIndex (2, 5, 7), true, ((mkRat (347939) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 257, 62], ⟨areaIndex (2, 5, 8), true, ((mkRat (23449) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [51, 261, 248], ⟨areaIndex (3, 4, 7), true, ((mkRat (79071) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [51, 214, 249], ⟨areaIndex (3, 4, 8), true, ((mkRat (364253) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [249, 243, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (174551) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 218, 43, 263, 87], ⟨areaIndex (0, 2, 6), true, ((mkRat (807) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [269, 43, 270, 42, 87], ⟨areaIndex (2, 5, 6), true, ((mkRat (21159) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [51, 1, 258, 10, 247], ⟨areaIndex (1, 3, 4), true, ((mkRat (150207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 29, 201, 198, 237], ⟨areaIndex (1, 2, 4), true, ((mkRat (25093) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 31, 59, 277, 86], ⟨areaIndex (1, 4, 7), true, ((mkRat (96903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [268, 15, 201, 219, 236], ⟨areaIndex (0, 2, 5), true, ((mkRat (31211) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [226, 278, 59, 27, 85], ⟨areaIndex (1, 7, 8), true, ((mkRat (1714) 15625))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [277, 219, 29, 5, 26, 10, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (4219) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [52, 1, 254, 10, 239, 15, 264], ⟨areaIndex (1, 3, 5), true, ((mkRat (160501) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [271, 234, 16, 282, 13, 29, 73], ⟨areaIndex (1, 5, 7), true, ((mkRat (169379) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [272, 234, 265, 282, 14, 29, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (38981) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [10, 44, 51, 274, 266, 36, 221], ⟨areaIndex (2, 4, 6), true, ((mkRat (41743) 250000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [276, 227, 51, 27, 258, 37, 85], ⟨areaIndex (1, 3, 9), true, ((mkRat (133671) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [219, 43, 52, 218, 12, 270, 84], ⟨areaIndex (0, 5, 6), true, ((mkRat (38527) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [218, 51, 47, 10, 24, 267, 89], ⟨areaIndex (0, 2, 9), true, ((mkRat (222193) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [222, 51, 64, 10, 24, 241, 89], ⟨areaIndex (0, 6, 9), true, ((mkRat (2303) 12500))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 272, 226, 241, 43, 271, 83], ⟨areaIndex (6, 7, 8), true, ((mkRat (30197) 200000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 51, 227, 241, 44, 271, 83], ⟨areaIndex (6, 7, 9), true, ((mkRat (110339) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [271, 287, 16, 52, 13, 250, 73], ⟨areaIndex (5, 6, 7), true, ((mkRat (156813) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 249, 276, 24, 1, 214, 73], ⟨areaIndex (1, 8, 9), true, ((mkRat (14597) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 64, 241, 24, 12, 249, 264], ⟨areaIndex (3, 8, 9), true, ((mkRat (73731) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [267, 70, 73], ⟨areaIndex (0, 2, 4), false, ((mkRat (959993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [281, 279, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (88213) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 274, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (459) 1600))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [47, 288, 24], ⟨areaIndex (0, 2, 8), true, ((mkRat (408193) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [52, 12, 287], ⟨areaIndex (0, 3, 5), true, ((mkRat (85027) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [55, 12, 289], ⟨areaIndex (0, 3, 9), true, ((mkRat (1157) 3125))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [294, 75, 24], ⟨areaIndex (0, 3, 9), false, ((mkRat (44859) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [24, 289, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (1157) 3125))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 259, 293], ⟨areaIndex (1, 2, 8), true, ((mkRat (458667) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [261, 286, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (88079) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [293, 256, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (353239) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 275, 52], ⟨areaIndex (2, 3, 5), true, ((mkRat (58359) 200000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [275, 42, 292], ⟨areaIndex (2, 5, 7), true, ((mkRat (44451) 125000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 290], ⟨areaIndex (2, 7, 8), true, ((mkRat (67397) 200000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 291], ⟨areaIndex (2, 7, 9), true, ((mkRat (296339) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [294, 230, 62], ⟨areaIndex (3, 5, 8), true, ((mkRat (40893) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 26, 279, 234, 300, 286, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (171997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [238, 254, 287, 234, 10, 276, 241], ⟨areaIndex (3, 4, 5), true, ((mkRat (64609) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [238, 254, 287, 234, 265, 31, 273], ⟨areaIndex (4, 5, 8), true, ((mkRat (16187) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [238, 254, 287, 234, 266, 258, 243], ⟨areaIndex (4, 5, 9), true, ((mkRat (8427) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [73, 312, 15, 299, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (19413) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [73, 312, 15, 299, 5, 296], ⟨areaIndex (0, 2, 5), true, ((mkRat (32463) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 312, 15, 299, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (639359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, false⟩, [73, 312, 15, 299, 76, 88], ⟨areaIndex (4, 5, 7), false, ((mkRat (30393) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [73, 241, 251, 12, 66, 67], ⟨areaIndex (0, 1, 6), false, ((mkRat (188647) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [317, 52, 287, 12, 0, 282], ⟨areaIndex (1, 3, 6), true, ((mkRat (62147) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [317, 52, 287, 12, 262, 286, 260], ⟨areaIndex (1, 6, 9), true, ((mkRat (72213) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [317, 52, 287, 12, 10, 312], ⟨areaIndex (3, 4, 6), true, ((mkRat (10331) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [317, 52, 287, 12, 14, 310], ⟨areaIndex (3, 6, 8), true, ((mkRat (16043) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [317, 52, 287, 12, 266, 51, 314], ⟨areaIndex (4, 6, 9), true, ((mkRat (65769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [75, 323, 302, 12, 1, 276, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (3597) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [78, 309, 33, 259, 1, 295, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (631529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 7, true⟩, [78, 309, 33, 259, 278, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (24607) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [255, 291, 33, 321, 31, 273, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (64699) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 3, 7, false⟩, [169, 64, 293, 321, 304, 54, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (126369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [84, 323, 43, 36, 296, 10, 265], ⟨areaIndex (0, 4, 6), true, ((mkRat (209359) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 5, false⟩, [84, 323, 43, 36, 281, 312, 313], ⟨areaIndex (4, 5, 6), true, ((mkRat (155851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [87, 290, 43, 42, 297, 298], ⟨areaIndex (0, 2, 6), true, ((mkRat (10169) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [87, 290, 43, 42, 27, 303], ⟨areaIndex (1, 2, 6), true, ((mkRat (168639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [87, 290, 43, 42, 26, 283, 284], ⟨areaIndex (1, 5, 6), true, ((mkRat (5669) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [87, 290, 43, 42, 78, 280], ⟨areaIndex (1, 6, 7), false, ((mkRat (654187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [87, 290, 43, 42, 307, 270], ⟨areaIndex (2, 5, 6), true, ((mkRat (106917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [89, 328, 294, 51, 320, 325, 305], ⟨areaIndex (1, 6, 9), true, ((mkRat (147957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [89, 328, 294, 51, 306, 281, 270], ⟨areaIndex (2, 5, 9), true, ((mkRat (24377) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [90, 62, 294, 311, 276, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (49949) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [171, 291, 327, 324, 277, 333, 27], ⟨areaIndex (1, 2, 9), true, ((mkRat (255487) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [281, 316, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (17893) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 332, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (28769) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [73, 322, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (732499) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [313, 15, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (34787) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [314, 15, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (5013) 15625))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [33, 337, 291], ⟨areaIndex (1, 6, 7), true, ((mkRat (5489) 15625))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 285, 322], ⟨areaIndex (2, 3, 4), true, ((mkRat (106317) 250000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [336, 42, 292], ⟨areaIndex (2, 5, 7), true, ((mkRat (35673) 100000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 338, 62], ⟨areaIndex (2, 5, 8), true, ((mkRat (47627) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [51, 329, 327], ⟨areaIndex (3, 4, 7), true, ((mkRat (317797) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [51, 294, 328], ⟨areaIndex (3, 4, 8), true, ((mkRat (18493) 50000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [328, 324, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (22121) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 15, 341, 299, 73], ⟨areaIndex (0, 2, 5), true, ((mkRat (131571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 298, 43, 342, 87], ⟨areaIndex (0, 2, 6), true, ((mkRat (10181) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [348, 43, 349, 42, 87], ⟨areaIndex (2, 5, 6), true, ((mkRat (53967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [51, 1, 339, 10, 326], ⟨areaIndex (1, 3, 4), true, ((mkRat (152573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 29, 281, 278, 318], ⟨areaIndex (1, 2, 4), true, ((mkRat (127701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 31, 59, 357, 86], ⟨areaIndex (1, 4, 7), true, ((mkRat (6073) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [308, 358, 59, 27, 85], ⟨areaIndex (1, 7, 8), true, ((mkRat (5537) 50000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [357, 299, 29, 5, 26, 10, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (17089) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [52, 1, 334, 10, 320, 15, 343], ⟨areaIndex (1, 3, 5), true, ((mkRat (163481) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [334, 16, 292, 1, 346, 15, 343], ⟨areaIndex (1, 5, 7), true, ((mkRat (171931) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [351, 315, 344, 361, 14, 29, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (79387) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [10, 44, 51, 354, 345, 36, 301], ⟨areaIndex (2, 4, 6), true, ((mkRat (168521) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [356, 309, 51, 27, 339, 37, 85], ⟨areaIndex (1, 3, 9), true, ((mkRat (33877) 250000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [299, 43, 52, 298, 12, 349, 84], ⟨areaIndex (0, 5, 6), true, ((mkRat (78313) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [298, 51, 47, 10, 24, 347, 89], ⟨areaIndex (0, 2, 9), true, ((mkRat (112037) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [302, 51, 64, 10, 24, 322, 89], ⟨areaIndex (0, 6, 9), true, ((mkRat (92533) 500000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 351, 308, 322, 43, 350, 83], ⟨areaIndex (6, 7, 8), true, ((mkRat (155171) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 51, 309, 322, 44, 350, 83], ⟨areaIndex (6, 7, 9), true, ((mkRat (113067) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [350, 366, 16, 52, 13, 331, 73], ⟨areaIndex (5, 6, 7), true, ((mkRat (31853) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 328, 356, 24, 1, 294, 73], ⟨areaIndex (1, 8, 9), true, ((mkRat (118799) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 64, 322, 24, 12, 328, 343], ⟨areaIndex (3, 8, 9), true, ((mkRat (148881) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [347, 70, 73], ⟨areaIndex (0, 2, 4), false, ((mkRat (950727) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [360, 353, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (361283) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 354, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (28781) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [47, 367, 24], ⟨areaIndex (0, 2, 8), true, ((mkRat (205037) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [52, 12, 366], ⟨areaIndex (0, 3, 5), true, ((mkRat (171313) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [55, 12, 368], ⟨areaIndex (0, 3, 9), true, ((mkRat (185533) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [373, 75, 24], ⟨areaIndex (0, 3, 9), false, ((mkRat (28653) 40000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [24, 368, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (185533) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 340, 372], ⟨areaIndex (1, 2, 8), true, ((mkRat (233643) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [329, 365, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (354877) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [372, 337, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (89939) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 355, 52], ⟨areaIndex (2, 3, 5), true, ((mkRat (146967) 500000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [355, 42, 371], ⟨areaIndex (2, 5, 7), true, ((mkRat (360199) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 369], ⟨areaIndex (2, 7, 8), true, ((mkRat (341171) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 370], ⟨areaIndex (2, 7, 9), true, ((mkRat (299067) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [373, 311, 62], ⟨areaIndex (3, 5, 8), true, ((mkRat (206939) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 26, 353, 315, 379, 365, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (173649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [319, 334, 366, 315, 10, 356, 322], ⟨areaIndex (3, 4, 5), true, ((mkRat (329) 1250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [319, 334, 366, 315, 344, 31, 352], ⟨areaIndex (4, 5, 8), true, ((mkRat (8243) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [319, 334, 366, 315, 345, 339, 324], ⟨areaIndex (4, 5, 9), true, ((mkRat (34291) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [73, 391, 15, 378, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (97301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [73, 391, 15, 378, 5, 375], ⟨areaIndex (0, 2, 5), true, ((mkRat (4177) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 391, 15, 378, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (126919) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, false⟩, [73, 391, 15, 378, 76, 88], ⟨areaIndex (4, 5, 7), false, ((mkRat (605417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [73, 322, 330, 12, 66, 67], ⟨areaIndex (0, 1, 6), false, ((mkRat (9389) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [396, 52, 366, 12, 0, 361], ⟨areaIndex (1, 3, 6), true, ((mkRat (125663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [396, 52, 366, 12, 10, 391], ⟨areaIndex (3, 4, 6), true, ((mkRat (33447) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [396, 52, 366, 12, 14, 389], ⟨areaIndex (3, 6, 8), true, ((mkRat (162359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [396, 52, 366, 12, 345, 51, 393], ⟨areaIndex (4, 6, 9), true, ((mkRat (132861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [75, 401, 381, 12, 1, 356, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (116069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [78, 388, 33, 340, 1, 374, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (627583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 7, true⟩, [78, 388, 33, 340, 358, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (9879) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [335, 370, 33, 337, 31, 352, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (65047) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 3, 7, false⟩, [169, 64, 372, 337, 383, 54, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (126699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [84, 401, 43, 36, 375, 10, 344], ⟨areaIndex (0, 4, 6), true, ((mkRat (84927) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 5, false⟩, [84, 401, 43, 36, 360, 391, 392], ⟨areaIndex (4, 5, 6), true, ((mkRat (79079) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [87, 369, 43, 42, 376, 377], ⟨areaIndex (0, 2, 6), true, ((mkRat (51051) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [87, 369, 43, 42, 27, 382], ⟨areaIndex (1, 2, 6), true, ((mkRat (1699) 10000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [87, 369, 43, 42, 26, 362, 363], ⟨areaIndex (1, 5, 6), true, ((mkRat (11417) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [87, 369, 43, 42, 78, 359], ⟨areaIndex (1, 6, 7), false, ((mkRat (327017) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [87, 369, 43, 42, 386, 349], ⟨areaIndex (2, 5, 6), true, ((mkRat (54221) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [89, 406, 373, 51, 399, 403, 384], ⟨areaIndex (1, 6, 9), true, ((mkRat (149731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [89, 406, 373, 51, 385, 360, 349], ⟨areaIndex (2, 5, 9), true, ((mkRat (98747) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [90, 62, 373, 390, 356, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (100183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [171, 370, 405, 402, 357, 411, 27], ⟨areaIndex (1, 2, 9), true, ((mkRat (258339) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [360, 395, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (22711) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 410, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (144051) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [73, 400, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (2283) 3125))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [392, 15, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (17543) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [393, 15, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (80791) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [33, 415, 370], ⟨areaIndex (1, 6, 7), true, ((mkRat (177899) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 364, 400], ⟨areaIndex (2, 3, 4), true, ((mkRat (107189) 250000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [414, 42, 371], ⟨areaIndex (2, 5, 7), true, ((mkRat (360707) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 416, 62], ⟨areaIndex (2, 5, 8), true, ((mkRat (191747) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [51, 407, 405], ⟨areaIndex (3, 4, 7), true, ((mkRat (318489) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [51, 373, 406], ⟨areaIndex (3, 4, 8), true, ((mkRat (14879) 40000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [406, 402, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (71191) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 15, 419, 378, 73], ⟨areaIndex (0, 2, 5), true, ((mkRat (33597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 377, 43, 420, 87], ⟨areaIndex (0, 2, 6), true, ((mkRat (20429) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [426, 43, 427, 42, 87], ⟨areaIndex (2, 5, 6), true, ((mkRat (108879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [51, 1, 417, 10, 404], ⟨areaIndex (1, 3, 4), true, ((mkRat (153931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 29, 360, 358, 397], ⟨areaIndex (1, 2, 4), true, ((mkRat (128549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 31, 59, 435, 86], ⟨areaIndex (1, 4, 7), true, ((mkRat (24317) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [387, 436, 59, 27, 85], ⟨areaIndex (1, 7, 8), true, ((mkRat (111241) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [435, 378, 29, 5, 26, 10, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (68669) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [52, 1, 412, 10, 399, 15, 421], ⟨areaIndex (1, 3, 5), true, ((mkRat (165039) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [412, 16, 371, 1, 424, 15, 421], ⟨areaIndex (1, 5, 7), true, ((mkRat (174023) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [429, 394, 422, 439, 14, 29, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (32023) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [10, 44, 51, 432, 423, 36, 380], ⟨areaIndex (2, 4, 6), true, ((mkRat (169201) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [434, 388, 51, 27, 417, 37, 85], ⟨areaIndex (1, 3, 9), true, ((mkRat (5459) 40000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [378, 43, 52, 377, 12, 427, 84], ⟨areaIndex (0, 5, 6), true, ((mkRat (7879) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [377, 51, 47, 10, 24, 425, 89], ⟨areaIndex (0, 2, 9), true, ((mkRat (224777) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [381, 51, 64, 10, 24, 400, 89], ⟨areaIndex (0, 6, 9), true, ((mkRat (185429) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 429, 387, 400, 43, 428, 83], ⟨areaIndex (6, 7, 8), true, ((mkRat (9829) 62500))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 51, 388, 400, 44, 428, 83], ⟨areaIndex (6, 7, 9), true, ((mkRat (114487) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [428, 444, 16, 52, 13, 409, 73], ⟨areaIndex (5, 6, 7), true, ((mkRat (160331) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 406, 434, 24, 1, 373, 73], ⟨areaIndex (1, 8, 9), true, ((mkRat (119547) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 64, 400, 24, 12, 406, 421], ⟨areaIndex (3, 8, 9), true, ((mkRat (37403) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [425, 70, 73], ⟨areaIndex (0, 2, 4), false, ((mkRat (947239) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [438, 431, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (182363) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 432, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (57629) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [47, 445, 24], ⟨areaIndex (0, 2, 8), true, ((mkRat (410777) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [52, 12, 444], ⟨areaIndex (0, 3, 5), true, ((mkRat (17179) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [55, 12, 446], ⟨areaIndex (0, 3, 9), true, ((mkRat (371429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [451, 75, 24], ⟨areaIndex (0, 3, 9), false, ((mkRat (357797) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [24, 446, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (371429) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 418, 450], ⟨areaIndex (1, 2, 8), true, ((mkRat (235443) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [407, 443, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (178087) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [450, 415, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (181139) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 433, 52], ⟨areaIndex (2, 3, 5), true, ((mkRat (294879) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [433, 42, 449], ⟨areaIndex (2, 5, 7), true, ((mkRat (36221) 100000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 447], ⟨areaIndex (2, 7, 8), true, ((mkRat (10727) 31250))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 448], ⟨areaIndex (2, 7, 9), true, ((mkRat (300487) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [451, 390, 62], ⟨areaIndex (3, 5, 8), true, ((mkRat (416261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 26, 431, 394, 457, 443, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (43623) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [398, 412, 444, 394, 10, 434, 400], ⟨areaIndex (3, 4, 5), true, ((mkRat (33213) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [398, 412, 444, 394, 422, 31, 430], ⟨areaIndex (4, 5, 8), true, ((mkRat (83129) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [398, 412, 444, 394, 423, 417, 402], ⟨areaIndex (4, 5, 9), true, ((mkRat (138309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [73, 469, 15, 456, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (97391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [73, 469, 15, 456, 5, 453], ⟨areaIndex (0, 2, 5), true, ((mkRat (67603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 469, 15, 456, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (632091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, false⟩, [73, 469, 15, 456, 76, 88], ⟨areaIndex (4, 5, 7), false, ((mkRat (604491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [73, 400, 408, 12, 66, 67], ⟨areaIndex (0, 1, 6), false, ((mkRat (374603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [474, 52, 444, 12, 0, 439], ⟨areaIndex (1, 3, 6), true, ((mkRat (126391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [474, 52, 444, 12, 10, 469], ⟨areaIndex (3, 4, 6), true, ((mkRat (84133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [474, 52, 444, 12, 14, 467], ⟨areaIndex (3, 6, 8), true, ((mkRat (163353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [474, 52, 444, 12, 423, 51, 471], ⟨areaIndex (4, 6, 9), true, ((mkRat (13353) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [75, 479, 459, 12, 1, 434, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (58309) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [78, 466, 33, 418, 1, 452, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (625661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 7, true⟩, [78, 466, 33, 418, 436, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (12371) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [413, 448, 33, 415, 31, 430, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (13039) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 3, 7, false⟩, [169, 64, 450, 415, 461, 54, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (63433) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [84, 479, 43, 36, 453, 10, 422], ⟨areaIndex (0, 4, 6), true, ((mkRat (21367) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 5, false⟩, [84, 479, 43, 36, 438, 469, 470], ⟨areaIndex (4, 5, 6), true, ((mkRat (9947) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [87, 447, 43, 42, 454, 455], ⟨areaIndex (0, 2, 6), true, ((mkRat (51127) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [87, 447, 43, 42, 27, 460], ⟨areaIndex (1, 2, 6), true, ((mkRat (170427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [87, 447, 43, 42, 26, 440, 441], ⟨areaIndex (1, 5, 6), true, ((mkRat (114673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [87, 447, 43, 42, 78, 437], ⟨areaIndex (1, 6, 7), false, ((mkRat (653961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [87, 447, 43, 42, 464, 427], ⟨areaIndex (2, 5, 6), true, ((mkRat (109099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [89, 484, 451, 51, 477, 481, 462], ⟨areaIndex (1, 6, 9), true, ((mkRat (9411) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [89, 484, 451, 51, 463, 438, 427], ⟨areaIndex (2, 5, 9), true, ((mkRat (99243) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [90, 62, 451, 468, 434, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (100347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [171, 448, 483, 480, 435, 489, 27], ⟨areaIndex (1, 2, 9), true, ((mkRat (4056) 15625))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [438, 473, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (45693) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 488, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (144127) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [73, 478, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (729529) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [470, 15, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (176129) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [471, 15, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (324309) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [33, 493, 448], ⟨areaIndex (1, 6, 7), true, ((mkRat (358063) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 442, 478], ⟨areaIndex (2, 3, 4), true, ((mkRat (430467) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [492, 42, 449], ⟨areaIndex (2, 5, 7), true, ((mkRat (36243) 100000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 494, 62], ⟨areaIndex (2, 5, 8), true, ((mkRat (192243) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [51, 485, 483], ⟨areaIndex (3, 4, 7), true, ((mkRat (159417) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [51, 451, 484], ⟨areaIndex (3, 4, 8), true, ((mkRat (186501) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [484, 480, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (8923) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 15, 497, 456, 73], ⟨areaIndex (0, 2, 5), true, ((mkRat (135489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 455, 43, 498, 87], ⟨areaIndex (0, 2, 6), true, ((mkRat (10227) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [504, 43, 505, 42, 87], ⟨areaIndex (2, 5, 6), true, ((mkRat (27319) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [51, 1, 495, 10, 482], ⟨areaIndex (1, 3, 4), true, ((mkRat (77317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 29, 438, 436, 475], ⟨areaIndex (1, 2, 4), true, ((mkRat (128869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 31, 59, 513, 86], ⟨areaIndex (1, 4, 7), true, ((mkRat (48653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [465, 514, 59, 27, 85], ⟨areaIndex (1, 7, 8), true, ((mkRat (1742) 15625))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [513, 456, 29, 5, 26, 10, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (17197) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [52, 1, 490, 10, 477, 15, 499], ⟨areaIndex (1, 3, 5), true, ((mkRat (16597) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [490, 16, 449, 1, 502, 15, 499], ⟨areaIndex (1, 5, 7), true, ((mkRat (43793) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [507, 472, 500, 517, 14, 29, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (160813) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [10, 44, 51, 510, 501, 36, 458], ⟨areaIndex (2, 4, 6), true, ((mkRat (169539) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [512, 466, 51, 27, 495, 37, 85], ⟨areaIndex (1, 3, 9), true, ((mkRat (136981) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [456, 43, 52, 455, 12, 505, 84], ⟨areaIndex (0, 5, 6), true, ((mkRat (157947) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [455, 51, 47, 10, 24, 503, 89], ⟨areaIndex (0, 2, 9), true, ((mkRat (225093) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [459, 51, 64, 10, 24, 478, 89], ⟨areaIndex (0, 6, 9), true, ((mkRat (185611) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 507, 465, 478, 43, 506, 83], ⟨areaIndex (6, 7, 8), true, ((mkRat (158343) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 51, 466, 478, 44, 506, 83], ⟨areaIndex (6, 7, 9), true, ((mkRat (115239) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [506, 522, 16, 52, 13, 487, 73], ⟨areaIndex (5, 6, 7), true, ((mkRat (10049) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 484, 512, 24, 1, 451, 73], ⟨areaIndex (1, 8, 9), true, ((mkRat (119889) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 64, 478, 24, 12, 484, 499], ⟨areaIndex (3, 8, 9), true, ((mkRat (149993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [503, 70, 73], ⟨areaIndex (0, 2, 4), false, ((mkRat (118191) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [516, 509, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (73213) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 510, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (28827) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [47, 523, 24], ⟨areaIndex (0, 2, 8), true, ((mkRat (411093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [52, 12, 522], ⟨areaIndex (0, 3, 5), true, ((mkRat (343947) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [55, 12, 524], ⟨areaIndex (0, 3, 9), true, ((mkRat (371611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [529, 75, 24], ⟨areaIndex (0, 3, 9), false, ((mkRat (715213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [24, 524, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (371611) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 496, 528], ⟨areaIndex (1, 2, 8), true, ((mkRat (472473) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [485, 521, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (356847) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [528, 493, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (72693) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 511, 52], ⟨areaIndex (2, 3, 5), true, ((mkRat (73819) 250000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [511, 42, 527], ⟨areaIndex (2, 5, 7), true, ((mkRat (18153) 50000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 525], ⟨areaIndex (2, 7, 8), true, ((mkRat (344343) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 526], ⟨areaIndex (2, 7, 9), true, ((mkRat (301239) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [529, 468, 62], ⟨areaIndex (3, 5, 8), true, ((mkRat (83497) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 26, 509, 472, 535, 521, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (174927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [476, 490, 522, 472, 10, 512, 478], ⟨areaIndex (3, 4, 5), true, ((mkRat (66779) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [476, 490, 522, 472, 500, 31, 508], ⟨areaIndex (4, 5, 8), true, ((mkRat (166989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [476, 490, 522, 472, 501, 495, 480], ⟨areaIndex (4, 5, 9), true, ((mkRat (6947) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [73, 547, 15, 534, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (3897) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [73, 547, 15, 534, 5, 531], ⟨areaIndex (0, 2, 5), true, ((mkRat (67903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 547, 15, 534, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (630679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, false⟩, [73, 547, 15, 534, 76, 88], ⟨areaIndex (4, 5, 7), false, ((mkRat (120827) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [73, 478, 486, 12, 66, 67], ⟨areaIndex (0, 1, 6), false, ((mkRat (187047) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [552, 52, 522, 12, 0, 517], ⟨areaIndex (1, 3, 6), true, ((mkRat (126811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [552, 52, 522, 12, 10, 547], ⟨areaIndex (3, 4, 6), true, ((mkRat (168851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [552, 52, 522, 12, 14, 545], ⟨areaIndex (3, 6, 8), true, ((mkRat (163899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [552, 52, 522, 12, 501, 51, 549], ⟨areaIndex (4, 6, 9), true, ((mkRat (133883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [75, 557, 537, 12, 1, 512, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (58451) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [78, 544, 33, 496, 1, 530, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (39041) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 7, true⟩, [78, 544, 33, 496, 514, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (99057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [491, 526, 33, 493, 31, 508, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (32633) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 3, 7, false⟩, [169, 64, 528, 493, 539, 54, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (126953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [84, 557, 43, 36, 531, 10, 500], ⟨areaIndex (0, 4, 6), true, ((mkRat (428541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 5, false⟩, [84, 557, 43, 36, 516, 547, 548], ⟨areaIndex (4, 5, 6), true, ((mkRat (159621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [87, 525, 43, 42, 532, 533], ⟨areaIndex (0, 2, 6), true, ((mkRat (102319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [87, 525, 43, 42, 27, 538], ⟨areaIndex (1, 2, 6), true, ((mkRat (170659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [87, 525, 43, 42, 26, 518, 519], ⟨areaIndex (1, 5, 6), true, ((mkRat (114943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [87, 525, 43, 42, 78, 515], ⟨areaIndex (1, 6, 7), false, ((mkRat (26157) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [87, 525, 43, 42, 542, 505], ⟨areaIndex (2, 5, 6), true, ((mkRat (13671) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [89, 562, 529, 51, 555, 559, 540], ⟨areaIndex (1, 6, 9), true, ((mkRat (30201) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [89, 562, 529, 51, 541, 516, 505], ⟨areaIndex (2, 5, 9), true, ((mkRat (49721) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [90, 62, 529, 546, 512, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (100431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [171, 526, 561, 558, 513, 567, 27], ⟨areaIndex (1, 2, 9), true, ((mkRat (130077) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [516, 551, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (183191) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 566, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (288319) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [73, 556, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (45559) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [548, 15, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (352989) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [549, 15, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (16247) 50000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [33, 571, 526], ⟨areaIndex (1, 6, 7), true, ((mkRat (89811) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 520, 556], ⟨areaIndex (2, 3, 4), true, ((mkRat (43139) 100000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [570, 42, 527], ⟨areaIndex (2, 5, 7), true, ((mkRat (22697) 62500))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 572, 62], ⟨areaIndex (2, 5, 8), true, ((mkRat (96221) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [51, 563, 561], ⟨areaIndex (3, 4, 7), true, ((mkRat (31901) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [51, 529, 562], ⟨areaIndex (3, 4, 8), true, ((mkRat (14941) 40000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [562, 558, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (71483) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 15, 575, 534, 73], ⟨areaIndex (0, 2, 5), true, ((mkRat (33979) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 533, 43, 576, 87], ⟨areaIndex (0, 2, 6), true, ((mkRat (51163) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [582, 43, 583, 42, 87], ⟨areaIndex (2, 5, 6), true, ((mkRat (342) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [51, 1, 573, 10, 560], ⟨areaIndex (1, 3, 4), true, ((mkRat (155001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 29, 516, 514, 553], ⟨areaIndex (1, 2, 4), true, ((mkRat (4031) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 31, 59, 591, 86], ⟨areaIndex (1, 4, 7), true, ((mkRat (2433) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [39, 33, 544, 592, 78], ⟨areaIndex (4, 7, 9), true, ((mkRat (99061) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [591, 534, 29, 5, 26, 10, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (137667) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [52, 1, 568, 10, 555, 15, 577], ⟨areaIndex (1, 3, 5), true, ((mkRat (83241) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [568, 16, 527, 1, 580, 15, 577], ⟨areaIndex (1, 5, 7), true, ((mkRat (87889) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [585, 550, 578, 595, 14, 29, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (80591) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [10, 44, 51, 588, 579, 36, 536], ⟨areaIndex (2, 4, 6), true, ((mkRat (84859) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [590, 544, 51, 27, 573, 37, 85], ⟨areaIndex (1, 3, 9), true, ((mkRat (4289) 31250))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [534, 43, 52, 533, 12, 583, 84], ⟨areaIndex (0, 5, 6), true, ((mkRat (158097) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [533, 51, 47, 10, 24, 581, 89], ⟨areaIndex (0, 2, 9), true, ((mkRat (45051) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [537, 51, 64, 10, 24, 556, 89], ⟨areaIndex (0, 6, 9), true, ((mkRat (185711) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 585, 543, 556, 43, 584, 83], ⟨areaIndex (6, 7, 8), true, ((mkRat (39731) 250000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 51, 544, 556, 44, 584, 83], ⟨areaIndex (6, 7, 9), true, ((mkRat (28913) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [584, 600, 16, 52, 13, 565, 73], ⟨areaIndex (5, 6, 7), true, ((mkRat (5031) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 562, 590, 24, 1, 529, 73], ⟨areaIndex (1, 8, 9), true, ((mkRat (60029) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 64, 556, 24, 12, 562, 577], ⟨areaIndex (3, 8, 9), true, ((mkRat (75103) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [581, 70, 73], ⟨areaIndex (0, 2, 4), false, ((mkRat (188921) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [594, 587, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (366583) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 588, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (144163) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [47, 601, 24], ⟨areaIndex (0, 2, 8), true, ((mkRat (82251) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [52, 12, 600], ⟨areaIndex (0, 3, 5), true, ((mkRat (344097) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [55, 12, 602], ⟨areaIndex (0, 3, 9), true, ((mkRat (371711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [607, 75, 24], ⟨areaIndex (0, 3, 9), false, ((mkRat (143) 200))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [24, 602, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (371711) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 574, 606], ⟨areaIndex (1, 2, 8), true, ((mkRat (118303) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [563, 599, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (357201) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [606, 571, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (364063) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 589, 52], ⟨areaIndex (2, 3, 5), true, ((mkRat (3693) 12500))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [589, 42, 605], ⟨areaIndex (2, 5, 7), true, ((mkRat (45429) 125000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 603], ⟨areaIndex (2, 7, 8), true, ((mkRat (86231) 250000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 604], ⟨areaIndex (2, 7, 9), true, ((mkRat (75413) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [607, 546, 62], ⟨areaIndex (3, 5, 8), true, ((mkRat (418133) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [593, 558, 604], ⟨areaIndex (4, 6, 7), true, ((mkRat (87149) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 26, 587, 550, 613, 599, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (35031) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [554, 568, 600, 550, 10, 590, 556], ⟨areaIndex (3, 4, 5), true, ((mkRat (267869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [554, 568, 600, 550, 578, 31, 586], ⟨areaIndex (4, 5, 8), true, ((mkRat (41843) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [554, 568, 600, 550, 579, 573, 558], ⟨areaIndex (4, 5, 9), true, ((mkRat (139277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [73, 626, 15, 612, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (97439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [73, 626, 15, 612, 5, 609], ⟨areaIndex (0, 2, 5), true, ((mkRat (136041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 626, 15, 612, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (314963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, false⟩, [73, 626, 15, 612, 76, 88], ⟨areaIndex (4, 5, 7), false, ((mkRat (603989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [73, 556, 564, 12, 66, 67], ⟨areaIndex (0, 1, 6), false, ((mkRat (747611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [631, 52, 600, 12, 0, 595], ⟨areaIndex (1, 3, 6), true, ((mkRat (63519) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [631, 52, 600, 12, 10, 626], ⟨areaIndex (3, 4, 6), true, ((mkRat (42291) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [631, 52, 600, 12, 14, 623], ⟨areaIndex (3, 6, 8), true, ((mkRat (164191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [631, 52, 600, 12, 579, 51, 628], ⟨areaIndex (4, 6, 9), true, ((mkRat (67037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [75, 636, 615, 12, 1, 590, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (117051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [78, 622, 33, 574, 1, 608, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (124821) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 7, true⟩, [78, 622, 33, 574, 592, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (3097) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [569, 604, 33, 571, 31, 586, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (32651) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 3, 7, false⟩, [169, 64, 606, 571, 617, 54, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (63499) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [84, 636, 43, 36, 609, 10, 578], ⟨areaIndex (0, 4, 6), true, ((mkRat (3433) 8000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 5, false⟩, [84, 636, 43, 36, 594, 626, 627], ⟨areaIndex (4, 5, 6), true, ((mkRat (39961) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 7, false⟩, [85, 624, 42, 598, 78, 592], ⟨areaIndex (1, 6, 7), false, ((mkRat (653829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [87, 603, 43, 42, 610, 611], ⟨areaIndex (0, 2, 6), true, ((mkRat (102351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [87, 603, 43, 42, 27, 616], ⟨areaIndex (1, 2, 6), true, ((mkRat (170767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [87, 603, 43, 42, 26, 596, 597], ⟨areaIndex (1, 5, 6), true, ((mkRat (23017) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [87, 603, 43, 42, 620, 583], ⟨areaIndex (2, 5, 6), true, ((mkRat (109481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [89, 641, 607, 51, 634, 638, 618], ⟨areaIndex (1, 6, 9), true, ((mkRat (37807) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [89, 641, 607, 51, 619, 594, 583], ⟨areaIndex (2, 5, 9), true, ((mkRat (49761) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [90, 62, 607, 625, 590, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (25119) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [171, 604, 640, 637, 591, 647, 27], ⟨areaIndex (1, 2, 9), true, ((mkRat (65107) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [594, 630, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (91677) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 646, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (288351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [73, 635, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (728631) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [627, 15, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (88343) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [628, 15, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (325277) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [33, 650, 604], ⟨areaIndex (1, 6, 7), true, ((mkRat (8997) 25000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 598, 635], ⟨areaIndex (2, 3, 4), true, ((mkRat (215941) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [649, 42, 605], ⟨areaIndex (2, 5, 7), true, ((mkRat (363473) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 651, 62], ⟨areaIndex (2, 5, 8), true, ((mkRat (96261) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [51, 642, 640], ⟨areaIndex (3, 4, 7), true, ((mkRat (159551) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [51, 607, 641], ⟨areaIndex (3, 4, 8), true, ((mkRat (37381) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [641, 637, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (178839) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 15, 654, 612, 73], ⟨areaIndex (0, 2, 5), true, ((mkRat (34021) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 611, 43, 655, 87], ⟨areaIndex (0, 2, 6), true, ((mkRat (51177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [661, 43, 662, 42, 87], ⟨areaIndex (2, 5, 6), true, ((mkRat (10951) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [51, 1, 652, 10, 639], ⟨areaIndex (1, 3, 4), true, ((mkRat (155201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 29, 594, 592, 632], ⟨areaIndex (1, 2, 4), true, ((mkRat (129041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 31, 59, 670, 86], ⟨areaIndex (1, 4, 7), true, ((mkRat (48663) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [39, 33, 622, 671, 78], ⟨areaIndex (4, 7, 9), true, ((mkRat (49553) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [670, 612, 29, 5, 26, 10, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (17213) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [52, 1, 648, 10, 634, 15, 656], ⟨areaIndex (1, 3, 5), true, ((mkRat (83377) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [648, 16, 605, 1, 659, 15, 656], ⟨areaIndex (1, 5, 7), true, ((mkRat (176097) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [664, 629, 657, 674, 14, 29, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (161377) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [10, 44, 51, 667, 658, 36, 614], ⟨areaIndex (2, 4, 6), true, ((mkRat (21227) 125000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [669, 622, 51, 27, 652, 37, 85], ⟨areaIndex (1, 3, 9), true, ((mkRat (27479) 200000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [612, 43, 52, 611, 12, 662, 84], ⟨areaIndex (0, 5, 6), true, ((mkRat (158163) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [611, 51, 47, 10, 24, 660, 89], ⟨areaIndex (0, 2, 9), true, ((mkRat (225341) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [615, 51, 64, 10, 24, 635, 89], ⟨areaIndex (0, 6, 9), true, ((mkRat (92883) 500000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 664, 621, 635, 43, 663, 83], ⟨areaIndex (6, 7, 8), true, ((mkRat (39809) 250000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 51, 622, 635, 44, 663, 83], ⟨areaIndex (6, 7, 9), true, ((mkRat (28969) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [663, 679, 16, 52, 13, 644, 73], ⟨areaIndex (5, 6, 7), true, ((mkRat (161091) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 641, 669, 24, 1, 607, 73], ⟨areaIndex (1, 8, 9), true, ((mkRat (30037) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 64, 635, 24, 12, 641, 656], ⟨areaIndex (3, 8, 9), true, ((mkRat (150319) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [660, 70, 73], ⟨areaIndex (0, 2, 4), false, ((mkRat (944113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [673, 666, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (91697) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 667, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (144177) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [47, 680, 24], ⟨areaIndex (0, 2, 8), true, ((mkRat (411341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [52, 12, 679], ⟨areaIndex (0, 3, 5), true, ((mkRat (344163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [55, 12, 681], ⟨areaIndex (0, 3, 9), true, ((mkRat (185883) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [686, 75, 24], ⟨areaIndex (0, 3, 9), false, ((mkRat (714887) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [24, 681, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (185883) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 653, 685], ⟨areaIndex (1, 2, 8), true, ((mkRat (59197) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [642, 678, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (357393) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [685, 650, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (45547) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 668, 52], ⟨areaIndex (2, 3, 5), true, ((mkRat (29551) 100000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [668, 42, 684], ⟨areaIndex (2, 5, 7), true, ((mkRat (363601) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 682], ⟨areaIndex (2, 7, 8), true, ((mkRat (86309) 250000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 683], ⟨areaIndex (2, 7, 9), true, ((mkRat (75469) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [686, 625, 62], ⟨areaIndex (3, 5, 8), true, ((mkRat (209237) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [672, 637, 683], ⟨areaIndex (4, 6, 7), true, ((mkRat (5454) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 26, 666, 629, 692, 678, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (2191) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [633, 648, 679, 629, 10, 669, 635], ⟨areaIndex (3, 4, 5), true, ((mkRat (134139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [633, 648, 679, 629, 657, 31, 665], ⟨areaIndex (4, 5, 8), true, ((mkRat (167577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [633, 648, 679, 629, 658, 652, 637], ⟨areaIndex (4, 5, 9), true, ((mkRat (6973) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [73, 705, 15, 691, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (48723) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [73, 705, 15, 691, 5, 688], ⟨areaIndex (0, 2, 5), true, ((mkRat (136137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 705, 15, 691, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (629517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, false⟩, [73, 705, 15, 691, 76, 88], ⟨areaIndex (4, 5, 7), false, ((mkRat (24157) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [73, 635, 643, 12, 66, 67], ⟨areaIndex (0, 1, 6), false, ((mkRat (373651) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [710, 52, 679, 12, 0, 674], ⟨areaIndex (1, 3, 6), true, ((mkRat (127161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [710, 52, 679, 12, 10, 705], ⟨areaIndex (3, 4, 6), true, ((mkRat (84667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [710, 52, 679, 12, 14, 702], ⟨areaIndex (3, 6, 8), true, ((mkRat (41087) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [710, 52, 679, 12, 658, 51, 707], ⟨areaIndex (4, 6, 9), true, ((mkRat (67089) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [75, 715, 694, 12, 1, 669, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (29283) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [78, 701, 33, 653, 1, 687, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (9747) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 7, true⟩, [78, 701, 33, 653, 671, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (99129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [645, 683, 33, 650, 31, 665, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (130647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 3, 7, false⟩, [169, 64, 685, 650, 696, 54, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (127023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 7, false⟩, [85, 703, 42, 677, 78, 671], ⟨areaIndex (1, 6, 7), false, ((mkRat (653723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [87, 682, 43, 42, 689, 690], ⟨areaIndex (0, 2, 6), true, ((mkRat (102367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [87, 682, 43, 42, 27, 695], ⟨areaIndex (1, 2, 6), true, ((mkRat (8541) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [87, 682, 43, 42, 26, 675, 676], ⟨areaIndex (1, 5, 6), true, ((mkRat (115161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [87, 682, 43, 42, 699, 662], ⟨areaIndex (2, 5, 6), true, ((mkRat (109529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [89, 720, 686, 51, 713, 717, 697], ⟨areaIndex (1, 6, 9), true, ((mkRat (37837) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [89, 720, 686, 51, 698, 673, 662], ⟨areaIndex (2, 5, 9), true, ((mkRat (199113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [90, 62, 686, 704, 669, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (201) 2000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [171, 683, 719, 716, 670, 724, 27], ⟨areaIndex (1, 2, 9), true, ((mkRat (52113) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [673, 709, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (366841) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 723, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (288367) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [73, 714, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (728461) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [706, 15, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (353577) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [707, 15, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (16273) 50000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [33, 727, 683], ⟨areaIndex (1, 6, 7), true, ((mkRat (11257) 31250))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 677, 714], ⟨areaIndex (2, 3, 4), true, ((mkRat (8643) 20000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [726, 42, 684], ⟨areaIndex (2, 5, 7), true, ((mkRat (18181) 50000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 728, 62], ⟨areaIndex (2, 5, 8), true, ((mkRat (385113) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [51, 721, 719], ⟨areaIndex (3, 4, 7), true, ((mkRat (19947) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [51, 686, 720], ⟨areaIndex (3, 4, 8), true, ((mkRat (186983) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [720, 716, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (14313) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 15, 731, 691, 73], ⟨areaIndex (0, 2, 5), true, ((mkRat (27231) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 690, 43, 732, 87], ⟨areaIndex (0, 2, 6), true, ((mkRat (102369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [738, 43, 739, 42, 87], ⟨areaIndex (2, 5, 6), true, ((mkRat (54771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [51, 1, 729, 10, 718], ⟨areaIndex (1, 3, 4), true, ((mkRat (38827) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 29, 673, 671, 711], ⟨areaIndex (1, 2, 4), true, ((mkRat (64531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 31, 59, 747, 86], ⟨areaIndex (1, 4, 7), true, ((mkRat (6083) 62500))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [747, 691, 29, 5, 26, 10, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (3443) 25000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [52, 1, 725, 10, 713, 15, 733], ⟨areaIndex (1, 3, 5), true, ((mkRat (1669) 10000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [725, 16, 684, 1, 736, 15, 733], ⟨areaIndex (1, 5, 7), true, ((mkRat (176267) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [741, 708, 734, 750, 14, 29, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (161481) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [10, 44, 51, 744, 735, 36, 693], ⟨areaIndex (2, 4, 6), true, ((mkRat (169869) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [746, 701, 51, 27, 729, 37, 85], ⟨areaIndex (1, 3, 9), true, ((mkRat (68737) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [691, 43, 52, 690, 12, 739, 84], ⟨areaIndex (0, 5, 6), true, ((mkRat (158193) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [690, 51, 47, 10, 24, 737, 89], ⟨areaIndex (0, 2, 9), true, ((mkRat (225387) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [694, 51, 64, 10, 24, 714, 89], ⟨areaIndex (0, 6, 9), true, ((mkRat (37159) 200000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 741, 700, 714, 43, 740, 83], ⟨areaIndex (6, 7, 8), true, ((mkRat (79703) 500000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 51, 701, 714, 44, 740, 83], ⟨areaIndex (6, 7, 9), true, ((mkRat (57999) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 720, 746, 24, 1, 686, 73], ⟨areaIndex (1, 8, 9), true, ((mkRat (60099) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 64, 714, 24, 12, 720, 733], ⟨areaIndex (3, 8, 9), true, ((mkRat (75191) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [737, 70, 73], ⟨areaIndex (0, 2, 4), false, ((mkRat (188769) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [749, 743, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (587) 1600))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 744, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (288369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [47, 756, 24], ⟨areaIndex (0, 2, 8), true, ((mkRat (411387) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [52, 12, 755], ⟨areaIndex (0, 3, 5), true, ((mkRat (344193) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [55, 12, 757], ⟨areaIndex (0, 3, 9), true, ((mkRat (74359) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [761, 75, 24], ⟨areaIndex (0, 3, 9), false, ((mkRat (89353) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [24, 757, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (74359) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 730, 760], ⟨areaIndex (1, 2, 8), true, ((mkRat (473763) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [721, 754, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (357497) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [760, 727, 64], ⟨areaIndex (1, 6, 8), true, ((mkRat (182273) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [36, 745, 52], ⟨areaIndex (2, 3, 5), true, ((mkRat (147771) 500000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 758], ⟨areaIndex (2, 7, 8), true, ((mkRat (172703) 500000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 759], ⟨areaIndex (2, 7, 9), true, ((mkRat (150999) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [761, 704, 62], ⟨areaIndex (3, 5, 8), true, ((mkRat (209331) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [719, 716, 759], ⟨areaIndex (4, 6, 7), true, ((mkRat (69861) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 26, 743, 708, 767, 754, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (175347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [712, 725, 755, 708, 10, 746, 714], ⟨areaIndex (3, 4, 5), true, ((mkRat (268497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [712, 725, 755, 708, 734, 31, 742], ⟨areaIndex (4, 5, 8), true, ((mkRat (167687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [712, 725, 755, 708, 735, 729, 716], ⟨areaIndex (4, 5, 9), true, ((mkRat (69779) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [73, 779, 15, 766, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (97449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [73, 779, 15, 766, 5, 763], ⟨areaIndex (0, 2, 5), true, ((mkRat (68089) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 779, 15, 766, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (314649) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, false⟩, [73, 779, 15, 766, 76, 88], ⟨areaIndex (4, 5, 7), false, ((mkRat (75487) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [784, 52, 755, 12, 0, 750], ⟨areaIndex (1, 3, 6), true, ((mkRat (127227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [784, 52, 755, 12, 10, 779], ⟨areaIndex (3, 4, 6), true, ((mkRat (84713) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [784, 52, 755, 12, 14, 776], ⟨areaIndex (3, 6, 8), true, ((mkRat (164433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [784, 52, 755, 12, 735, 51, 781], ⟨areaIndex (4, 6, 9), true, ((mkRat (67117) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [75, 788, 769, 12, 1, 746, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (14647) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [78, 775, 33, 730, 1, 762, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (311823) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 7, true⟩, [78, 775, 33, 730, 748, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (49571) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [722, 759, 33, 727, 31, 742, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (65337) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 3, 7, false⟩, [169, 64, 760, 727, 771, 54, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (31759) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 7, false⟩, [85, 777, 42, 753, 78, 748], ⟨areaIndex (1, 6, 7), false, ((mkRat (326833) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [87, 758, 43, 42, 764, 765], ⟨areaIndex (0, 2, 6), true, ((mkRat (12797) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [87, 758, 43, 42, 27, 770], ⟨areaIndex (1, 2, 6), true, ((mkRat (170847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [87, 758, 43, 42, 26, 751, 752], ⟨areaIndex (1, 5, 6), true, ((mkRat (115201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [89, 793, 761, 51, 786, 790, 772], ⟨areaIndex (1, 6, 9), true, ((mkRat (151413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [89, 793, 761, 51, 773, 749, 739], ⟨areaIndex (2, 5, 9), true, ((mkRat (39829) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [90, 62, 761, 778, 746, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (100513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [171, 759, 792, 789, 747, 797, 27], ⟨areaIndex (1, 2, 9), true, ((mkRat (52127) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [749, 783, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (183449) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 796, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (36047) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [73, 787, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (728369) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [780, 15, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (353687) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [781, 15, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (162779) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 753, 787], ⟨areaIndex (2, 3, 4), true, ((mkRat (86459) 200000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 800, 62], ⟨areaIndex (2, 5, 8), true, ((mkRat (77029) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [51, 794, 792], ⟨areaIndex (3, 4, 7), true, ((mkRat (159589) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [51, 761, 793], ⟨areaIndex (3, 4, 8), true, ((mkRat (46757) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [761, 778, 62], ⟨areaIndex (3, 5, 8), true, ((mkRat (418729) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [793, 789, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (89477) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 15, 803, 766, 73], ⟨areaIndex (0, 2, 5), true, ((mkRat (68093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 765, 43, 804, 87], ⟨areaIndex (0, 2, 6), true, ((mkRat (102377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [812, 12, 52, 14, 784], ⟨areaIndex (3, 6, 8), true, ((mkRat (164443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [51, 1, 801, 10, 791], ⟨areaIndex (1, 3, 4), true, ((mkRat (155367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 29, 749, 748, 785], ⟨areaIndex (1, 2, 4), true, ((mkRat (129071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 31, 59, 818, 86], ⟨areaIndex (1, 4, 7), true, ((mkRat (9733) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [39, 33, 775, 819, 78], ⟨areaIndex (4, 7, 9), true, ((mkRat (99143) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [818, 766, 29, 5, 26, 10, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (137727) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [52, 1, 798, 10, 786, 15, 805], ⟨areaIndex (1, 3, 5), true, ((mkRat (83489) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [808, 24, 51, 765, 38, 806, 75], ⟨areaIndex (2, 4, 9), true, ((mkRat (184867) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [811, 782, 806, 822, 14, 29, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (80769) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [10, 44, 51, 815, 807, 36, 768], ⟨areaIndex (2, 4, 6), true, ((mkRat (84949) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [817, 775, 51, 27, 801, 37, 85], ⟨areaIndex (1, 3, 9), true, ((mkRat (137517) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [766, 43, 52, 765, 12, 809, 84], ⟨areaIndex (0, 5, 6), true, ((mkRat (2472) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [765, 51, 47, 10, 24, 808, 89], ⟨areaIndex (0, 2, 9), true, ((mkRat (56353) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [769, 51, 64, 10, 24, 787, 89], ⟨areaIndex (0, 6, 9), true, ((mkRat (185811) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 811, 774, 787, 43, 810, 83], ⟨areaIndex (6, 7, 8), true, ((mkRat (79749) 500000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 51, 775, 787, 44, 810, 83], ⟨areaIndex (6, 7, 9), true, ((mkRat (3627) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 793, 817, 24, 1, 761, 73], ⟨areaIndex (1, 8, 9), true, ((mkRat (120229) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 64, 787, 24, 12, 793, 805], ⟨areaIndex (3, 8, 9), true, ((mkRat (9401) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [26, 814, 782], ⟨areaIndex (0, 1, 2), true, ((mkRat (65327) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [824, 782, 19], ⟨areaIndex (0, 1, 8), true, ((mkRat (351987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [808, 70, 73], ⟨areaIndex (0, 2, 4), false, ((mkRat (9437) 10000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [821, 814, 15], ⟨areaIndex (0, 2, 4), true, ((mkRat (366913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 815, 21], ⟨areaIndex (0, 2, 7), true, ((mkRat (288377) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [47, 828, 24], ⟨areaIndex (0, 2, 8), true, ((mkRat (102853) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [52, 12, 827], ⟨areaIndex (0, 3, 5), true, ((mkRat (21513) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [55, 12, 829], ⟨areaIndex (0, 3, 9), true, ((mkRat (371811) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [794, 826, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (357553) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [36, 43, 816], ⟨areaIndex (2, 3, 8), true, ((mkRat (350443) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [823, 47, 793], ⟨areaIndex (2, 4, 8), true, ((mkRat (408541) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 831], ⟨areaIndex (2, 7, 9), true, ((mkRat (18879) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [51, 794, 820], ⟨areaIndex (3, 4, 7), true, ((mkRat (319179) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [51, 833, 793], ⟨areaIndex (3, 4, 8), true, ((mkRat (37409) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [75, 833, 24, 841, 70, 72], ⟨areaIndex (0, 2, 9), false, ((mkRat (376933) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [78, 845, 33, 802, 1, 836, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (311779) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 2, 4, false⟩, [78, 845, 33, 802, 818, 85], ⟨areaIndex (2, 4, 9), false, ((mkRat (117763) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [795, 831, 33, 799, 31, 813, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (130689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 3, 7, false⟩, [169, 64, 832, 799, 842, 54, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (127043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 1, true⟩, [87, 830, 43, 42, 834, 3, 835], ⟨areaIndex (0, 1, 6), true, ((mkRat (38409) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [87, 830, 43, 42, 838, 839], ⟨areaIndex (0, 2, 6), true, ((mkRat (102381) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 838 (0, 2, 7) true, [((mkRat (-288377) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 839 (0, 2, 8) true, [((mkRat (-102853) 250000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 836 (0, 2, 4) true, [((mkRat (9437) 10000), []), (-1, [1])]⟩,
    ⟨.endpoint 843 (2, 3, 8) true, [((mkRat (-350443) 1000000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 39 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 844 (2, 4, 8) false, [((mkRat (-408541) 1000000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 846 (3, 4, 7) false, [((mkRat (-1319179) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 842 (1, 3, 7) true, [((mkRat (-357553) 1000000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 847 (3, 4, 8) false, [((mkRat (-137409) 100000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 31 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 26 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 854 (0, 2, 6) true, [((mkRat (-102381) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 54 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 813 (4, 6, 8) true, [((mkRat (-89477) 250000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 853 (0, 1, 6) false, [((mkRat (-38409) 100000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 852 (3, 7, 9) true, [((mkRat (-127043) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 851 (4, 8, 9) false, [((mkRat (-130689) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 51 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 38 (2, 3, 9) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 833 (3, 8, 9) true, [((mkRat (-9401) 62500), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 840 (0, 3, 5) true, [((mkRat (-21513) 62500), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 12 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 15 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 825 (2, 4, 6) false, [((mkRat (-84949) 500000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 43 (2, 6, 8) true, [((mkRat (-93) 1000), []), (1, [1, 7]), (-1, [1, 11]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 805 (0, 4, 6) false, [((mkRat (728369) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 807 (0, 4, 9) false, [((mkRat (-162779) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 64 (6, 8, 9) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.relation (.quad (2, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (-1, [1, 5]), (1, [1, 9]), (-1, [4, 11]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.relation (.quad (2, 7, 8, 9) [6] false), [((mkRat (-449) 1000), []), (1, [1, 9]), (-1, [1, 13]), (1, [8, 11]), (-1, [9, 10]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.pentagon ⟨⟨(0, 2, 3, 9, 4), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (3049) 10000)), ⟨.record 5, (mkRat (93) 1000)⟩, ⟨.record 38, (mkRat (279) 1000)⟩, ⟨.record 51, (mkRat (93) 1000)⟩, ⟨.record 837, (mkRat (366913) 1000000)⟩, ⟨.record 848, (mkRat (376933) 500000)⟩, ⟨.record 807, (mkRat (162779) 500000)⟩, ⟨.record 850, (mkRat (117763) 250000)⟩⟩, false, ⟨.record 849, (mkRat (311779) 500000)⟩⟩, [((mkRat (-335743) 500000), [1]), ((mkRat (323761) 250000), [1, 13])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 14 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 56 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 59 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 52 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 42 (2, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 9]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩],
    [⟨0, 1, true, ((mkRat (6541) 20000))⟩,
    ⟨1, 1, true, ((mkRat (102853) 250000))⟩,
    ⟨2, 1, false, ((mkRat (9437) 10000))⟩,
    ⟨3, 1, false, ((mkRat (795467) 1000000))⟩,
    ⟨4, 3, false, ((mkRat (36483) 125000))⟩,
    ⟨4, 8, true, ((mkRat (413239) 500000))⟩,
    ⟨5, 10, true, ((mkRat (503613) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (449537) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (227189) 500000))⟩,
    ⟨8, 10, true, ((mkRat (254633) 500000))⟩,
    ⟨9, 0, false, ((mkRat (973057) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (462269) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (141717) 200000))⟩,
    ⟨11, 7, true, ((mkRat (25741) 200000))⟩,
    ⟨12, 6, false, ((mkRat (226211) 250000))⟩,
    ⟨13, 7, false, ((mkRat (54491) 100000))⟩,
    ⟨14, 6, true, ((mkRat (15789) 40000))⟩,
    ⟨15, 12, false, ((mkRat (838147) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (33353) 40000))⟩,
    ⟨17, 12, true, ((mkRat (364539) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (72227) 200000))⟩,
    ⟨18, 13, true, ((mkRat (442077) 1000000))⟩,
    ⟨19, 12, false, ((mkRat (788171) 1000000))⟩,
    ⟨20, 5, true, ((mkRat (355887) 1000000))⟩,
    ⟨21, 7, true, ((mkRat (131219) 1000000))⟩,
    ⟨22, 4, true, ((mkRat (63417) 500000))⟩,
    ⟨23, 6, true, ((mkRat (408933) 1000000))⟩,
    ⟨24, 6, true, ((mkRat (129313) 250000))⟩,
    ⟨25, 6, false, ((mkRat (887409) 1000000))⟩,
    ⟨26, 12, true, ((mkRat (367587) 1000000))⟩,
    ⟨27, 12, false, ((mkRat (393383) 500000))⟩,
    ⟨28, 4, false, ((mkRat (406503) 1000000))⟩,
    ⟨29, 12, false, ((mkRat (91173) 125000))⟩,
    ⟨30, 13, true, ((mkRat (64813) 125000))⟩,
    ⟨31, 2, true, ((mkRat (7307) 62500))⟩,
    ⟨32, 11, true, ((mkRat (753539) 1000000))⟩,
    ⟨33, 3, true, ((mkRat (3823) 40000))⟩,
    ⟨3, 1, false, ((mkRat (92937) 125000))⟩,
    ⟨4, 8, true, ((mkRat (413461) 500000))⟩,
    ⟨34, 10, false, ((mkRat (439203) 500000))⟩,
    ⟨6, 9, true, ((mkRat (23491) 50000))⟩,
    ⟨7, 9, true, ((mkRat (94893) 200000))⟩,
    ⟨8, 10, true, ((mkRat (51919) 100000))⟩,
    ⟨35, 9, false, ((mkRat (881201) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (964083) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (372573) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (134907) 200000))⟩,
    ⟨11, 7, true, ((mkRat (68851) 500000))⟩,
    ⟨13, 7, false, ((mkRat (542803) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (26033) 31250))⟩,
    ⟨17, 12, true, ((mkRat (46483) 125000))⟩,
    ⟨36, 7, false, ((mkRat (463249) 1000000))⟩,
    ⟨20, 5, true, ((mkRat (89759) 250000))⟩,
    ⟨21, 7, true, ((mkRat (2398) 15625))⟩,
    ⟨22, 4, true, ((mkRat (63657) 500000))⟩,
    ⟨37, 6, false, ((mkRat (797927) 1000000))⟩,
    ⟨24, 6, true, ((mkRat (65119) 125000))⟩,
    ⟨26, 12, true, ((mkRat (187557) 500000))⟩,
    ⟨38, 2, false, ((mkRat (5009) 12500))⟩,
    ⟨29, 12, false, ((mkRat (35923) 50000))⟩,
    ⟨39, 10, false, ((mkRat (878319) 1000000))⟩,
    ⟨40, 9, false, ((mkRat (220297) 250000))⟩,
    ⟨31, 2, true, ((mkRat (31271) 250000))⟩,
    ⟨32, 11, true, ((mkRat (379471) 500000))⟩,
    ⟨33, 3, true, ((mkRat (6029) 62500))⟩,
    ⟨3, 1, false, ((mkRat (73673) 100000))⟩,
    ⟨4, 3, false, ((mkRat (72947) 250000))⟩,
    ⟨4, 8, true, ((mkRat (827883) 1000000))⟩,
    ⟨34, 10, false, ((mkRat (438501) 500000))⟩,
    ⟨6, 9, true, ((mkRat (478339) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (482637) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (131009) 250000))⟩,
    ⟨35, 9, false, ((mkRat (220213) 250000))⟩,
    ⟨9, 0, false, ((mkRat (240319) 250000))⟩,
    ⟨10, 4, false, ((mkRat (22801) 62500))⟩,
    ⟨10, 5, false, ((mkRat (26757) 40000))⟩,
    ⟨16, 13, false, ((mkRat (416283) 500000))⟩,
    ⟨17, 12, true, ((mkRat (37567) 100000))⟩,
    ⟨36, 7, false, ((mkRat (456583) 1000000))⟩,
    ⟨20, 5, true, ((mkRat (90033) 250000))⟩,
    ⟨21, 7, true, ((mkRat (79081) 500000))⟩,
    ⟨22, 4, true, ((mkRat (127739) 1000000))⟩,
    ⟨37, 6, false, ((mkRat (793097) 1000000))⟩,
    ⟨24, 6, true, ((mkRat (32639) 62500))⟩,
    ⟨38, 2, false, ((mkRat (400131) 1000000))⟩,
    ⟨29, 12, false, ((mkRat (178481) 250000))⟩,
    ⟨39, 10, false, ((mkRat (876947) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (240319) 250000)), ((mkRat (102853) 250000), (mkRat (73673) 100000)), ((mkRat (31271) 250000), (mkRat (400131) 1000000)), ((mkRat (6029) 62500), (mkRat (72947) 250000)), ((mkRat (127739) 1000000), (mkRat (22801) 62500)), ((mkRat (90033) 250000), (mkRat (26757) 40000)), ((mkRat (32639) 62500), (mkRat (793097) 1000000)), ((mkRat (79081) 500000), (mkRat (456583) 1000000)), ((mkRat (827883) 1000000), 1), ((mkRat (482637) 1000000), (mkRat (220213) 250000)), ((mkRat (131009) 250000), (mkRat (876947) 1000000)), ((mkRat (379471) 500000), 1), ((mkRat (37567) 100000), (mkRat (178481) 250000)), ((mkRat (64813) 125000), (mkRat (416283) 500000))]⟩⟩

def bittt_node_rmpppmmmmpppmmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-58210218989) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-97249639899) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-16592153999) 125000000000)),
    .box (0, 6, 8) true ((mkRat (4061365093) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-218244621) 6250000000)),
    .box (1, 5, 7) true ((mkRat (56349437983) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-10717914419) 500000000000)),
    .box (1, 5, 9) true ((mkRat (27301911743) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-28922137) 1000000000)),
    .box (1, 6, 8) true ((mkRat (-2080136251) 20000000000)),
    .box (2, 5, 6) false ((mkRat (42332881991) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-10779592989) 62500000000)),
    .box (2, 5, 8) false ((mkRat (-379615839) 5000000000)),
    .box (2, 5, 9) false ((mkRat (12170790961) 250000000000)),
    .box (2, 7, 9) true ((mkRat (1263160521) 25000000000)),
    .box (3, 4, 5) true ((mkRat (-4022045173) 62500000000)),
    .box (3, 5, 8) false ((mkRat (-12496842351) 125000000000)),
    .box (3, 5, 9) false ((mkRat (23156880597) 250000000000)),
    .box (3, 6, 8) false ((mkRat (13317234131) 500000000000)),
    .box (4, 5, 6) true ((mkRat (2654700593) 31250000000)),
    .box (4, 5, 7) true ((mkRat (-103319149649) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (18386144071) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-249721941) 7812500000)),
    .box (5, 6, 7) true ((mkRat (2623804059) 62500000000)),
    .box (5, 6, 8) true ((mkRat (-13380337399) 1000000000000)),
    .box (5, 6, 9) true ((mkRat (62117696233) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (62405656361) 1000000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(5, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 9), [], 6, ((1, 6, 9), true)⟩ false ((mkRat (8427136589) 31250000000)),
    .capacity ⟨(2, 3, 8), [6], 9, ((2, 8, 9), true)⟩ true ((mkRat (8976570931) 15625000000)),
    .plucker ⟨2, 0, 6, 8, 9⟩ ((2, 6, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (102853) 250000))),
    (.floor (0, 2, 5) true, ((mkRat (9260164149) 62500000000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 2, 9) true, ((mkRat (6666211489) 31250000000))),
    (.floor (0, 3, 4) true, ((mkRat (220811643943) 250000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 2, 8) true, ((mkRat (88669425529) 250000000000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (2, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (17705021687) 25000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (240319) 250000))),
    (.cap (0, 1, 5) false .box, ((mkRat (5479513519) 15625000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (240319) 250000))),
    (.cap (0, 1, 8) false .box, ((mkRat (210747026093) 250000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (29478851163) 100000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (73673) 100000))),
    (.cap (0, 2, 7) true .box, ((mkRat (16223752349) 25000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (73673) 100000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15436467141) 15625000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (163236723731) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (58403217561) 62500000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (24307501901) 31250000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (59590181527) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (25116763091) 31250000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (5186773673) 7812500000))),
    (.cap (0, 7, 8) true .box, ((mkRat (186770209267) 250000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (36520710663) 50000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (29005893791) 31250000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (217879309223) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (94471) 125000))),
    (.cap (1, 5, 7) true .box, ((mkRat (73858839833) 125000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (491354148761) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (178652114547) 250000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (507227589063) 1000000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (8976570931) 15625000000))),
    (.cap (2, 3, 9) true .box, ((mkRat (50433983901) 100000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (54125660981) 62500000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (780483) 1000000))),
    (.cap (2, 5, 7) false .box, ((mkRat (356269412541) 500000000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (33389468157) 62500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (5334871841) 7812500000))),
    (.cap (3, 4, 8) false .box, ((mkRat (170714266107) 250000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (183557935883) 250000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (143604354887) 250000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (403793026329) 1000000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [47, 8, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (199659) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [73, 47, 21], ⟨areaIndex (0, 2, 9), false, ((mkRat (55073) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [76, 56, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (187113) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [92, 46, 59], ⟨areaIndex (2, 4, 9), false, ((mkRat (494011) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [95, 42, 43], ⟨areaIndex (6, 7, 8), false, ((mkRat (43529) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [22, 2, 23, 0, 65], ⟨areaIndex (1, 3, 5), true, ((mkRat (127773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [26, 1, 29, 0, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (107343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [24, 27, 23, 28, 86], ⟨areaIndex (1, 2, 4), true, ((mkRat (123869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 101, 43, 7, 95], ⟨areaIndex (0, 2, 6), true, ((mkRat (59041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 5, 7⟩), [36, 23, 34, 24, 94], ⟨areaIndex (1, 2, 3), true, ((mkRat (283879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 7⟩), [38, 23, 40, 108, 83], ⟨areaIndex (2, 4, 5), true, ((mkRat (6673) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 7, 8⟩), [42, 25, 43, 24, 95], ⟨areaIndex (1, 2, 6), true, ((mkRat (36511) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [36, 111, 34, 38, 88], ⟨areaIndex (2, 5, 7), true, ((mkRat (17803) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 8⟩), [38, 43, 39, 42, 95], ⟨areaIndex (2, 4, 6), true, ((mkRat (169381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [107, 10, 106, 9, 66], ⟨areaIndex (3, 4, 5), true, ((mkRat (37139) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [37, 9, 50, 4, 103], ⟨areaIndex (2, 3, 4), true, ((mkRat (340803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [37, 9, 50, 4, 88], ⟨areaIndex (0, 3, 9), true, ((mkRat (356943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [115, 11, 51, 9, 75], ⟨areaIndex (3, 4, 6), true, ((mkRat (1837) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [52, 11, 51, 13, 75], ⟨areaIndex (3, 6, 8), true, ((mkRat (27717) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [50, 1, 30, 9, 80], ⟨areaIndex (1, 3, 4), true, ((mkRat (8547) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [38, 27, 111, 28, 99], ⟨areaIndex (1, 2, 4), true, ((mkRat (64823) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [38, 29, 58, 121, 93], ⟨areaIndex (1, 4, 7), true, ((mkRat (98143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 5, 7, 8⟩), [42, 62, 43, 61, 105], ⟨areaIndex (2, 5, 6), true, ((mkRat (99347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [45, 122, 58, 24, 92], ⟨areaIndex (1, 7, 8), true, ((mkRat (53073) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [38, 32, 46, 122, 83], ⟨areaIndex (4, 7, 9), true, ((mkRat (19807) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 4, 7⟩), [37, 125, 46, 50, 104], ⟨areaIndex (3, 7, 9), true, ((mkRat (54227) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [110, 14, 34, 1, 23, 9, 71], ⟨areaIndex (1, 3, 5), true, ((mkRat (182549) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 15, 113, 1, 24, 14, 71], ⟨areaIndex (1, 5, 7), true, ((mkRat (211169) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [49, 2, 16, 127, 13, 27, 74], ⟨areaIndex (1, 5, 8), true, ((mkRat (143147) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 4 9), [116, 32, 50, 24, 37, 122, 85], ⟨areaIndex (2, 4, 9), true, ((mkRat (81783) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [120, 6, 9, 23, 1, 34, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (1669) 12500))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [50, 6, 17, 34, 117, 131, 74], ⟨areaIndex (2, 5, 9), true, ((mkRat (7049) 50000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [120, 46, 50, 24, 30, 36, 92], ⟨areaIndex (1, 3, 9), true, ((mkRat (32143) 250000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [10, 43, 51, 101, 11, 41, 90], ⟨areaIndex (0, 5, 6), true, ((mkRat (15497) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [101, 50, 47, 9, 21, 116, 97], ⟨areaIndex (0, 2, 9), true, ((mkRat (22109) 100000))⟩⟩,
    ⟨.relation (.six 3 4 1 2 7 9), [24, 50, 46, 120, 32, 116, 96], ⟨areaIndex (1, 2, 9), true, ((mkRat (49201) 250000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 49, 45, 118, 43, 48, 88], ⟨areaIndex (6, 7, 8), true, ((mkRat (25999) 200000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 50, 46, 118, 44, 48, 88], ⟨areaIndex (6, 7, 9), true, ((mkRat (105789) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [23, 53, 128, 35, 24, 51, 94], ⟨areaIndex (1, 3, 6), true, ((mkRat (3257) 25000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [127, 16, 10, 29, 2, 49, 66], ⟨areaIndex (4, 5, 8), true, ((mkRat (106967) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [120, 134, 9, 31, 1, 51, 66], ⟨areaIndex (4, 5, 6), true, ((mkRat (58247) 500000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [48, 123, 38, 51, 36, 141, 88], ⟨areaIndex (5, 6, 7), true, ((mkRat (72133) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 57, 9, 44, 5, 54, 88], ⟨areaIndex (0, 6, 9), true, ((mkRat (180591) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 64, 118, 21, 11, 60, 77], ⟨areaIndex (3, 8, 9), true, ((mkRat (33573) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 109, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (152041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [47, 135, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (40709) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [51, 11, 134], ⟨areaIndex (0, 3, 5), true, ((mkRat (34097) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [54, 11, 143], ⟨areaIndex (0, 3, 9), true, ((mkRat (366591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [140, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (292967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [21, 143, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (366591) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [35, 112, 139], ⟨areaIndex (1, 2, 3), true, ((mkRat (81167) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 136, 33], ⟨areaIndex (1, 2, 8), true, ((mkRat (95701) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [35, 114, 118], ⟨areaIndex (2, 3, 4), true, ((mkRat (409341) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [35, 123, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (285347) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [35, 43, 119], ⟨areaIndex (2, 3, 8), true, ((mkRat (64917) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [130, 47, 60], ⟨areaIndex (2, 4, 8), true, ((mkRat (174783) 500000))⟩⟩,
    ⟨.relation (.affine (2, 5, 8, 9)), [47, 132, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (16349) 50000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 137], ⟨areaIndex (2, 7, 8), true, ((mkRat (63199) 200000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 138], ⟨areaIndex (2, 7, 9), true, ((mkRat (291789) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 126, 125], ⟨areaIndex (3, 4, 7), true, ((mkRat (300489) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 144, 60], ⟨areaIndex (3, 4, 8), true, ((mkRat (80073) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 1, 4, 9, 3) false)) ⟨areaIndex (1, 2, 3), areaIndex (2, 3, 9), areaIndex (1, 2, 9), (mkRat (1023) 1000)⟩, [151, 91], ⟨areaIndex (1, 2, 9), true, ((mkRat (102879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [65, 23, 6, 2, 9, 120, 153], ⟨areaIndex (3, 4, 5), true, ((mkRat (16911) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 23, 6, 2, 148, 133, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (89791) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [66, 127, 147, 2, 149, 29, 161], ⟨areaIndex (4, 5, 8), true, ((mkRat (152963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [66, 127, 147, 2, 17, 30, 50], ⟨areaIndex (4, 5, 9), true, ((mkRat (128321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [71, 131, 14, 6, 13, 155, 161], ⟨areaIndex (3, 5, 8), true, ((mkRat (194281) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, false⟩, [72, 42, 20, 109, 73, 81], ⟨areaIndex (0, 6, 8), false, ((mkRat (127707) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 2, 3, true⟩, [73, 47, 21, 135, 70, 90], ⟨areaIndex (2, 3, 9), false, ((mkRat (466671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [74, 163, 14, 147, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (97427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [74, 163, 14, 147, 74], ⟨areaIndex (0, 3, 5), false, ((mkRat (312179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [171, 51, 134, 11, 0, 127], ⟨areaIndex (1, 3, 6), true, ((mkRat (32641) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [171, 51, 134, 11, 9, 163], ⟨areaIndex (3, 4, 6), true, ((mkRat (34373) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [171, 51, 134, 11, 13, 167], ⟨areaIndex (3, 6, 8), true, ((mkRat (129) 800))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [171, 51, 134, 11, 17, 50, 166], ⟨areaIndex (4, 6, 9), true, ((mkRat (62983) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 7, false⟩, [79, 165, 18, 14, 145, 38, 158], ⟨areaIndex (2, 5, 7), true, ((mkRat (350577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 3, 7, false⟩, [168, 64, 21, 143, 12, 53, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (12009) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [83, 159, 32, 162, 1, 71, 78], ⟨areaIndex (0, 4, 9), false, ((mkRat (301383) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 7, true⟩, [83, 159, 32, 162, 122, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (25097) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [85, 177, 32, 133, 29, 161, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (120969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 7, 8, false⟩, [88, 173, 114, 35, 158, 55, 58], ⟨areaIndex (6, 7, 8), true, ((mkRat (14663) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 5, false⟩, [90, 174, 43, 35, 131, 163, 165], ⟨areaIndex (4, 5, 6), true, ((mkRat (79427) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [95, 181, 43, 42, 145, 146], ⟨areaIndex (0, 2, 6), true, ((mkRat (61901) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [95, 181, 43, 42, 24, 152], ⟨areaIndex (1, 2, 6), true, ((mkRat (46863) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [95, 181, 43, 42, 23, 128, 129], ⟨areaIndex (1, 5, 6), true, ((mkRat (1223) 10000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [95, 181, 43, 42, 83, 124], ⟨areaIndex (1, 6, 7), false, ((mkRat (586549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 8, false⟩, [95, 181, 43, 42, 84, 87], ⟨areaIndex (1, 6, 8), false, ((mkRat (653623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 4, true⟩, [95, 181, 43, 42, 38, 156], ⟨areaIndex (2, 4, 6), true, ((mkRat (36333) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [95, 181, 43, 42, 176, 157], ⟨areaIndex (2, 5, 6), true, ((mkRat (2359) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 3, 4, true⟩, [95, 181, 43, 42, 88, 160, 161], ⟨areaIndex (3, 4, 6), false, ((mkRat (178871) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 4, 7, false⟩, [95, 181, 43, 42, 92, 58], ⟨areaIndex (4, 6, 7), false, ((mkRat (137077) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 4, 8, false⟩, [95, 181, 43, 42, 93, 100], ⟨areaIndex (4, 6, 8), false, ((mkRat (579041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [97, 180, 144, 50, 154, 131, 157], ⟨areaIndex (2, 5, 9), true, ((mkRat (46691) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [98, 63, 144, 164, 120, 27, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (98541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [191, 138, 179, 175, 121, 184, 24], ⟨areaIndex (1, 2, 9), true, ((mkRat (269881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 5, false⟩, [191, 138, 179, 175, 27, 185, 128], ⟨areaIndex (1, 5, 9), true, ((mkRat (15689) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 4, true⟩, [191, 138, 179, 175, 188, 38], ⟨areaIndex (2, 4, 9), true, ((mkRat (192697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 2, false⟩, [192, 64, 180, 175, 5, 183, 146], ⟨areaIndex (0, 2, 9), true, ((mkRat (115811) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [192, 64, 180, 175, 160, 53, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (31581) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [196, 170, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (315939) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 183, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (154901) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [47, 198, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (208811) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [74, 173, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (723069) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [165, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (338963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [166, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (314321) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [35, 184, 172], ⟨areaIndex (1, 2, 3), true, ((mkRat (51377) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [199, 133, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (43487) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [35, 188, 173], ⟨areaIndex (2, 3, 4), true, ((mkRat (44653) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [35, 189, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (6079) 20000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [35, 43, 174], ⟨areaIndex (2, 3, 8), true, ((mkRat (1389) 4000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [197, 47, 180], ⟨areaIndex (2, 4, 8), true, ((mkRat (203333) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [189, 42, 142], ⟨areaIndex (2, 5, 7), true, ((mkRat (22201) 62500))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 193, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (93191) 250000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [42, 43, 181], ⟨areaIndex (2, 7, 8), true, ((mkRat (33263) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [50, 199, 179], ⟨areaIndex (3, 4, 7), true, ((mkRat (9991) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 144, 180], ⟨areaIndex (3, 4, 8), true, ((mkRat (348261) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [144, 164, 63], ⟨areaIndex (3, 5, 8), true, ((mkRat (203437) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [180, 175, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (67987) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 202, 43, 201, 95], ⟨areaIndex (0, 2, 6), true, ((mkRat (126631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 8⟩), [38, 43, 211, 42, 95], ⟨areaIndex (2, 4, 6), true, ((mkRat (38321) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [212, 43, 213, 42, 95], ⟨areaIndex (2, 5, 6), true, ((mkRat (15841) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 7⟩), [215, 147, 163, 12, 74], ⟨areaIndex (3, 5, 7), true, ((mkRat (46689) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [50, 1, 194, 9, 178], ⟨areaIndex (1, 3, 4), true, ((mkRat (158743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [38, 27, 131, 122, 99], ⟨areaIndex (1, 2, 4), true, ((mkRat (135173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [38, 29, 58, 224, 93], ⟨areaIndex (1, 4, 7), true, ((mkRat (98801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [214, 225, 58, 24, 92], ⟨areaIndex (1, 7, 8), true, ((mkRat (28119) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [38, 32, 159, 225, 83], ⟨areaIndex (4, 7, 9), true, ((mkRat (50297) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [224, 147, 27, 4, 23, 9, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (71197) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [206, 14, 209, 1, 23, 9, 71], ⟨areaIndex (1, 3, 5), true, ((mkRat (201747) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 15, 212, 1, 24, 14, 71], ⟨areaIndex (1, 5, 7), true, ((mkRat (55013) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [216, 170, 204, 229, 13, 27, 74], ⟨areaIndex (1, 5, 8), true, ((mkRat (84447) 500000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 6 9), [220, 32, 175, 24, 44, 225, 186], ⟨areaIndex (2, 4, 9), true, ((mkRat (195087) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [223, 159, 50, 24, 194, 36, 92], ⟨areaIndex (1, 3, 9), true, ((mkRat (34649) 250000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [147, 43, 51, 202, 11, 213, 90], ⟨areaIndex (0, 5, 6), true, ((mkRat (183143) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 7 9), [207, 47, 32, 210, 233, 214, 84], ⟨areaIndex (3, 7, 9), true, ((mkRat (31769) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [202, 50, 47, 9, 21, 208, 97], ⟨areaIndex (0, 2, 9), true, ((mkRat (118991) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [150, 50, 64, 9, 21, 173, 97], ⟨areaIndex (0, 6, 9), true, ((mkRat (1549) 8000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 50, 159, 173, 44, 215, 88], ⟨areaIndex (6, 7, 9), true, ((mkRat (61943) 500000))⟩⟩,
    ⟨.relation (.six 3 5 2 6 7 8), [42, 217, 214, 51, 43, 222, 89], ⟨areaIndex (6, 7, 8), true, ((mkRat (169829) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [5, 51, 228, 11, 14, 35, 190], ⟨areaIndex (0, 2, 5), true, ((mkRat (84073) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [215, 234, 15, 51, 12, 182, 74], ⟨areaIndex (5, 6, 7), true, ((mkRat (8473) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 180, 223, 21, 1, 144, 74], ⟨areaIndex (1, 8, 9), true, ((mkRat (56281) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 64, 173, 21, 11, 180, 203], ⟨areaIndex (3, 8, 9), true, ((mkRat (30253) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 219, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (312631) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [47, 236, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (211991) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [51, 11, 234], ⟨areaIndex (0, 3, 5), true, ((mkRat (369143) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [54, 11, 237], ⟨areaIndex (0, 3, 9), true, ((mkRat (3037) 8000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 195, 242], ⟨areaIndex (1, 2, 8), true, ((mkRat (475443) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [235, 233, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (22417) 62500))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [35, 220, 173], ⟨areaIndex (2, 3, 4), true, ((mkRat (45647) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [35, 221, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (39091) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [232, 47, 180], ⟨areaIndex (2, 4, 8), true, ((mkRat (12783) 31250))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [221, 42, 241], ⟨areaIndex (2, 5, 7), true, ((mkRat (97297) 250000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 239], ⟨areaIndex (2, 7, 8), true, ((mkRat (355829) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 238], ⟨areaIndex (2, 7, 9), true, ((mkRat (154943) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 235, 227], ⟨areaIndex (3, 4, 7), true, ((mkRat (32067) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 243, 180], ⟨areaIndex (3, 4, 8), true, ((mkRat (182617) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [243, 164, 63], ⟨areaIndex (3, 5, 8), true, ((mkRat (423847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [65, 23, 240, 170, 9, 223, 250], ⟨areaIndex (3, 4, 5), true, ((mkRat (147421) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 23, 240, 170, 247, 233, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (94781) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [66, 229, 246, 170, 204, 29, 257], ⟨areaIndex (4, 5, 8), true, ((mkRat (43053) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [66, 229, 246, 170, 205, 194, 50], ⟨areaIndex (4, 5, 9), true, ((mkRat (141577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [74, 259, 14, 246, 74], ⟨areaIndex (0, 3, 5), false, ((mkRat (150023) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 7, false⟩, [74, 259, 14, 246, 68, 85, 225], ⟨areaIndex (1, 5, 7), false, ((mkRat (545831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [74, 259, 14, 246, 74], ⟨areaIndex (3, 4, 5), false, ((mkRat (525791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, false⟩, [74, 259, 14, 246, 78, 96], ⟨areaIndex (4, 5, 7), false, ((mkRat (571717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [263, 51, 234, 11, 0, 229], ⟨areaIndex (1, 3, 6), true, ((mkRat (138819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [263, 51, 234, 11, 200, 233, 196], ⟨areaIndex (1, 6, 9), true, ((mkRat (19877) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [263, 51, 234, 11, 9, 259], ⟨areaIndex (3, 4, 6), true, ((mkRat (7303) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [263, 51, 234, 11, 13, 258], ⟨areaIndex (3, 6, 8), true, ((mkRat (173239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [263, 51, 234, 11, 205, 50, 262], ⟨areaIndex (4, 6, 9), true, ((mkRat (134827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [83, 255, 32, 195, 1, 71, 78], ⟨areaIndex (0, 4, 9), false, ((mkRat (582363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 7, true⟩, [83, 255, 32, 195, 225, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (102521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [186, 238, 32, 268, 29, 218, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (16519) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 3, 7, false⟩, [187, 64, 242, 268, 249, 53, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (327) 2500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 4, 5, false⟩, [169, 54, 44, 35, 228, 259, 262], ⟨areaIndex (4, 5, 6), true, ((mkRat (172283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [95, 239, 43, 42, 244, 245], ⟨areaIndex (0, 2, 6), true, ((mkRat (12823) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [95, 239, 43, 42, 24, 248], ⟨areaIndex (1, 2, 6), true, ((mkRat (101789) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [95, 239, 43, 42, 23, 230, 231], ⟨areaIndex (1, 5, 6), true, ((mkRat (128329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [95, 239, 43, 42, 83, 226], ⟨areaIndex (1, 6, 7), false, ((mkRat (73181) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 4, true⟩, [95, 239, 43, 42, 38, 252], ⟨areaIndex (2, 4, 6), true, ((mkRat (96011) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [95, 239, 43, 42, 253, 213], ⟨areaIndex (2, 5, 6), true, ((mkRat (66321) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 3, 4, true⟩, [95, 239, 43, 42, 88, 256, 257], ⟨areaIndex (3, 4, 6), false, ((mkRat (69281) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [97, 274, 243, 50, 251, 228, 213], ⟨areaIndex (2, 5, 9), true, ((mkRat (206733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [98, 63, 243, 260, 223, 27, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (101327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [191, 238, 273, 271, 224, 278, 24], ⟨areaIndex (1, 2, 9), true, ((mkRat (4459) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 5, false⟩, [191, 238, 273, 271, 27, 279, 230], ⟨areaIndex (1, 5, 9), true, ((mkRat (130847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 4, true⟩, [191, 238, 273, 271, 281, 38], ⟨areaIndex (2, 4, 9), true, ((mkRat (41311) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 2, false⟩, [192, 64, 274, 271, 5, 277, 245], ⟨areaIndex (0, 2, 9), true, ((mkRat (15161) 62500))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 3, 2, 5, 1), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 3, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 5, 7) false .box), ((mkRat (82403368931) 125000000000))⟩, ⟨.seed (.cost (1, 5, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 5) false .box), ((mkRat (105892779769) 200000000000))⟩⟩) ⟨areaIndex (1, 3, 7), areaIndex (1, 5, 7), areaIndex (3, 5, 7), (mkRat (20164) 15625)⟩, [249, 264], ⟨areaIndex (3, 5, 7), true, ((mkRat (206967) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 277, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (31423) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [47, 289, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (13393) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [74, 269, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (712359) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [261, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (89553) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [262, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (327577) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [35, 278, 267], ⟨areaIndex (1, 2, 3), true, ((mkRat (435397) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [275, 233, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (90599) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [35, 282, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (159321) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [35, 43, 270], ⟨areaIndex (2, 3, 8), true, ((mkRat (359239) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [288, 47, 274], ⟨areaIndex (2, 4, 8), true, ((mkRat (431707) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [282, 42, 241], ⟨areaIndex (2, 5, 7), true, ((mkRat (197551) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 284, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (392733) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [50, 275, 273], ⟨areaIndex (3, 4, 7), true, ((mkRat (326321) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 243, 274], ⟨areaIndex (3, 4, 8), true, ((mkRat (376417) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [243, 260, 63], ⟨areaIndex (3, 5, 8), true, ((mkRat (433827) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [274, 271, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (359979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 292, 43, 291, 95], ⟨areaIndex (0, 2, 6), true, ((mkRat (129309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 8⟩), [38, 43, 300, 42, 95], ⟨areaIndex (2, 4, 6), true, ((mkRat (39193) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [301, 43, 302, 42, 95], ⟨areaIndex (2, 5, 6), true, ((mkRat (137147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [50, 1, 285, 9, 272], ⟨areaIndex (1, 3, 4), true, ((mkRat (16853) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [38, 27, 228, 225, 266], ⟨areaIndex (1, 2, 4), true, ((mkRat (137499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [38, 29, 58, 311, 93], ⟨areaIndex (1, 4, 7), true, ((mkRat (49539) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [229, 14, 27, 246, 265], ⟨areaIndex (0, 1, 5), true, ((mkRat (6311) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [254, 312, 58, 24, 92], ⟨areaIndex (1, 7, 8), true, ((mkRat (115237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [38, 32, 255, 312, 83], ⟨areaIndex (4, 7, 9), true, ((mkRat (102613) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [311, 246, 27, 4, 23, 9, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (147249) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [296, 14, 298, 1, 23, 9, 71], ⟨areaIndex (1, 3, 5), true, ((mkRat (5167) 25000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 15, 301, 1, 24, 14, 71], ⟨areaIndex (1, 5, 7), true, ((mkRat (225087) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [304, 313, 294, 317, 13, 27, 74], ⟨areaIndex (1, 5, 8), true, ((mkRat (178743) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [310, 255, 50, 24, 285, 36, 92], ⟨areaIndex (1, 3, 9), true, ((mkRat (72857) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [246, 43, 51, 292, 11, 302, 90], ⟨areaIndex (0, 5, 6), true, ((mkRat (19271) 100000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 7 9), [297, 47, 32, 299, 320, 254, 84], ⟨areaIndex (3, 7, 9), true, ((mkRat (136499) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 50, 255, 269, 44, 303, 88], ⟨areaIndex (6, 7, 9), true, ((mkRat (133743) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 2 6 7 8), [42, 305, 254, 51, 43, 290, 89], ⟨areaIndex (6, 7, 8), true, ((mkRat (18273) 100000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [5, 51, 316, 11, 14, 35, 283], ⟨areaIndex (0, 2, 5), true, ((mkRat (21869) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [303, 321, 15, 51, 12, 276, 74], ⟨areaIndex (5, 6, 7), true, ((mkRat (177637) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 274, 310, 21, 1, 243, 74], ⟨areaIndex (1, 8, 9), true, ((mkRat (122937) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 64, 269, 21, 11, 274, 293], ⟨areaIndex (3, 8, 9), true, ((mkRat (78199) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [287, 313, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (324823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [316, 325, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (415201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 307, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (315309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [50, 9, 272], ⟨areaIndex (0, 3, 9), true, ((mkRat (393883) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [51, 11, 321], ⟨areaIndex (0, 3, 5), true, ((mkRat (37871) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 286, 327], ⟨areaIndex (1, 2, 8), true, ((mkRat (501313) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [322, 320, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (375213) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [35, 308, 269], ⟨areaIndex (2, 3, 4), true, ((mkRat (23577) 50000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [35, 309, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (323147) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [309, 42, 326], ⟨areaIndex (2, 5, 7), true, ((mkRat (50973) 125000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 324], ⟨areaIndex (2, 7, 8), true, ((mkRat (36873) 100000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 323], ⟨areaIndex (2, 7, 9), true, ((mkRat (319743) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 322, 315], ⟨areaIndex (3, 4, 7), true, ((mkRat (20757) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 328, 274], ⟨areaIndex (3, 4, 8), true, ((mkRat (7631) 20000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [328, 260, 63], ⟨areaIndex (3, 5, 8), true, ((mkRat (5487) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [65, 23, 325, 313, 9, 310, 336], ⟨areaIndex (3, 4, 5), true, ((mkRat (305589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 23, 325, 313, 332, 320, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (197307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [66, 317, 333, 313, 294, 29, 342], ⟨areaIndex (4, 5, 8), true, ((mkRat (45083) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [66, 317, 333, 313, 295, 285, 50], ⟨areaIndex (4, 5, 9), true, ((mkRat (29343) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [74, 344, 14, 333, 74], ⟨areaIndex (0, 3, 5), false, ((mkRat (117869) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [74, 344, 14, 333, 74], ⟨areaIndex (3, 4, 5), false, ((mkRat (8066) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 7, false⟩, [74, 344, 14, 333, 78, 96], ⟨areaIndex (4, 5, 7), false, ((mkRat (140621) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [348, 51, 321, 11, 66, 67], ⟨areaIndex (0, 1, 6), false, ((mkRat (713233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [348, 51, 321, 11, 0, 317], ⟨areaIndex (1, 3, 6), true, ((mkRat (142129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [348, 51, 321, 11, 329, 320, 287], ⟨areaIndex (1, 6, 9), true, ((mkRat (83159) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [348, 51, 321, 11, 9, 344], ⟨areaIndex (3, 4, 6), true, ((mkRat (469) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [348, 51, 321, 11, 13, 343], ⟨areaIndex (3, 6, 8), true, ((mkRat (178783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [348, 51, 321, 11, 332, 345], ⟨areaIndex (3, 6, 9), true, ((mkRat (93291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [348, 51, 321, 11, 295, 50, 347], ⟨areaIndex (4, 6, 9), true, ((mkRat (138493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [83, 340, 32, 286, 1, 71, 78], ⟨areaIndex (0, 4, 9), false, ((mkRat (571251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, false⟩, [83, 340, 32, 286, 335, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (138571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 7, true⟩, [83, 340, 32, 286, 312, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (20733) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [280, 323, 32, 353, 29, 306, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (13541) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 4, 5, false⟩, [169, 356, 44, 35, 316, 344, 347], ⟨areaIndex (4, 5, 6), true, ((mkRat (89241) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [95, 324, 43, 42, 331, 292], ⟨areaIndex (0, 2, 6), true, ((mkRat (16187) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [95, 324, 43, 42, 24, 334], ⟨areaIndex (1, 2, 6), true, ((mkRat (104041) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [95, 324, 43, 42, 23, 318, 319], ⟨areaIndex (1, 5, 6), true, ((mkRat (3273) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [95, 324, 43, 42, 83, 314], ⟨areaIndex (1, 6, 7), false, ((mkRat (584967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [95, 324, 43, 42, 338, 302], ⟨areaIndex (2, 5, 6), true, ((mkRat (27871) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 3, 4, true⟩, [95, 324, 43, 42, 88, 341, 342], ⟨areaIndex (3, 4, 6), false, ((mkRat (341573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [97, 361, 328, 50, 337, 316, 302], ⟨areaIndex (2, 5, 9), true, ((mkRat (107781) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [98, 63, 328, 345, 310, 27, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (51283) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [191, 323, 360, 357, 311, 364, 24], ⟨areaIndex (1, 2, 9), true, ((mkRat (145703) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 5, false⟩, [191, 323, 360, 357, 27, 365, 318], ⟨areaIndex (1, 5, 9), true, ((mkRat (33383) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 2, false⟩, [192, 64, 361, 357, 330, 363, 292], ⟨areaIndex (0, 2, 9), true, ((mkRat (61729) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 363, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (39437) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [47, 373, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (108229) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [74, 354, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (353667) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [346, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (91583) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [347, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (66543) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [35, 364, 352], ⟨areaIndex (1, 2, 3), true, ((mkRat (443211) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [340, 371, 32], ⟨areaIndex (1, 2, 7), true, ((mkRat (704149) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [359, 320, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (75457) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [35, 367, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (65071) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [35, 43, 355], ⟨areaIndex (2, 3, 8), true, ((mkRat (364783) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [367, 42, 326], ⟨areaIndex (2, 5, 7), true, ((mkRat (51249) 125000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 369, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (200781) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [50, 359, 360], ⟨areaIndex (3, 4, 7), true, ((mkRat (83809) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 328, 361], ⟨areaIndex (3, 4, 8), true, ((mkRat (48101) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [360, 357, 323], ⟨areaIndex (4, 6, 7), true, ((mkRat (375901) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [361, 357, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (366903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 375, 43, 374, 95], ⟨areaIndex (0, 2, 6), true, ((mkRat (32571) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [384, 43, 385, 42, 95], ⟨areaIndex (2, 5, 6), true, ((mkRat (35319) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [50, 1, 370, 9, 358], ⟨areaIndex (1, 3, 4), true, ((mkRat (43431) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [38, 27, 316, 312, 350], ⟨areaIndex (1, 2, 4), true, ((mkRat (140681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [38, 29, 58, 393, 93], ⟨areaIndex (1, 4, 7), true, ((mkRat (49729) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [317, 14, 27, 333, 349], ⟨areaIndex (0, 1, 5), true, ((mkRat (5273) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 8⟩), [42, 389, 43, 388, 105], ⟨areaIndex (2, 4, 6), true, ((mkRat (1587) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [339, 394, 58, 380, 92], ⟨areaIndex (1, 7, 8), true, ((mkRat (23593) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [38, 32, 340, 394, 83], ⟨areaIndex (4, 7, 9), true, ((mkRat (25949) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [393, 333, 27, 4, 23, 9, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (149871) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [379, 14, 382, 1, 23, 9, 71], ⟨areaIndex (1, 3, 5), true, ((mkRat (104257) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 15, 384, 1, 380, 14, 71], ⟨areaIndex (1, 5, 7), true, ((mkRat (228247) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [387, 395, 377, 400, 13, 27, 74], ⟨areaIndex (1, 5, 8), true, ((mkRat (91863) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [392, 340, 50, 380, 370, 36, 92], ⟨areaIndex (1, 3, 9), true, ((mkRat (150773) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 3 4 6 9), [354, 340, 357, 36, 50, 42, 92], ⟨areaIndex (3, 6, 9), true, ((mkRat (23531) 250000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [333, 43, 51, 375, 11, 385, 90], ⟨areaIndex (0, 5, 6), true, ((mkRat (19639) 100000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 7 9), [381, 47, 32, 383, 403, 339, 84], ⟨areaIndex (3, 7, 9), true, ((mkRat (2234) 15625))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 387, 339, 354, 43, 386, 88], ⟨areaIndex (6, 7, 8), true, ((mkRat (95253) 500000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 50, 340, 354, 44, 386, 88], ⟨areaIndex (6, 7, 9), true, ((mkRat (13967) 100000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [330, 51, 399, 11, 14, 35, 368], ⟨areaIndex (0, 2, 5), true, ((mkRat (179173) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [386, 405, 15, 51, 12, 362, 74], ⟨areaIndex (5, 6, 7), true, ((mkRat (22797) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 361, 392, 21, 1, 328, 74], ⟨areaIndex (1, 8, 9), true, ((mkRat (63099) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 64, 354, 21, 11, 361, 376], ⟨areaIndex (3, 8, 9), true, ((mkRat (79299) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [372, 395, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (41499) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [399, 409, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (105511) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 390, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (79071) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [50, 9, 358], ⟨areaIndex (0, 3, 9), true, ((mkRat (80999) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [51, 11, 405], ⟨areaIndex (0, 3, 5), true, ((mkRat (38239) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 371, 411], ⟨areaIndex (1, 2, 8), true, ((mkRat (127651) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [406, 403, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (386749) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [35, 396, 354], ⟨areaIndex (2, 3, 4), true, ((mkRat (19159) 40000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [35, 391, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (81819) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 9)), [35, 44, 404], ⟨areaIndex (2, 3, 9), true, ((mkRat (70031) 250000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [391, 42, 410], ⟨areaIndex (2, 5, 7), true, ((mkRat (104163) 250000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 407], ⟨areaIndex (2, 7, 8), true, ((mkRat (188253) 500000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 408], ⟨areaIndex (2, 7, 9), true, ((mkRat (32567) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 406, 398], ⟨areaIndex (3, 4, 7), true, ((mkRat (84943) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 412, 361], ⟨areaIndex (3, 4, 8), true, ((mkRat (6047) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [65, 23, 409, 395, 9, 392, 420], ⟨areaIndex (3, 4, 5), true, ((mkRat (312353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 23, 409, 395, 416, 403, 422], ⟨areaIndex (3, 5, 9), true, ((mkRat (203419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [66, 400, 417, 395, 377, 29, 427], ⟨areaIndex (4, 5, 8), true, ((mkRat (5767) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [351, 365, 405, 395, 378, 370, 357], ⟨areaIndex (4, 5, 9), true, ((mkRat (37531) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [74, 428, 14, 417, 74], ⟨areaIndex (0, 3, 5), false, ((mkRat (582581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 7, false⟩, [74, 428, 14, 417, 68, 85, 394], ⟨areaIndex (1, 5, 7), false, ((mkRat (531363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [74, 428, 14, 417, 74], ⟨areaIndex (3, 4, 5), false, ((mkRat (16017) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [432, 51, 405, 11, 66, 67], ⟨areaIndex (0, 1, 6), false, ((mkRat (710353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [432, 51, 405, 11, 0, 400], ⟨areaIndex (1, 3, 6), true, ((mkRat (18009) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [432, 51, 405, 11, 413, 403, 372], ⟨areaIndex (1, 6, 9), true, ((mkRat (6841) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [432, 51, 405, 11, 9, 428], ⟨areaIndex (3, 4, 6), true, ((mkRat (95429) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [432, 51, 405, 11, 416, 429], ⟨areaIndex (3, 6, 9), true, ((mkRat (97123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [432, 51, 405, 11, 378, 50, 431], ⟨areaIndex (4, 6, 9), true, ((mkRat (28077) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [83, 425, 32, 371, 1, 71, 78], ⟨areaIndex (0, 4, 9), false, ((mkRat (70571) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [83, 425, 32, 371, 83], ⟨areaIndex (1, 2, 9), false, ((mkRat (509519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, false⟩, [83, 425, 32, 371, 419, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (29003) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 7, true⟩, [83, 425, 32, 371, 394, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (104431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [366, 408, 32, 437, 29, 389, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (68273) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [95, 407, 43, 42, 415, 375], ⟨areaIndex (0, 2, 6), true, ((mkRat (65211) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [95, 407, 43, 42, 380, 418], ⟨areaIndex (1, 2, 6), true, ((mkRat (105733) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [95, 407, 43, 42, 23, 401, 402], ⟨areaIndex (1, 5, 6), true, ((mkRat (132337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [95, 407, 43, 42, 83, 397], ⟨areaIndex (1, 6, 7), false, ((mkRat (146123) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [95, 407, 43, 42, 423, 385], ⟨areaIndex (2, 5, 6), true, ((mkRat (35609) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 3, 4, true⟩, [95, 407, 43, 42, 88, 426, 427], ⟨areaIndex (3, 4, 6), false, ((mkRat (339289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [97, 445, 412, 50, 421, 399, 385], ⟨areaIndex (2, 5, 9), true, ((mkRat (219623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [98, 63, 412, 429, 392, 27, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (12903) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 2, false⟩, [191, 408, 444, 440, 414, 446, 415], ⟨areaIndex (0, 2, 9), true, ((mkRat (252293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [191, 408, 444, 440, 393, 447, 380], ⟨areaIndex (1, 2, 9), true, ((mkRat (298429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 5, false⟩, [191, 408, 444, 440, 27, 448, 401], ⟨areaIndex (1, 5, 9), true, ((mkRat (135119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 4, true⟩, [191, 408, 444, 440, 396, 38], ⟨areaIndex (2, 4, 9), true, ((mkRat (215469) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [400, 417, 395], ⟨areaIndex (0, 1, 3), true, ((mkRat (174091) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 446, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (158211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [47, 454, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (438293) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [74, 438, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (176019) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [430, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (23159) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [431, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (84031) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [35, 447, 436], ⟨areaIndex (1, 2, 3), true, ((mkRat (224269) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [425, 455, 32], ⟨areaIndex (1, 2, 7), true, ((mkRat (717099) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [443, 403, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (97197) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [35, 450, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (82109) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [35, 44, 439], ⟨areaIndex (2, 3, 9), true, ((mkRat (283123) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [450, 42, 410], ⟨areaIndex (2, 5, 7), true, ((mkRat (104453) 250000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 452, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (405623) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [50, 443, 444], ⟨areaIndex (3, 4, 7), true, ((mkRat (171223) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 412, 445], ⟨areaIndex (3, 4, 8), true, ((mkRat (24259) 62500))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [444, 440, 408], ⟨areaIndex (4, 6, 7), true, ((mkRat (192243) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [445, 440, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (369931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [465, 27, 23, 394, 433], ⟨areaIndex (1, 2, 4), true, ((mkRat (28583) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 460, 43, 459, 95], ⟨areaIndex (0, 2, 6), true, ((mkRat (65691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [469, 43, 470, 42, 95], ⟨areaIndex (2, 5, 6), true, ((mkRat (28669) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [50, 1, 453, 9, 441], ⟨areaIndex (1, 3, 4), true, ((mkRat (176809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [38, 29, 58, 475, 93], ⟨areaIndex (1, 4, 7), true, ((mkRat (24931) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [400, 14, 27, 417, 434], ⟨areaIndex (0, 1, 5), true, ((mkRat (53609) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 8⟩), [42, 474, 43, 473, 105], ⟨areaIndex (2, 4, 6), true, ((mkRat (201477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [424, 479, 58, 465, 92], ⟨areaIndex (1, 7, 8), true, ((mkRat (30091) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 7⟩), [468, 32, 425, 403, 442], ⟨areaIndex (3, 7, 9), true, ((mkRat (74023) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 7⟩), [457, 32, 425, 453, 442], ⟨areaIndex (4, 7, 9), true, ((mkRat (52653) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [475, 417, 27, 4, 23, 9, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (151299) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [464, 14, 467, 1, 23, 9, 71], ⟨areaIndex (1, 3, 5), true, ((mkRat (8383) 40000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 15, 469, 1, 465, 14, 71], ⟨areaIndex (1, 5, 7), true, ((mkRat (230869) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [472, 480, 462, 486, 13, 27, 74], ⟨areaIndex (1, 5, 8), true, ((mkRat (186059) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 6 9), [481, 32, 440, 465, 44, 479, 449], ⟨areaIndex (2, 4, 9), true, ((mkRat (220159) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [478, 425, 50, 465, 453, 36, 92], ⟨areaIndex (1, 3, 9), true, ((mkRat (19323) 125000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [417, 43, 51, 460, 11, 470, 90], ⟨areaIndex (0, 5, 6), true, ((mkRat (99257) 500000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 472, 424, 438, 43, 471, 88], ⟨areaIndex (6, 7, 8), true, ((mkRat (195637) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 50, 425, 438, 44, 471, 88], ⟨areaIndex (6, 7, 9), true, ((mkRat (143649) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [414, 51, 485, 11, 14, 35, 451], ⟨areaIndex (0, 2, 5), true, ((mkRat (91323) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 7), [466, 491, 12, 448, 3, 51, 66], ⟨areaIndex (5, 6, 7), true, ((mkRat (2323) 12500))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [458, 445, 478, 21, 1, 412, 74], ⟨areaIndex (1, 8, 9), true, ((mkRat (6391) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 64, 438, 21, 11, 445, 461], ⟨areaIndex (3, 8, 9), true, ((mkRat (19989) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [486, 417, 480], ⟨areaIndex (0, 1, 3), true, ((mkRat (699183) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [456, 480, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (335337) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [485, 494, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (85389) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 476, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (158691) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [50, 9, 441], ⟨areaIndex (0, 3, 9), true, ((mkRat (205839) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [51, 11, 491], ⟨areaIndex (0, 3, 5), true, ((mkRat (192257) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 455, 496], ⟨areaIndex (1, 2, 8), true, ((mkRat (519249) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [483, 490, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (39563) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [35, 481, 438], ⟨areaIndex (2, 3, 4), true, ((mkRat (97067) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [35, 477, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (65869) 200000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [477, 42, 495], ⟨areaIndex (2, 5, 7), true, ((mkRat (84437) 200000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 492], ⟨areaIndex (2, 7, 8), true, ((mkRat (381637) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 493], ⟨areaIndex (2, 7, 9), true, ((mkRat (329649) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 483, 484], ⟨areaIndex (3, 4, 7), true, ((mkRat (21647) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 497, 445], ⟨areaIndex (3, 4, 8), true, ((mkRat (194729) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [65, 23, 494, 480, 9, 478, 506], ⟨areaIndex (3, 4, 5), true, ((mkRat (158143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 23, 494, 480, 502, 490, 468], ⟨areaIndex (3, 5, 9), true, ((mkRat (41561) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [66, 486, 503, 480, 462, 29, 512], ⟨areaIndex (4, 5, 8), true, ((mkRat (7463) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [435, 448, 491, 480, 463, 453, 440], ⟨areaIndex (4, 5, 9), true, ((mkRat (152221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [74, 513, 14, 503, 74], ⟨areaIndex (0, 3, 5), false, ((mkRat (72331) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 7, false⟩, [74, 513, 14, 503, 68, 85, 479], ⟨areaIndex (1, 5, 7), false, ((mkRat (528979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [74, 513, 14, 503, 74], ⟨areaIndex (3, 4, 5), false, ((mkRat (25521) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [517, 51, 491, 11, 66, 67], ⟨areaIndex (0, 1, 6), false, ((mkRat (708647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [517, 51, 491, 11, 498, 486], ⟨areaIndex (1, 3, 6), true, ((mkRat (29211) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [517, 51, 491, 11, 499, 490, 456], ⟨areaIndex (1, 6, 9), true, ((mkRat (6959) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [517, 51, 491, 11, 9, 513], ⟨areaIndex (3, 4, 6), true, ((mkRat (48197) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [517, 51, 491, 11, 502, 514], ⟨areaIndex (3, 6, 9), true, ((mkRat (49781) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [517, 51, 491, 11, 463, 50, 516], ⟨areaIndex (4, 6, 9), true, ((mkRat (17699) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [83, 510, 32, 455, 1, 71, 78], ⟨areaIndex (0, 4, 9), false, ((mkRat (280041) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [83, 510, 32, 455, 83], ⟨areaIndex (1, 2, 9), false, ((mkRat (25277) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, false⟩, [83, 510, 32, 455, 505, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (149827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [449, 493, 32, 522, 29, 474, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (137063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [95, 492, 43, 42, 501, 460], ⟨areaIndex (0, 2, 6), true, ((mkRat (131549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [95, 492, 43, 42, 465, 504], ⟨areaIndex (1, 2, 6), true, ((mkRat (8609) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [95, 492, 43, 42, 23, 487, 488], ⟨areaIndex (1, 5, 6), true, ((mkRat (333) 2500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [95, 492, 43, 42, 83, 482], ⟨areaIndex (1, 6, 7), false, ((mkRat (292037) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [95, 492, 43, 42, 508, 470], ⟨areaIndex (2, 5, 6), true, ((mkRat (72053) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 3, 4, true⟩, [95, 492, 43, 42, 88, 511, 512], ⟨areaIndex (3, 4, 6), false, ((mkRat (337717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [97, 529, 497, 50, 507, 485, 470], ⟨areaIndex (2, 5, 9), true, ((mkRat (221673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [98, 63, 497, 514, 478, 27, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (20723) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 2, false⟩, [191, 493, 484, 525, 500, 530, 501], ⟨areaIndex (0, 2, 9), true, ((mkRat (256927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [191, 493, 484, 525, 475, 531, 465], ⟨areaIndex (1, 2, 9), true, ((mkRat (76269) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 5, false⟩, [191, 493, 484, 525, 27, 532, 487], ⟨areaIndex (1, 5, 9), true, ((mkRat (136323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 530, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (317549) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [47, 538, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (442927) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [74, 523, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (351073) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [515, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (14903) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [516, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (338221) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [35, 531, 521], ⟨areaIndex (1, 2, 3), true, ((mkRat (11357) 25000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [510, 539, 32], ⟨areaIndex (1, 2, 7), true, ((mkRat (29109) 40000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [528, 490, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (397411) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [35, 534, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (165053) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [35, 44, 524], ⟨areaIndex (2, 3, 9), true, ((mkRat (142781) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [534, 42, 495], ⟨areaIndex (2, 5, 7), true, ((mkRat (211473) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 536, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (407673) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [50, 528, 484], ⟨areaIndex (3, 4, 7), true, ((mkRat (348133) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 497, 529], ⟨areaIndex (3, 4, 8), true, ((mkRat (15599) 40000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [484, 525, 493], ⟨areaIndex (4, 6, 7), true, ((mkRat (390547) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [529, 525, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (74331) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [547, 27, 23, 479, 518], ⟨areaIndex (1, 2, 4), true, ((mkRat (72737) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 542, 43, 541, 95], ⟨areaIndex (0, 2, 6), true, ((mkRat (26477) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [551, 43, 552, 42, 95], ⟨areaIndex (2, 5, 6), true, ((mkRat (28919) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [50, 1, 537, 9, 526], ⟨areaIndex (1, 3, 4), true, ((mkRat (89421) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [38, 29, 58, 557, 93], ⟨areaIndex (1, 4, 7), true, ((mkRat (100029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [486, 14, 27, 503, 519], ⟨areaIndex (0, 1, 5), true, ((mkRat (27061) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 8⟩), [42, 556, 43, 555, 105], ⟨areaIndex (2, 4, 6), true, ((mkRat (50889) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [509, 561, 58, 547, 92], ⟨areaIndex (1, 7, 8), true, ((mkRat (12223) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 7⟩), [550, 32, 510, 490, 527], ⟨areaIndex (3, 7, 9), true, ((mkRat (38333) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 7⟩), [489, 32, 510, 537, 527], ⟨areaIndex (4, 7, 9), true, ((mkRat (21613) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [557, 503, 27, 4, 23, 9, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (76319) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [546, 14, 549, 1, 23, 9, 71], ⟨areaIndex (1, 3, 5), true, ((mkRat (210511) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 15, 551, 1, 547, 14, 71], ⟨areaIndex (1, 5, 7), true, ((mkRat (232859) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [554, 562, 544, 568, 13, 27, 74], ⟨areaIndex (1, 5, 8), true, ((mkRat (187447) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 6 9), [563, 32, 525, 547, 44, 561, 533], ⟨areaIndex (2, 4, 9), true, ((mkRat (112377) 500000))⟩⟩,
    ⟨.relation (.six 1 9 4 6 7 8), [492, 537, 58, 522, 556, 32, 191], ⟨areaIndex (1, 8, 9), true, ((mkRat (25903) 200000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [560, 510, 50, 547, 537, 36, 92], ⟨areaIndex (1, 3, 9), true, ((mkRat (157353) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [503, 43, 51, 542, 11, 552, 90], ⟨areaIndex (0, 5, 6), true, ((mkRat (199939) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 554, 509, 523, 43, 553, 88], ⟨areaIndex (6, 7, 8), true, ((mkRat (24877) 125000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 50, 510, 523, 44, 553, 88], ⟨areaIndex (6, 7, 9), true, ((mkRat (73171) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [500, 51, 567, 11, 14, 35, 535], ⟨areaIndex (0, 2, 5), true, ((mkRat (92607) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 7), [548, 574, 12, 532, 3, 51, 66], ⟨areaIndex (5, 6, 7), true, ((mkRat (9423) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 64, 523, 21, 11, 529, 543], ⟨areaIndex (3, 8, 9), true, ((mkRat (40169) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [568, 503, 562], ⟨areaIndex (0, 1, 3), true, ((mkRat (703269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [540, 562, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (337567) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [567, 577, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (107713) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 558, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (63677) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [50, 9, 526], ⟨areaIndex (0, 3, 9), true, ((mkRat (104041) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [51, 11, 574], ⟨areaIndex (0, 3, 5), true, ((mkRat (385939) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 539, 572], ⟨areaIndex (1, 2, 8), true, ((mkRat (527591) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [565, 573, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (80737) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [35, 563, 523], ⟨areaIndex (2, 3, 4), true, ((mkRat (7646) 15625))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [35, 559, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (66119) 200000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [559, 42, 578], ⟨areaIndex (2, 5, 7), true, ((mkRat (85211) 200000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 575], ⟨areaIndex (2, 7, 8), true, ((mkRat (48127) 125000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 576], ⟨areaIndex (2, 7, 9), true, ((mkRat (166171) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 565, 566], ⟨areaIndex (3, 4, 7), true, ((mkRat (354397) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 579, 529], ⟨areaIndex (3, 4, 8), true, ((mkRat (390739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [65, 23, 577, 562, 9, 560, 588], ⟨areaIndex (3, 4, 5), true, ((mkRat (318801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 23, 577, 562, 584, 573, 550], ⟨areaIndex (3, 5, 9), true, ((mkRat (42187) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [520, 532, 574, 562, 544, 29, 556], ⟨areaIndex (4, 5, 8), true, ((mkRat (188113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [520, 532, 574, 562, 545, 537, 525], ⟨areaIndex (4, 5, 9), true, ((mkRat (153513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [74, 595, 14, 585, 74], ⟨areaIndex (0, 3, 5), false, ((mkRat (576133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 7, false⟩, [74, 595, 14, 585, 68, 85, 561], ⟨areaIndex (1, 5, 7), false, ((mkRat (527329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [74, 595, 14, 585, 74], ⟨areaIndex (3, 4, 5), false, ((mkRat (101799) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [599, 51, 574, 11, 66, 67], ⟨areaIndex (0, 1, 6), false, ((mkRat (141509) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [599, 51, 574, 11, 580, 568], ⟨areaIndex (1, 3, 6), true, ((mkRat (147503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [599, 51, 574, 11, 581, 573, 540], ⟨areaIndex (1, 6, 9), true, ((mkRat (88053) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [599, 51, 574, 11, 9, 595], ⟨areaIndex (3, 4, 6), true, ((mkRat (38807) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [599, 51, 574, 11, 584, 596], ⟨areaIndex (3, 6, 9), true, ((mkRat (50613) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [599, 51, 574, 11, 545, 50, 598], ⟨areaIndex (4, 6, 9), true, ((mkRat (142351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [83, 592, 32, 539, 1, 71, 78], ⟨areaIndex (0, 4, 9), false, ((mkRat (278523) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [83, 592, 32, 539, 83], ⟨areaIndex (1, 2, 9), false, ((mkRat (502847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, false⟩, [83, 592, 32, 539, 587, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (153859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [533, 576, 32, 604, 29, 556, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (137369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [95, 575, 43, 42, 583, 542], ⟨areaIndex (0, 2, 6), true, ((mkRat (13253) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [95, 575, 43, 42, 547, 586], ⟨areaIndex (1, 2, 6), true, ((mkRat (218527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [95, 575, 43, 42, 23, 569, 570], ⟨areaIndex (1, 5, 6), true, ((mkRat (33447) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [95, 575, 43, 42, 83, 564], ⟨areaIndex (1, 6, 7), false, ((mkRat (467) 800))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [95, 575, 43, 42, 590, 552], ⟨areaIndex (2, 5, 6), true, ((mkRat (9071) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 3, 4, true⟩, [95, 575, 43, 42, 88, 593, 594], ⟨areaIndex (3, 4, 6), false, ((mkRat (168047) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [97, 611, 579, 50, 589, 567, 552], ⟨areaIndex (2, 5, 9), true, ((mkRat (223171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [98, 63, 579, 596, 560, 27, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (103873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 2, false⟩, [191, 576, 566, 607, 582, 612, 583], ⟨areaIndex (0, 2, 9), true, ((mkRat (130201) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [191, 576, 566, 607, 557, 613, 547], ⟨areaIndex (1, 2, 9), true, ((mkRat (62207) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 5, false⟩, [191, 576, 566, 607, 27, 614, 569], ⟨areaIndex (1, 5, 9), true, ((mkRat (34337) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 612, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (31853) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [47, 620, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (223201) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [74, 605, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (700899) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [597, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (374113) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [598, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (339513) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [35, 613, 603], ⟨areaIndex (1, 2, 3), true, ((mkRat (45903) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [592, 621, 32], ⟨areaIndex (1, 2, 7), true, ((mkRat (736377) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [610, 573, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (101053) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [35, 616, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (5174) 15625))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [35, 44, 606], ⟨areaIndex (2, 3, 9), true, ((mkRat (143613) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [616, 42, 578], ⟨areaIndex (2, 5, 7), true, ((mkRat (106649) 250000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 618, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (409171) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [50, 610, 566], ⟨areaIndex (3, 4, 7), true, ((mkRat (88731) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 579, 611], ⟨areaIndex (3, 4, 8), true, ((mkRat (78209) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [566, 607, 576], ⟨areaIndex (4, 6, 7), true, ((mkRat (198379) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [611, 607, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (4659) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [629, 27, 23, 561, 600], ⟨areaIndex (1, 2, 4), true, ((mkRat (36877) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 624, 43, 623, 95], ⟨areaIndex (0, 2, 6), true, ((mkRat (3329) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [633, 43, 634, 42, 95], ⟨areaIndex (2, 5, 6), true, ((mkRat (145491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [50, 1, 619, 9, 608], ⟨areaIndex (1, 3, 4), true, ((mkRat (90113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [38, 29, 58, 639, 93], ⟨areaIndex (1, 4, 7), true, ((mkRat (100271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [568, 14, 27, 585, 601], ⟨areaIndex (0, 1, 5), true, ((mkRat (108979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 8⟩), [42, 638, 43, 637, 105], ⟨areaIndex (2, 4, 6), true, ((mkRat (205499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [591, 643, 58, 629, 92], ⟨areaIndex (1, 7, 8), true, ((mkRat (123657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 7⟩), [632, 32, 592, 573, 609], ⟨areaIndex (3, 7, 9), true, ((mkRat (157119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 7⟩), [571, 32, 592, 619, 609], ⟨areaIndex (4, 7, 9), true, ((mkRat (110219) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [639, 585, 27, 4, 23, 9, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (15367) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [628, 14, 631, 1, 23, 9, 71], ⟨areaIndex (1, 3, 5), true, ((mkRat (5281) 25000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 15, 633, 1, 629, 14, 71], ⟨areaIndex (1, 5, 7), true, ((mkRat (58603) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [636, 644, 626, 650, 13, 27, 74], ⟨areaIndex (1, 5, 8), true, ((mkRat (188459) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 6 9), [645, 32, 607, 629, 44, 643, 615], ⟨areaIndex (2, 4, 9), true, ((mkRat (228283) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 4 6 7 8), [575, 619, 58, 604, 638, 32, 191], ⟨areaIndex (1, 8, 9), true, ((mkRat (13079) 100000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [642, 592, 50, 629, 619, 36, 92], ⟨areaIndex (1, 3, 9), true, ((mkRat (159397) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [585, 43, 51, 624, 11, 634, 90], ⟨areaIndex (0, 5, 6), true, ((mkRat (8039) 40000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 636, 591, 605, 43, 635, 88], ⟨areaIndex (6, 7, 8), true, ((mkRat (201623) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 50, 592, 605, 44, 635, 88], ⟨areaIndex (6, 7, 9), true, ((mkRat (37133) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [582, 51, 649, 11, 14, 35, 617], ⟨areaIndex (0, 2, 5), true, ((mkRat (7499) 40000))⟩⟩,
    ⟨.relation (.six 5 6 1 2 3 7), [36, 614, 630, 641, 629, 51, 82], ⟨areaIndex (5, 6, 7), true, ((mkRat (47827) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 64, 605, 21, 11, 611, 625], ⟨areaIndex (3, 8, 9), true, ((mkRat (10073) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [650, 585, 644], ⟨areaIndex (0, 1, 3), true, ((mkRat (353079) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [622, 644, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (339327) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [649, 659, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (86829) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 640, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (7979) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [50, 9, 608], ⟨areaIndex (0, 3, 9), true, ((mkRat (262) 625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [51, 11, 656], ⟨areaIndex (0, 3, 5), true, ((mkRat (15479) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 621, 654], ⟨areaIndex (1, 2, 8), true, ((mkRat (21393) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [647, 655, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (102379) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [35, 645, 605], ⟨areaIndex (2, 3, 4), true, ((mkRat (246267) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [35, 641, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (331491) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [641, 42, 660], ⟨areaIndex (2, 5, 7), true, ((mkRat (429799) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 657], ⟨areaIndex (2, 7, 8), true, ((mkRat (387623) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 658], ⟨areaIndex (2, 7, 9), true, ((mkRat (83633) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 647, 648], ⟨areaIndex (3, 4, 7), true, ((mkRat (180169) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 661, 611], ⟨areaIndex (3, 4, 8), true, ((mkRat (391537) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [648, 607, 658], ⟨areaIndex (4, 6, 7), true, ((mkRat (200551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [65, 23, 659, 644, 9, 642, 670], ⟨areaIndex (3, 4, 5), true, ((mkRat (80151) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 23, 659, 644, 666, 655, 632], ⟨areaIndex (3, 5, 9), true, ((mkRat (3331) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [602, 614, 656, 644, 626, 29, 638], ⟨areaIndex (4, 5, 8), true, ((mkRat (94619) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [602, 614, 656, 644, 627, 619, 607], ⟨areaIndex (4, 5, 9), true, ((mkRat (38589) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [74, 678, 14, 667, 74], ⟨areaIndex (0, 3, 5), false, ((mkRat (57433) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 7, false⟩, [74, 678, 14, 667, 68, 85, 643], ⟨areaIndex (1, 5, 7), false, ((mkRat (526121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [74, 678, 14, 667, 74], ⟨areaIndex (3, 4, 5), false, ((mkRat (507959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [682, 51, 656, 11, 66, 67], ⟨areaIndex (0, 1, 6), false, ((mkRat (176687) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [682, 51, 656, 11, 662, 650], ⟨areaIndex (1, 3, 6), true, ((mkRat (18569) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [682, 51, 656, 11, 663, 655, 622], ⟨areaIndex (1, 6, 9), true, ((mkRat (177769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [682, 51, 656, 11, 9, 678], ⟨areaIndex (3, 4, 6), true, ((mkRat (24367) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [682, 51, 656, 11, 666, 679], ⟨areaIndex (3, 6, 9), true, ((mkRat (64) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [682, 51, 656, 11, 627, 50, 681], ⟨areaIndex (4, 6, 9), true, ((mkRat (35713) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [83, 674, 32, 621, 1, 71, 78], ⟨areaIndex (0, 4, 9), false, ((mkRat (554577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [83, 674, 32, 621, 83], ⟨areaIndex (1, 2, 9), false, ((mkRat (500657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [615, 658, 32, 687, 29, 638, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (137563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [95, 657, 43, 42, 665, 624], ⟨areaIndex (0, 2, 6), true, ((mkRat (13327) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [95, 657, 43, 42, 629, 668], ⟨areaIndex (1, 2, 6), true, ((mkRat (221293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [95, 657, 43, 42, 23, 651, 652], ⟨areaIndex (1, 5, 6), true, ((mkRat (67117) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [95, 657, 43, 42, 83, 646], ⟨areaIndex (1, 6, 7), false, ((mkRat (583501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [95, 657, 43, 42, 672, 634], ⟨areaIndex (2, 5, 6), true, ((mkRat (146049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 3, 4, true⟩, [95, 657, 43, 42, 88, 675, 676], ⟨areaIndex (3, 4, 6), false, ((mkRat (8373) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [97, 693, 661, 50, 671, 649, 634], ⟨areaIndex (2, 5, 9), true, ((mkRat (224289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [98, 63, 661, 679, 642, 27, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (6503) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 2, false⟩, [191, 658, 648, 690, 664, 694, 665], ⟨areaIndex (0, 2, 9), true, ((mkRat (65801) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [191, 658, 648, 690, 639, 695, 629], ⟨areaIndex (1, 2, 9), true, ((mkRat (315759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 5, false⟩, [191, 658, 648, 690, 27, 696, 651], ⟨areaIndex (1, 5, 9), true, ((mkRat (138131) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 694, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (31927) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [47, 702, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (112301) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [74, 688, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (349999) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [680, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (187619) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [681, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (85089) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [35, 695, 686], ⟨areaIndex (1, 2, 3), true, ((mkRat (92569) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [674, 703, 32], ⟨areaIndex (1, 2, 7), true, ((mkRat (743291) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [35, 698, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (332049) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [35, 44, 689], ⟨areaIndex (2, 3, 9), true, ((mkRat (721) 2500))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [645, 42, 677], ⟨areaIndex (2, 4, 7), true, ((mkRat (699601) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [698, 42, 660], ⟨areaIndex (2, 5, 7), true, ((mkRat (430357) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 700, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (410289) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 661, 693], ⟨areaIndex (3, 4, 8), true, ((mkRat (391731) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [648, 690, 658], ⟨areaIndex (4, 6, 7), true, ((mkRat (401603) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [693, 690, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (74683) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [711, 27, 23, 643, 683], ⟨areaIndex (1, 2, 4), true, ((mkRat (18639) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 706, 43, 705, 95], ⟨areaIndex (0, 2, 6), true, ((mkRat (133777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [715, 43, 716, 42, 95], ⟨areaIndex (2, 5, 6), true, ((mkRat (146341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [50, 1, 701, 9, 691], ⟨areaIndex (1, 3, 4), true, ((mkRat (181307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [714, 29, 58, 720, 93], ⟨areaIndex (1, 4, 7), true, ((mkRat (10113) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [650, 14, 27, 667, 684], ⟨areaIndex (0, 1, 5), true, ((mkRat (27381) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 8⟩), [42, 719, 43, 718, 105], ⟨areaIndex (2, 4, 6), true, ((mkRat (103489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [673, 724, 58, 711, 92], ⟨areaIndex (1, 7, 8), true, ((mkRat (62543) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 7⟩), [713, 32, 674, 655, 692], ⟨areaIndex (3, 7, 9), true, ((mkRat (80039) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 7⟩), [653, 32, 674, 701, 692], ⟨areaIndex (4, 7, 9), true, ((mkRat (13991) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [720, 667, 27, 4, 23, 9, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (6179) 40000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [710, 14, 712, 1, 23, 9, 71], ⟨areaIndex (1, 3, 5), true, ((mkRat (211837) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 15, 715, 1, 711, 14, 71], ⟨areaIndex (1, 5, 7), true, ((mkRat (235759) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [717, 725, 708, 731, 13, 27, 74], ⟨areaIndex (1, 5, 8), true, ((mkRat (94609) 500000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 6 9), [726, 32, 690, 711, 44, 724, 697], ⟨areaIndex (2, 4, 9), true, ((mkRat (115539) 500000))⟩⟩,
    ⟨.relation (.six 1 9 4 6 7 8), [657, 701, 58, 687, 719, 32, 191], ⟨areaIndex (1, 8, 9), true, ((mkRat (32937) 250000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [723, 674, 50, 711, 701, 36, 92], ⟨areaIndex (1, 3, 9), true, ((mkRat (20129) 125000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [667, 43, 51, 706, 11, 716, 90], ⟨areaIndex (0, 5, 6), true, ((mkRat (201777) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 717, 673, 688, 43, 675, 88], ⟨areaIndex (6, 7, 8), true, ((mkRat (203613) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 50, 674, 688, 44, 675, 88], ⟨areaIndex (6, 7, 9), true, ((mkRat (150253) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [664, 51, 730, 11, 14, 35, 699], ⟨areaIndex (0, 2, 5), true, ((mkRat (189271) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 1 2 3 7), [36, 696, 669, 722, 711, 51, 82], ⟨areaIndex (5, 6, 7), true, ((mkRat (96889) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 64, 688, 21, 11, 693, 707], ⟨areaIndex (3, 8, 9), true, ((mkRat (2019) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [731, 667, 725], ⟨areaIndex (0, 1, 3), true, ((mkRat (44271) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [704, 725, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (68131) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [730, 740, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (218373) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 721, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (319777) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [50, 9, 691], ⟨areaIndex (0, 3, 9), true, ((mkRat (421669) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [51, 11, 737], ⟨areaIndex (0, 3, 5), true, ((mkRat (387777) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 703, 735], ⟨areaIndex (1, 2, 8), true, ((mkRat (540507) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [728, 736, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (41411) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [35, 726, 688], ⟨areaIndex (2, 3, 4), true, ((mkRat (247457) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [35, 722, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (332341) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [722, 42, 741], ⟨areaIndex (2, 5, 7), true, ((mkRat (433119) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 738], ⟨areaIndex (2, 7, 8), true, ((mkRat (389613) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 739], ⟨areaIndex (2, 7, 9), true, ((mkRat (336253) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 728, 729], ⟨areaIndex (3, 4, 7), true, ((mkRat (182503) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 742, 693], ⟨areaIndex (3, 4, 8), true, ((mkRat (392083) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [729, 690, 739], ⟨areaIndex (4, 6, 7), true, ((mkRat (405033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [65, 23, 740, 725, 9, 723, 751], ⟨areaIndex (3, 4, 5), true, ((mkRat (5031) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 23, 740, 725, 747, 736, 713], ⟨areaIndex (3, 5, 9), true, ((mkRat (53739) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [685, 696, 737, 725, 708, 29, 719], ⟨areaIndex (4, 5, 8), true, ((mkRat (190061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [685, 696, 737, 725, 709, 701, 690], ⟨areaIndex (4, 5, 9), true, ((mkRat (154943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [74, 759, 14, 748, 74], ⟨areaIndex (0, 3, 5), false, ((mkRat (11459) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 7, false⟩, [74, 759, 14, 748, 68, 85, 724], ⟨areaIndex (1, 5, 7), false, ((mkRat (524923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [74, 759, 14, 748, 74], ⟨areaIndex (3, 4, 5), false, ((mkRat (507157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [763, 51, 737, 11, 66, 67], ⟨areaIndex (0, 1, 6), false, ((mkRat (141227) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [763, 51, 737, 11, 743, 731], ⟨areaIndex (1, 3, 6), true, ((mkRat (1867) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [763, 51, 737, 11, 744, 736, 704], ⟨areaIndex (1, 6, 9), true, ((mkRat (179069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [763, 51, 737, 11, 9, 759], ⟨areaIndex (3, 4, 6), true, ((mkRat (19563) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [763, 51, 737, 11, 747, 760], ⟨areaIndex (3, 6, 9), true, ((mkRat (20667) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [763, 51, 737, 11, 709, 50, 762], ⟨areaIndex (4, 6, 9), true, ((mkRat (35801) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [83, 755, 32, 703, 1, 71, 78], ⟨areaIndex (0, 4, 9), false, ((mkRat (552637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [83, 755, 32, 703, 83], ⟨areaIndex (1, 2, 9), false, ((mkRat (62367) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [697, 739, 32, 768, 29, 719, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (137693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [95, 738, 43, 42, 746, 706], ⟨areaIndex (0, 2, 6), true, ((mkRat (26773) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [95, 738, 43, 42, 711, 749], ⟨areaIndex (1, 2, 6), true, ((mkRat (44697) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [95, 738, 43, 42, 23, 732, 733], ⟨areaIndex (1, 5, 6), true, ((mkRat (134601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [95, 738, 43, 42, 83, 727], ⟨areaIndex (1, 6, 7), false, ((mkRat (145813) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [95, 738, 43, 42, 753, 716], ⟨areaIndex (2, 5, 6), true, ((mkRat (73411) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 3, 4, true⟩, [95, 738, 43, 42, 88, 756, 757], ⟨areaIndex (3, 4, 6), false, ((mkRat (334013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [97, 774, 742, 50, 752, 730, 716], ⟨areaIndex (2, 5, 9), true, ((mkRat (11259) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [98, 63, 742, 760, 723, 27, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (20837) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 2, false⟩, [191, 739, 729, 771, 745, 775, 746], ⟨areaIndex (0, 2, 9), true, ((mkRat (265419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [191, 739, 729, 771, 720, 776, 711], ⟨areaIndex (1, 2, 9), true, ((mkRat (159739) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 5, false⟩, [191, 739, 729, 771, 27, 777, 732], ⟨areaIndex (1, 5, 9), true, ((mkRat (138777) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 775, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (63973) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [47, 783, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (451419) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [74, 769, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (87413) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [761, 14, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (376061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [762, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (340943) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [35, 776, 767], ⟨areaIndex (1, 2, 3), true, ((mkRat (93169) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [755, 784, 32], ⟨areaIndex (1, 2, 7), true, ((mkRat (748731) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [35, 779, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (166411) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [35, 44, 770], ⟨areaIndex (2, 3, 9), true, ((mkRat (57867) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [726, 42, 758], ⟨areaIndex (2, 4, 7), true, ((mkRat (705011) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [779, 42, 741], ⟨areaIndex (2, 5, 7), true, ((mkRat (271) 625))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 781, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (20559) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 742, 774], ⟨areaIndex (3, 4, 8), true, ((mkRat (392213) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [729, 771, 739], ⟨areaIndex (4, 6, 7), true, ((mkRat (81077) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [774, 771, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (373897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [792, 27, 23, 724, 764], ⟨areaIndex (1, 2, 4), true, ((mkRat (18821) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 787, 43, 786, 95], ⟨areaIndex (0, 2, 6), true, ((mkRat (67133) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [796, 43, 797, 42, 95], ⟨areaIndex (2, 5, 6), true, ((mkRat (7353) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [50, 1, 782, 9, 772], ⟨areaIndex (1, 3, 4), true, ((mkRat (182163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [795, 29, 58, 801, 93], ⟨areaIndex (1, 4, 7), true, ((mkRat (25487) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [731, 14, 27, 748, 765], ⟨areaIndex (0, 1, 5), true, ((mkRat (54977) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 8⟩), [42, 800, 43, 799, 105], ⟨areaIndex (2, 4, 6), true, ((mkRat (208117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [754, 805, 58, 792, 92], ⟨areaIndex (1, 7, 8), true, ((mkRat (126271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 7⟩), [794, 32, 755, 736, 773], ⟨areaIndex (3, 7, 9), true, ((mkRat (162457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 7⟩), [734, 32, 755, 782, 773], ⟨areaIndex (4, 7, 9), true, ((mkRat (56643) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [801, 748, 27, 4, 23, 9, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (155187) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [791, 14, 793, 1, 23, 9, 71], ⟨areaIndex (1, 3, 5), true, ((mkRat (212313) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 15, 796, 1, 792, 14, 71], ⟨areaIndex (1, 5, 7), true, ((mkRat (47371) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [798, 806, 789, 812, 13, 27, 74], ⟨areaIndex (1, 5, 8), true, ((mkRat (949) 5000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 6 9), [807, 32, 771, 792, 44, 805, 778], ⟨areaIndex (2, 4, 9), true, ((mkRat (233273) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 4 6 7 8), [738, 782, 58, 768, 800, 32, 191], ⟨areaIndex (1, 8, 9), true, ((mkRat (66239) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [804, 755, 50, 792, 782, 36, 92], ⟨areaIndex (1, 3, 9), true, ((mkRat (162323) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [748, 43, 51, 787, 11, 797, 90], ⟨areaIndex (0, 5, 6), true, ((mkRat (20241) 100000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 798, 754, 769, 43, 756, 88], ⟨areaIndex (6, 7, 8), true, ((mkRat (41041) 200000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 50, 755, 769, 44, 756, 88], ⟨areaIndex (6, 7, 9), true, ((mkRat (151657) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [745, 51, 811, 11, 14, 35, 780], ⟨areaIndex (0, 2, 5), true, ((mkRat (190707) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 1 2 3 7), [36, 777, 750, 803, 792, 51, 82], ⟨areaIndex (5, 6, 7), true, ((mkRat (97923) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 64, 769, 21, 11, 774, 788], ⟨areaIndex (3, 8, 9), true, ((mkRat (16179) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [812, 748, 806], ⟨areaIndex (0, 1, 3), true, ((mkRat (177511) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [785, 806, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (341731) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [811, 821, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (219447) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 802, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (160133) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [50, 9, 772], ⟨areaIndex (0, 3, 9), true, ((mkRat (423609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [51, 11, 818], ⟨areaIndex (0, 3, 5), true, ((mkRat (38841) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [47, 784, 816], ⟨areaIndex (1, 2, 8), true, ((mkRat (136239) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [35, 807, 769], ⟨areaIndex (2, 3, 4), true, ((mkRat (496747) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [35, 803, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (16653) 50000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [803, 42, 822], ⟨areaIndex (2, 5, 7), true, ((mkRat (217953) 500000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 819], ⟨areaIndex (2, 7, 8), true, ((mkRat (78241) 200000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 820], ⟨areaIndex (2, 7, 9), true, ((mkRat (337657) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 809, 810], ⟨areaIndex (3, 4, 7), true, ((mkRat (368743) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 823, 774], ⟨areaIndex (3, 4, 8), true, ((mkRat (392483) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [810, 771, 820], ⟨areaIndex (4, 6, 7), true, ((mkRat (408147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [65, 23, 821, 806, 9, 804, 831], ⟨areaIndex (3, 4, 5), true, ((mkRat (32307) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [65, 23, 821, 806, 828, 817, 794], ⟨areaIndex (3, 5, 9), true, ((mkRat (108177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [766, 777, 818, 806, 790, 782, 771], ⟨areaIndex (4, 5, 9), true, ((mkRat (15539) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [74, 839, 14, 829, 74], ⟨areaIndex (0, 3, 5), false, ((mkRat (71483) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 7, false⟩, [74, 839, 14, 829, 68, 85, 805], ⟨areaIndex (1, 5, 7), false, ((mkRat (6549) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [74, 839, 14, 829, 74], ⟨areaIndex (3, 4, 5), false, ((mkRat (126631) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [842, 51, 818, 11, 824, 812], ⟨areaIndex (1, 3, 6), true, ((mkRat (149999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [842, 51, 818, 11, 825, 817, 785], ⟨areaIndex (1, 6, 9), true, ((mkRat (45029) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [842, 51, 818, 11, 9, 839], ⟨areaIndex (3, 4, 6), true, ((mkRat (98089) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [842, 51, 818, 11, 828, 840], ⟨areaIndex (3, 6, 9), true, ((mkRat (52037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [842, 51, 818, 11, 790, 50, 841], ⟨areaIndex (4, 6, 9), true, ((mkRat (35867) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [83, 835, 32, 784, 1, 71, 78], ⟨areaIndex (0, 4, 9), false, ((mkRat (275527) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [83, 835, 32, 784, 83], ⟨areaIndex (1, 2, 9), false, ((mkRat (124383) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [778, 820, 32, 846, 29, 800, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (137789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [95, 819, 43, 42, 827, 787], ⟨areaIndex (0, 2, 6), true, ((mkRat (2099) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [95, 819, 43, 42, 792, 830], ⟨areaIndex (1, 2, 6), true, ((mkRat (225207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [95, 819, 43, 42, 23, 813, 814], ⟨areaIndex (1, 5, 6), true, ((mkRat (134893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [95, 819, 43, 42, 83, 808], ⟨areaIndex (1, 6, 7), false, ((mkRat (291523) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [95, 819, 43, 42, 833, 797], ⟨areaIndex (2, 5, 6), true, ((mkRat (73731) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 3, 4, true⟩, [95, 819, 43, 42, 88, 836, 837], ⟨areaIndex (3, 4, 6), false, ((mkRat (333293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [97, 852, 823, 50, 832, 811, 797], ⟨areaIndex (2, 5, 9), true, ((mkRat (225943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [98, 63, 823, 840, 804, 27, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (104293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 2, false⟩, [191, 820, 810, 849, 826, 853, 827], ⟨areaIndex (0, 2, 9), true, ((mkRat (267223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [191, 820, 810, 849, 801, 854, 792], ⟨areaIndex (1, 2, 9), true, ((mkRat (161251) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 5, false⟩, [191, 820, 810, 849, 27, 855, 813], ⟨areaIndex (1, 5, 9), true, ((mkRat (4353) 31250))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [42, 853, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (20021) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [47, 861, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (453223) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [74, 847, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (174689) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [841, 14, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (34139) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [35, 854, 845], ⟨areaIndex (1, 2, 3), true, ((mkRat (234103) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [835, 862, 32], ⟨areaIndex (1, 2, 7), true, ((mkRat (753159) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [35, 857, 51], ⟨areaIndex (2, 3, 5), true, ((mkRat (166731) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [35, 44, 848], ⟨areaIndex (2, 3, 9), true, ((mkRat (145037) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [807, 42, 838], ⟨areaIndex (2, 4, 7), true, ((mkRat (44329) 62500))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [47, 859, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (411943) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 823, 852], ⟨areaIndex (3, 4, 8), true, ((mkRat (392579) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [823, 840, 63], ⟨areaIndex (3, 5, 8), true, ((mkRat (58893) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [810, 849, 820], ⟨areaIndex (4, 6, 7), true, ((mkRat (408411) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [852, 849, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (374257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [869, 27, 23, 805, 843], ⟨areaIndex (1, 2, 4), true, ((mkRat (37947) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [42, 865, 43, 864, 95], ⟨areaIndex (0, 2, 6), true, ((mkRat (67331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [875, 11, 51, 13, 842], ⟨areaIndex (3, 6, 8), true, ((mkRat (94741) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [50, 1, 860, 9, 850], ⟨areaIndex (1, 3, 4), true, ((mkRat (182859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [872, 29, 58, 878, 93], ⟨areaIndex (1, 4, 7), true, ((mkRat (513) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [812, 14, 27, 829, 844], ⟨areaIndex (0, 1, 5), true, ((mkRat (22059) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 8⟩), [42, 877, 43, 876, 105], ⟨areaIndex (2, 4, 6), true, ((mkRat (209021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 7⟩), [871, 32, 835, 817, 851], ⟨areaIndex (3, 7, 9), true, ((mkRat (5137) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 7⟩), [815, 32, 835, 860, 851], ⟨areaIndex (4, 7, 9), true, ((mkRat (114383) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [878, 829, 27, 4, 23, 9, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (155779) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [868, 14, 870, 1, 23, 9, 71], ⟨areaIndex (1, 3, 5), true, ((mkRat (53173) 250000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 6 9), [884, 32, 849, 869, 44, 882, 856], ⟨areaIndex (2, 4, 9), true, ((mkRat (29379) 125000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [881, 835, 50, 869, 860, 36, 92], ⟨areaIndex (1, 3, 9), true, ((mkRat (163377) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [829, 43, 51, 865, 11, 873, 90], ⟨areaIndex (0, 5, 6), true, ((mkRat (12683) 62500))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [42, 874, 834, 847, 43, 836, 88], ⟨areaIndex (6, 7, 8), true, ((mkRat (103237) 500000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [42, 50, 835, 847, 44, 836, 88], ⟨areaIndex (6, 7, 9), true, ((mkRat (152787) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [826, 51, 887, 11, 14, 35, 858], ⟨areaIndex (0, 2, 5), true, ((mkRat (191883) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 64, 847, 21, 11, 852, 866], ⟨areaIndex (3, 8, 9), true, ((mkRat (162003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [888, 829, 883], ⟨areaIndex (0, 1, 3), true, ((mkRat (711397) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [863, 883, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (342591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [887, 894, 14], ⟨areaIndex (0, 2, 4), true, ((mkRat (220331) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [42, 879, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (160331) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [51, 11, 891], ⟨areaIndex (0, 3, 5), true, ((mkRat (6077) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [885, 890, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (420761) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [35, 884, 847], ⟨areaIndex (2, 3, 4), true, ((mkRat (498199) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [35, 43, 880], ⟨areaIndex (2, 3, 8), true, ((mkRat (187741) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [884, 42, 876], ⟨areaIndex (2, 4, 7), true, ((mkRat (22201) 31250))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [889, 47, 852], ⟨areaIndex (2, 4, 8), true, ((mkRat (465821) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [42, 43, 892], ⟨areaIndex (2, 7, 8), true, ((mkRat (196237) 500000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [42, 44, 893], ⟨areaIndex (2, 7, 9), true, ((mkRat (338787) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [50, 885, 886], ⟨areaIndex (3, 4, 7), true, ((mkRat (371767) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [50, 895, 852], ⟨areaIndex (3, 4, 8), true, ((mkRat (49099) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [65, 23, 894, 883, 9, 881, 902], ⟨areaIndex (3, 4, 5), true, ((mkRat (323943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [74, 910, 14, 900, 74], ⟨areaIndex (0, 3, 5), false, ((mkRat (570991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [911, 51, 891, 11, 897, 890, 863], ⟨areaIndex (1, 6, 9), true, ((mkRat (36193) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [83, 907, 32, 862, 1, 71, 78], ⟨areaIndex (0, 4, 9), false, ((mkRat (27489) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 2, 4, false⟩, [83, 907, 32, 862, 878, 92], ⟨areaIndex (2, 4, 9), false, ((mkRat (407747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 8, true⟩, [856, 893, 32, 912, 29, 877, 58], ⟨areaIndex (4, 8, 9), true, ((mkRat (68931) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [95, 892, 43, 42, 899, 865], ⟨areaIndex (0, 2, 6), true, ((mkRat (134719) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 865 (0, 2, 8) true, [((mkRat (-453223) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 13 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 896 (0, 1, 3) false, [((mkRat (-711397) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 903 (2, 3, 8) true, [((mkRat (-187741) 500000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 906 (2, 7, 8) true, [((mkRat (-196237) 500000), []), (1, [1, 9]), (-1, [1, 11]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 904 (2, 4, 7) false, [((mkRat (-22201) 31250), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 869 (1, 2, 7) true, [((mkRat (-753159) 1000000), []), (-1, [0, 1]), (1, [0, 8]), (1, [1, 9])]⟩,
    ⟨.endpoint 905 (2, 4, 8) false, [((mkRat (-465821) 1000000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 908 (3, 4, 7) false, [((mkRat (-1371767) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 901 (1, 3, 7) true, [((mkRat (-420761) 1000000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 909 (3, 4, 8) false, [((mkRat (-174099) 125000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 58 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 29 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 23 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 916 (0, 2, 6) true, [((mkRat (-134719) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 877 (4, 6, 8) true, [((mkRat (-374257) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 915 (4, 8, 9) false, [((mkRat (-68931) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 50 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 895 (3, 8, 9) true, [((mkRat (-162003) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 51 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 900 (0, 3, 5) true, [((mkRat (-6077) 15625), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 14 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 42 (2, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 9]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 43 (2, 6, 8) true, [((mkRat (-93) 1000), []), (1, [1, 7]), (-1, [1, 11]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 907 (2, 7, 9) true, [((mkRat (-338787) 1000000), []), (1, [1, 9]), (-1, [1, 13]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (2, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (-1, [1, 5]), (1, [1, 9]), (-1, [4, 11]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.pentagon ⟨⟨(0, 2, 3, 9, 4), true, ((mkRat (3049) 10000), (mkRat (1077) 2000), (mkRat (3049) 10000)), ⟨.record 4, (mkRat (93) 1000)⟩, ⟨.record 871, (mkRat (145037) 500000)⟩, ⟨.record 50, (mkRat (93) 1000)⟩, ⟨.record 898, (mkRat (220331) 500000)⟩, ⟨.record 102, (mkRat (55073) 100000)⟩, ⟨.record 867, (mkRat (34139) 100000)⟩, ⟨.record 914, (mkRat (407747) 1000000)⟩⟩, false, ⟨.record 913, (mkRat (27489) 50000)⟩⟩, [((mkRat (-76881289) 100000000), [1]), ((mkRat (131859289) 100000000), [1, 13])]⟩,
    ⟨.endpoint 21 (0, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [10, 13]), (1, [11, 12])]⟩],
    [⟨0, 2, true, ((mkRat (126233) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (453223) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (15203) 20000))⟩,
    ⟨3, 0, true, ((mkRat (711397) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (48373) 500000))⟩,
    ⟨5, 1, false, ((mkRat (691543) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (879873) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (193233) 250000))⟩,
    ⟨6, 11, true, ((mkRat (780301) 1000000))⟩,
    ⟨7, 3, false, ((mkRat (33429) 125000))⟩,
    ⟨8, 9, true, ((mkRat (251041) 500000))⟩,
    ⟨9, 10, true, ((mkRat (562567) 1000000))⟩,
    ⟨10, 9, true, ((mkRat (537819) 1000000))⟩,
    ⟨11, 9, true, ((mkRat (273497) 500000))⟩,
    ⟨12, 11, true, ((mkRat (780751) 1000000))⟩,
    ⟨13, 9, false, ((mkRat (13476) 15625))⟩,
    ⟨14, 0, false, ((mkRat (932017) 1000000))⟩,
    ⟨15, 4, false, ((mkRat (324547) 1000000))⟩,
    ⟨15, 5, false, ((mkRat (625377) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (194809) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (223259) 500000))⟩,
    ⟨18, 13, false, ((mkRat (796119) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (413943) 1000000))⟩,
    ⟨20, 12, false, ((mkRat (712653) 1000000))⟩,
    ⟨21, 7, false, ((mkRat (105443) 250000))⟩,
    ⟨22, 5, true, ((mkRat (101263) 250000))⟩,
    ⟨23, 4, true, ((mkRat (132187) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (379683) 500000))⟩,
    ⟨25, 6, true, ((mkRat (141881) 250000))⟩,
    ⟨26, 12, false, ((mkRat (125933) 200000))⟩,
    ⟨27, 2, false, ((mkRat (399943) 1000000))⟩,
    ⟨28, 4, false, ((mkRat (78749) 250000))⟩,
    ⟨28, 11, true, ((mkRat (394673) 500000))⟩,
    ⟨29, 13, true, ((mkRat (116611) 200000))⟩,
    ⟨0, 2, true, ((mkRat (134481) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (99783) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (665809) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (905507) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (183829) 250000))⟩,
    ⟨6, 11, true, ((mkRat (413591) 500000))⟩,
    ⟨7, 3, false, ((mkRat (263471) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (141401) 250000))⟩,
    ⟨10, 9, true, ((mkRat (109491) 200000))⟩,
    ⟨11, 9, true, ((mkRat (277621) 500000))⟩,
    ⟨12, 2, false, ((mkRat (381949) 1000000))⟩,
    ⟨13, 9, false, ((mkRat (853667) 1000000))⟩,
    ⟨14, 0, false, ((mkRat (899401) 1000000))⟩,
    ⟨15, 4, false, ((mkRat (52511) 200000))⟩,
    ⟨15, 5, false, ((mkRat (290579) 500000))⟩,
    ⟨16, 7, true, ((mkRat (101169) 500000))⟩,
    ⟨17, 7, false, ((mkRat (205557) 500000))⟩,
    ⟨17, 10, true, ((mkRat (22759) 40000))⟩,
    ⟨18, 13, false, ((mkRat (783077) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (108213) 250000))⟩,
    ⟨19, 13, true, ((mkRat (11877) 20000))⟩,
    ⟨21, 7, false, ((mkRat (18703) 50000))⟩,
    ⟨22, 5, true, ((mkRat (25419) 62500))⟩,
    ⟨23, 4, true, ((mkRat (66791) 500000))⟩,
    ⟨24, 6, false, ((mkRat (11304) 15625))⟩,
    ⟨25, 6, true, ((mkRat (142411) 250000))⟩,
    ⟨26, 12, false, ((mkRat (614201) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (139679) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (51701) 500000))⟩,
    ⟨5, 1, false, ((mkRat (658843) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (909967) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (365563) 500000))⟩,
    ⟨6, 11, true, ((mkRat (835339) 1000000))⟩,
    ⟨7, 3, false, ((mkRat (52303) 200000))⟩,
    ⟨8, 9, true, ((mkRat (576729) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (569223) 1000000))⟩,
    ⟨12, 2, false, ((mkRat (374261) 1000000))⟩,
    ⟨12, 11, true, ((mkRat (167153) 200000))⟩,
    ⟨13, 9, false, ((mkRat (425923) 500000))⟩,
    ⟨14, 0, false, ((mkRat (893423) 1000000))⟩,
    ⟨15, 4, false, ((mkRat (254831) 1000000))⟩,
    ⟨15, 5, false, ((mkRat (571123) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (102239) 500000))⟩,
    ⟨17, 3, false, ((mkRat (4073) 15625))⟩,
    ⟨17, 10, true, ((mkRat (17933) 31250))⟩,
    ⟨18, 13, false, ((mkRat (780379) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (220191) 500000))⟩,
    ⟨19, 13, true, ((mkRat (613593) 1000000))⟩,
    ⟨21, 7, false, ((mkRat (182353) 500000))⟩,
    ⟨22, 5, true, ((mkRat (203793) 500000))⟩,
    ⟨23, 4, true, ((mkRat (27029) 200000))⟩,
    ⟨30, 12, true, ((mkRat (222557) 500000))⟩,
    ⟨24, 6, false, ((mkRat (713327) 1000000))⟩,
    ⟨25, 1, false, ((mkRat (129401) 200000))⟩,
    ⟨25, 6, true, ((mkRat (570889) 1000000))⟩,
    ⟨26, 12, false, ((mkRat (302823) 500000))⟩],
    [((mkRat (711397) 1000000), (mkRat (893423) 1000000)), ((mkRat (453223) 1000000), (mkRat (129401) 200000)), ((mkRat (139679) 1000000), (mkRat (374261) 1000000)), ((mkRat (51701) 500000), (mkRat (4073) 15625)), ((mkRat (27029) 200000), (mkRat (254831) 1000000)), ((mkRat (203793) 500000), (mkRat (571123) 1000000)), ((mkRat (570889) 1000000), (mkRat (713327) 1000000)), ((mkRat (102239) 500000), (mkRat (182353) 500000)), ((mkRat (909967) 1000000), 1), ((mkRat (576729) 1000000), (mkRat (425923) 500000)), ((mkRat (17933) 31250), (mkRat (365563) 500000)), ((mkRat (167153) 200000), 1), ((mkRat (222557) 500000), (mkRat (302823) 500000)), ((mkRat (613593) 1000000), (mkRat (780379) 1000000))]⟩⟩

def bittt_node_rmpppmmmmpppmmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-193461661197) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-7434693087) 15625000000)),
    .box (0, 4, 9) false ((mkRat (-3776422583) 15625000000)),
    .box (0, 6, 8) true ((mkRat (-210483006129) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-27077959509) 125000000000)),
    .box (1, 3, 5) false ((mkRat (2708734829) 500000000000)),
    .box (1, 3, 6) false ((mkRat (30565442893) 500000000000)),
    .box (1, 3, 9) true ((mkRat (12185931383) 250000000000)),
    .box (1, 5, 6) true ((mkRat (49097792103) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-1866542597) 20000000000)),
    .box (1, 5, 8) true ((mkRat (-6081549369) 62500000000)),
    .box (1, 5, 9) true ((mkRat (-1172325941) 31250000000)),
    .box (1, 6, 7) true ((mkRat (-219415048761) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-131139207293) 500000000000)),
    .box (1, 6, 9) true ((mkRat (-4466130541) 125000000000)),
    .box (1, 8, 9) false ((mkRat (-246170211) 50000000000)),
    .box (2, 4, 5) true ((mkRat (1398818983) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-35160224469) 1000000000000)),
    .box (2, 5, 6) false ((mkRat (-4589919613) 125000000000)),
    .box (2, 5, 7) false ((mkRat (-37572609969) 125000000000)),
    .box (2, 5, 8) false ((mkRat (-107488705909) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-117100706049) 1000000000000)),
    .box (2, 6, 9) true ((mkRat (25471161181) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-75206999167) 500000000000)),
    .box (2, 8, 9) true ((mkRat (78403435631) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-254252711737) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-126956501) 488281250)),
    .box (3, 5, 9) false ((mkRat (-4319176211) 62500000000)),
    .box (3, 6, 8) false ((mkRat (-10365515599) 100000000000)),
    .box (3, 6, 9) false ((mkRat (-54970081) 5000000000)),
    .box (4, 5, 6) true ((mkRat (-80029321161) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-279333059229) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-16077147579) 200000000000)),
    .box (4, 6, 7) true ((mkRat (-8835899329) 40000000000)),
    .box (4, 6, 9) true ((mkRat (57734164637) 1000000000000)),
    .box (5, 6, 7) true ((mkRat (-40775614987) 500000000000)),
    .box (5, 6, 8) true ((mkRat (-74504595191) 500000000000)),
    .box (5, 6, 9) true ((mkRat (-52700629271) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (-33730290603) 500000000000)),
    .box (6, 8, 9) true ((mkRat (26436113949) 1000000000000)),
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .capacity ⟨(2, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (127525891389) 200000000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (711397) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (12757482401) 31250000000))),
    (.floor (0, 1, 9) false, ((mkRat (158326382129) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (453223) 1000000))),
    (.floor (0, 2, 5) true, ((mkRat (92363674839) 500000000000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 2, 9) true, ((mkRat (278094460239) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (14100634947) 15625000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (193461661197) 500000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 6) false, ((mkRat (7434693087) 15625000000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.floor (0, 5, 6) false, ((mkRat (34936992317) 250000000000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (34149259541) 100000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 2, 8) true, ((mkRat (29037867181) 62500000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 6) false, ((mkRat (115514032187) 1000000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (406957607107) 1000000000000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.floor (2, 5, 9) false, ((mkRat (117100706049) 1000000000000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (254252711737) 1000000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.floor (3, 6, 8) false, ((mkRat (10365515599) 100000000000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.floor (4, 5, 8) true, ((mkRat (4197419199) 31250000000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (115609829623) 200000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (893423) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (326602392149) 500000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (270549033129) 500000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (48429747661) 200000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (129401) 200000))),
    (.cap (0, 2, 6) true .box, ((mkRat (23596660553) 100000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (129401) 200000))),
    (.cap (0, 3, 4) true .box, ((mkRat (492778456021) 500000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (110449216309) 200000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (28745136493) 31250000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (53171448107) 250000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (173045891461) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (470182533971) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (271099628307) 500000000000))),
    (.cap (0, 6, 8) true .box, ((mkRat (2328070597) 3906250000))),
    (.cap (0, 7, 8) true .box, ((mkRat (20907518843) 31250000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (329063420437) 500000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (874579347329) 1000000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (722160636183) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (712167) 1000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (96043615267) 200000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (48382784521) 125000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (677701357281) 1000000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (431321110929) 1000000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (529927103193) 1000000000000))),
    (.cap (2, 3, 9) true .box, ((mkRat (107432042733) 250000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (422385309783) 500000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (156931) 250000))),
    (.cap (2, 5, 7) false .box, ((mkRat (127525891389) 200000000000))),
    (.cap (2, 5, 8) false .box, ((mkRat (559903437883) 1000000000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (477204450543) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (319263753933) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (135011034851) 250000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (672019691737) 1000000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (305598693537) 1000000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (66424341301) 250000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (438147315297) 1000000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [45, 9, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (232047) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [70, 45, 21], ⟨areaIndex (0, 2, 9), false, ((mkRat (92201) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [50, 11, 18], ⟨areaIndex (0, 3, 5), true, ((mkRat (325747) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [55, 15, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (320317) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [35, 42, 53], ⟨areaIndex (2, 3, 8), true, ((mkRat (57931) 200000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [45, 40, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (3031) 10000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [94, 41, 42], ⟨areaIndex (6, 7, 8), false, ((mkRat (58241) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [103, 1, 15, 0, 71], ⟨areaIndex (0, 1, 5), true, ((mkRat (97867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [28, 2, 31, 1, 65], ⟨areaIndex (1, 4, 7), true, ((mkRat (112049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [24, 26, 23, 109, 84], ⟨areaIndex (1, 2, 4), true, ((mkRat (156101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [41, 101, 42, 8, 69], ⟨areaIndex (2, 7, 8), true, ((mkRat (29287) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [41, 101, 42, 8, 94], ⟨areaIndex (0, 2, 6), true, ((mkRat (144817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 5, 7⟩), [36, 23, 34, 24, 80], ⟨areaIndex (2, 5, 7), true, ((mkRat (307349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 7, 8⟩), [41, 25, 42, 24, 94], ⟨areaIndex (1, 2, 6), true, ((mkRat (112897) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 8⟩), [38, 42, 39, 41, 94], ⟨areaIndex (2, 4, 6), true, ((mkRat (189623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 5, 6, 7, 8⟩), [113, 42, 106, 41, 94], ⟨areaIndex (2, 5, 6), true, ((mkRat (118967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [46, 11, 50, 10, 72], ⟨areaIndex (3, 4, 6), true, ((mkRat (19479) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 7⟩), [47, 103, 46, 12, 71], ⟨areaIndex (3, 5, 7), true, ((mkRat (164191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [51, 11, 50, 13, 72], ⟨areaIndex (3, 6, 8), true, ((mkRat (10241) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [49, 1, 29, 10, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (170741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [38, 28, 57, 110, 91], ⟨areaIndex (1, 4, 7), true, ((mkRat (62973) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [118, 19, 103, 59, 97], ⟨areaIndex (0, 5, 7), true, ((mkRat (157961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 6, 7⟩), [113, 50, 116, 118, 87], ⟨areaIndex (5, 6, 7), true, ((mkRat (27889) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 5, 7, 8⟩), [41, 58, 42, 123, 107], ⟨areaIndex (2, 5, 6), true, ((mkRat (15591) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 5, 9⟩), [32, 122, 2, 60, 84], ⟨areaIndex (0, 7, 9), true, ((mkRat (2578) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 9⟩), [38, 32, 44, 121, 81], ⟨areaIndex (4, 7, 9), true, ((mkRat (4559) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [45, 3, 25, 21, 70], ⟨areaIndex (1, 8, 9), true, ((mkRat (62731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [105, 21, 45, 13, 70], ⟨areaIndex (3, 8, 9), true, ((mkRat (141389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [56, 21, 104, 62, 78], ⟨areaIndex (4, 8, 9), true, ((mkRat (93519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 5, 7, 9⟩), [111, 61, 45, 59, 93], ⟨areaIndex (7, 8, 9), true, ((mkRat (94987) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [110, 103, 26, 5, 23, 10, 64], ⟨areaIndex (2, 4, 5), true, ((mkRat (80267) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [22, 15, 34, 1, 23, 10, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (43781) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 6), [23, 16, 124, 1, 114, 15, 68], ⟨areaIndex (1, 5, 6), true, ((mkRat (118777) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 5 7 9), [30, 21, 60, 3, 32, 19, 79], ⟨areaIndex (1, 5, 9), true, ((mkRat (108457) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 5), [10, 23, 15, 22, 103, 110, 63], ⟨areaIndex (3, 4, 5), true, ((mkRat (144049) 500000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [10, 32, 49, 2, 14, 121, 77], ⟨areaIndex (1, 3, 7), true, ((mkRat (45463) 125000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 4 9), [33, 32, 49, 24, 37, 121, 83], ⟨areaIndex (2, 4, 9), true, ((mkRat (193111) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [120, 44, 49, 24, 29, 36, 90], ⟨areaIndex (1, 3, 9), true, ((mkRat (14303) 100000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 5 6), [103, 42, 50, 101, 11, 106, 88], ⟨areaIndex (0, 5, 6), true, ((mkRat (95903) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 7 9), [136, 45, 32, 105, 138, 111, 82], ⟨areaIndex (3, 7, 9), true, ((mkRat (28429) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [2, 49, 32, 10, 125, 120, 66], ⟨areaIndex (3, 4, 7), true, ((mkRat (326447) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [112, 48, 42, 10, 101, 117, 86], ⟨areaIndex (0, 6, 8), true, ((mkRat (316853) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [101, 49, 45, 10, 21, 33, 96], ⟨areaIndex (0, 2, 9), true, ((mkRat (305409) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [101, 49, 45, 10, 21, 33, 102], ⟨areaIndex (3, 4, 8), true, ((mkRat (89443) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [142, 49, 62, 10, 21, 117, 96], ⟨areaIndex (0, 6, 9), true, ((mkRat (60879) 250000))⟩⟩,
    ⟨.relation (.six 3 4 2 5 8 9), [106, 49, 61, 33, 45, 135, 96], ⟨areaIndex (2, 5, 9), true, ((mkRat (17189) 100000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [41, 144, 111, 117, 42, 141, 86], ⟨areaIndex (6, 7, 8), true, ((mkRat (178073) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [41, 49, 44, 117, 43, 141, 86], ⟨areaIndex (6, 7, 9), true, ((mkRat (17219) 125000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [58, 49, 62, 135, 61, 117, 96], ⟨areaIndex (5, 6, 9), true, ((mkRat (131203) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [23, 52, 30, 35, 24, 50, 92], ⟨areaIndex (1, 3, 6), true, ((mkRat (155479) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [110, 128, 28, 37, 25, 49, 91], ⟨areaIndex (1, 3, 9), true, ((mkRat (9083) 62500))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 5), [132, 17, 103, 29, 108, 49, 64], ⟨areaIndex (4, 5, 9), true, ((mkRat (22491) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 7), [136, 139, 12, 133, 2, 50, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (37483) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 62, 117, 21, 11, 129, 75], ⟨areaIndex (3, 8, 9), true, ((mkRat (79993) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [141, 10, 76], ⟨areaIndex (0, 3, 7), true, ((mkRat (144261) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [144, 10, 73], ⟨areaIndex (0, 4, 8), true, ((mkRat (21273) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [49, 10, 77], ⟨areaIndex (0, 3, 9), true, ((mkRat (453241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [50, 11, 139], ⟨areaIndex (0, 3, 5), true, ((mkRat (188903) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [154, 157, 21], ⟨areaIndex (0, 3, 8), true, ((mkRat (706227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [152, 15, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (59691) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [21, 145, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (107379) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [35, 114, 150], ⟨areaIndex (1, 2, 3), true, ((mkRat (474273) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [41, 81, 114], ⟨areaIndex (1, 6, 7), false, ((mkRat (277893) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [98, 150, 163], ⟨areaIndex (1, 3, 7), false, ((mkRat (352953) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [140, 151, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (380473) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [154, 151, 127], ⟨areaIndex (1, 3, 8), true, ((mkRat (53847) 125000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [32, 134, 60], ⟨areaIndex (1, 5, 7), true, ((mkRat (294457) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [35, 115, 117], ⟨areaIndex (2, 3, 4), true, ((mkRat (477413) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [35, 124, 50], ⟨areaIndex (2, 3, 5), true, ((mkRat (38841) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [35, 42, 119], ⟨areaIndex (2, 3, 8), true, ((mkRat (10933) 31250))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [137, 45, 129], ⟨areaIndex (2, 4, 8), true, ((mkRat (37963) 100000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [124, 41, 153], ⟨areaIndex (2, 5, 7), true, ((mkRat (405143) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 8, 9)), [45, 146, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (35789) 100000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [41, 42, 147], ⟨areaIndex (2, 7, 8), true, ((mkRat (364073) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [41, 43, 148], ⟨areaIndex (2, 7, 9), true, ((mkRat (40469) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [49, 140, 126], ⟨areaIndex (3, 4, 7), true, ((mkRat (1091) 3125))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [154, 97, 61], ⟨areaIndex (3, 5, 9), false, ((mkRat (209517) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [126, 152, 60], ⟨areaIndex (4, 5, 7), true, ((mkRat (31943) 100000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [61, 149, 62], ⟨areaIndex (5, 6, 8), true, ((mkRat (317203) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 7, 8, 9)), [130, 60, 61], ⟨areaIndex (5, 7, 8), true, ((mkRat (280987) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 1, 4, 9, 3) false)) ⟨areaIndex (1, 2, 3), areaIndex (2, 3, 9), areaIndex (1, 2, 9), (mkRat (1023) 1000)⟩, [162, 89], ⟨areaIndex (1, 2, 9), true, ((mkRat (137523) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [132, 177], ⟨areaIndex (1, 5, 9), true, ((mkRat (64619) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [180, 84], ⟨areaIndex (1, 7, 8), true, ((mkRat (29817) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 8, 7) false)) ⟨areaIndex (1, 5, 7), areaIndex (5, 7, 8), areaIndex (1, 5, 8), (mkRat (1023) 1000)⟩, [167, 100], ⟨areaIndex (1, 5, 8), true, ((mkRat (84171) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [63, 23, 7, 108, 10, 120, 168], ⟨areaIndex (3, 4, 5), true, ((mkRat (170191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [63, 23, 7, 108, 157, 151, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (108749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [63, 23, 7, 108, 16, 27, 115], ⟨areaIndex (4, 5, 6), true, ((mkRat (186029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [64, 132, 158, 108, 156, 28, 144], ⟨areaIndex (4, 5, 8), true, ((mkRat (182613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [64, 132, 158, 108, 160, 29, 49], ⟨areaIndex (4, 5, 9), true, ((mkRat (7167) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 6, false⟩, [66, 182, 20, 108, 112, 114, 43], ⟨areaIndex (2, 5, 6), true, ((mkRat (128199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [68, 131, 15, 7, 159, 170, 144], ⟨areaIndex (3, 5, 8), true, ((mkRat (220269) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [70, 45, 21, 143, 1, 110, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (10207) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 2, 3, true⟩, [70, 45, 21, 143, 67, 88], ⟨areaIndex (2, 3, 9), false, ((mkRat (412391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 2, 4, false⟩, [70, 45, 21, 143, 6, 91], ⟨areaIndex (2, 4, 9), false, ((mkRat (382121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [71, 185, 15, 158, 71], ⟨areaIndex (0, 3, 5), false, ((mkRat (22087) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [195, 50, 139, 11, 71, 74], ⟨areaIndex (0, 4, 6), false, ((mkRat (344697) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [195, 50, 139, 11, 0, 132], ⟨areaIndex (1, 3, 6), true, ((mkRat (31337) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [195, 50, 139, 11, 4, 151, 182], ⟨areaIndex (1, 6, 9), true, ((mkRat (20799) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [195, 50, 139, 11, 10, 185], ⟨areaIndex (3, 4, 6), true, ((mkRat (104661) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [195, 50, 139, 11, 159, 191], ⟨areaIndex (3, 6, 8), true, ((mkRat (193143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 9, false⟩, [195, 50, 139, 11, 157, 186], ⟨areaIndex (3, 6, 9), true, ((mkRat (112969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [195, 50, 139, 11, 160, 49, 189], ⟨areaIndex (4, 6, 9), true, ((mkRat (68041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 8, true⟩, [196, 187, 139, 15, 70, 91, 42], ⟨areaIndex (2, 5, 8), false, ((mkRat (270907) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 4, false⟩, [81, 175, 32, 181, 1, 68, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (526639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, false⟩, [81, 175, 32, 181, 165, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (37683) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 7, true⟩, [81, 175, 32, 181, 121, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (6021) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [164, 205, 32, 151, 28, 144, 57], ⟨areaIndex (4, 8, 9), true, ((mkRat (63941) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 5, true⟩, [163, 148, 32, 198, 23, 190, 172], ⟨areaIndex (2, 5, 9), true, ((mkRat (192339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 2, true⟩, [87, 50, 190, 35, 80, 23], ⟨areaIndex (1, 2, 6), false, ((mkRat (354269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 7, true⟩, [87, 50, 190, 35, 24, 165, 167], ⟨areaIndex (1, 6, 7), true, ((mkRat (406171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 7, true⟩, [87, 50, 190, 35, 38, 176, 178], ⟨areaIndex (4, 6, 7), true, ((mkRat (204509) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 7, 8, false⟩, [87, 50, 190, 35, 174, 54, 180], ⟨areaIndex (6, 7, 8), true, ((mkRat (9599) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 7, 9, false⟩, [87, 50, 190, 35, 175, 205, 60], ⟨areaIndex (6, 7, 9), true, ((mkRat (159913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 5, false⟩, [88, 200, 42, 35, 131, 185, 188], ⟨areaIndex (4, 5, 6), true, ((mkRat (195971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 1, 4, true⟩, [193, 201, 43, 35, 110, 120, 192], ⟨areaIndex (1, 4, 6), true, ((mkRat (132357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 5), 9, 1, 4, true⟩, [203, 61, 45, 208, 110, 26, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (103831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 5), 9, 7, 8, false⟩, [203, 61, 45, 208, 174, 180], ⟨areaIndex (7, 8, 9), true, ((mkRat (110721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 8, false⟩, [94, 212, 42, 41, 70, 79], ⟨areaIndex (0, 6, 8), false, ((mkRat (52979) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 3, false⟩, [94, 212, 42, 41, 80, 165, 166], ⟨areaIndex (1, 3, 6), false, ((mkRat (243509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 5, false⟩, [94, 212, 42, 41, 23, 167, 184], ⟨areaIndex (1, 5, 6), true, ((mkRat (146943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 7, false⟩, [94, 212, 42, 41, 81, 183], ⟨areaIndex (1, 6, 7), false, ((mkRat (504641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 8, false⟩, [94, 212, 42, 41, 82, 85], ⟨areaIndex (1, 6, 8), false, ((mkRat (516117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 4, true⟩, [94, 212, 42, 41, 38, 171], ⟨areaIndex (2, 4, 6), true, ((mkRat (104617) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 2, 5, true⟩, [94, 212, 42, 41, 172, 173], ⟨areaIndex (2, 5, 6), true, ((mkRat (148703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 3, 4, true⟩, [94, 212, 42, 41, 86, 176, 144], ⟨areaIndex (3, 4, 6), false, ((mkRat (17237) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 4, 7, false⟩, [94, 212, 42, 41, 90, 57], ⟨areaIndex (4, 6, 7), false, ((mkRat (497381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 4, 8, false⟩, [94, 212, 42, 41, 91, 99], ⟨areaIndex (4, 6, 8), false, ((mkRat (434837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 5, 7, false⟩, [94, 212, 42, 41, 92, 180], ⟨areaIndex (5, 6, 7), false, ((mkRat (334341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 5, 8, false⟩, [94, 212, 42, 41, 203, 100], ⟨areaIndex (5, 6, 8), false, ((mkRat (20801) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [95, 206, 205, 49, 197, 215, 210], ⟨areaIndex (1, 6, 9), true, ((mkRat (7073) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [96, 207, 154, 49, 169, 131, 173], ⟨areaIndex (2, 5, 9), true, ((mkRat (115043) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [96, 207, 154, 49, 50, 214, 179], ⟨areaIndex (5, 6, 9), true, ((mkRat (81057) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 2, false⟩, [226, 213, 206, 202, 110, 114, 24], ⟨areaIndex (1, 2, 9), true, ((mkRat (320141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 5, false⟩, [226, 213, 206, 202, 26, 220, 167], ⟨areaIndex (1, 5, 9), true, ((mkRat (80589) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 4, true⟩, [226, 213, 206, 202, 223, 38], ⟨areaIndex (2, 4, 9), true, ((mkRat (240533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 6, 8), 9, 1, 2, true⟩, [229, 62, 61, 232, 23, 209, 82], ⟨areaIndex (1, 2, 9), false, ((mkRat (457693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 3, 6, true⟩, [100, 217, 61, 60, 50, 52, 200], ⟨areaIndex (3, 6, 9), true, ((mkRat (7141) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [71, 199, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (136647) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [200, 11, 161], ⟨areaIndex (0, 3, 8), true, ((mkRat (715659) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [218, 21, 62], ⟨areaIndex (0, 6, 9), false, ((mkRat (34379) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [35, 114, 197], ⟨areaIndex (1, 2, 3), true, ((mkRat (475479) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [175, 233, 32], ⟨areaIndex (1, 2, 7), true, ((mkRat (736893) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [205, 151, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (19453) 50000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 9), [32, 234, 60], ⟨areaIndex (1, 5, 7), true, ((mkRat (173589) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 230, 213], ⟨areaIndex (1, 6, 7), true, ((mkRat (214869) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [35, 223, 199], ⟨areaIndex (2, 3, 4), true, ((mkRat (127889) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [35, 224, 50], ⟨areaIndex (2, 3, 5), true, ((mkRat (334703) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [35, 42, 200], ⟨areaIndex (2, 3, 8), true, ((mkRat (379143) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [35, 43, 237], ⟨areaIndex (2, 3, 9), true, ((mkRat (9383) 31250))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [223, 41, 211], ⟨areaIndex (2, 4, 7), true, ((mkRat (177813) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [235, 45, 207], ⟨areaIndex (2, 4, 8), true, ((mkRat (92283) 200000))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [45, 231, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (208043) 500000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [41, 42, 212], ⟨areaIndex (2, 7, 8), true, ((mkRat (18899) 50000))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [41, 43, 213], ⟨areaIndex (2, 7, 9), true, ((mkRat (345913) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [49, 205, 206], ⟨areaIndex (3, 4, 7), true, ((mkRat (45519) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [154, 186, 61], ⟨areaIndex (3, 5, 8), true, ((mkRat (117621) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [206, 202, 213], ⟨areaIndex (4, 6, 7), true, ((mkRat (83283) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [207, 202, 62], ⟨areaIndex (4, 6, 8), true, ((mkRat (89241) 250000))⟩⟩,
    ⟨.relation (.fan (5, 6, 8) 9), [61, 232, 62], ⟨areaIndex (5, 6, 8), true, ((mkRat (174057) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [242, 26, 23, 121, 84], ⟨areaIndex (1, 2, 4), true, ((mkRat (167099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 8⟩), [250, 42, 251, 41, 94], ⟨areaIndex (2, 4, 6), true, ((mkRat (45707) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [185, 11, 50, 10, 225], ⟨areaIndex (0, 3, 5), true, ((mkRat (419093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 7⟩), [255, 262, 185, 155, 71], ⟨areaIndex (3, 5, 7), true, ((mkRat (7953) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [255, 11, 199, 155, 71], ⟨areaIndex (3, 6, 7), true, ((mkRat (95641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [256, 11, 50, 239, 195], ⟨areaIndex (3, 6, 8), true, ((mkRat (7991) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [49, 1, 216, 10, 204], ⟨areaIndex (1, 3, 4), true, ((mkRat (97173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [250, 28, 57, 260, 91], ⟨areaIndex (1, 4, 7), true, ((mkRat (130131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 6, 7, 9⟩), [250, 202, 261, 206, 226], ⟨areaIndex (2, 4, 9), true, ((mkRat (124963) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [50, 245, 264, 220, 228], ⟨areaIndex (1, 3, 6), true, ((mkRat (161569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [50, 245, 264, 220, 219], ⟨areaIndex (5, 6, 7), true, ((mkRat (221837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 7, 8⟩), [41, 265, 42, 264, 107], ⟨areaIndex (2, 3, 6), true, ((mkRat (11793) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 8⟩), [41, 258, 42, 257, 107], ⟨areaIndex (2, 4, 6), true, ((mkRat (61747) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 5, 7, 8⟩), [41, 259, 42, 270, 107], ⟨areaIndex (2, 5, 6), true, ((mkRat (182021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 4⟩), [249, 216, 49, 233, 194], ⟨areaIndex (1, 3, 9), true, ((mkRat (159501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 7⟩), [268, 32, 254, 216, 236], ⟨areaIndex (4, 7, 9), true, ((mkRat (16157) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [260, 262, 26, 5, 23, 10, 64], ⟨areaIndex (2, 4, 5), true, ((mkRat (182003) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [241, 15, 247, 1, 23, 10, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (246171) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 2 6 7 9), [41, 274, 254, 269, 43, 243, 80], ⟨areaIndex (6, 7, 9), true, ((mkRat (81219) 500000))⟩⟩,
    ⟨.relation (.six 1 4 2 3 5 6), [50, 260, 273, 266, 271, 26, 87], ⟨areaIndex (1, 4, 6), true, ((mkRat (138387) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 2 4 6 7), [272, 244, 257, 23, 41, 26, 90], ⟨areaIndex (1, 5, 6), true, ((mkRat (78793) 500000))⟩⟩,
    ⟨.relation (.six 1 5 4 6 7 9), [278, 26, 275, 280, 202, 244, 226], ⟨areaIndex (1, 5, 9), true, ((mkRat (166311) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [262, 272, 50, 6, 11, 276, 86], ⟨areaIndex (0, 5, 6), true, ((mkRat (239909) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [266, 254, 49, 242, 216, 36, 90], ⟨areaIndex (1, 3, 9), true, ((mkRat (86067) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [277, 41, 50, 242, 280, 36, 92], ⟨areaIndex (1, 3, 6), true, ((mkRat (83183) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 5 9), [277, 45, 281, 248, 283, 252, 82], ⟨areaIndex (3, 5, 9), true, ((mkRat (43639) 200000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 7 9), [267, 45, 32, 251, 216, 253, 82], ⟨areaIndex (4, 7, 9), true, ((mkRat (32631) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [161, 49, 62, 10, 21, 199, 96], ⟨areaIndex (0, 6, 9), true, ((mkRat (13271) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [161, 49, 62, 10, 21, 199, 240], ⟨areaIndex (3, 4, 8), true, ((mkRat (416937) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 2 7 9), [242, 49, 254, 266, 32, 246, 236], ⟨areaIndex (3, 4, 7), true, ((mkRat (400557) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 2 6 7 8), [41, 256, 253, 50, 42, 263, 87], ⟨areaIndex (6, 7, 8), true, ((mkRat (29727) 125000))⟩⟩,
    ⟨.relation (.six 3 5 2 6 7 9), [41, 285, 254, 50, 43, 263, 87], ⟨areaIndex (6, 7, 9), true, ((mkRat (22063) 125000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 4 5), [1, 50, 26, 11, 15, 284, 225], ⟨areaIndex (0, 1, 5), true, ((mkRat (118821) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 4 5), [6, 50, 276, 11, 15, 271, 225], ⟨areaIndex (0, 2, 5), true, ((mkRat (123009) 500000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 7 9), [242, 202, 254, 279, 32, 272, 226], ⟨areaIndex (1, 2, 9), true, ((mkRat (344037) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 6 7 9), [291, 28, 32, 258, 230, 57, 221], ⟨areaIndex (4, 8, 9), true, ((mkRat (130899) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 5 6 7), [280, 286, 270, 216, 244, 202, 221], ⟨areaIndex (4, 5, 9), true, ((mkRat (180023) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 1 4 7 9), [267, 62, 32, 258, 216, 290, 222], ⟨areaIndex (4, 7, 9), true, ((mkRat (135613) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 3 4 7 9), [289, 62, 297, 265, 49, 290, 227], ⟨areaIndex (3, 7, 9), true, ((mkRat (99417) 500000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 5 6), [50, 254, 273, 298, 271, 60, 87], ⟨areaIndex (6, 7, 9), true, ((mkRat (44709) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 62, 199, 21, 11, 295, 238], ⟨areaIndex (3, 8, 9), true, ((mkRat (169147) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [50, 11, 282], ⟨areaIndex (0, 3, 5), true, ((mkRat (425909) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [237, 11, 287], ⟨areaIndex (0, 3, 9), true, ((mkRat (118169) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [300, 302, 21], ⟨areaIndex (0, 3, 8), true, ((mkRat (734823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [296, 15, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (366023) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [21, 287, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (22571) 50000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [271, 272, 199], ⟨areaIndex (2, 3, 4), true, ((mkRat (275327) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [271, 42, 265], ⟨areaIndex (2, 3, 8), true, ((mkRat (387119) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [41, 43, 299], ⟨areaIndex (2, 7, 9), true, ((mkRat (91209) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [63, 23, 293, 292, 10, 266, 306], ⟨areaIndex (3, 4, 5), true, ((mkRat (381509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [68, 276, 15, 293, 303, 307, 288], ⟨areaIndex (3, 5, 8), true, ((mkRat (248133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [71, 309, 15, 301, 71], ⟨areaIndex (0, 3, 5), false, ((mkRat (63881) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [311, 50, 282, 11, 303, 310], ⟨areaIndex (3, 6, 8), true, ((mkRat (7001) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [311, 50, 282, 11, 304, 49, 296], ⟨areaIndex (4, 6, 9), true, ((mkRat (3963) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [73, 312, 305, 11, 1, 266, 28], ⟨areaIndex (1, 4, 6), true, ((mkRat (8921) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 6, true⟩, [81, 308, 32, 294, 314, 272, 226], ⟨areaIndex (4, 6, 9), false, ((mkRat (151199) 1000000))⟩⟩]⟩, .interval 313 315⟩

def bittt_node_rmpppmmmmpppmmmmpStage0Input : Box := [((mkRat (347) 500), (mkRat (978187) 1000000)), ((mkRat (31849) 100000), (mkRat (960471) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (152163) 500000)), ((mkRat (120629) 1000000), (mkRat (284287) 500000)), ((mkRat (290673) 1000000), (mkRat (758511) 1000000)), ((mkRat (312399) 1000000), (mkRat (907) 1000)), ((mkRat (7703) 62500), (mkRat (622603) 1000000)), ((mkRat (81549) 100000), 1), ((mkRat (25321) 62500), (mkRat (881751) 1000000)), ((mkRat (431651) 1000000), (mkRat (440763) 500000)), ((mkRat (735793) 1000000), 1), ((mkRat (348349) 1000000), (mkRat (220381) 250000)), ((mkRat (158921) 500000), (mkRat (106247) 125000))]

def bittt_node_rmpppmmmmpppmmmmpStage0Facts0 : List SFact := (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))

def bittt_node_rmpppmmmmpppmmmmpStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmmpStage0Facts1 : List SFact := bittt_node_rmpppmmmmpppmmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpStage0Facts0
theorem bittt_node_rmpppmmmmpppmmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts0 bittt_node_rmpppmmmmpppmmmmpStage0SignData1 = some bittt_node_rmpppmmmmpppmmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmmpStage0Facts2 : List SFact := bittt_node_rmpppmmmmpppmmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpStage0Facts1
theorem bittt_node_rmpppmmmmpppmmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts1 bittt_node_rmpppmmmmpppmmmmpStage0SignData2 = some bittt_node_rmpppmmmmpppmmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmmpStage0Facts3 : List SFact := bittt_node_rmpppmmmmpppmmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpStage0Facts2
theorem bittt_node_rmpppmmmmpppmmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts2 bittt_node_rmpppmmmmpppmmmmpStage0SignData3 = some bittt_node_rmpppmmmmpppmmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmmpStage0Facts4 : List SFact := bittt_node_rmpppmmmmpppmmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpStage0Facts3
theorem bittt_node_rmpppmmmmpppmmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts3 bittt_node_rmpppmmmmpppmmmmpStage0SignData4 = some bittt_node_rmpppmmmmpppmmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpStage0.signs.drop 32).take 8
def bittt_node_rmpppmmmmpppmmmmpStage0Facts5 : List SFact := bittt_node_rmpppmmmmpppmmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpStage0Facts4
theorem bittt_node_rmpppmmmmpppmmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts4 bittt_node_rmpppmmmmpppmmmmpStage0SignData5 = some bittt_node_rmpppmmmmpppmmmmpStage0Facts5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0SignData6 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpStage0.signs.drop 40).take 1
def bittt_node_rmpppmmmmpppmmmmpStage0Facts6 : List SFact := bittt_node_rmpppmmmmpppmmmmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpStage0Facts5
theorem bittt_node_rmpppmmmmpppmmmmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts5 bittt_node_rmpppmmmmpppmmmmpStage0SignData6 = some bittt_node_rmpppmmmmpppmmmmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts0 bittt_node_rmpppmmmmpppmmmmpStage0.signs = some bittt_node_rmpppmmmmpppmmmmpStage0Facts6 := by
  let chunks := bittt_node_rmpppmmmmpppmmmmpStage0SignData1 ++ (bittt_node_rmpppmmmmpppmmmmpStage0SignData2 ++ (bittt_node_rmpppmmmmpppmmmmpStage0SignData3 ++ (bittt_node_rmpppmmmmpppmmmmpStage0SignData4 ++ (bittt_node_rmpppmmmmpppmmmmpStage0SignData5 ++ (bittt_node_rmpppmmmmpppmmmmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts0 steps = some bittt_node_rmpppmmmmpppmmmmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmpStage0Signs4_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmpStage0Signs5_checked (bittt_node_rmpppmmmmpppmmmmpStage0Signs6_checked))))))

theorem bittt_node_rmpppmmmmpppmmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Seeds9_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Seeds10_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.area.seeds (80,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Seeds11_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.area.seeds (88,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Seeds_checked : bittt_node_rmpppmmmmpppmmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 8), (88, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmpStage0Seeds0_checked, bittt_node_rmpppmmmmpppmmmmpStage0Seeds1_checked, bittt_node_rmpppmmmmpppmmmmpStage0Seeds2_checked, bittt_node_rmpppmmmmpppmmmmpStage0Seeds3_checked, bittt_node_rmpppmmmmpppmmmmpStage0Seeds4_checked, bittt_node_rmpppmmmmpppmmmmpStage0Seeds5_checked, bittt_node_rmpppmmmmpppmmmmpStage0Seeds6_checked, bittt_node_rmpppmmmmpppmmmmpStage0Seeds7_checked, bittt_node_rmpppmmmmpppmmmmpStage0Seeds8_checked, bittt_node_rmpppmmmmpppmmmmpStage0Seeds9_checked, bittt_node_rmpppmmmmpppmmmmpStage0Seeds10_checked, bittt_node_rmpppmmmmpppmmmmpStage0Seeds11_checked]

def bittt_node_rmpppmmmmpppmmmmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (31849) 100000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨29, true, ((mkRat (5061474929) 50000000000))⟩,
    ⟨34, true, ((mkRat (438974572361) 500000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨257, true, ((mkRat (279) 1000))⟩,
    ⟨258, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨279, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (939520246077) 1000000000000))⟩,
    ⟨13, false, ((mkRat (978187) 1000000))⟩,
    ⟨14, false, ((mkRat (148843868481) 500000000000))⟩,
    ⟨17, false, ((mkRat (978187) 1000000))⟩,
    ⟨18, false, ((mkRat (431148636681) 500000000000))⟩,
    ⟨23, false, ((mkRat (385199775963) 1000000000000))⟩,
    ⟨24, false, ((mkRat (960471) 1000000))⟩,
    ⟨28, false, ((mkRat (960471) 1000000))⟩,
    ⟨34, false, ((mkRat (1238493317) 1250000000))⟩,
    ⟨35, false, ((mkRat (29873243883) 40000000000))⟩,
    ⟨38, false, ((mkRat (38328215677) 40000000000))⟩,
    ⟨47, false, ((mkRat (1877896309) 1953125000))⟩,
    ⟨48, false, ((mkRat (25361646497) 31250000000))⟩,
    ⟨127, false, ((mkRat (23686827459) 25000000000))⟩,
    ⟨128, false, ((mkRat (90568317) 100000000))⟩,
    ⟨137, false, ((mkRat (392463) 500000))⟩,
    ⟨157, false, ((mkRat (168970255439) 250000000000))⟩,
    ⟨178, false, ((mkRat (8760017601) 15625000000))⟩,
    ⟨234, false, ((mkRat (385556229577) 500000000000))⟩,
    ⟨238, false, ((mkRat (26822127447) 40000000000))⟩,
    ⟨247, false, ((mkRat (439254522459) 500000000000))⟩,
    ⟨248, false, ((mkRat (393227) 500000))⟩,
    ⟨278, false, ((mkRat (39729025319) 62500000000))⟩,
    ⟨347, false, ((mkRat (11098461177) 15625000000))⟩,
    ⟨348, false, ((mkRat (14206111829) 20000000000))⟩,
    ⟨358, false, ((mkRat (771259954973) 1000000000000))⟩,
    ⟨457, false, ((mkRat (638867773763) 1000000000000))⟩,
    ⟨478, false, ((mkRat (14619786633) 31250000000))⟩,
    ⟨28, true, ((mkRat (287229) 1000000))⟩,
    ⟨46, false, ((mkRat (160959) 200000))⟩,
    ⟨39, false, ((mkRat (386103) 500000))⟩,
    ⟨249, false, ((mkRat (50651) 100000))⟩,
    ⟨25, true, ((mkRat (98413) 1000000))⟩,
    ⟨135, true, ((mkRat (48157) 500000))⟩,
    ⟨134, true, ((mkRat (104939) 1000000))⟩,
    ⟨124, true, ((mkRat (108289) 1000000))⟩,
    ⟨245, true, ((mkRat (100007) 1000000))⟩,
    ⟨345, true, ((mkRat (931) 8000))⟩,
    ⟨234, true, ((mkRat (65681) 200000))⟩,
    ⟨39, true, ((mkRat (328871) 1000000))⟩,
    ⟨346, true, ((mkRat (123819) 1000000))⟩,
    ⟨368, true, ((mkRat (121163) 1000000))⟩,
    ⟨134, true, ((mkRat (132577) 1000000))⟩,
    ⟨124, true, ((mkRat (115583) 1000000))⟩,
    ⟨147, true, ((mkRat (19147) 200000))⟩,
    ⟨178, true, ((mkRat (103871) 1000000))⟩,
    ⟨479, true, ((mkRat (9631) 100000))⟩,
    ⟨379, true, ((mkRat (104277) 1000000))⟩,
    ⟨245, true, ((mkRat (62639) 500000))⟩,
    ⟨135, true, ((mkRat (139039) 1000000))⟩,
    ⟨157, true, ((mkRat (161411) 1000000))⟩,
    ⟨158, true, ((mkRat (65241) 500000))⟩,
    ⟨249, true, ((mkRat (31033) 200000))⟩,
    ⟨259, true, ((mkRat (16173) 125000))⟩,
    ⟨246, true, ((mkRat (18817) 125000))⟩,
    ⟨139, true, ((mkRat (125417) 1000000))⟩,
    ⟨56, true, ((mkRat (58613) 500000))⟩,
    ⟨29, true, ((mkRat (97777) 500000))⟩,
    ⟨69, true, ((mkRat (16769) 100000))⟩,
    ⟨129, true, ((mkRat (92969) 500000))⟩,
    ⟨678, true, ((mkRat (112097) 1000000))⟩,
    ⟨169, true, ((mkRat (96309) 1000000))⟩,
    ⟨389, true, ((mkRat (31627) 250000))⟩,
    ⟨28, true, ((mkRat (190777) 500000))⟩,
    ⟨35, true, ((mkRat (151613) 500000))⟩,
    ⟨39, true, ((mkRat (35369) 100000))⟩,
    ⟨39, false, ((mkRat (369349) 500000))⟩,
    ⟨68, true, ((mkRat (35369) 100000))⟩,
    ⟨128, true, ((mkRat (185969) 500000))⟩,
    ⟨168, true, ((mkRat (282309) 1000000))⟩,
    ⟨234, true, ((mkRat (73471) 200000))⟩,
    ⟨238, true, ((mkRat (307163) 1000000))⟩,
    ⟨248, true, ((mkRat (68233) 200000))⟩,
    ⟨258, true, ((mkRat (39423) 125000))⟩,
    ⟨278, true, ((mkRat (298097) 1000000))⟩,
    ⟨347, true, ((mkRat (293587) 1000000))⟩,
    ⟨348, true, ((mkRat (78127) 250000))⟩,
    ⟨345, true, ((mkRat (114799) 500000))⟩,
    ⟨359, true, ((mkRat (32643) 200000))⟩,
    ⟨458, true, ((mkRat (140307) 1000000))⟩,
    ⟨459, true, ((mkRat (119437) 1000000))⟩,
    ⟨49, false, ((mkRat (384909) 500000))⟩,
    ⟨358, true, ((mkRat (358167) 1000000))⟩,
    ⟨25, true, ((mkRat (106201) 1000000))⟩,
    ⟨35, false, ((mkRat (668197) 1000000))⟩,
    ⟨68, false, ((mkRat (135707) 200000))⟩,
    ⟨136, true, ((mkRat (57971) 500000))⟩,
    ⟨346, true, ((mkRat (38537) 250000))⟩,
    ⟨368, true, ((mkRat (146441) 1000000))⟩,
    ⟨469, true, ((mkRat (122567) 1000000))⟩,
    ⟨146, true, ((mkRat (13451) 125000))⟩,
    ⟨239, false, ((mkRat (283899) 500000))⟩,
    ⟨257, true, ((mkRat (65827) 200000))⟩,
    ⟨379, true, ((mkRat (118493) 1000000))⟩,
    ⟨49, false, ((mkRat (650873) 1000000))⟩,
    ⟨489, true, ((mkRat (119007) 1000000))⟩,
    ⟨678, true, ((mkRat (133999) 1000000))⟩,
    ⟨456, true, ((mkRat (14183) 100000))⟩,
    ⟨46, true, ((mkRat (38357) 100000))⟩,
    ⟨56, true, ((mkRat (25919) 200000))⟩,
    ⟨26, true, ((mkRat (96641) 1000000))⟩,
    ⟨126, true, ((mkRat (3119) 20000))⟩,
    ⟨156, true, ((mkRat (27123) 250000))⟩,
    ⟨167, false, ((mkRat (655039) 1000000))⟩,
    ⟨168, false, ((mkRat (361349) 500000))⟩,
    ⟨246, true, ((mkRat (18931) 125000))⟩,
    ⟨467, false, ((mkRat (121569) 200000))⟩,
    ⟨468, false, ((mkRat (312389) 500000))⟩,
    ⟨169, true, ((mkRat (131877) 1000000))⟩,
    ⟨259, true, ((mkRat (175923) 1000000))⟩,
    ⟨149, true, ((mkRat (24443) 250000))⟩,
    ⟨129, true, ((mkRat (59653) 250000))⟩,
    ⟨159, true, ((mkRat (109249) 1000000))⟩,
    ⟨379, true, ((mkRat (122857) 1000000))⟩,
    ⟨16, false, ((mkRat (153849) 200000))⟩,
    ⟨24, true, ((mkRat (324479) 1000000))⟩,
    ⟨27, true, ((mkRat (282641) 1000000))⟩,
    ⟨46, false, ((mkRat (743647) 1000000))⟩,
    ⟨35, true, ((mkRat (63119) 200000))⟩,
    ⟨48, true, ((mkRat (326307) 1000000))⟩,
    ⟨49, true, ((mkRat (305437) 1000000))⟩,
    ⟨234, true, ((mkRat (99649) 250000))⟩,
    ⟨258, true, ((mkRat (361923) 1000000))⟩,
    ⟨278, true, ((mkRat (319999) 1000000))⟩,
    ⟨347, true, ((mkRat (312167) 1000000))⟩,
    ⟨348, true, ((mkRat (67703) 200000))⟩,
    ⟨468, true, ((mkRat (167287) 500000))⟩,
    ⟨15, true, ((mkRat (23691) 250000))⟩,
    ⟨25, true, ((mkRat (28021) 250000))⟩,
    ⟨26, true, ((mkRat (48587) 500000))⟩,
    ⟨256, true, ((mkRat (6319) 62500))⟩,
    ⟨134, true, ((mkRat (14517) 100000))⟩,
    ⟨124, true, ((mkRat (59899) 500000))⟩,
    ⟨147, true, ((mkRat (96233) 1000000))⟩,
    ⟨178, true, ((mkRat (2713) 25000))⟩,
    ⟨479, true, ((mkRat (96457) 1000000))⟩,
    ⟨245, true, ((mkRat (65481) 500000))⟩,
    ⟨157, true, ((mkRat (33253) 200000))⟩,
    ⟨135, true, ((mkRat (30843) 200000))⟩,
    ⟨158, true, ((mkRat (148307) 1000000))⟩,
    ⟨246, true, ((mkRat (80609) 500000))⟩,
    ⟨139, true, ((mkRat (129921) 1000000))⟩,
    ⟨56, true, ((mkRat (36721) 250000))⟩,
    ⟨29, true, ((mkRat (108547) 500000))⟩,
    ⟨69, true, ((mkRat (567) 3125))⟩,
    ⟨678, true, ((mkRat (35611) 250000))⟩,
    ⟨679, true, ((mkRat (52319) 500000))⟩,
    ⟨567, true, ((mkRat (75679) 500000))⟩,
    ⟨189, true, ((mkRat (54429) 500000))⟩,
    ⟨389, true, ((mkRat (35989) 250000))⟩,
    ⟨19, true, ((mkRat (297013) 1000000))⟩,
    ⟨24, true, ((mkRat (168023) 500000))⟩,
    ⟨27, true, ((mkRat (141587) 500000))⟩,
    ⟨28, true, ((mkRat (201547) 500000))⟩,
    ⟨35, true, ((mkRat (83221) 250000))⟩,
    ⟨39, true, ((mkRat (4593) 12500))⟩,
    ⟨39, false, ((mkRat (577) 800))⟩,
    ⟨68, true, ((mkRat (4593) 12500))⟩,
    ⟨128, true, ((mkRat (44047) 100000))⟩,
    ⟨168, true, ((mkRat (66747) 200000))⟩,
    ⟨235, true, ((mkRat (4486) 15625))⟩,
    ⟨278, true, ((mkRat (82111) 250000))⟩,
    ⟨279, true, ((mkRat (145319) 500000))⟩,
    ⟨347, true, ((mkRat (156157) 500000))⟩,
    ⟨358, true, ((mkRat (400171) 1000000))⟩,
    ⟨359, true, ((mkRat (42117) 250000))⟩,
    ⟨345, true, ((mkRat (31203) 125000))⟩,
    ⟨458, true, ((mkRat (9729) 62500))⟩,
    ⟨459, true, ((mkRat (65057) 500000))⟩,
    ⟨15, true, ((mkRat (96387) 1000000))⟩,
    ⟨35, false, ((mkRat (648171) 1000000))⟩,
    ⟨345, false, ((mkRat (564911) 1000000))⟩,
    ⟨457, false, ((mkRat (614871) 1000000))⟩,
    ⟨16, false, ((mkRat (762127) 1000000))⟩,
    ⟨136, true, ((mkRat (60851) 500000))⟩,
    ⟨169, true, ((mkRat (70437) 500000))⟩,
    ⟨346, true, ((mkRat (20223) 125000))⟩,
    ⟨368, true, ((mkRat (2453) 15625))⟩,
    ⟨469, true, ((mkRat (25761) 200000))⟩,
    ⟨146, true, ((mkRat (22601) 200000))⟩,
    ⟨239, false, ((mkRat (281301) 500000))⟩,
    ⟨256, true, ((mkRat (103581) 1000000))⟩,
    ⟨49, false, ((mkRat (637921) 1000000))⟩,
    ⟨479, true, ((mkRat (97639) 1000000))⟩,
    ⟨489, true, ((mkRat (127297) 1000000))⟩,
    ⟨456, true, ((mkRat (30169) 200000))⟩,
    ⟨46, true, ((mkRat (202567) 500000))⟩,
    ⟨26, true, ((mkRat (100403) 1000000))⟩,
    ⟨126, true, ((mkRat (165977) 1000000))⟩,
    ⟨156, true, ((mkRat (11181) 100000))⟩,
    ⟨167, false, ((mkRat (654359) 1000000))⟩,
    ⟨169, true, ((mkRat (143463) 1000000))⟩,
    ⟨259, true, ((mkRat (2956) 15625))⟩,
    ⟨149, true, ((mkRat (9929) 100000))⟩,
    ⟨129, true, ((mkRat (248891) 1000000))⟩,
    ⟨159, true, ((mkRat (55773) 500000))⟩,
    ⟨379, true, ((mkRat (25129) 200000))⟩,
    ⟨19, true, ((mkRat (300933) 1000000))⟩,
    ⟨27, true, ((mkRat (286403) 1000000))⟩,
    ⟨46, false, ((mkRat (736011) 1000000))⟩,
    ⟨48, true, ((mkRat (10677) 31250))⟩,
    ⟨49, true, ((mkRat (158057) 500000))⟩,
    ⟨234, true, ((mkRat (208001) 500000))⟩,
    ⟨235, true, ((mkRat (289581) 1000000))⟩,
    ⟨257, true, ((mkRat (347939) 1000000))⟩,
    ⟨258, true, ((mkRat (23449) 62500))⟩,
    ⟨347, true, ((mkRat (79071) 250000))⟩,
    ⟨348, true, ((mkRat (364253) 1000000))⟩,
    ⟨468, true, ((mkRat (174551) 500000))⟩,
    ⟨26, true, ((mkRat (807) 8000))⟩,
    ⟨256, true, ((mkRat (21159) 200000))⟩,
    ⟨134, true, ((mkRat (150207) 1000000))⟩,
    ⟨124, true, ((mkRat (25093) 200000))⟩,
    ⟨147, true, ((mkRat (96903) 1000000))⟩,
    ⟨25, true, ((mkRat (31211) 250000))⟩,
    ⟨178, true, ((mkRat (1714) 15625))⟩,
    ⟨245, true, ((mkRat (4219) 31250))⟩,
    ⟨135, true, ((mkRat (160501) 1000000))⟩,
    ⟨157, true, ((mkRat (169379) 1000000))⟩,
    ⟨158, true, ((mkRat (38981) 250000))⟩,
    ⟨246, true, ((mkRat (41743) 250000))⟩,
    ⟨139, true, ((mkRat (133671) 1000000))⟩,
    ⟨56, true, ((mkRat (38527) 250000))⟩,
    ⟨29, true, ((mkRat (222193) 1000000))⟩,
    ⟨69, true, ((mkRat (2303) 12500))⟩,
    ⟨678, true, ((mkRat (30197) 200000))⟩,
    ⟨679, true, ((mkRat (110339) 1000000))⟩,
    ⟨567, true, ((mkRat (156813) 1000000))⟩,
    ⟨189, true, ((mkRat (14597) 125000))⟩,
    ⟨389, true, ((mkRat (73731) 500000))⟩,
    ⟨24, false, ((mkRat (959993) 1000000))⟩,
    ⟨24, true, ((mkRat (88213) 250000))⟩,
    ⟨27, true, ((mkRat (459) 1600))⟩,
    ⟨28, true, ((mkRat (408193) 1000000))⟩,
    ⟨35, true, ((mkRat (85027) 250000))⟩,
    ⟨39, true, ((mkRat (1157) 3125))⟩,
    ⟨39, false, ((mkRat (44859) 62500))⟩,
    ⟨68, true, ((mkRat (1157) 3125))⟩,
    ⟨128, true, ((mkRat (458667) 1000000))⟩,
    ⟨137, true, ((mkRat (88079) 250000))⟩,
    ⟨168, true, ((mkRat (353239) 1000000))⟩,
    ⟨235, true, ((mkRat (58359) 200000))⟩,
    ⟨257, true, ((mkRat (44451) 125000))⟩,
    ⟨278, true, ((mkRat (67397) 200000))⟩,
    ⟨279, true, ((mkRat (296339) 1000000))⟩,
    ⟨358, true, ((mkRat (40893) 100000))⟩,
    ⟨359, true, ((mkRat (171997) 1000000))⟩,
    ⟨345, true, ((mkRat (64609) 250000))⟩,
    ⟨458, true, ((mkRat (16187) 100000))⟩,
    ⟨459, true, ((mkRat (8427) 62500))⟩,
    ⟨15, true, ((mkRat (19413) 200000))⟩,
    ⟨25, true, ((mkRat (32463) 250000))⟩,
    ⟨35, false, ((mkRat (639359) 1000000))⟩,
    ⟨457, false, ((mkRat (30393) 50000))⟩,
    ⟨16, false, ((mkRat (188647) 250000))⟩,
    ⟨136, true, ((mkRat (62147) 500000))⟩,
    ⟨169, true, ((mkRat (72213) 500000))⟩,
    ⟨346, true, ((mkRat (10331) 62500))⟩,
    ⟨368, true, ((mkRat (16043) 100000))⟩,
    ⟨469, true, ((mkRat (65769) 500000))⟩,
    ⟨146, true, ((mkRat (3597) 31250))⟩,
    ⟨49, false, ((mkRat (631529) 1000000))⟩,
    ⟨479, true, ((mkRat (24607) 250000))⟩,
    ⟨489, true, ((mkRat (64699) 500000))⟩,
    ⟨379, true, ((mkRat (126369) 1000000))⟩,
    ⟨46, true, ((mkRat (209359) 500000))⟩,
    ⟨456, true, ((mkRat (155851) 1000000))⟩,
    ⟨26, true, ((mkRat (10169) 100000))⟩,
    ⟨126, true, ((mkRat (168639) 1000000))⟩,
    ⟨156, true, ((mkRat (5669) 50000))⟩,
    ⟨167, false, ((mkRat (654187) 1000000))⟩,
    ⟨256, true, ((mkRat (106917) 1000000))⟩,
    ⟨169, true, ((mkRat (147957) 1000000))⟩,
    ⟨259, true, ((mkRat (24377) 125000))⟩,
    ⟨149, true, ((mkRat (49949) 500000))⟩,
    ⟨129, true, ((mkRat (255487) 1000000))⟩,
    ⟨24, true, ((mkRat (17893) 50000))⟩,
    ⟨27, true, ((mkRat (28769) 100000))⟩,
    ⟨46, false, ((mkRat (732499) 1000000))⟩,
    ⟨48, true, ((mkRat (34787) 100000))⟩,
    ⟨49, true, ((mkRat (5013) 15625))⟩,
    ⟨167, true, ((mkRat (5489) 15625))⟩,
    ⟨234, true, ((mkRat (106317) 250000))⟩,
    ⟨257, true, ((mkRat (35673) 100000))⟩,
    ⟨258, true, ((mkRat (47627) 125000))⟩,
    ⟨347, true, ((mkRat (317797) 1000000))⟩,
    ⟨348, true, ((mkRat (18493) 50000))⟩,
    ⟨468, true, ((mkRat (22121) 62500))⟩,
    ⟨25, true, ((mkRat (131571) 1000000))⟩,
    ⟨26, true, ((mkRat (10181) 100000))⟩,
    ⟨256, true, ((mkRat (53967) 500000))⟩,
    ⟨134, true, ((mkRat (152573) 1000000))⟩,
    ⟨124, true, ((mkRat (127701) 1000000))⟩,
    ⟨147, true, ((mkRat (6073) 62500))⟩,
    ⟨178, true, ((mkRat (5537) 50000))⟩,
    ⟨245, true, ((mkRat (17089) 125000))⟩,
    ⟨135, true, ((mkRat (163481) 1000000))⟩,
    ⟨157, true, ((mkRat (171931) 1000000))⟩,
    ⟨158, true, ((mkRat (79387) 500000))⟩,
    ⟨246, true, ((mkRat (168521) 1000000))⟩,
    ⟨139, true, ((mkRat (33877) 250000))⟩,
    ⟨56, true, ((mkRat (78313) 500000))⟩,
    ⟨29, true, ((mkRat (112037) 500000))⟩,
    ⟨69, true, ((mkRat (92533) 500000))⟩,
    ⟨678, true, ((mkRat (155171) 1000000))⟩,
    ⟨679, true, ((mkRat (113067) 1000000))⟩,
    ⟨567, true, ((mkRat (31853) 200000))⟩,
    ⟨189, true, ((mkRat (118799) 1000000))⟩,
    ⟨389, true, ((mkRat (148881) 1000000))⟩,
    ⟨24, false, ((mkRat (950727) 1000000))⟩,
    ⟨24, true, ((mkRat (361283) 1000000))⟩,
    ⟨27, true, ((mkRat (28781) 100000))⟩,
    ⟨28, true, ((mkRat (205037) 500000))⟩,
    ⟨35, true, ((mkRat (171313) 500000))⟩,
    ⟨39, true, ((mkRat (185533) 500000))⟩,
    ⟨39, false, ((mkRat (28653) 40000))⟩,
    ⟨68, true, ((mkRat (185533) 500000))⟩,
    ⟨128, true, ((mkRat (233643) 500000))⟩,
    ⟨137, true, ((mkRat (354877) 1000000))⟩,
    ⟨168, true, ((mkRat (89939) 250000))⟩,
    ⟨235, true, ((mkRat (146967) 500000))⟩,
    ⟨257, true, ((mkRat (360199) 1000000))⟩,
    ⟨278, true, ((mkRat (341171) 1000000))⟩,
    ⟨279, true, ((mkRat (299067) 1000000))⟩,
    ⟨358, true, ((mkRat (206939) 500000))⟩,
    ⟨359, true, ((mkRat (173649) 1000000))⟩,
    ⟨345, true, ((mkRat (329) 1250))⟩,
    ⟨458, true, ((mkRat (8243) 50000))⟩,
    ⟨459, true, ((mkRat (34291) 250000))⟩,
    ⟨15, true, ((mkRat (97301) 1000000))⟩,
    ⟨25, true, ((mkRat (4177) 31250))⟩,
    ⟨35, false, ((mkRat (126919) 200000))⟩,
    ⟨457, false, ((mkRat (605417) 1000000))⟩,
    ⟨16, false, ((mkRat (9389) 12500))⟩,
    ⟨136, true, ((mkRat (125663) 1000000))⟩,
    ⟨346, true, ((mkRat (33447) 200000))⟩,
    ⟨368, true, ((mkRat (162359) 1000000))⟩,
    ⟨469, true, ((mkRat (132861) 1000000))⟩,
    ⟨146, true, ((mkRat (116069) 1000000))⟩,
    ⟨49, false, ((mkRat (627583) 1000000))⟩,
    ⟨479, true, ((mkRat (9879) 100000))⟩,
    ⟨489, true, ((mkRat (65047) 500000))⟩,
    ⟨379, true, ((mkRat (126699) 1000000))⟩,
    ⟨46, true, ((mkRat (84927) 200000))⟩,
    ⟨456, true, ((mkRat (79079) 500000))⟩,
    ⟨26, true, ((mkRat (51051) 500000))⟩,
    ⟨126, true, ((mkRat (1699) 10000))⟩,
    ⟨156, true, ((mkRat (11417) 100000))⟩,
    ⟨167, false, ((mkRat (327017) 500000))⟩,
    ⟨256, true, ((mkRat (54221) 500000))⟩,
    ⟨169, true, ((mkRat (149731) 1000000))⟩,
    ⟨259, true, ((mkRat (98747) 500000))⟩,
    ⟨149, true, ((mkRat (100183) 1000000))⟩,
    ⟨129, true, ((mkRat (258339) 1000000))⟩,
    ⟨24, true, ((mkRat (22711) 62500))⟩,
    ⟨27, true, ((mkRat (144051) 500000))⟩,
    ⟨46, false, ((mkRat (2283) 3125))⟩,
    ⟨48, true, ((mkRat (17543) 50000))⟩,
    ⟨49, true, ((mkRat (80791) 250000))⟩,
    ⟨167, true, ((mkRat (177899) 500000))⟩,
    ⟨234, true, ((mkRat (107189) 250000))⟩,
    ⟨257, true, ((mkRat (360707) 1000000))⟩,
    ⟨258, true, ((mkRat (191747) 500000))⟩,
    ⟨347, true, ((mkRat (318489) 1000000))⟩,
    ⟨348, true, ((mkRat (14879) 40000))⟩,
    ⟨468, true, ((mkRat (71191) 200000))⟩,
    ⟨25, true, ((mkRat (33597) 250000))⟩,
    ⟨26, true, ((mkRat (20429) 200000))⟩,
    ⟨256, true, ((mkRat (108879) 1000000))⟩,
    ⟨134, true, ((mkRat (153931) 1000000))⟩,
    ⟨124, true, ((mkRat (128549) 1000000))⟩,
    ⟨147, true, ((mkRat (24317) 250000))⟩,
    ⟨178, true, ((mkRat (111241) 1000000))⟩,
    ⟨245, true, ((mkRat (68669) 500000))⟩,
    ⟨135, true, ((mkRat (165039) 1000000))⟩,
    ⟨157, true, ((mkRat (174023) 1000000))⟩,
    ⟨158, true, ((mkRat (32023) 200000))⟩,
    ⟨246, true, ((mkRat (169201) 1000000))⟩,
    ⟨139, true, ((mkRat (5459) 40000))⟩,
    ⟨56, true, ((mkRat (7879) 50000))⟩,
    ⟨29, true, ((mkRat (224777) 1000000))⟩,
    ⟨69, true, ((mkRat (185429) 1000000))⟩,
    ⟨678, true, ((mkRat (9829) 62500))⟩,
    ⟨679, true, ((mkRat (114487) 1000000))⟩,
    ⟨567, true, ((mkRat (160331) 1000000))⟩,
    ⟨189, true, ((mkRat (119547) 1000000))⟩,
    ⟨389, true, ((mkRat (37403) 250000))⟩,
    ⟨24, false, ((mkRat (947239) 1000000))⟩,
    ⟨24, true, ((mkRat (182363) 500000))⟩,
    ⟨27, true, ((mkRat (57629) 200000))⟩,
    ⟨28, true, ((mkRat (410777) 1000000))⟩,
    ⟨35, true, ((mkRat (17179) 50000))⟩,
    ⟨39, true, ((mkRat (371429) 1000000))⟩,
    ⟨39, false, ((mkRat (357797) 500000))⟩,
    ⟨68, true, ((mkRat (371429) 1000000))⟩,
    ⟨128, true, ((mkRat (235443) 500000))⟩,
    ⟨137, true, ((mkRat (178087) 500000))⟩,
    ⟨168, true, ((mkRat (181139) 500000))⟩,
    ⟨235, true, ((mkRat (294879) 1000000))⟩,
    ⟨257, true, ((mkRat (36221) 100000))⟩,
    ⟨278, true, ((mkRat (10727) 31250))⟩,
    ⟨279, true, ((mkRat (300487) 1000000))⟩,
    ⟨358, true, ((mkRat (416261) 1000000))⟩,
    ⟨359, true, ((mkRat (43623) 250000))⟩,
    ⟨345, true, ((mkRat (33213) 125000))⟩,
    ⟨458, true, ((mkRat (83129) 500000))⟩,
    ⟨459, true, ((mkRat (138309) 1000000))⟩,
    ⟨15, true, ((mkRat (97391) 1000000))⟩,
    ⟨25, true, ((mkRat (67603) 500000))⟩,
    ⟨35, false, ((mkRat (632091) 1000000))⟩,
    ⟨457, false, ((mkRat (604491) 1000000))⟩,
    ⟨16, false, ((mkRat (374603) 500000))⟩,
    ⟨136, true, ((mkRat (126391) 1000000))⟩,
    ⟨346, true, ((mkRat (84133) 500000))⟩,
    ⟨368, true, ((mkRat (163353) 1000000))⟩,
    ⟨469, true, ((mkRat (13353) 100000))⟩,
    ⟨146, true, ((mkRat (58309) 500000))⟩,
    ⟨49, false, ((mkRat (625661) 1000000))⟩,
    ⟨479, true, ((mkRat (12371) 125000))⟩,
    ⟨489, true, ((mkRat (13039) 100000))⟩,
    ⟨379, true, ((mkRat (63433) 500000))⟩,
    ⟨46, true, ((mkRat (21367) 50000))⟩,
    ⟨456, true, ((mkRat (9947) 62500))⟩,
    ⟨26, true, ((mkRat (51127) 500000))⟩,
    ⟨126, true, ((mkRat (170427) 1000000))⟩,
    ⟨156, true, ((mkRat (114673) 1000000))⟩,
    ⟨167, false, ((mkRat (653961) 1000000))⟩,
    ⟨256, true, ((mkRat (109099) 1000000))⟩,
    ⟨169, true, ((mkRat (9411) 62500))⟩,
    ⟨259, true, ((mkRat (99243) 500000))⟩,
    ⟨149, true, ((mkRat (100347) 1000000))⟩,
    ⟨129, true, ((mkRat (4056) 15625))⟩,
    ⟨24, true, ((mkRat (45693) 125000))⟩,
    ⟨27, true, ((mkRat (144127) 500000))⟩,
    ⟨46, false, ((mkRat (729529) 1000000))⟩,
    ⟨48, true, ((mkRat (176129) 500000))⟩,
    ⟨49, true, ((mkRat (324309) 1000000))⟩,
    ⟨167, true, ((mkRat (358063) 1000000))⟩,
    ⟨234, true, ((mkRat (430467) 1000000))⟩,
    ⟨257, true, ((mkRat (36243) 100000))⟩,
    ⟨258, true, ((mkRat (192243) 500000))⟩,
    ⟨347, true, ((mkRat (159417) 500000))⟩,
    ⟨348, true, ((mkRat (186501) 500000))⟩,
    ⟨468, true, ((mkRat (8923) 25000))⟩,
    ⟨25, true, ((mkRat (135489) 1000000))⟩,
    ⟨26, true, ((mkRat (10227) 100000))⟩,
    ⟨256, true, ((mkRat (27319) 250000))⟩,
    ⟨134, true, ((mkRat (77317) 500000))⟩,
    ⟨124, true, ((mkRat (128869) 1000000))⟩,
    ⟨147, true, ((mkRat (48653) 500000))⟩,
    ⟨178, true, ((mkRat (1742) 15625))⟩,
    ⟨245, true, ((mkRat (17197) 125000))⟩,
    ⟨135, true, ((mkRat (16597) 100000))⟩,
    ⟨157, true, ((mkRat (43793) 250000))⟩,
    ⟨158, true, ((mkRat (160813) 1000000))⟩,
    ⟨246, true, ((mkRat (169539) 1000000))⟩,
    ⟨139, true, ((mkRat (136981) 1000000))⟩,
    ⟨56, true, ((mkRat (157947) 1000000))⟩,
    ⟨29, true, ((mkRat (225093) 1000000))⟩,
    ⟨69, true, ((mkRat (185611) 1000000))⟩,
    ⟨678, true, ((mkRat (158343) 1000000))⟩,
    ⟨679, true, ((mkRat (115239) 1000000))⟩,
    ⟨567, true, ((mkRat (10049) 62500))⟩,
    ⟨189, true, ((mkRat (119889) 1000000))⟩,
    ⟨389, true, ((mkRat (149993) 1000000))⟩,
    ⟨24, false, ((mkRat (118191) 125000))⟩,
    ⟨24, true, ((mkRat (73213) 200000))⟩,
    ⟨27, true, ((mkRat (28827) 100000))⟩,
    ⟨28, true, ((mkRat (411093) 1000000))⟩,
    ⟨35, true, ((mkRat (343947) 1000000))⟩,
    ⟨39, true, ((mkRat (371611) 1000000))⟩,
    ⟨39, false, ((mkRat (715213) 1000000))⟩,
    ⟨68, true, ((mkRat (371611) 1000000))⟩,
    ⟨128, true, ((mkRat (472473) 1000000))⟩,
    ⟨137, true, ((mkRat (356847) 1000000))⟩,
    ⟨168, true, ((mkRat (72693) 200000))⟩,
    ⟨235, true, ((mkRat (73819) 250000))⟩,
    ⟨257, true, ((mkRat (18153) 50000))⟩,
    ⟨278, true, ((mkRat (344343) 1000000))⟩,
    ⟨279, true, ((mkRat (301239) 1000000))⟩,
    ⟨358, true, ((mkRat (83497) 200000))⟩,
    ⟨359, true, ((mkRat (174927) 1000000))⟩,
    ⟨345, true, ((mkRat (66779) 250000))⟩,
    ⟨458, true, ((mkRat (166989) 1000000))⟩,
    ⟨459, true, ((mkRat (6947) 50000))⟩,
    ⟨15, true, ((mkRat (3897) 40000))⟩,
    ⟨25, true, ((mkRat (67903) 500000))⟩,
    ⟨35, false, ((mkRat (630679) 1000000))⟩,
    ⟨457, false, ((mkRat (120827) 200000))⟩,
    ⟨16, false, ((mkRat (187047) 250000))⟩,
    ⟨136, true, ((mkRat (126811) 1000000))⟩,
    ⟨346, true, ((mkRat (168851) 1000000))⟩,
    ⟨368, true, ((mkRat (163899) 1000000))⟩,
    ⟨469, true, ((mkRat (133883) 1000000))⟩,
    ⟨146, true, ((mkRat (58451) 500000))⟩,
    ⟨49, false, ((mkRat (39041) 62500))⟩,
    ⟨479, true, ((mkRat (99057) 1000000))⟩,
    ⟨489, true, ((mkRat (32633) 250000))⟩,
    ⟨379, true, ((mkRat (126953) 1000000))⟩,
    ⟨46, true, ((mkRat (428541) 1000000))⟩,
    ⟨456, true, ((mkRat (159621) 1000000))⟩,
    ⟨26, true, ((mkRat (102319) 1000000))⟩,
    ⟨126, true, ((mkRat (170659) 1000000))⟩,
    ⟨156, true, ((mkRat (114943) 1000000))⟩,
    ⟨167, false, ((mkRat (26157) 40000))⟩,
    ⟨256, true, ((mkRat (13671) 125000))⟩,
    ⟨169, true, ((mkRat (30201) 200000))⟩,
    ⟨259, true, ((mkRat (49721) 250000))⟩,
    ⟨149, true, ((mkRat (100431) 1000000))⟩,
    ⟨129, true, ((mkRat (130077) 500000))⟩,
    ⟨24, true, ((mkRat (183191) 500000))⟩,
    ⟨27, true, ((mkRat (288319) 1000000))⟩,
    ⟨46, false, ((mkRat (45559) 62500))⟩,
    ⟨48, true, ((mkRat (352989) 1000000))⟩,
    ⟨49, true, ((mkRat (16247) 50000))⟩,
    ⟨167, true, ((mkRat (89811) 250000))⟩,
    ⟨234, true, ((mkRat (43139) 100000))⟩,
    ⟨257, true, ((mkRat (22697) 62500))⟩,
    ⟨258, true, ((mkRat (96221) 250000))⟩,
    ⟨347, true, ((mkRat (31901) 100000))⟩,
    ⟨348, true, ((mkRat (14941) 40000))⟩,
    ⟨468, true, ((mkRat (71483) 200000))⟩,
    ⟨25, true, ((mkRat (33979) 250000))⟩,
    ⟨26, true, ((mkRat (51163) 500000))⟩,
    ⟨256, true, ((mkRat (342) 3125))⟩,
    ⟨134, true, ((mkRat (155001) 1000000))⟩,
    ⟨124, true, ((mkRat (4031) 31250))⟩,
    ⟨147, true, ((mkRat (2433) 25000))⟩,
    ⟨479, true, ((mkRat (99061) 1000000))⟩,
    ⟨245, true, ((mkRat (137667) 1000000))⟩,
    ⟨135, true, ((mkRat (83241) 500000))⟩,
    ⟨157, true, ((mkRat (87889) 500000))⟩,
    ⟨158, true, ((mkRat (80591) 500000))⟩,
    ⟨246, true, ((mkRat (84859) 500000))⟩,
    ⟨139, true, ((mkRat (4289) 31250))⟩,
    ⟨56, true, ((mkRat (158097) 1000000))⟩,
    ⟨29, true, ((mkRat (45051) 200000))⟩,
    ⟨69, true, ((mkRat (185711) 1000000))⟩,
    ⟨678, true, ((mkRat (39731) 250000))⟩,
    ⟨679, true, ((mkRat (28913) 250000))⟩,
    ⟨567, true, ((mkRat (5031) 31250))⟩,
    ⟨189, true, ((mkRat (60029) 500000))⟩,
    ⟨389, true, ((mkRat (75103) 500000))⟩,
    ⟨24, false, ((mkRat (188921) 200000))⟩,
    ⟨24, true, ((mkRat (366583) 1000000))⟩,
    ⟨27, true, ((mkRat (144163) 500000))⟩,
    ⟨28, true, ((mkRat (82251) 200000))⟩,
    ⟨35, true, ((mkRat (344097) 1000000))⟩,
    ⟨39, true, ((mkRat (371711) 1000000))⟩,
    ⟨39, false, ((mkRat (143) 200))⟩,
    ⟨68, true, ((mkRat (371711) 1000000))⟩,
    ⟨128, true, ((mkRat (118303) 250000))⟩,
    ⟨137, true, ((mkRat (357201) 1000000))⟩,
    ⟨168, true, ((mkRat (364063) 1000000))⟩,
    ⟨235, true, ((mkRat (3693) 12500))⟩,
    ⟨257, true, ((mkRat (45429) 125000))⟩,
    ⟨278, true, ((mkRat (86231) 250000))⟩,
    ⟨279, true, ((mkRat (75413) 250000))⟩,
    ⟨358, true, ((mkRat (418133) 1000000))⟩,
    ⟨467, true, ((mkRat (87149) 250000))⟩,
    ⟨359, true, ((mkRat (35031) 200000))⟩,
    ⟨345, true, ((mkRat (267869) 1000000))⟩,
    ⟨458, true, ((mkRat (41843) 250000))⟩,
    ⟨459, true, ((mkRat (139277) 1000000))⟩,
    ⟨15, true, ((mkRat (97439) 1000000))⟩,
    ⟨25, true, ((mkRat (136041) 1000000))⟩,
    ⟨35, false, ((mkRat (314963) 500000))⟩,
    ⟨457, false, ((mkRat (603989) 1000000))⟩,
    ⟨16, false, ((mkRat (747611) 1000000))⟩,
    ⟨136, true, ((mkRat (63519) 500000))⟩,
    ⟨346, true, ((mkRat (42291) 250000))⟩,
    ⟨368, true, ((mkRat (164191) 1000000))⟩,
    ⟨469, true, ((mkRat (67037) 500000))⟩,
    ⟨146, true, ((mkRat (117051) 1000000))⟩,
    ⟨49, false, ((mkRat (124821) 200000))⟩,
    ⟨479, true, ((mkRat (3097) 31250))⟩,
    ⟨489, true, ((mkRat (32651) 250000))⟩,
    ⟨379, true, ((mkRat (63499) 500000))⟩,
    ⟨46, true, ((mkRat (3433) 8000))⟩,
    ⟨456, true, ((mkRat (39961) 250000))⟩,
    ⟨167, false, ((mkRat (653829) 1000000))⟩,
    ⟨26, true, ((mkRat (102351) 1000000))⟩,
    ⟨126, true, ((mkRat (170767) 1000000))⟩,
    ⟨156, true, ((mkRat (23017) 200000))⟩,
    ⟨256, true, ((mkRat (109481) 1000000))⟩,
    ⟨169, true, ((mkRat (37807) 250000))⟩,
    ⟨259, true, ((mkRat (49761) 250000))⟩,
    ⟨149, true, ((mkRat (25119) 250000))⟩,
    ⟨129, true, ((mkRat (65107) 250000))⟩,
    ⟨24, true, ((mkRat (91677) 250000))⟩,
    ⟨27, true, ((mkRat (288351) 1000000))⟩,
    ⟨46, false, ((mkRat (728631) 1000000))⟩,
    ⟨48, true, ((mkRat (88343) 250000))⟩,
    ⟨49, true, ((mkRat (325277) 1000000))⟩,
    ⟨167, true, ((mkRat (8997) 25000))⟩,
    ⟨234, true, ((mkRat (215941) 500000))⟩,
    ⟨257, true, ((mkRat (363473) 1000000))⟩,
    ⟨258, true, ((mkRat (96261) 250000))⟩,
    ⟨347, true, ((mkRat (159551) 500000))⟩,
    ⟨348, true, ((mkRat (37381) 100000))⟩,
    ⟨468, true, ((mkRat (178839) 500000))⟩,
    ⟨25, true, ((mkRat (34021) 250000))⟩,
    ⟨26, true, ((mkRat (51177) 500000))⟩,
    ⟨256, true, ((mkRat (10951) 100000))⟩,
    ⟨134, true, ((mkRat (155201) 1000000))⟩,
    ⟨124, true, ((mkRat (129041) 1000000))⟩,
    ⟨147, true, ((mkRat (48663) 500000))⟩,
    ⟨479, true, ((mkRat (49553) 500000))⟩,
    ⟨245, true, ((mkRat (17213) 125000))⟩,
    ⟨135, true, ((mkRat (83377) 500000))⟩,
    ⟨157, true, ((mkRat (176097) 1000000))⟩,
    ⟨158, true, ((mkRat (161377) 1000000))⟩,
    ⟨246, true, ((mkRat (21227) 125000))⟩,
    ⟨139, true, ((mkRat (27479) 200000))⟩,
    ⟨56, true, ((mkRat (158163) 1000000))⟩,
    ⟨29, true, ((mkRat (225341) 1000000))⟩,
    ⟨69, true, ((mkRat (92883) 500000))⟩,
    ⟨678, true, ((mkRat (39809) 250000))⟩,
    ⟨679, true, ((mkRat (28969) 250000))⟩,
    ⟨567, true, ((mkRat (161091) 1000000))⟩,
    ⟨189, true, ((mkRat (30037) 250000))⟩,
    ⟨389, true, ((mkRat (150319) 1000000))⟩,
    ⟨24, false, ((mkRat (944113) 1000000))⟩,
    ⟨24, true, ((mkRat (91697) 250000))⟩,
    ⟨27, true, ((mkRat (144177) 500000))⟩,
    ⟨28, true, ((mkRat (411341) 1000000))⟩,
    ⟨35, true, ((mkRat (344163) 1000000))⟩,
    ⟨39, true, ((mkRat (185883) 500000))⟩,
    ⟨39, false, ((mkRat (714887) 1000000))⟩,
    ⟨68, true, ((mkRat (185883) 500000))⟩,
    ⟨128, true, ((mkRat (59197) 125000))⟩,
    ⟨137, true, ((mkRat (357393) 1000000))⟩,
    ⟨168, true, ((mkRat (45547) 125000))⟩,
    ⟨235, true, ((mkRat (29551) 100000))⟩,
    ⟨257, true, ((mkRat (363601) 1000000))⟩,
    ⟨278, true, ((mkRat (86309) 250000))⟩,
    ⟨279, true, ((mkRat (75469) 250000))⟩,
    ⟨358, true, ((mkRat (209237) 500000))⟩,
    ⟨467, true, ((mkRat (5454) 15625))⟩,
    ⟨359, true, ((mkRat (2191) 12500))⟩,
    ⟨345, true, ((mkRat (134139) 500000))⟩,
    ⟨458, true, ((mkRat (167577) 1000000))⟩,
    ⟨459, true, ((mkRat (6973) 50000))⟩,
    ⟨15, true, ((mkRat (48723) 500000))⟩,
    ⟨25, true, ((mkRat (136137) 1000000))⟩,
    ⟨35, false, ((mkRat (629517) 1000000))⟩,
    ⟨457, false, ((mkRat (24157) 40000))⟩,
    ⟨16, false, ((mkRat (373651) 500000))⟩,
    ⟨136, true, ((mkRat (127161) 1000000))⟩,
    ⟨346, true, ((mkRat (84667) 500000))⟩,
    ⟨368, true, ((mkRat (41087) 250000))⟩,
    ⟨469, true, ((mkRat (67089) 500000))⟩,
    ⟨146, true, ((mkRat (29283) 250000))⟩,
    ⟨49, false, ((mkRat (9747) 15625))⟩,
    ⟨479, true, ((mkRat (99129) 1000000))⟩,
    ⟨489, true, ((mkRat (130647) 1000000))⟩,
    ⟨379, true, ((mkRat (127023) 1000000))⟩,
    ⟨167, false, ((mkRat (653723) 1000000))⟩,
    ⟨26, true, ((mkRat (102367) 1000000))⟩,
    ⟨126, true, ((mkRat (8541) 50000))⟩,
    ⟨156, true, ((mkRat (115161) 1000000))⟩,
    ⟨256, true, ((mkRat (109529) 1000000))⟩,
    ⟨169, true, ((mkRat (37837) 250000))⟩,
    ⟨259, true, ((mkRat (199113) 1000000))⟩,
    ⟨149, true, ((mkRat (201) 2000))⟩,
    ⟨129, true, ((mkRat (52113) 200000))⟩,
    ⟨24, true, ((mkRat (366841) 1000000))⟩,
    ⟨27, true, ((mkRat (288367) 1000000))⟩,
    ⟨46, false, ((mkRat (728461) 1000000))⟩,
    ⟨48, true, ((mkRat (353577) 1000000))⟩,
    ⟨49, true, ((mkRat (16273) 50000))⟩,
    ⟨167, true, ((mkRat (11257) 31250))⟩,
    ⟨234, true, ((mkRat (8643) 20000))⟩,
    ⟨257, true, ((mkRat (18181) 50000))⟩,
    ⟨258, true, ((mkRat (385113) 1000000))⟩,
    ⟨347, true, ((mkRat (19947) 62500))⟩,
    ⟨348, true, ((mkRat (186983) 500000))⟩,
    ⟨468, true, ((mkRat (14313) 40000))⟩,
    ⟨25, true, ((mkRat (27231) 200000))⟩,
    ⟨26, true, ((mkRat (102369) 1000000))⟩,
    ⟨256, true, ((mkRat (54771) 500000))⟩,
    ⟨134, true, ((mkRat (38827) 250000))⟩,
    ⟨124, true, ((mkRat (64531) 500000))⟩,
    ⟨147, true, ((mkRat (6083) 62500))⟩,
    ⟨245, true, ((mkRat (3443) 25000))⟩,
    ⟨135, true, ((mkRat (1669) 10000))⟩,
    ⟨157, true, ((mkRat (176267) 1000000))⟩,
    ⟨158, true, ((mkRat (161481) 1000000))⟩,
    ⟨246, true, ((mkRat (169869) 1000000))⟩,
    ⟨139, true, ((mkRat (68737) 500000))⟩,
    ⟨56, true, ((mkRat (158193) 1000000))⟩,
    ⟨29, true, ((mkRat (225387) 1000000))⟩,
    ⟨69, true, ((mkRat (37159) 200000))⟩,
    ⟨678, true, ((mkRat (79703) 500000))⟩,
    ⟨679, true, ((mkRat (57999) 500000))⟩,
    ⟨189, true, ((mkRat (60099) 500000))⟩,
    ⟨389, true, ((mkRat (75191) 500000))⟩,
    ⟨24, false, ((mkRat (188769) 200000))⟩,
    ⟨24, true, ((mkRat (587) 1600))⟩,
    ⟨27, true, ((mkRat (288369) 1000000))⟩,
    ⟨28, true, ((mkRat (411387) 1000000))⟩,
    ⟨35, true, ((mkRat (344193) 1000000))⟩,
    ⟨39, true, ((mkRat (74359) 200000))⟩,
    ⟨39, false, ((mkRat (89353) 125000))⟩,
    ⟨68, true, ((mkRat (74359) 200000))⟩,
    ⟨128, true, ((mkRat (473763) 1000000))⟩,
    ⟨137, true, ((mkRat (357497) 1000000))⟩,
    ⟨168, true, ((mkRat (182273) 500000))⟩,
    ⟨235, true, ((mkRat (147771) 500000))⟩,
    ⟨278, true, ((mkRat (172703) 500000))⟩,
    ⟨279, true, ((mkRat (150999) 500000))⟩,
    ⟨358, true, ((mkRat (209331) 500000))⟩,
    ⟨467, true, ((mkRat (69861) 200000))⟩,
    ⟨359, true, ((mkRat (175347) 1000000))⟩,
    ⟨345, true, ((mkRat (268497) 1000000))⟩,
    ⟨458, true, ((mkRat (167687) 1000000))⟩,
    ⟨459, true, ((mkRat (69779) 500000))⟩,
    ⟨15, true, ((mkRat (97449) 1000000))⟩,
    ⟨25, true, ((mkRat (68089) 500000))⟩,
    ⟨35, false, ((mkRat (314649) 500000))⟩,
    ⟨457, false, ((mkRat (75487) 125000))⟩,
    ⟨136, true, ((mkRat (127227) 1000000))⟩,
    ⟨346, true, ((mkRat (84713) 500000))⟩,
    ⟨368, true, ((mkRat (164433) 1000000))⟩,
    ⟨469, true, ((mkRat (67117) 500000))⟩,
    ⟨146, true, ((mkRat (14647) 125000))⟩,
    ⟨49, false, ((mkRat (311823) 500000))⟩,
    ⟨479, true, ((mkRat (49571) 500000))⟩,
    ⟨489, true, ((mkRat (65337) 500000))⟩,
    ⟨379, true, ((mkRat (31759) 250000))⟩,
    ⟨167, false, ((mkRat (326833) 500000))⟩,
    ⟨26, true, ((mkRat (12797) 125000))⟩,
    ⟨126, true, ((mkRat (170847) 1000000))⟩,
    ⟨156, true, ((mkRat (115201) 1000000))⟩,
    ⟨169, true, ((mkRat (151413) 1000000))⟩,
    ⟨259, true, ((mkRat (39829) 200000))⟩,
    ⟨149, true, ((mkRat (100513) 1000000))⟩,
    ⟨129, true, ((mkRat (52127) 200000))⟩,
    ⟨24, true, ((mkRat (183449) 500000))⟩,
    ⟨27, true, ((mkRat (36047) 125000))⟩,
    ⟨46, false, ((mkRat (728369) 1000000))⟩,
    ⟨48, true, ((mkRat (353687) 1000000))⟩,
    ⟨49, true, ((mkRat (162779) 500000))⟩,
    ⟨234, true, ((mkRat (86459) 200000))⟩,
    ⟨258, true, ((mkRat (77029) 200000))⟩,
    ⟨347, true, ((mkRat (159589) 500000))⟩,
    ⟨348, true, ((mkRat (46757) 125000))⟩,
    ⟨358, true, ((mkRat (418729) 1000000))⟩,
    ⟨468, true, ((mkRat (89477) 250000))⟩,
    ⟨25, true, ((mkRat (68093) 500000))⟩,
    ⟨26, true, ((mkRat (102377) 1000000))⟩,
    ⟨368, true, ((mkRat (164443) 1000000))⟩,
    ⟨134, true, ((mkRat (155367) 1000000))⟩,
    ⟨124, true, ((mkRat (129071) 1000000))⟩,
    ⟨147, true, ((mkRat (9733) 100000))⟩,
    ⟨479, true, ((mkRat (99143) 1000000))⟩,
    ⟨245, true, ((mkRat (137727) 1000000))⟩,
    ⟨135, true, ((mkRat (83489) 500000))⟩,
    ⟨249, true, ((mkRat (184867) 1000000))⟩,
    ⟨158, true, ((mkRat (80769) 500000))⟩,
    ⟨246, true, ((mkRat (84949) 500000))⟩,
    ⟨139, true, ((mkRat (137517) 1000000))⟩,
    ⟨56, true, ((mkRat (2472) 15625))⟩,
    ⟨29, true, ((mkRat (56353) 250000))⟩,
    ⟨69, true, ((mkRat (185811) 1000000))⟩,
    ⟨678, true, ((mkRat (79749) 500000))⟩,
    ⟨679, true, ((mkRat (3627) 31250))⟩,
    ⟨189, true, ((mkRat (120229) 1000000))⟩,
    ⟨389, true, ((mkRat (9401) 62500))⟩,
    ⟨12, true, ((mkRat (65327) 200000))⟩,
    ⟨18, true, ((mkRat (351987) 1000000))⟩,
    ⟨24, false, ((mkRat (9437) 10000))⟩,
    ⟨24, true, ((mkRat (366913) 1000000))⟩,
    ⟨27, true, ((mkRat (288377) 1000000))⟩,
    ⟨28, true, ((mkRat (102853) 250000))⟩,
    ⟨35, true, ((mkRat (21513) 62500))⟩,
    ⟨39, true, ((mkRat (371811) 1000000))⟩,
    ⟨137, true, ((mkRat (357553) 1000000))⟩,
    ⟨238, true, ((mkRat (350443) 1000000))⟩,
    ⟨248, true, ((mkRat (408541) 1000000))⟩,
    ⟨279, true, ((mkRat (18879) 62500))⟩,
    ⟨347, true, ((mkRat (319179) 1000000))⟩,
    ⟨348, true, ((mkRat (37409) 100000))⟩,
    ⟨29, false, ((mkRat (376933) 500000))⟩,
    ⟨49, false, ((mkRat (311779) 500000))⟩,
    ⟨249, false, ((mkRat (117763) 250000))⟩,
    ⟨489, true, ((mkRat (130689) 1000000))⟩,
    ⟨379, true, ((mkRat (127043) 1000000))⟩,
    ⟨16, true, ((mkRat (38409) 100000))⟩,
    ⟨26, true, ((mkRat (102381) 1000000))⟩]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Records_eq : bittt_node_rmpppmmmmpppmmmmpStage0Records = bittt_node_rmpppmmmmpppmmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area0_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area1_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area2_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area3_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area4_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area5_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area6_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area7_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area8_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area9_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area10_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area11_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area12_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area13_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area14_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area15_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area16_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area17_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area18_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area19_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area20_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area21_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area22_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area23_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area24_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area25_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area26_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area27_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area28_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area29_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area30_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area31_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area32_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area33_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area34_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area35_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area36_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area37_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area38_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area39_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area40_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area41_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area42_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area43_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area44_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area45_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area46_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area47_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area48_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area49_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (588,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area50_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (600,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area51_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (612,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area52_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (624,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area53_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (636,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area54_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (648,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area55_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (660,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area56_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (672,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area57_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (684,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area58_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (696,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area59_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (708,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area60_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (720,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area61_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (732,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area62_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (744,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area63_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records (756,6) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Area_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.area.check .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 12), (672, 12), (684, 12), (696, 12), (708, 12), (720, 12), (732, 12), (744, 12), (756, 6)] bittt_node_rmpppmmmmpppmmmmpStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmpStage0Area0_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area1_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area2_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area3_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area4_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area5_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area6_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area7_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area8_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area9_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area10_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area11_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area12_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area13_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area14_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area15_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area16_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area17_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area18_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area19_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area20_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area21_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area22_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area23_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area24_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area25_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area26_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area27_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area28_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area29_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area30_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area31_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area32_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area33_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area34_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area35_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area36_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area37_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area38_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area39_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area40_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area41_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area42_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area43_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area44_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area45_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area46_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area47_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area48_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area49_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area50_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area51_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area52_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area53_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area54_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area55_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area56_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area57_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area58_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area59_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area60_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area61_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area62_checked, bittt_node_rmpppmmmmpppmmmmpStage0Area63_checked]

theorem bittt_node_rmpppmmmmpppmmmmpStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Factors4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Factors5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors (40,1)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Factors_checked : bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmpStage0Factors0_checked, bittt_node_rmpppmmmmpppmmmmpStage0Factors1_checked, bittt_node_rmpppmmmmpppmmmmpStage0Factors2_checked, bittt_node_rmpppmmmmpppmmmmpStage0Factors3_checked, bittt_node_rmpppmmmmpppmmmmpStage0Factors4_checked, bittt_node_rmpppmmmmpppmmmmpStage0Factors5_checked]

def bittt_node_rmpppmmmmpppmmmmpStage0CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (978187) 1000000)), ((mkRat (102853) 250000), (mkRat (795467) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (36483) 125000)), ((mkRat (120629) 1000000), (mkRat (284287) 500000)), ((mkRat (290673) 1000000), (mkRat (758511) 1000000)), ((mkRat (312399) 1000000), (mkRat (907) 1000)), ((mkRat (7703) 62500), (mkRat (622603) 1000000)), ((mkRat (81549) 100000), 1), ((mkRat (25321) 62500), (mkRat (881751) 1000000)), ((mkRat (431651) 1000000), (mkRat (440763) 500000)), ((mkRat (735793) 1000000), 1), ((mkRat (348349) 1000000), (mkRat (220381) 250000)), ((mkRat (158921) 500000), (mkRat (106247) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0CutData1 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (978187) 1000000)), ((mkRat (102853) 250000), (mkRat (795467) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (36483) 125000)), ((mkRat (120629) 1000000), (mkRat (284287) 500000)), ((mkRat (290673) 1000000), (mkRat (758511) 1000000)), ((mkRat (312399) 1000000), (mkRat (907) 1000)), ((mkRat (7703) 62500), (mkRat (622603) 1000000)), ((mkRat (413239) 500000), 1), ((mkRat (227189) 500000), (mkRat (881751) 1000000)), ((mkRat (254633) 500000), (mkRat (440763) 500000)), ((mkRat (735793) 1000000), 1), ((mkRat (348349) 1000000), (mkRat (220381) 250000)), ((mkRat (158921) 500000), (mkRat (106247) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox1 bittt_node_rmpppmmmmpppmmmmpStage0CutData2 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData3 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (973057) 1000000)), ((mkRat (102853) 250000), (mkRat (795467) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (36483) 125000)), ((mkRat (120629) 1000000), (mkRat (462269) 1000000)), ((mkRat (290673) 1000000), (mkRat (141717) 200000)), ((mkRat (312399) 1000000), (mkRat (226211) 250000)), ((mkRat (25741) 200000), (mkRat (622603) 1000000)), ((mkRat (413239) 500000), 1), ((mkRat (227189) 500000), (mkRat (881751) 1000000)), ((mkRat (254633) 500000), (mkRat (440763) 500000)), ((mkRat (735793) 1000000), 1), ((mkRat (348349) 1000000), (mkRat (220381) 250000)), ((mkRat (158921) 500000), (mkRat (106247) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox2 bittt_node_rmpppmmmmpppmmmmpStage0CutData3 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData4 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (973057) 1000000)), ((mkRat (102853) 250000), (mkRat (795467) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (36483) 125000)), ((mkRat (120629) 1000000), (mkRat (462269) 1000000)), ((mkRat (290673) 1000000), (mkRat (141717) 200000)), ((mkRat (15789) 40000), (mkRat (226211) 250000)), ((mkRat (25741) 200000), (mkRat (54491) 100000)), ((mkRat (413239) 500000), 1), ((mkRat (227189) 500000), (mkRat (881751) 1000000)), ((mkRat (254633) 500000), (mkRat (440763) 500000)), ((mkRat (735793) 1000000), 1), ((mkRat (364539) 1000000), (mkRat (838147) 1000000)), ((mkRat (158921) 500000), (mkRat (33353) 40000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox3 bittt_node_rmpppmmmmpppmmmmpStage0CutData4 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData5 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (973057) 1000000)), ((mkRat (102853) 250000), (mkRat (795467) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (36483) 125000)), ((mkRat (120629) 1000000), (mkRat (462269) 1000000)), ((mkRat (355887) 1000000), (mkRat (141717) 200000)), ((mkRat (15789) 40000), (mkRat (226211) 250000)), ((mkRat (131219) 1000000), (mkRat (54491) 100000)), ((mkRat (413239) 500000), 1), ((mkRat (227189) 500000), (mkRat (881751) 1000000)), ((mkRat (254633) 500000), (mkRat (440763) 500000)), ((mkRat (735793) 1000000), 1), ((mkRat (364539) 1000000), (mkRat (788171) 1000000)), ((mkRat (442077) 1000000), (mkRat (33353) 40000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox4 bittt_node_rmpppmmmmpppmmmmpStage0CutData5 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData6 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (973057) 1000000)), ((mkRat (102853) 250000), (mkRat (795467) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (36483) 125000)), ((mkRat (63417) 500000), (mkRat (462269) 1000000)), ((mkRat (355887) 1000000), (mkRat (141717) 200000)), ((mkRat (129313) 250000), (mkRat (887409) 1000000)), ((mkRat (131219) 1000000), (mkRat (54491) 100000)), ((mkRat (413239) 500000), 1), ((mkRat (227189) 500000), (mkRat (881751) 1000000)), ((mkRat (254633) 500000), (mkRat (440763) 500000)), ((mkRat (735793) 1000000), 1), ((mkRat (367587) 1000000), (mkRat (788171) 1000000)), ((mkRat (442077) 1000000), (mkRat (33353) 40000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox5 bittt_node_rmpppmmmmpppmmmmpStage0CutData6 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData7 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (973057) 1000000)), ((mkRat (102853) 250000), (mkRat (795467) 1000000)), ((mkRat (7307) 62500), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (36483) 125000)), ((mkRat (63417) 500000), (mkRat (406503) 1000000)), ((mkRat (355887) 1000000), (mkRat (141717) 200000)), ((mkRat (129313) 250000), (mkRat (887409) 1000000)), ((mkRat (131219) 1000000), (mkRat (54491) 100000)), ((mkRat (413239) 500000), 1), ((mkRat (227189) 500000), (mkRat (881751) 1000000)), ((mkRat (254633) 500000), (mkRat (440763) 500000)), ((mkRat (735793) 1000000), 1), ((mkRat (367587) 1000000), (mkRat (91173) 125000)), ((mkRat (64813) 125000), (mkRat (33353) 40000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox6 bittt_node_rmpppmmmmpppmmmmpStage0CutData7 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData8 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (973057) 1000000)), ((mkRat (102853) 250000), (mkRat (92937) 125000)), ((mkRat (7307) 62500), (mkRat (401053) 1000000)), ((mkRat (3823) 40000), (mkRat (36483) 125000)), ((mkRat (63417) 500000), (mkRat (406503) 1000000)), ((mkRat (355887) 1000000), (mkRat (141717) 200000)), ((mkRat (129313) 250000), (mkRat (887409) 1000000)), ((mkRat (131219) 1000000), (mkRat (54491) 100000)), ((mkRat (413461) 500000), 1), ((mkRat (227189) 500000), (mkRat (881751) 1000000)), ((mkRat (254633) 500000), (mkRat (439203) 500000)), ((mkRat (753539) 1000000), 1), ((mkRat (367587) 1000000), (mkRat (91173) 125000)), ((mkRat (64813) 125000), (mkRat (33353) 40000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox7 bittt_node_rmpppmmmmpppmmmmpStage0CutData8 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData9 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (964083) 1000000)), ((mkRat (102853) 250000), (mkRat (92937) 125000)), ((mkRat (7307) 62500), (mkRat (401053) 1000000)), ((mkRat (3823) 40000), (mkRat (36483) 125000)), ((mkRat (63417) 500000), (mkRat (406503) 1000000)), ((mkRat (355887) 1000000), (mkRat (141717) 200000)), ((mkRat (129313) 250000), (mkRat (887409) 1000000)), ((mkRat (131219) 1000000), (mkRat (54491) 100000)), ((mkRat (413461) 500000), 1), ((mkRat (94893) 200000), (mkRat (881201) 1000000)), ((mkRat (51919) 100000), (mkRat (439203) 500000)), ((mkRat (753539) 1000000), 1), ((mkRat (367587) 1000000), (mkRat (91173) 125000)), ((mkRat (64813) 125000), (mkRat (33353) 40000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox8 bittt_node_rmpppmmmmpppmmmmpStage0CutData9 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData10 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (964083) 1000000)), ((mkRat (102853) 250000), (mkRat (92937) 125000)), ((mkRat (7307) 62500), (mkRat (401053) 1000000)), ((mkRat (3823) 40000), (mkRat (36483) 125000)), ((mkRat (63417) 500000), (mkRat (372573) 1000000)), ((mkRat (355887) 1000000), (mkRat (134907) 200000)), ((mkRat (129313) 250000), (mkRat (887409) 1000000)), ((mkRat (68851) 500000), (mkRat (542803) 1000000)), ((mkRat (413461) 500000), 1), ((mkRat (94893) 200000), (mkRat (881201) 1000000)), ((mkRat (51919) 100000), (mkRat (439203) 500000)), ((mkRat (753539) 1000000), 1), ((mkRat (367587) 1000000), (mkRat (91173) 125000)), ((mkRat (64813) 125000), (mkRat (26033) 31250))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox9 bittt_node_rmpppmmmmpppmmmmpStage0CutData10 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData11 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (964083) 1000000)), ((mkRat (102853) 250000), (mkRat (92937) 125000)), ((mkRat (7307) 62500), (mkRat (401053) 1000000)), ((mkRat (3823) 40000), (mkRat (36483) 125000)), ((mkRat (63657) 500000), (mkRat (372573) 1000000)), ((mkRat (89759) 250000), (mkRat (134907) 200000)), ((mkRat (129313) 250000), (mkRat (887409) 1000000)), ((mkRat (2398) 15625), (mkRat (463249) 1000000)), ((mkRat (413461) 500000), 1), ((mkRat (94893) 200000), (mkRat (881201) 1000000)), ((mkRat (51919) 100000), (mkRat (439203) 500000)), ((mkRat (753539) 1000000), 1), ((mkRat (46483) 125000), (mkRat (91173) 125000)), ((mkRat (64813) 125000), (mkRat (26033) 31250))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox10 bittt_node_rmpppmmmmpppmmmmpStage0CutData11 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData12 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (964083) 1000000)), ((mkRat (102853) 250000), (mkRat (92937) 125000)), ((mkRat (7307) 62500), (mkRat (5009) 12500)), ((mkRat (3823) 40000), (mkRat (36483) 125000)), ((mkRat (63657) 500000), (mkRat (372573) 1000000)), ((mkRat (89759) 250000), (mkRat (134907) 200000)), ((mkRat (65119) 125000), (mkRat (797927) 1000000)), ((mkRat (2398) 15625), (mkRat (463249) 1000000)), ((mkRat (413461) 500000), 1), ((mkRat (94893) 200000), (mkRat (881201) 1000000)), ((mkRat (51919) 100000), (mkRat (439203) 500000)), ((mkRat (753539) 1000000), 1), ((mkRat (187557) 500000), (mkRat (35923) 50000)), ((mkRat (64813) 125000), (mkRat (26033) 31250))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox11 bittt_node_rmpppmmmmpppmmmmpStage0CutData12 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData13 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (964083) 1000000)), ((mkRat (102853) 250000), (mkRat (92937) 125000)), ((mkRat (31271) 250000), (mkRat (5009) 12500)), ((mkRat (6029) 62500), (mkRat (36483) 125000)), ((mkRat (63657) 500000), (mkRat (372573) 1000000)), ((mkRat (89759) 250000), (mkRat (134907) 200000)), ((mkRat (65119) 125000), (mkRat (797927) 1000000)), ((mkRat (2398) 15625), (mkRat (463249) 1000000)), ((mkRat (413461) 500000), 1), ((mkRat (94893) 200000), (mkRat (220297) 250000)), ((mkRat (51919) 100000), (mkRat (878319) 1000000)), ((mkRat (379471) 500000), 1), ((mkRat (187557) 500000), (mkRat (35923) 50000)), ((mkRat (64813) 125000), (mkRat (26033) 31250))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox12 bittt_node_rmpppmmmmpppmmmmpStage0CutData13 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData14 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (964083) 1000000)), ((mkRat (102853) 250000), (mkRat (73673) 100000)), ((mkRat (31271) 250000), (mkRat (5009) 12500)), ((mkRat (6029) 62500), (mkRat (72947) 250000)), ((mkRat (63657) 500000), (mkRat (372573) 1000000)), ((mkRat (89759) 250000), (mkRat (134907) 200000)), ((mkRat (65119) 125000), (mkRat (797927) 1000000)), ((mkRat (2398) 15625), (mkRat (463249) 1000000)), ((mkRat (827883) 1000000), 1), ((mkRat (478339) 1000000), (mkRat (220297) 250000)), ((mkRat (51919) 100000), (mkRat (438501) 500000)), ((mkRat (379471) 500000), 1), ((mkRat (187557) 500000), (mkRat (35923) 50000)), ((mkRat (64813) 125000), (mkRat (26033) 31250))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox13 bittt_node_rmpppmmmmpppmmmmpStage0CutData14 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData15 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (240319) 250000)), ((mkRat (102853) 250000), (mkRat (73673) 100000)), ((mkRat (31271) 250000), (mkRat (5009) 12500)), ((mkRat (6029) 62500), (mkRat (72947) 250000)), ((mkRat (63657) 500000), (mkRat (22801) 62500)), ((mkRat (89759) 250000), (mkRat (134907) 200000)), ((mkRat (65119) 125000), (mkRat (797927) 1000000)), ((mkRat (2398) 15625), (mkRat (463249) 1000000)), ((mkRat (827883) 1000000), 1), ((mkRat (482637) 1000000), (mkRat (220213) 250000)), ((mkRat (131009) 250000), (mkRat (438501) 500000)), ((mkRat (379471) 500000), 1), ((mkRat (187557) 500000), (mkRat (35923) 50000)), ((mkRat (64813) 125000), (mkRat (26033) 31250))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox14 bittt_node_rmpppmmmmpppmmmmpStage0CutData15 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData16 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (240319) 250000)), ((mkRat (102853) 250000), (mkRat (73673) 100000)), ((mkRat (31271) 250000), (mkRat (5009) 12500)), ((mkRat (6029) 62500), (mkRat (72947) 250000)), ((mkRat (63657) 500000), (mkRat (22801) 62500)), ((mkRat (90033) 250000), (mkRat (26757) 40000)), ((mkRat (65119) 125000), (mkRat (797927) 1000000)), ((mkRat (2398) 15625), (mkRat (456583) 1000000)), ((mkRat (827883) 1000000), 1), ((mkRat (482637) 1000000), (mkRat (220213) 250000)), ((mkRat (131009) 250000), (mkRat (438501) 500000)), ((mkRat (379471) 500000), 1), ((mkRat (37567) 100000), (mkRat (35923) 50000)), ((mkRat (64813) 125000), (mkRat (416283) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut16_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox15 bittt_node_rmpppmmmmpppmmmmpStage0CutData16 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox16 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData17 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox17 : Box := [((mkRat (347) 500), (mkRat (240319) 250000)), ((mkRat (102853) 250000), (mkRat (73673) 100000)), ((mkRat (31271) 250000), (mkRat (400131) 1000000)), ((mkRat (6029) 62500), (mkRat (72947) 250000)), ((mkRat (127739) 1000000), (mkRat (22801) 62500)), ((mkRat (90033) 250000), (mkRat (26757) 40000)), ((mkRat (32639) 62500), (mkRat (793097) 1000000)), ((mkRat (79081) 500000), (mkRat (456583) 1000000)), ((mkRat (827883) 1000000), 1), ((mkRat (482637) 1000000), (mkRat (220213) 250000)), ((mkRat (131009) 250000), (mkRat (438501) 500000)), ((mkRat (379471) 500000), 1), ((mkRat (37567) 100000), (mkRat (35923) 50000)), ((mkRat (64813) 125000), (mkRat (416283) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut17_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox16 bittt_node_rmpppmmmmpppmmmmpStage0CutData17 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox17 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage0CutData18 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates.drop 85).take 2
def bittt_node_rmpppmmmmpppmmmmpStage0CutBox18 : Box := [((mkRat (347) 500), (mkRat (240319) 250000)), ((mkRat (102853) 250000), (mkRat (73673) 100000)), ((mkRat (31271) 250000), (mkRat (400131) 1000000)), ((mkRat (6029) 62500), (mkRat (72947) 250000)), ((mkRat (127739) 1000000), (mkRat (22801) 62500)), ((mkRat (90033) 250000), (mkRat (26757) 40000)), ((mkRat (32639) 62500), (mkRat (793097) 1000000)), ((mkRat (79081) 500000), (mkRat (456583) 1000000)), ((mkRat (827883) 1000000), 1), ((mkRat (482637) 1000000), (mkRat (220213) 250000)), ((mkRat (131009) 250000), (mkRat (876947) 1000000)), ((mkRat (379471) 500000), 1), ((mkRat (37567) 100000), (mkRat (178481) 250000)), ((mkRat (64813) 125000), (mkRat (416283) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage0Cut18_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0CutBox17 bittt_node_rmpppmmmmpppmmmmpStage0CutData18 = some bittt_node_rmpppmmmmpppmmmmpStage0CutBox18 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates = some bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmmmpStage0CutData1 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData2 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData3 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData4 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData5 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData6 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData7 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData8 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData9 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData10 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData11 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData12 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData13 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData14 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData15 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData16 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData17 ++ (bittt_node_rmpppmmmmpppmmmmpStage0CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmmmpStage0CutBox18 = bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0Input updates = some bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut15_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut16_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage0Cut17_checked (bittt_node_rmpppmmmmpppmmmmpStage0Cut18_checked)))))))))))))))))))

theorem bittt_node_rmpppmmmmpppmmmmpStage0Coordinate_checked :
    bittt_node_rmpppmmmmpppmmmmpStage0.coordinate.check .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input bittt_node_rmpppmmmmpppmmmmpStage0Facts6 bittt_node_rmpppmmmmpppmmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmmmpStage0Factors_checked bittt_node_rmpppmmmmpppmmmmpStage0Cuts_checked

theorem bittt_node_rmpppmmmmpppmmmmpStage0_checked : bittt_node_rmpppmmmmpppmmmmpStage0.check .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmmmpStage0Signs_checked bittt_node_rmpppmmmmpppmmmmpStage0Area_checked (bittt_node_rmpppmmmmpppmmmmpStage0Records_eq ▸ bittt_node_rmpppmmmmpppmmmmpStage0Coordinate_checked)

def bittt_node_rmpppmmmmpppmmmmpStage1Input : Box := [((mkRat (347) 500), (mkRat (240319) 250000)), ((mkRat (102853) 250000), (mkRat (73673) 100000)), ((mkRat (31271) 250000), (mkRat (400131) 1000000)), ((mkRat (6029) 62500), (mkRat (72947) 250000)), ((mkRat (127739) 1000000), (mkRat (22801) 62500)), ((mkRat (90033) 250000), (mkRat (26757) 40000)), ((mkRat (32639) 62500), (mkRat (793097) 1000000)), ((mkRat (79081) 500000), (mkRat (456583) 1000000)), ((mkRat (827883) 1000000), 1), ((mkRat (482637) 1000000), (mkRat (220213) 250000)), ((mkRat (131009) 250000), (mkRat (876947) 1000000)), ((mkRat (379471) 500000), 1), ((mkRat (37567) 100000), (mkRat (178481) 250000)), ((mkRat (64813) 125000), (mkRat (416283) 500000))]

def bittt_node_rmpppmmmmpppmmmmpStage1Facts0 : List SFact := (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))

def bittt_node_rmpppmmmmpppmmmmpStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmmpStage1Facts1 : List SFact := bittt_node_rmpppmmmmpppmmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpStage1Facts0
theorem bittt_node_rmpppmmmmpppmmmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts0 bittt_node_rmpppmmmmpppmmmmpStage1SignData1 = some bittt_node_rmpppmmmmpppmmmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmmpStage1Facts2 : List SFact := bittt_node_rmpppmmmmpppmmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpStage1Facts1
theorem bittt_node_rmpppmmmmpppmmmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts1 bittt_node_rmpppmmmmpppmmmmpStage1SignData2 = some bittt_node_rmpppmmmmpppmmmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmmpStage1Facts3 : List SFact := bittt_node_rmpppmmmmpppmmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpStage1Facts2
theorem bittt_node_rmpppmmmmpppmmmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts2 bittt_node_rmpppmmmmpppmmmmpStage1SignData3 = some bittt_node_rmpppmmmmpppmmmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmmpStage1Facts4 : List SFact := bittt_node_rmpppmmmmpppmmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpStage1Facts3
theorem bittt_node_rmpppmmmmpppmmmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts3 bittt_node_rmpppmmmmpppmmmmpStage1SignData4 = some bittt_node_rmpppmmmmpppmmmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpStage1.signs.drop 32).take 8
def bittt_node_rmpppmmmmpppmmmmpStage1Facts5 : List SFact := bittt_node_rmpppmmmmpppmmmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpStage1Facts4
theorem bittt_node_rmpppmmmmpppmmmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts4 bittt_node_rmpppmmmmpppmmmmpStage1SignData5 = some bittt_node_rmpppmmmmpppmmmmpStage1Facts5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1SignData6 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpStage1.signs.drop 40).take 1
def bittt_node_rmpppmmmmpppmmmmpStage1Facts6 : List SFact := bittt_node_rmpppmmmmpppmmmmpStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpStage1Facts5
theorem bittt_node_rmpppmmmmpppmmmmpStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts5 bittt_node_rmpppmmmmpppmmmmpStage1SignData6 = some bittt_node_rmpppmmmmpppmmmmpStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts0 bittt_node_rmpppmmmmpppmmmmpStage1.signs = some bittt_node_rmpppmmmmpppmmmmpStage1Facts6 := by
  let chunks := bittt_node_rmpppmmmmpppmmmmpStage1SignData1 ++ (bittt_node_rmpppmmmmpppmmmmpStage1SignData2 ++ (bittt_node_rmpppmmmmpppmmmmpStage1SignData3 ++ (bittt_node_rmpppmmmmpppmmmmpStage1SignData4 ++ (bittt_node_rmpppmmmmpppmmmmpStage1SignData5 ++ (bittt_node_rmpppmmmmpppmmmmpStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts0 steps = some bittt_node_rmpppmmmmpppmmmmpStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmmpStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmpStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmpStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmpStage1Signs4_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmpStage1Signs5_checked (bittt_node_rmpppmmmmpppmmmmpStage1Signs6_checked))))))

theorem bittt_node_rmpppmmmmpppmmmmpStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Seeds9_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Seeds10_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.area.seeds (80,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Seeds11_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.area.seeds (88,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Seeds12_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.area.seeds (96,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Seeds_checked : bittt_node_rmpppmmmmpppmmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 8), (88, 8), (96, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmpStage1Seeds0_checked, bittt_node_rmpppmmmmpppmmmmpStage1Seeds1_checked, bittt_node_rmpppmmmmpppmmmmpStage1Seeds2_checked, bittt_node_rmpppmmmmpppmmmmpStage1Seeds3_checked, bittt_node_rmpppmmmmpppmmmmpStage1Seeds4_checked, bittt_node_rmpppmmmmpppmmmmpStage1Seeds5_checked, bittt_node_rmpppmmmmpppmmmmpStage1Seeds6_checked, bittt_node_rmpppmmmmpppmmmmpStage1Seeds7_checked, bittt_node_rmpppmmmmpppmmmmpStage1Seeds8_checked, bittt_node_rmpppmmmmpppmmmmpStage1Seeds9_checked, bittt_node_rmpppmmmmpppmmmmpStage1Seeds10_checked, bittt_node_rmpppmmmmpppmmmmpStage1Seeds11_checked, bittt_node_rmpppmmmmpppmmmmpStage1Seeds12_checked]

def bittt_node_rmpppmmmmpppmmmmpStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (102853) 250000))⟩,
    ⟨25, true, ((mkRat (9260164149) 62500000000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨29, true, ((mkRat (6666211489) 31250000000))⟩,
    ⟨34, true, ((mkRat (220811643943) 250000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨128, true, ((mkRat (88669425529) 250000000000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨257, true, ((mkRat (279) 1000))⟩,
    ⟨258, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨279, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (279) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (17705021687) 25000000000))⟩,
    ⟨13, false, ((mkRat (240319) 250000))⟩,
    ⟨15, false, ((mkRat (5479513519) 15625000000))⟩,
    ⟨17, false, ((mkRat (240319) 250000))⟩,
    ⟨18, false, ((mkRat (210747026093) 250000000000))⟩,
    ⟨23, false, ((mkRat (29478851163) 100000000000))⟩,
    ⟨24, false, ((mkRat (73673) 100000))⟩,
    ⟨27, false, ((mkRat (16223752349) 25000000000))⟩,
    ⟨28, false, ((mkRat (73673) 100000))⟩,
    ⟨34, false, ((mkRat (15436467141) 15625000000))⟩,
    ⟨35, false, ((mkRat (163236723731) 250000000000))⟩,
    ⟨38, false, ((mkRat (58403217561) 62500000000))⟩,
    ⟨46, false, ((mkRat (24307501901) 31250000000))⟩,
    ⟨47, false, ((mkRat (59590181527) 62500000000))⟩,
    ⟨48, false, ((mkRat (25116763091) 31250000000))⟩,
    ⟨49, false, ((mkRat (5186773673) 7812500000))⟩,
    ⟨78, false, ((mkRat (186770209267) 250000000000))⟩,
    ⟨123, false, ((mkRat (36520710663) 50000000000))⟩,
    ⟨127, false, ((mkRat (29005893791) 31250000000))⟩,
    ⟨128, false, ((mkRat (217879309223) 250000000000))⟩,
    ⟨137, false, ((mkRat (94471) 125000))⟩,
    ⟨157, false, ((mkRat (73858839833) 125000000000))⟩,
    ⟨178, false, ((mkRat (491354148761) 1000000000000))⟩,
    ⟨234, false, ((mkRat (178652114547) 250000000000))⟩,
    ⟨235, false, ((mkRat (507227589063) 1000000000000))⟩,
    ⟨238, false, ((mkRat (8976570931) 15625000000))⟩,
    ⟨239, false, ((mkRat (50433983901) 100000000000))⟩,
    ⟨247, false, ((mkRat (54125660981) 62500000000))⟩,
    ⟨248, false, ((mkRat (780483) 1000000))⟩,
    ⟨257, false, ((mkRat (356269412541) 500000000000))⟩,
    ⟨278, false, ((mkRat (33389468157) 62500000000))⟩,
    ⟨347, false, ((mkRat (5334871841) 7812500000))⟩,
    ⟨348, false, ((mkRat (170714266107) 250000000000))⟩,
    ⟨358, false, ((mkRat (183557935883) 250000000000))⟩,
    ⟨457, false, ((mkRat (143604354887) 250000000000))⟩,
    ⟨478, false, ((mkRat (403793026329) 1000000000000))⟩,
    ⟨28, true, ((mkRat (199659) 500000))⟩,
    ⟨29, false, ((mkRat (55073) 100000))⟩,
    ⟨39, false, ((mkRat (187113) 250000))⟩,
    ⟨249, false, ((mkRat (494011) 1000000))⟩,
    ⟨678, false, ((mkRat (43529) 125000))⟩,
    ⟨135, true, ((mkRat (127773) 1000000))⟩,
    ⟨134, true, ((mkRat (107343) 1000000))⟩,
    ⟨124, true, ((mkRat (123869) 1000000))⟩,
    ⟨26, true, ((mkRat (59041) 500000))⟩,
    ⟨123, true, ((mkRat (283879) 1000000))⟩,
    ⟨245, true, ((mkRat (6673) 62500))⟩,
    ⟨126, true, ((mkRat (36511) 200000))⟩,
    ⟨257, true, ((mkRat (17803) 62500))⟩,
    ⟨246, true, ((mkRat (169381) 1000000))⟩,
    ⟨345, true, ((mkRat (37139) 250000))⟩,
    ⟨234, true, ((mkRat (340803) 1000000))⟩,
    ⟨39, true, ((mkRat (356943) 1000000))⟩,
    ⟨346, true, ((mkRat (1837) 12500))⟩,
    ⟨368, true, ((mkRat (27717) 200000))⟩,
    ⟨134, true, ((mkRat (8547) 62500))⟩,
    ⟨124, true, ((mkRat (64823) 500000))⟩,
    ⟨147, true, ((mkRat (98143) 1000000))⟩,
    ⟨256, true, ((mkRat (99347) 1000000))⟩,
    ⟨178, true, ((mkRat (53073) 500000))⟩,
    ⟨479, true, ((mkRat (19807) 200000))⟩,
    ⟨379, true, ((mkRat (54227) 500000))⟩,
    ⟨135, true, ((mkRat (182549) 1000000))⟩,
    ⟨157, true, ((mkRat (211169) 1000000))⟩,
    ⟨158, true, ((mkRat (143147) 1000000))⟩,
    ⟨249, true, ((mkRat (81783) 500000))⟩,
    ⟨245, true, ((mkRat (1669) 12500))⟩,
    ⟨259, true, ((mkRat (7049) 50000))⟩,
    ⟨139, true, ((mkRat (32143) 250000))⟩,
    ⟨56, true, ((mkRat (15497) 100000))⟩,
    ⟨29, true, ((mkRat (22109) 100000))⟩,
    ⟨129, true, ((mkRat (49201) 250000))⟩,
    ⟨678, true, ((mkRat (25999) 200000))⟩,
    ⟨679, true, ((mkRat (105789) 1000000))⟩,
    ⟨136, true, ((mkRat (3257) 25000))⟩,
    ⟨458, true, ((mkRat (106967) 1000000))⟩,
    ⟨456, true, ((mkRat (58247) 500000))⟩,
    ⟨567, true, ((mkRat (72133) 500000))⟩,
    ⟨69, true, ((mkRat (180591) 1000000))⟩,
    ⟨389, true, ((mkRat (33573) 250000))⟩,
    ⟨27, true, ((mkRat (152041) 500000))⟩,
    ⟨28, true, ((mkRat (40709) 100000))⟩,
    ⟨35, true, ((mkRat (34097) 100000))⟩,
    ⟨39, true, ((mkRat (366591) 1000000))⟩,
    ⟨48, true, ((mkRat (292967) 1000000))⟩,
    ⟨68, true, ((mkRat (366591) 1000000))⟩,
    ⟨123, true, ((mkRat (81167) 200000))⟩,
    ⟨128, true, ((mkRat (95701) 250000))⟩,
    ⟨234, true, ((mkRat (409341) 1000000))⟩,
    ⟨235, true, ((mkRat (285347) 1000000))⟩,
    ⟨238, true, ((mkRat (64917) 200000))⟩,
    ⟨248, true, ((mkRat (174783) 500000))⟩,
    ⟨258, true, ((mkRat (16349) 50000))⟩,
    ⟨278, true, ((mkRat (63199) 200000))⟩,
    ⟨279, true, ((mkRat (291789) 1000000))⟩,
    ⟨347, true, ((mkRat (300489) 1000000))⟩,
    ⟨348, true, ((mkRat (80073) 250000))⟩,
    ⟨129, true, ((mkRat (102879) 500000))⟩,
    ⟨345, true, ((mkRat (16911) 62500))⟩,
    ⟨359, true, ((mkRat (89791) 500000))⟩,
    ⟨458, true, ((mkRat (152963) 1000000))⟩,
    ⟨459, true, ((mkRat (128321) 1000000))⟩,
    ⟨358, true, ((mkRat (194281) 500000))⟩,
    ⟨68, false, ((mkRat (127707) 200000))⟩,
    ⟨239, false, ((mkRat (466671) 1000000))⟩,
    ⟨15, true, ((mkRat (97427) 1000000))⟩,
    ⟨35, false, ((mkRat (312179) 500000))⟩,
    ⟨136, true, ((mkRat (32641) 250000))⟩,
    ⟨346, true, ((mkRat (34373) 200000))⟩,
    ⟨368, true, ((mkRat (129) 800))⟩,
    ⟨469, true, ((mkRat (62983) 500000))⟩,
    ⟨257, true, ((mkRat (350577) 1000000))⟩,
    ⟨379, true, ((mkRat (12009) 100000))⟩,
    ⟨49, false, ((mkRat (301383) 500000))⟩,
    ⟨479, true, ((mkRat (25097) 250000))⟩,
    ⟨489, true, ((mkRat (120969) 1000000))⟩,
    ⟨678, true, ((mkRat (14663) 100000))⟩,
    ⟨456, true, ((mkRat (79427) 500000))⟩,
    ⟨26, true, ((mkRat (61901) 500000))⟩,
    ⟨126, true, ((mkRat (46863) 250000))⟩,
    ⟨156, true, ((mkRat (1223) 10000))⟩,
    ⟨167, false, ((mkRat (586549) 1000000))⟩,
    ⟨168, false, ((mkRat (653623) 1000000))⟩,
    ⟨246, true, ((mkRat (36333) 200000))⟩,
    ⟨256, true, ((mkRat (2359) 20000))⟩,
    ⟨346, false, ((mkRat (178871) 500000))⟩,
    ⟨467, false, ((mkRat (137077) 250000))⟩,
    ⟨468, false, ((mkRat (579041) 1000000))⟩,
    ⟨259, true, ((mkRat (46691) 250000))⟩,
    ⟨149, true, ((mkRat (98541) 1000000))⟩,
    ⟨129, true, ((mkRat (269881) 1000000))⟩,
    ⟨159, true, ((mkRat (15689) 125000))⟩,
    ⟨249, true, ((mkRat (192697) 1000000))⟩,
    ⟨29, true, ((mkRat (115811) 500000))⟩,
    ⟨379, true, ((mkRat (31581) 250000))⟩,
    ⟨19, true, ((mkRat (315939) 1000000))⟩,
    ⟨27, true, ((mkRat (154901) 500000))⟩,
    ⟨28, true, ((mkRat (208811) 500000))⟩,
    ⟨46, false, ((mkRat (723069) 1000000))⟩,
    ⟨48, true, ((mkRat (338963) 1000000))⟩,
    ⟨49, true, ((mkRat (314321) 1000000))⟩,
    ⟨123, true, ((mkRat (51377) 125000))⟩,
    ⟨137, true, ((mkRat (43487) 125000))⟩,
    ⟨234, true, ((mkRat (44653) 100000))⟩,
    ⟨235, true, ((mkRat (6079) 20000))⟩,
    ⟨238, true, ((mkRat (1389) 4000))⟩,
    ⟨248, true, ((mkRat (203333) 500000))⟩,
    ⟨257, true, ((mkRat (22201) 62500))⟩,
    ⟨258, true, ((mkRat (93191) 250000))⟩,
    ⟨278, true, ((mkRat (33263) 100000))⟩,
    ⟨347, true, ((mkRat (9991) 31250))⟩,
    ⟨348, true, ((mkRat (348261) 1000000))⟩,
    ⟨358, true, ((mkRat (203437) 500000))⟩,
    ⟨468, true, ((mkRat (67987) 200000))⟩,
    ⟨26, true, ((mkRat (126631) 1000000))⟩,
    ⟨246, true, ((mkRat (38321) 200000))⟩,
    ⟨256, true, ((mkRat (15841) 125000))⟩,
    ⟨357, true, ((mkRat (46689) 250000))⟩,
    ⟨134, true, ((mkRat (158743) 1000000))⟩,
    ⟨124, true, ((mkRat (135173) 1000000))⟩,
    ⟨147, true, ((mkRat (98801) 1000000))⟩,
    ⟨178, true, ((mkRat (28119) 250000))⟩,
    ⟨479, true, ((mkRat (50297) 500000))⟩,
    ⟨245, true, ((mkRat (71197) 500000))⟩,
    ⟨135, true, ((mkRat (201747) 1000000))⟩,
    ⟨157, true, ((mkRat (55013) 250000))⟩,
    ⟨158, true, ((mkRat (84447) 500000))⟩,
    ⟨249, true, ((mkRat (195087) 1000000))⟩,
    ⟨139, true, ((mkRat (34649) 250000))⟩,
    ⟨56, true, ((mkRat (183143) 1000000))⟩,
    ⟨379, true, ((mkRat (31769) 250000))⟩,
    ⟨29, true, ((mkRat (118991) 500000))⟩,
    ⟨69, true, ((mkRat (1549) 8000))⟩,
    ⟨679, true, ((mkRat (61943) 500000))⟩,
    ⟨678, true, ((mkRat (169829) 1000000))⟩,
    ⟨25, true, ((mkRat (84073) 500000))⟩,
    ⟨567, true, ((mkRat (8473) 50000))⟩,
    ⟨189, true, ((mkRat (56281) 500000))⟩,
    ⟨389, true, ((mkRat (30253) 200000))⟩,
    ⟨27, true, ((mkRat (312631) 1000000))⟩,
    ⟨28, true, ((mkRat (211991) 500000))⟩,
    ⟨35, true, ((mkRat (369143) 1000000))⟩,
    ⟨39, true, ((mkRat (3037) 8000))⟩,
    ⟨128, true, ((mkRat (475443) 1000000))⟩,
    ⟨137, true, ((mkRat (22417) 62500))⟩,
    ⟨234, true, ((mkRat (45647) 100000))⟩,
    ⟨235, true, ((mkRat (39091) 125000))⟩,
    ⟨248, true, ((mkRat (12783) 31250))⟩,
    ⟨257, true, ((mkRat (97297) 250000))⟩,
    ⟨278, true, ((mkRat (355829) 1000000))⟩,
    ⟨279, true, ((mkRat (154943) 500000))⟩,
    ⟨347, true, ((mkRat (32067) 100000))⟩,
    ⟨348, true, ((mkRat (182617) 500000))⟩,
    ⟨358, true, ((mkRat (423847) 1000000))⟩,
    ⟨345, true, ((mkRat (147421) 500000))⟩,
    ⟨359, true, ((mkRat (94781) 500000))⟩,
    ⟨458, true, ((mkRat (43053) 250000))⟩,
    ⟨459, true, ((mkRat (141577) 1000000))⟩,
    ⟨35, false, ((mkRat (150023) 250000))⟩,
    ⟨157, false, ((mkRat (545831) 1000000))⟩,
    ⟨345, false, ((mkRat (525791) 1000000))⟩,
    ⟨457, false, ((mkRat (571717) 1000000))⟩,
    ⟨136, true, ((mkRat (138819) 1000000))⟩,
    ⟨169, true, ((mkRat (19877) 125000))⟩,
    ⟨346, true, ((mkRat (7303) 40000))⟩,
    ⟨368, true, ((mkRat (173239) 1000000))⟩,
    ⟨469, true, ((mkRat (134827) 1000000))⟩,
    ⟨49, false, ((mkRat (582363) 1000000))⟩,
    ⟨479, true, ((mkRat (102521) 1000000))⟩,
    ⟨489, true, ((mkRat (16519) 125000))⟩,
    ⟨379, true, ((mkRat (327) 2500))⟩,
    ⟨456, true, ((mkRat (172283) 1000000))⟩,
    ⟨26, true, ((mkRat (12823) 100000))⟩,
    ⟨126, true, ((mkRat (101789) 500000))⟩,
    ⟨156, true, ((mkRat (128329) 1000000))⟩,
    ⟨167, false, ((mkRat (73181) 125000))⟩,
    ⟨246, true, ((mkRat (96011) 500000))⟩,
    ⟨256, true, ((mkRat (66321) 500000))⟩,
    ⟨346, false, ((mkRat (69281) 200000))⟩,
    ⟨259, true, ((mkRat (206733) 1000000))⟩,
    ⟨149, true, ((mkRat (101327) 1000000))⟩,
    ⟨129, true, ((mkRat (4459) 15625))⟩,
    ⟨159, true, ((mkRat (130847) 1000000))⟩,
    ⟨249, true, ((mkRat (41311) 200000))⟩,
    ⟨29, true, ((mkRat (15161) 62500))⟩,
    ⟨357, true, ((mkRat (206967) 1000000))⟩,
    ⟨27, true, ((mkRat (31423) 100000))⟩,
    ⟨28, true, ((mkRat (13393) 31250))⟩,
    ⟨46, false, ((mkRat (712359) 1000000))⟩,
    ⟨48, true, ((mkRat (89553) 250000))⟩,
    ⟨49, true, ((mkRat (327577) 1000000))⟩,
    ⟨123, true, ((mkRat (435397) 1000000))⟩,
    ⟨137, true, ((mkRat (90599) 250000))⟩,
    ⟨235, true, ((mkRat (159321) 500000))⟩,
    ⟨238, true, ((mkRat (359239) 1000000))⟩,
    ⟨248, true, ((mkRat (431707) 1000000))⟩,
    ⟨257, true, ((mkRat (197551) 500000))⟩,
    ⟨258, true, ((mkRat (392733) 1000000))⟩,
    ⟨347, true, ((mkRat (326321) 1000000))⟩,
    ⟨348, true, ((mkRat (376417) 1000000))⟩,
    ⟨358, true, ((mkRat (433827) 1000000))⟩,
    ⟨468, true, ((mkRat (359979) 1000000))⟩,
    ⟨26, true, ((mkRat (129309) 1000000))⟩,
    ⟨246, true, ((mkRat (39193) 200000))⟩,
    ⟨256, true, ((mkRat (137147) 1000000))⟩,
    ⟨134, true, ((mkRat (16853) 100000))⟩,
    ⟨124, true, ((mkRat (137499) 1000000))⟩,
    ⟨147, true, ((mkRat (49539) 500000))⟩,
    ⟨15, true, ((mkRat (6311) 62500))⟩,
    ⟨178, true, ((mkRat (115237) 1000000))⟩,
    ⟨479, true, ((mkRat (102613) 1000000))⟩,
    ⟨245, true, ((mkRat (147249) 1000000))⟩,
    ⟨135, true, ((mkRat (5167) 25000))⟩,
    ⟨157, true, ((mkRat (225087) 1000000))⟩,
    ⟨158, true, ((mkRat (178743) 1000000))⟩,
    ⟨139, true, ((mkRat (72857) 500000))⟩,
    ⟨56, true, ((mkRat (19271) 100000))⟩,
    ⟨379, true, ((mkRat (136499) 1000000))⟩,
    ⟨679, true, ((mkRat (133743) 1000000))⟩,
    ⟨678, true, ((mkRat (18273) 100000))⟩,
    ⟨25, true, ((mkRat (21869) 125000))⟩,
    ⟨567, true, ((mkRat (177637) 1000000))⟩,
    ⟨189, true, ((mkRat (122937) 1000000))⟩,
    ⟨389, true, ((mkRat (78199) 500000))⟩,
    ⟨19, true, ((mkRat (324823) 1000000))⟩,
    ⟨24, true, ((mkRat (415201) 1000000))⟩,
    ⟨27, true, ((mkRat (315309) 1000000))⟩,
    ⟨39, true, ((mkRat (393883) 1000000))⟩,
    ⟨35, true, ((mkRat (37871) 100000))⟩,
    ⟨128, true, ((mkRat (501313) 1000000))⟩,
    ⟨137, true, ((mkRat (375213) 1000000))⟩,
    ⟨234, true, ((mkRat (23577) 50000))⟩,
    ⟨235, true, ((mkRat (323147) 1000000))⟩,
    ⟨257, true, ((mkRat (50973) 125000))⟩,
    ⟨278, true, ((mkRat (36873) 100000))⟩,
    ⟨279, true, ((mkRat (319743) 1000000))⟩,
    ⟨347, true, ((mkRat (20757) 62500))⟩,
    ⟨348, true, ((mkRat (7631) 20000))⟩,
    ⟨358, true, ((mkRat (5487) 12500))⟩,
    ⟨345, true, ((mkRat (305589) 1000000))⟩,
    ⟨359, true, ((mkRat (197307) 1000000))⟩,
    ⟨458, true, ((mkRat (45083) 250000))⟩,
    ⟨459, true, ((mkRat (29343) 200000))⟩,
    ⟨35, false, ((mkRat (117869) 200000))⟩,
    ⟨345, false, ((mkRat (8066) 15625))⟩,
    ⟨457, false, ((mkRat (140621) 250000))⟩,
    ⟨16, false, ((mkRat (713233) 1000000))⟩,
    ⟨136, true, ((mkRat (142129) 1000000))⟩,
    ⟨169, true, ((mkRat (83159) 500000))⟩,
    ⟨346, true, ((mkRat (469) 2500))⟩,
    ⟨368, true, ((mkRat (178783) 1000000))⟩,
    ⟨369, true, ((mkRat (93291) 1000000))⟩,
    ⟨469, true, ((mkRat (138493) 1000000))⟩,
    ⟨49, false, ((mkRat (571251) 1000000))⟩,
    ⟨379, true, ((mkRat (138571) 1000000))⟩,
    ⟨479, true, ((mkRat (20733) 200000))⟩,
    ⟨489, true, ((mkRat (13541) 100000))⟩,
    ⟨456, true, ((mkRat (89241) 500000))⟩,
    ⟨26, true, ((mkRat (16187) 125000))⟩,
    ⟨126, true, ((mkRat (104041) 500000))⟩,
    ⟨156, true, ((mkRat (3273) 25000))⟩,
    ⟨167, false, ((mkRat (584967) 1000000))⟩,
    ⟨256, true, ((mkRat (27871) 200000))⟩,
    ⟨346, false, ((mkRat (341573) 1000000))⟩,
    ⟨259, true, ((mkRat (107781) 500000))⟩,
    ⟨149, true, ((mkRat (51283) 500000))⟩,
    ⟨129, true, ((mkRat (145703) 500000))⟩,
    ⟨159, true, ((mkRat (33383) 250000))⟩,
    ⟨29, true, ((mkRat (61729) 250000))⟩,
    ⟨27, true, ((mkRat (39437) 125000))⟩,
    ⟨28, true, ((mkRat (108229) 250000))⟩,
    ⟨46, false, ((mkRat (353667) 500000))⟩,
    ⟨48, true, ((mkRat (91583) 250000))⟩,
    ⟨49, true, ((mkRat (66543) 200000))⟩,
    ⟨123, true, ((mkRat (443211) 1000000))⟩,
    ⟨127, true, ((mkRat (704149) 1000000))⟩,
    ⟨137, true, ((mkRat (75457) 200000))⟩,
    ⟨235, true, ((mkRat (65071) 200000))⟩,
    ⟨238, true, ((mkRat (364783) 1000000))⟩,
    ⟨257, true, ((mkRat (51249) 125000))⟩,
    ⟨258, true, ((mkRat (200781) 500000))⟩,
    ⟨347, true, ((mkRat (83809) 250000))⟩,
    ⟨348, true, ((mkRat (48101) 125000))⟩,
    ⟨467, true, ((mkRat (375901) 1000000))⟩,
    ⟨468, true, ((mkRat (366903) 1000000))⟩,
    ⟨26, true, ((mkRat (32571) 250000))⟩,
    ⟨256, true, ((mkRat (35319) 250000))⟩,
    ⟨134, true, ((mkRat (43431) 250000))⟩,
    ⟨124, true, ((mkRat (140681) 1000000))⟩,
    ⟨147, true, ((mkRat (49729) 500000))⟩,
    ⟨15, true, ((mkRat (5273) 50000))⟩,
    ⟨246, true, ((mkRat (1587) 8000))⟩,
    ⟨178, true, ((mkRat (23593) 200000))⟩,
    ⟨479, true, ((mkRat (25949) 250000))⟩,
    ⟨245, true, ((mkRat (149871) 1000000))⟩,
    ⟨135, true, ((mkRat (104257) 500000))⟩,
    ⟨157, true, ((mkRat (228247) 1000000))⟩,
    ⟨158, true, ((mkRat (91863) 500000))⟩,
    ⟨139, true, ((mkRat (150773) 1000000))⟩,
    ⟨369, true, ((mkRat (23531) 250000))⟩,
    ⟨56, true, ((mkRat (19639) 100000))⟩,
    ⟨379, true, ((mkRat (2234) 15625))⟩,
    ⟨678, true, ((mkRat (95253) 500000))⟩,
    ⟨679, true, ((mkRat (13967) 100000))⟩,
    ⟨25, true, ((mkRat (179173) 1000000))⟩,
    ⟨567, true, ((mkRat (22797) 125000))⟩,
    ⟨189, true, ((mkRat (63099) 500000))⟩,
    ⟨389, true, ((mkRat (79299) 500000))⟩,
    ⟨19, true, ((mkRat (41499) 125000))⟩,
    ⟨24, true, ((mkRat (105511) 250000))⟩,
    ⟨27, true, ((mkRat (79071) 250000))⟩,
    ⟨39, true, ((mkRat (80999) 200000))⟩,
    ⟨35, true, ((mkRat (38239) 100000))⟩,
    ⟨128, true, ((mkRat (127651) 250000))⟩,
    ⟨137, true, ((mkRat (386749) 1000000))⟩,
    ⟨234, true, ((mkRat (19159) 40000))⟩,
    ⟨235, true, ((mkRat (81819) 250000))⟩,
    ⟨239, true, ((mkRat (70031) 250000))⟩,
    ⟨257, true, ((mkRat (104163) 250000))⟩,
    ⟨278, true, ((mkRat (188253) 500000))⟩,
    ⟨279, true, ((mkRat (32567) 100000))⟩,
    ⟨347, true, ((mkRat (84943) 250000))⟩,
    ⟨348, true, ((mkRat (6047) 15625))⟩,
    ⟨345, true, ((mkRat (312353) 1000000))⟩,
    ⟨359, true, ((mkRat (203419) 1000000))⟩,
    ⟨458, true, ((mkRat (5767) 31250))⟩,
    ⟨459, true, ((mkRat (37531) 250000))⟩,
    ⟨35, false, ((mkRat (582581) 1000000))⟩,
    ⟨157, false, ((mkRat (531363) 1000000))⟩,
    ⟨345, false, ((mkRat (16017) 31250))⟩,
    ⟨16, false, ((mkRat (710353) 1000000))⟩,
    ⟨136, true, ((mkRat (18009) 125000))⟩,
    ⟨169, true, ((mkRat (6841) 40000))⟩,
    ⟨346, true, ((mkRat (95429) 500000))⟩,
    ⟨369, true, ((mkRat (97123) 1000000))⟩,
    ⟨469, true, ((mkRat (28077) 200000))⟩,
    ⟨49, false, ((mkRat (70571) 125000))⟩,
    ⟨129, false, ((mkRat (509519) 1000000))⟩,
    ⟨379, true, ((mkRat (29003) 200000))⟩,
    ⟨479, true, ((mkRat (104431) 1000000))⟩,
    ⟨489, true, ((mkRat (68273) 500000))⟩,
    ⟨26, true, ((mkRat (65211) 500000))⟩,
    ⟨126, true, ((mkRat (105733) 500000))⟩,
    ⟨156, true, ((mkRat (132337) 1000000))⟩,
    ⟨167, false, ((mkRat (146123) 250000))⟩,
    ⟨256, true, ((mkRat (35609) 250000))⟩,
    ⟨346, false, ((mkRat (339289) 1000000))⟩,
    ⟨259, true, ((mkRat (219623) 1000000))⟩,
    ⟨149, true, ((mkRat (12903) 125000))⟩,
    ⟨29, true, ((mkRat (252293) 1000000))⟩,
    ⟨129, true, ((mkRat (298429) 1000000))⟩,
    ⟨159, true, ((mkRat (135119) 1000000))⟩,
    ⟨249, true, ((mkRat (215469) 1000000))⟩,
    ⟨13, true, ((mkRat (174091) 250000))⟩,
    ⟨27, true, ((mkRat (158211) 500000))⟩,
    ⟨28, true, ((mkRat (438293) 1000000))⟩,
    ⟨46, false, ((mkRat (176019) 250000))⟩,
    ⟨48, true, ((mkRat (23159) 62500))⟩,
    ⟨49, true, ((mkRat (84031) 250000))⟩,
    ⟨123, true, ((mkRat (224269) 500000))⟩,
    ⟨127, true, ((mkRat (717099) 1000000))⟩,
    ⟨137, true, ((mkRat (97197) 250000))⟩,
    ⟨235, true, ((mkRat (82109) 250000))⟩,
    ⟨239, true, ((mkRat (283123) 1000000))⟩,
    ⟨257, true, ((mkRat (104453) 250000))⟩,
    ⟨258, true, ((mkRat (405623) 1000000))⟩,
    ⟨347, true, ((mkRat (171223) 500000))⟩,
    ⟨348, true, ((mkRat (24259) 62500))⟩,
    ⟨467, true, ((mkRat (192243) 500000))⟩,
    ⟨468, true, ((mkRat (369931) 1000000))⟩,
    ⟨124, true, ((mkRat (28583) 200000))⟩,
    ⟨26, true, ((mkRat (65691) 500000))⟩,
    ⟨256, true, ((mkRat (28669) 200000))⟩,
    ⟨134, true, ((mkRat (176809) 1000000))⟩,
    ⟨147, true, ((mkRat (24931) 250000))⟩,
    ⟨15, true, ((mkRat (53609) 500000))⟩,
    ⟨246, true, ((mkRat (201477) 1000000))⟩,
    ⟨178, true, ((mkRat (30091) 250000))⟩,
    ⟨379, true, ((mkRat (74023) 500000))⟩,
    ⟨479, true, ((mkRat (52653) 500000))⟩,
    ⟨245, true, ((mkRat (151299) 1000000))⟩,
    ⟨135, true, ((mkRat (8383) 40000))⟩,
    ⟨157, true, ((mkRat (230869) 1000000))⟩,
    ⟨158, true, ((mkRat (186059) 1000000))⟩,
    ⟨249, true, ((mkRat (220159) 1000000))⟩,
    ⟨139, true, ((mkRat (19323) 125000))⟩,
    ⟨56, true, ((mkRat (99257) 500000))⟩,
    ⟨678, true, ((mkRat (195637) 1000000))⟩,
    ⟨679, true, ((mkRat (143649) 1000000))⟩,
    ⟨25, true, ((mkRat (91323) 500000))⟩,
    ⟨567, true, ((mkRat (2323) 12500))⟩,
    ⟨189, true, ((mkRat (6391) 50000))⟩,
    ⟨389, true, ((mkRat (19989) 125000))⟩,
    ⟨13, true, ((mkRat (699183) 1000000))⟩,
    ⟨19, true, ((mkRat (335337) 1000000))⟩,
    ⟨24, true, ((mkRat (85389) 200000))⟩,
    ⟨27, true, ((mkRat (158691) 500000))⟩,
    ⟨39, true, ((mkRat (205839) 500000))⟩,
    ⟨35, true, ((mkRat (192257) 500000))⟩,
    ⟨128, true, ((mkRat (519249) 1000000))⟩,
    ⟨137, true, ((mkRat (39563) 100000))⟩,
    ⟨234, true, ((mkRat (97067) 200000))⟩,
    ⟨235, true, ((mkRat (65869) 200000))⟩,
    ⟨257, true, ((mkRat (84437) 200000))⟩,
    ⟨278, true, ((mkRat (381637) 1000000))⟩,
    ⟨279, true, ((mkRat (329649) 1000000))⟩,
    ⟨347, true, ((mkRat (21647) 62500))⟩,
    ⟨348, true, ((mkRat (194729) 500000))⟩,
    ⟨345, true, ((mkRat (158143) 500000))⟩,
    ⟨359, true, ((mkRat (41561) 200000))⟩,
    ⟨458, true, ((mkRat (7463) 40000))⟩,
    ⟨459, true, ((mkRat (152221) 1000000))⟩,
    ⟨35, false, ((mkRat (72331) 125000))⟩,
    ⟨157, false, ((mkRat (528979) 1000000))⟩,
    ⟨345, false, ((mkRat (25521) 50000))⟩,
    ⟨16, false, ((mkRat (708647) 1000000))⟩,
    ⟨136, true, ((mkRat (29211) 200000))⟩,
    ⟨169, true, ((mkRat (6959) 40000))⟩,
    ⟨346, true, ((mkRat (48197) 250000))⟩,
    ⟨369, true, ((mkRat (49781) 500000))⟩,
    ⟨469, true, ((mkRat (17699) 125000))⟩,
    ⟨49, false, ((mkRat (280041) 500000))⟩,
    ⟨129, false, ((mkRat (25277) 50000))⟩,
    ⟨379, true, ((mkRat (149827) 1000000))⟩,
    ⟨489, true, ((mkRat (137063) 1000000))⟩,
    ⟨26, true, ((mkRat (131549) 1000000))⟩,
    ⟨126, true, ((mkRat (8609) 40000))⟩,
    ⟨156, true, ((mkRat (333) 2500))⟩,
    ⟨167, false, ((mkRat (292037) 500000))⟩,
    ⟨256, true, ((mkRat (72053) 500000))⟩,
    ⟨346, false, ((mkRat (337717) 1000000))⟩,
    ⟨259, true, ((mkRat (221673) 1000000))⟩,
    ⟨149, true, ((mkRat (20723) 200000))⟩,
    ⟨29, true, ((mkRat (256927) 1000000))⟩,
    ⟨129, true, ((mkRat (76269) 250000))⟩,
    ⟨159, true, ((mkRat (136323) 1000000))⟩,
    ⟨27, true, ((mkRat (317549) 1000000))⟩,
    ⟨28, true, ((mkRat (442927) 1000000))⟩,
    ⟨46, false, ((mkRat (351073) 500000))⟩,
    ⟨48, true, ((mkRat (14903) 40000))⟩,
    ⟨49, true, ((mkRat (338221) 1000000))⟩,
    ⟨123, true, ((mkRat (11357) 25000))⟩,
    ⟨127, true, ((mkRat (29109) 40000))⟩,
    ⟨137, true, ((mkRat (397411) 1000000))⟩,
    ⟨235, true, ((mkRat (165053) 500000))⟩,
    ⟨239, true, ((mkRat (142781) 500000))⟩,
    ⟨257, true, ((mkRat (211473) 500000))⟩,
    ⟨258, true, ((mkRat (407673) 1000000))⟩,
    ⟨347, true, ((mkRat (348133) 1000000))⟩,
    ⟨348, true, ((mkRat (15599) 40000))⟩,
    ⟨467, true, ((mkRat (390547) 1000000))⟩,
    ⟨468, true, ((mkRat (74331) 200000))⟩,
    ⟨124, true, ((mkRat (72737) 500000))⟩,
    ⟨26, true, ((mkRat (26477) 200000))⟩,
    ⟨256, true, ((mkRat (28919) 200000))⟩,
    ⟨134, true, ((mkRat (89421) 500000))⟩,
    ⟨147, true, ((mkRat (100029) 1000000))⟩,
    ⟨15, true, ((mkRat (27061) 250000))⟩,
    ⟨246, true, ((mkRat (50889) 250000))⟩,
    ⟨178, true, ((mkRat (12223) 100000))⟩,
    ⟨379, true, ((mkRat (38333) 250000))⟩,
    ⟨479, true, ((mkRat (21613) 200000))⟩,
    ⟨245, true, ((mkRat (76319) 500000))⟩,
    ⟨135, true, ((mkRat (210511) 1000000))⟩,
    ⟨157, true, ((mkRat (232859) 1000000))⟩,
    ⟨158, true, ((mkRat (187447) 1000000))⟩,
    ⟨249, true, ((mkRat (112377) 500000))⟩,
    ⟨189, true, ((mkRat (25903) 200000))⟩,
    ⟨139, true, ((mkRat (157353) 1000000))⟩,
    ⟨56, true, ((mkRat (199939) 1000000))⟩,
    ⟨678, true, ((mkRat (24877) 125000))⟩,
    ⟨679, true, ((mkRat (73171) 500000))⟩,
    ⟨25, true, ((mkRat (92607) 500000))⟩,
    ⟨567, true, ((mkRat (9423) 50000))⟩,
    ⟨389, true, ((mkRat (40169) 250000))⟩,
    ⟨13, true, ((mkRat (703269) 1000000))⟩,
    ⟨19, true, ((mkRat (337567) 1000000))⟩,
    ⟨24, true, ((mkRat (107713) 250000))⟩,
    ⟨27, true, ((mkRat (63677) 200000))⟩,
    ⟨39, true, ((mkRat (104041) 250000))⟩,
    ⟨35, true, ((mkRat (385939) 1000000))⟩,
    ⟨128, true, ((mkRat (527591) 1000000))⟩,
    ⟨137, true, ((mkRat (80737) 200000))⟩,
    ⟨234, true, ((mkRat (7646) 15625))⟩,
    ⟨235, true, ((mkRat (66119) 200000))⟩,
    ⟨257, true, ((mkRat (85211) 200000))⟩,
    ⟨278, true, ((mkRat (48127) 125000))⟩,
    ⟨279, true, ((mkRat (166171) 500000))⟩,
    ⟨347, true, ((mkRat (354397) 1000000))⟩,
    ⟨348, true, ((mkRat (390739) 1000000))⟩,
    ⟨345, true, ((mkRat (318801) 1000000))⟩,
    ⟨359, true, ((mkRat (42187) 200000))⟩,
    ⟨458, true, ((mkRat (188113) 1000000))⟩,
    ⟨459, true, ((mkRat (153513) 1000000))⟩,
    ⟨35, false, ((mkRat (576133) 1000000))⟩,
    ⟨157, false, ((mkRat (527329) 1000000))⟩,
    ⟨345, false, ((mkRat (101799) 200000))⟩,
    ⟨16, false, ((mkRat (141509) 200000))⟩,
    ⟨136, true, ((mkRat (147503) 1000000))⟩,
    ⟨169, true, ((mkRat (88053) 500000))⟩,
    ⟨346, true, ((mkRat (38807) 200000))⟩,
    ⟨369, true, ((mkRat (50613) 500000))⟩,
    ⟨469, true, ((mkRat (142351) 1000000))⟩,
    ⟨49, false, ((mkRat (278523) 500000))⟩,
    ⟨129, false, ((mkRat (502847) 1000000))⟩,
    ⟨379, true, ((mkRat (153859) 1000000))⟩,
    ⟨489, true, ((mkRat (137369) 1000000))⟩,
    ⟨26, true, ((mkRat (13253) 100000))⟩,
    ⟨126, true, ((mkRat (218527) 1000000))⟩,
    ⟨156, true, ((mkRat (33447) 250000))⟩,
    ⟨167, false, ((mkRat (467) 800))⟩,
    ⟨256, true, ((mkRat (9071) 62500))⟩,
    ⟨346, false, ((mkRat (168047) 500000))⟩,
    ⟨259, true, ((mkRat (223171) 1000000))⟩,
    ⟨149, true, ((mkRat (103873) 1000000))⟩,
    ⟨29, true, ((mkRat (130201) 500000))⟩,
    ⟨129, true, ((mkRat (62207) 200000))⟩,
    ⟨159, true, ((mkRat (34337) 250000))⟩,
    ⟨27, true, ((mkRat (31853) 100000))⟩,
    ⟨28, true, ((mkRat (223201) 500000))⟩,
    ⟨46, false, ((mkRat (700899) 1000000))⟩,
    ⟨48, true, ((mkRat (374113) 1000000))⟩,
    ⟨49, true, ((mkRat (339513) 1000000))⟩,
    ⟨123, true, ((mkRat (45903) 100000))⟩,
    ⟨127, true, ((mkRat (736377) 1000000))⟩,
    ⟨137, true, ((mkRat (101053) 250000))⟩,
    ⟨235, true, ((mkRat (5174) 15625))⟩,
    ⟨239, true, ((mkRat (143613) 500000))⟩,
    ⟨257, true, ((mkRat (106649) 250000))⟩,
    ⟨258, true, ((mkRat (409171) 1000000))⟩,
    ⟨347, true, ((mkRat (88731) 250000))⟩,
    ⟨348, true, ((mkRat (78209) 200000))⟩,
    ⟨467, true, ((mkRat (198379) 500000))⟩,
    ⟨468, true, ((mkRat (4659) 12500))⟩,
    ⟨124, true, ((mkRat (36877) 250000))⟩,
    ⟨26, true, ((mkRat (3329) 25000))⟩,
    ⟨256, true, ((mkRat (145491) 1000000))⟩,
    ⟨134, true, ((mkRat (90113) 500000))⟩,
    ⟨147, true, ((mkRat (100271) 1000000))⟩,
    ⟨15, true, ((mkRat (108979) 1000000))⟩,
    ⟨246, true, ((mkRat (205499) 1000000))⟩,
    ⟨178, true, ((mkRat (123657) 1000000))⟩,
    ⟨379, true, ((mkRat (157119) 1000000))⟩,
    ⟨479, true, ((mkRat (110219) 1000000))⟩,
    ⟨245, true, ((mkRat (15367) 100000))⟩,
    ⟨135, true, ((mkRat (5281) 25000))⟩,
    ⟨157, true, ((mkRat (58603) 250000))⟩,
    ⟨158, true, ((mkRat (188459) 1000000))⟩,
    ⟨249, true, ((mkRat (228283) 1000000))⟩,
    ⟨189, true, ((mkRat (13079) 100000))⟩,
    ⟨139, true, ((mkRat (159397) 1000000))⟩,
    ⟨56, true, ((mkRat (8039) 40000))⟩,
    ⟨678, true, ((mkRat (201623) 1000000))⟩,
    ⟨679, true, ((mkRat (37133) 250000))⟩,
    ⟨25, true, ((mkRat (7499) 40000))⟩,
    ⟨567, true, ((mkRat (47827) 250000))⟩,
    ⟨389, true, ((mkRat (10073) 62500))⟩,
    ⟨13, true, ((mkRat (353079) 500000))⟩,
    ⟨19, true, ((mkRat (339327) 1000000))⟩,
    ⟨24, true, ((mkRat (86829) 200000))⟩,
    ⟨27, true, ((mkRat (7979) 25000))⟩,
    ⟨39, true, ((mkRat (262) 625))⟩,
    ⟨35, true, ((mkRat (15479) 40000))⟩,
    ⟨128, true, ((mkRat (21393) 40000))⟩,
    ⟨137, true, ((mkRat (102379) 250000))⟩,
    ⟨234, true, ((mkRat (246267) 500000))⟩,
    ⟨235, true, ((mkRat (331491) 1000000))⟩,
    ⟨257, true, ((mkRat (429799) 1000000))⟩,
    ⟨278, true, ((mkRat (387623) 1000000))⟩,
    ⟨279, true, ((mkRat (83633) 250000))⟩,
    ⟨347, true, ((mkRat (180169) 500000))⟩,
    ⟨348, true, ((mkRat (391537) 1000000))⟩,
    ⟨467, true, ((mkRat (200551) 500000))⟩,
    ⟨345, true, ((mkRat (80151) 250000))⟩,
    ⟨359, true, ((mkRat (3331) 15625))⟩,
    ⟨458, true, ((mkRat (94619) 500000))⟩,
    ⟨459, true, ((mkRat (38589) 250000))⟩,
    ⟨35, false, ((mkRat (57433) 100000))⟩,
    ⟨157, false, ((mkRat (526121) 1000000))⟩,
    ⟨345, false, ((mkRat (507959) 1000000))⟩,
    ⟨16, false, ((mkRat (176687) 250000))⟩,
    ⟨136, true, ((mkRat (18569) 125000))⟩,
    ⟨169, true, ((mkRat (177769) 1000000))⟩,
    ⟨346, true, ((mkRat (24367) 125000))⟩,
    ⟨369, true, ((mkRat (64) 625))⟩,
    ⟨469, true, ((mkRat (35713) 250000))⟩,
    ⟨49, false, ((mkRat (554577) 1000000))⟩,
    ⟨129, false, ((mkRat (500657) 1000000))⟩,
    ⟨489, true, ((mkRat (137563) 1000000))⟩,
    ⟨26, true, ((mkRat (13327) 100000))⟩,
    ⟨126, true, ((mkRat (221293) 1000000))⟩,
    ⟨156, true, ((mkRat (67117) 500000))⟩,
    ⟨167, false, ((mkRat (583501) 1000000))⟩,
    ⟨256, true, ((mkRat (146049) 1000000))⟩,
    ⟨346, false, ((mkRat (8373) 25000))⟩,
    ⟨259, true, ((mkRat (224289) 1000000))⟩,
    ⟨149, true, ((mkRat (6503) 62500))⟩,
    ⟨29, true, ((mkRat (65801) 250000))⟩,
    ⟨129, true, ((mkRat (315759) 1000000))⟩,
    ⟨159, true, ((mkRat (138131) 1000000))⟩,
    ⟨27, true, ((mkRat (31927) 100000))⟩,
    ⟨28, true, ((mkRat (112301) 250000))⟩,
    ⟨46, false, ((mkRat (349999) 500000))⟩,
    ⟨48, true, ((mkRat (187619) 500000))⟩,
    ⟨49, true, ((mkRat (85089) 250000))⟩,
    ⟨123, true, ((mkRat (92569) 200000))⟩,
    ⟨127, true, ((mkRat (743291) 1000000))⟩,
    ⟨235, true, ((mkRat (332049) 1000000))⟩,
    ⟨239, true, ((mkRat (721) 2500))⟩,
    ⟨247, true, ((mkRat (699601) 1000000))⟩,
    ⟨257, true, ((mkRat (430357) 1000000))⟩,
    ⟨258, true, ((mkRat (410289) 1000000))⟩,
    ⟨348, true, ((mkRat (391731) 1000000))⟩,
    ⟨467, true, ((mkRat (401603) 1000000))⟩,
    ⟨468, true, ((mkRat (74683) 200000))⟩,
    ⟨124, true, ((mkRat (18639) 125000))⟩,
    ⟨26, true, ((mkRat (133777) 1000000))⟩,
    ⟨256, true, ((mkRat (146341) 1000000))⟩,
    ⟨134, true, ((mkRat (181307) 1000000))⟩,
    ⟨147, true, ((mkRat (10113) 100000))⟩,
    ⟨15, true, ((mkRat (27381) 250000))⟩,
    ⟨246, true, ((mkRat (103489) 500000))⟩,
    ⟨178, true, ((mkRat (62543) 500000))⟩,
    ⟨379, true, ((mkRat (80039) 500000))⟩,
    ⟨479, true, ((mkRat (13991) 125000))⟩,
    ⟨245, true, ((mkRat (6179) 40000))⟩,
    ⟨135, true, ((mkRat (211837) 1000000))⟩,
    ⟨157, true, ((mkRat (235759) 1000000))⟩,
    ⟨158, true, ((mkRat (94609) 500000))⟩,
    ⟨249, true, ((mkRat (115539) 500000))⟩,
    ⟨189, true, ((mkRat (32937) 250000))⟩,
    ⟨139, true, ((mkRat (20129) 125000))⟩,
    ⟨56, true, ((mkRat (201777) 1000000))⟩,
    ⟨678, true, ((mkRat (203613) 1000000))⟩,
    ⟨679, true, ((mkRat (150253) 1000000))⟩,
    ⟨25, true, ((mkRat (189271) 1000000))⟩,
    ⟨567, true, ((mkRat (96889) 500000))⟩,
    ⟨389, true, ((mkRat (2019) 12500))⟩,
    ⟨13, true, ((mkRat (44271) 62500))⟩,
    ⟨19, true, ((mkRat (68131) 200000))⟩,
    ⟨24, true, ((mkRat (218373) 500000))⟩,
    ⟨27, true, ((mkRat (319777) 1000000))⟩,
    ⟨39, true, ((mkRat (421669) 1000000))⟩,
    ⟨35, true, ((mkRat (387777) 1000000))⟩,
    ⟨128, true, ((mkRat (540507) 1000000))⟩,
    ⟨137, true, ((mkRat (41411) 100000))⟩,
    ⟨234, true, ((mkRat (247457) 500000))⟩,
    ⟨235, true, ((mkRat (332341) 1000000))⟩,
    ⟨257, true, ((mkRat (433119) 1000000))⟩,
    ⟨278, true, ((mkRat (389613) 1000000))⟩,
    ⟨279, true, ((mkRat (336253) 1000000))⟩,
    ⟨347, true, ((mkRat (182503) 500000))⟩,
    ⟨348, true, ((mkRat (392083) 1000000))⟩,
    ⟨467, true, ((mkRat (405033) 1000000))⟩,
    ⟨345, true, ((mkRat (5031) 15625))⟩,
    ⟨359, true, ((mkRat (53739) 250000))⟩,
    ⟨458, true, ((mkRat (190061) 1000000))⟩,
    ⟨459, true, ((mkRat (154943) 1000000))⟩,
    ⟨35, false, ((mkRat (11459) 20000))⟩,
    ⟨157, false, ((mkRat (524923) 1000000))⟩,
    ⟨345, false, ((mkRat (507157) 1000000))⟩,
    ⟨16, false, ((mkRat (141227) 200000))⟩,
    ⟨136, true, ((mkRat (1867) 12500))⟩,
    ⟨169, true, ((mkRat (179069) 1000000))⟩,
    ⟨346, true, ((mkRat (19563) 100000))⟩,
    ⟨369, true, ((mkRat (20667) 200000))⟩,
    ⟨469, true, ((mkRat (35801) 250000))⟩,
    ⟨49, false, ((mkRat (552637) 1000000))⟩,
    ⟨129, false, ((mkRat (62367) 125000))⟩,
    ⟨489, true, ((mkRat (137693) 1000000))⟩,
    ⟨26, true, ((mkRat (26773) 200000))⟩,
    ⟨126, true, ((mkRat (44697) 200000))⟩,
    ⟨156, true, ((mkRat (134601) 1000000))⟩,
    ⟨167, false, ((mkRat (145813) 250000))⟩,
    ⟨256, true, ((mkRat (73411) 500000))⟩,
    ⟨346, false, ((mkRat (334013) 1000000))⟩,
    ⟨259, true, ((mkRat (11259) 50000))⟩,
    ⟨149, true, ((mkRat (20837) 200000))⟩,
    ⟨29, true, ((mkRat (265419) 1000000))⟩,
    ⟨129, true, ((mkRat (159739) 500000))⟩,
    ⟨159, true, ((mkRat (138777) 1000000))⟩,
    ⟨27, true, ((mkRat (63973) 200000))⟩,
    ⟨28, true, ((mkRat (451419) 1000000))⟩,
    ⟨46, false, ((mkRat (87413) 125000))⟩,
    ⟨48, true, ((mkRat (376061) 1000000))⟩,
    ⟨49, true, ((mkRat (340943) 1000000))⟩,
    ⟨123, true, ((mkRat (93169) 200000))⟩,
    ⟨127, true, ((mkRat (748731) 1000000))⟩,
    ⟨235, true, ((mkRat (166411) 500000))⟩,
    ⟨239, true, ((mkRat (57867) 200000))⟩,
    ⟨247, true, ((mkRat (705011) 1000000))⟩,
    ⟨257, true, ((mkRat (271) 625))⟩,
    ⟨258, true, ((mkRat (20559) 50000))⟩,
    ⟨348, true, ((mkRat (392213) 1000000))⟩,
    ⟨467, true, ((mkRat (81077) 200000))⟩,
    ⟨468, true, ((mkRat (373897) 1000000))⟩,
    ⟨124, true, ((mkRat (18821) 125000))⟩,
    ⟨26, true, ((mkRat (67133) 500000))⟩,
    ⟨256, true, ((mkRat (7353) 50000))⟩,
    ⟨134, true, ((mkRat (182163) 1000000))⟩,
    ⟨147, true, ((mkRat (25487) 250000))⟩,
    ⟨15, true, ((mkRat (54977) 500000))⟩,
    ⟨246, true, ((mkRat (208117) 1000000))⟩,
    ⟨178, true, ((mkRat (126271) 1000000))⟩,
    ⟨379, true, ((mkRat (162457) 1000000))⟩,
    ⟨479, true, ((mkRat (56643) 500000))⟩,
    ⟨245, true, ((mkRat (155187) 1000000))⟩,
    ⟨135, true, ((mkRat (212313) 1000000))⟩,
    ⟨157, true, ((mkRat (47371) 200000))⟩,
    ⟨158, true, ((mkRat (949) 5000))⟩,
    ⟨249, true, ((mkRat (233273) 1000000))⟩,
    ⟨189, true, ((mkRat (66239) 500000))⟩,
    ⟨139, true, ((mkRat (162323) 1000000))⟩,
    ⟨56, true, ((mkRat (20241) 100000))⟩,
    ⟨678, true, ((mkRat (41041) 200000))⟩,
    ⟨679, true, ((mkRat (151657) 1000000))⟩,
    ⟨25, true, ((mkRat (190707) 1000000))⟩,
    ⟨567, true, ((mkRat (97923) 500000))⟩,
    ⟨389, true, ((mkRat (16179) 100000))⟩,
    ⟨13, true, ((mkRat (177511) 250000))⟩,
    ⟨19, true, ((mkRat (341731) 1000000))⟩,
    ⟨24, true, ((mkRat (219447) 500000))⟩,
    ⟨27, true, ((mkRat (160133) 500000))⟩,
    ⟨39, true, ((mkRat (423609) 1000000))⟩,
    ⟨35, true, ((mkRat (38841) 100000))⟩,
    ⟨128, true, ((mkRat (136239) 250000))⟩,
    ⟨234, true, ((mkRat (496747) 1000000))⟩,
    ⟨235, true, ((mkRat (16653) 50000))⟩,
    ⟨257, true, ((mkRat (217953) 500000))⟩,
    ⟨278, true, ((mkRat (78241) 200000))⟩,
    ⟨279, true, ((mkRat (337657) 1000000))⟩,
    ⟨347, true, ((mkRat (368743) 1000000))⟩,
    ⟨348, true, ((mkRat (392483) 1000000))⟩,
    ⟨467, true, ((mkRat (408147) 1000000))⟩,
    ⟨345, true, ((mkRat (32307) 100000))⟩,
    ⟨359, true, ((mkRat (108177) 500000))⟩,
    ⟨459, true, ((mkRat (15539) 100000))⟩,
    ⟨35, false, ((mkRat (71483) 125000))⟩,
    ⟨157, false, ((mkRat (6549) 12500))⟩,
    ⟨345, false, ((mkRat (126631) 250000))⟩,
    ⟨136, true, ((mkRat (149999) 1000000))⟩,
    ⟨169, true, ((mkRat (45029) 250000))⟩,
    ⟨346, true, ((mkRat (98089) 500000))⟩,
    ⟨369, true, ((mkRat (52037) 500000))⟩,
    ⟨469, true, ((mkRat (35867) 250000))⟩,
    ⟨49, false, ((mkRat (275527) 500000))⟩,
    ⟨129, false, ((mkRat (124383) 250000))⟩,
    ⟨489, true, ((mkRat (137789) 1000000))⟩,
    ⟨26, true, ((mkRat (2099) 15625))⟩,
    ⟨126, true, ((mkRat (225207) 1000000))⟩,
    ⟨156, true, ((mkRat (134893) 1000000))⟩,
    ⟨167, false, ((mkRat (291523) 500000))⟩,
    ⟨256, true, ((mkRat (73731) 500000))⟩,
    ⟨346, false, ((mkRat (333293) 1000000))⟩,
    ⟨259, true, ((mkRat (225943) 1000000))⟩,
    ⟨149, true, ((mkRat (104293) 1000000))⟩,
    ⟨29, true, ((mkRat (267223) 1000000))⟩,
    ⟨129, true, ((mkRat (161251) 500000))⟩,
    ⟨159, true, ((mkRat (4353) 31250))⟩,
    ⟨27, true, ((mkRat (20021) 62500))⟩,
    ⟨28, true, ((mkRat (453223) 1000000))⟩,
    ⟨46, false, ((mkRat (174689) 250000))⟩,
    ⟨49, true, ((mkRat (34139) 100000))⟩,
    ⟨123, true, ((mkRat (234103) 500000))⟩,
    ⟨127, true, ((mkRat (753159) 1000000))⟩,
    ⟨235, true, ((mkRat (166731) 500000))⟩,
    ⟨239, true, ((mkRat (145037) 500000))⟩,
    ⟨247, true, ((mkRat (44329) 62500))⟩,
    ⟨258, true, ((mkRat (411943) 1000000))⟩,
    ⟨348, true, ((mkRat (392579) 1000000))⟩,
    ⟨358, true, ((mkRat (58893) 125000))⟩,
    ⟨467, true, ((mkRat (408411) 1000000))⟩,
    ⟨468, true, ((mkRat (374257) 1000000))⟩,
    ⟨124, true, ((mkRat (37947) 250000))⟩,
    ⟨26, true, ((mkRat (67331) 500000))⟩,
    ⟨368, true, ((mkRat (94741) 500000))⟩,
    ⟨134, true, ((mkRat (182859) 1000000))⟩,
    ⟨147, true, ((mkRat (513) 5000))⟩,
    ⟨15, true, ((mkRat (22059) 200000))⟩,
    ⟨246, true, ((mkRat (209021) 1000000))⟩,
    ⟨379, true, ((mkRat (5137) 31250))⟩,
    ⟨479, true, ((mkRat (114383) 1000000))⟩,
    ⟨245, true, ((mkRat (155779) 1000000))⟩,
    ⟨135, true, ((mkRat (53173) 250000))⟩,
    ⟨249, true, ((mkRat (29379) 125000))⟩,
    ⟨139, true, ((mkRat (163377) 1000000))⟩,
    ⟨56, true, ((mkRat (12683) 62500))⟩,
    ⟨678, true, ((mkRat (103237) 500000))⟩,
    ⟨679, true, ((mkRat (152787) 1000000))⟩,
    ⟨25, true, ((mkRat (191883) 1000000))⟩,
    ⟨389, true, ((mkRat (162003) 1000000))⟩,
    ⟨13, true, ((mkRat (711397) 1000000))⟩,
    ⟨19, true, ((mkRat (342591) 1000000))⟩,
    ⟨24, true, ((mkRat (220331) 500000))⟩,
    ⟨27, true, ((mkRat (160331) 500000))⟩,
    ⟨35, true, ((mkRat (6077) 15625))⟩,
    ⟨137, true, ((mkRat (420761) 1000000))⟩,
    ⟨234, true, ((mkRat (498199) 1000000))⟩,
    ⟨238, true, ((mkRat (187741) 500000))⟩,
    ⟨247, true, ((mkRat (22201) 31250))⟩,
    ⟨248, true, ((mkRat (465821) 1000000))⟩,
    ⟨278, true, ((mkRat (196237) 500000))⟩,
    ⟨279, true, ((mkRat (338787) 1000000))⟩,
    ⟨347, true, ((mkRat (371767) 1000000))⟩,
    ⟨348, true, ((mkRat (49099) 125000))⟩,
    ⟨345, true, ((mkRat (323943) 1000000))⟩,
    ⟨35, false, ((mkRat (570991) 1000000))⟩,
    ⟨169, true, ((mkRat (36193) 200000))⟩,
    ⟨49, false, ((mkRat (27489) 50000))⟩,
    ⟨249, false, ((mkRat (407747) 1000000))⟩,
    ⟨489, true, ((mkRat (68931) 500000))⟩,
    ⟨26, true, ((mkRat (134719) 1000000))⟩]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Records_eq : bittt_node_rmpppmmmmpppmmmmpStage1Records = bittt_node_rmpppmmmmpppmmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area0_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area1_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area2_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area3_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area4_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area5_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area6_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area7_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area8_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area9_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area10_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area11_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area12_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area13_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area14_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area15_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area16_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area17_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area18_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area19_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area20_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area21_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area22_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area23_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area24_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area25_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area26_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area27_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area28_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area29_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area30_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area31_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area32_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area33_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area34_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area35_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area36_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area37_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area38_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area39_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area40_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area41_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area42_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area43_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area44_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area45_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area46_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area47_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area48_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area49_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (588,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area50_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (600,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area51_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (612,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area52_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (624,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area53_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (636,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area54_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (648,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area55_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (660,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area56_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (672,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area57_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (684,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area58_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (696,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area59_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (708,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area60_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (720,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area61_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (732,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area62_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (744,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area63_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (756,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area64_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (768,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area65_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (780,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area66_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (792,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area67_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records (804,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Area_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.area.check .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 12), (672, 12), (684, 12), (696, 12), (708, 12), (720, 12), (732, 12), (744, 12), (756, 12), (768, 12), (780, 12), (792, 12), (804, 12)] bittt_node_rmpppmmmmpppmmmmpStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmpStage1Area0_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area1_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area2_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area3_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area4_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area5_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area6_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area7_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area8_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area9_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area10_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area11_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area12_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area13_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area14_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area15_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area16_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area17_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area18_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area19_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area20_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area21_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area22_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area23_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area24_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area25_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area26_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area27_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area28_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area29_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area30_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area31_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area32_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area33_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area34_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area35_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area36_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area37_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area38_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area39_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area40_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area41_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area42_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area43_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area44_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area45_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area46_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area47_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area48_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area49_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area50_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area51_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area52_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area53_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area54_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area55_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area56_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area57_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area58_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area59_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area60_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area61_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area62_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area63_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area64_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area65_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area66_checked, bittt_node_rmpppmmmmpppmmmmpStage1Area67_checked]

theorem bittt_node_rmpppmmmmpppmmmmpStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Factors3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Factors_checked : bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmpStage1Factors0_checked, bittt_node_rmpppmmmmpppmmmmpStage1Factors1_checked, bittt_node_rmpppmmmmpppmmmmpStage1Factors2_checked, bittt_node_rmpppmmmmpppmmmmpStage1Factors3_checked]

def bittt_node_rmpppmmmmpppmmmmpStage1CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox1 : Box := [((mkRat (711397) 1000000), (mkRat (240319) 250000)), ((mkRat (453223) 1000000), (mkRat (73673) 100000)), ((mkRat (126233) 1000000), (mkRat (400131) 1000000)), ((mkRat (48373) 500000), (mkRat (72947) 250000)), ((mkRat (127739) 1000000), (mkRat (22801) 62500)), ((mkRat (90033) 250000), (mkRat (26757) 40000)), ((mkRat (32639) 62500), (mkRat (793097) 1000000)), ((mkRat (79081) 500000), (mkRat (456583) 1000000)), ((mkRat (827883) 1000000), 1), ((mkRat (482637) 1000000), (mkRat (220213) 250000)), ((mkRat (131009) 250000), (mkRat (876947) 1000000)), ((mkRat (15203) 20000), 1), ((mkRat (37567) 100000), (mkRat (178481) 250000)), ((mkRat (64813) 125000), (mkRat (416283) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1CutData1 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox2 : Box := [((mkRat (711397) 1000000), (mkRat (240319) 250000)), ((mkRat (453223) 1000000), (mkRat (691543) 1000000)), ((mkRat (126233) 1000000), (mkRat (400131) 1000000)), ((mkRat (48373) 500000), (mkRat (33429) 125000)), ((mkRat (127739) 1000000), (mkRat (22801) 62500)), ((mkRat (90033) 250000), (mkRat (26757) 40000)), ((mkRat (32639) 62500), (mkRat (793097) 1000000)), ((mkRat (79081) 500000), (mkRat (456583) 1000000)), ((mkRat (879873) 1000000), 1), ((mkRat (482637) 1000000), (mkRat (220213) 250000)), ((mkRat (131009) 250000), (mkRat (193233) 250000)), ((mkRat (780301) 1000000), 1), ((mkRat (37567) 100000), (mkRat (178481) 250000)), ((mkRat (64813) 125000), (mkRat (416283) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox1 bittt_node_rmpppmmmmpppmmmmpStage1CutData2 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData3 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox3 : Box := [((mkRat (711397) 1000000), (mkRat (240319) 250000)), ((mkRat (453223) 1000000), (mkRat (691543) 1000000)), ((mkRat (126233) 1000000), (mkRat (400131) 1000000)), ((mkRat (48373) 500000), (mkRat (33429) 125000)), ((mkRat (127739) 1000000), (mkRat (22801) 62500)), ((mkRat (90033) 250000), (mkRat (26757) 40000)), ((mkRat (32639) 62500), (mkRat (793097) 1000000)), ((mkRat (79081) 500000), (mkRat (456583) 1000000)), ((mkRat (879873) 1000000), 1), ((mkRat (273497) 500000), (mkRat (220213) 250000)), ((mkRat (562567) 1000000), (mkRat (193233) 250000)), ((mkRat (780751) 1000000), 1), ((mkRat (37567) 100000), (mkRat (178481) 250000)), ((mkRat (64813) 125000), (mkRat (416283) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox2 bittt_node_rmpppmmmmpppmmmmpStage1CutData3 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData4 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox4 : Box := [((mkRat (711397) 1000000), (mkRat (932017) 1000000)), ((mkRat (453223) 1000000), (mkRat (691543) 1000000)), ((mkRat (126233) 1000000), (mkRat (400131) 1000000)), ((mkRat (48373) 500000), (mkRat (33429) 125000)), ((mkRat (127739) 1000000), (mkRat (324547) 1000000)), ((mkRat (90033) 250000), (mkRat (625377) 1000000)), ((mkRat (32639) 62500), (mkRat (793097) 1000000)), ((mkRat (194809) 1000000), (mkRat (456583) 1000000)), ((mkRat (879873) 1000000), 1), ((mkRat (273497) 500000), (mkRat (13476) 15625)), ((mkRat (562567) 1000000), (mkRat (193233) 250000)), ((mkRat (780751) 1000000), 1), ((mkRat (37567) 100000), (mkRat (178481) 250000)), ((mkRat (64813) 125000), (mkRat (416283) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox3 bittt_node_rmpppmmmmpppmmmmpStage1CutData4 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData5 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox5 : Box := [((mkRat (711397) 1000000), (mkRat (932017) 1000000)), ((mkRat (453223) 1000000), (mkRat (691543) 1000000)), ((mkRat (126233) 1000000), (mkRat (400131) 1000000)), ((mkRat (48373) 500000), (mkRat (33429) 125000)), ((mkRat (127739) 1000000), (mkRat (324547) 1000000)), ((mkRat (90033) 250000), (mkRat (625377) 1000000)), ((mkRat (32639) 62500), (mkRat (793097) 1000000)), ((mkRat (194809) 1000000), (mkRat (105443) 250000)), ((mkRat (879873) 1000000), 1), ((mkRat (273497) 500000), (mkRat (13476) 15625)), ((mkRat (562567) 1000000), (mkRat (193233) 250000)), ((mkRat (780751) 1000000), 1), ((mkRat (413943) 1000000), (mkRat (712653) 1000000)), ((mkRat (64813) 125000), (mkRat (796119) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox4 bittt_node_rmpppmmmmpppmmmmpStage1CutData5 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData6 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox6 : Box := [((mkRat (711397) 1000000), (mkRat (932017) 1000000)), ((mkRat (453223) 1000000), (mkRat (691543) 1000000)), ((mkRat (126233) 1000000), (mkRat (400131) 1000000)), ((mkRat (48373) 500000), (mkRat (33429) 125000)), ((mkRat (132187) 1000000), (mkRat (324547) 1000000)), ((mkRat (101263) 250000), (mkRat (625377) 1000000)), ((mkRat (141881) 250000), (mkRat (379683) 500000)), ((mkRat (194809) 1000000), (mkRat (105443) 250000)), ((mkRat (879873) 1000000), 1), ((mkRat (273497) 500000), (mkRat (13476) 15625)), ((mkRat (562567) 1000000), (mkRat (193233) 250000)), ((mkRat (780751) 1000000), 1), ((mkRat (413943) 1000000), (mkRat (125933) 200000)), ((mkRat (64813) 125000), (mkRat (796119) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox5 bittt_node_rmpppmmmmpppmmmmpStage1CutData6 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData7 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox7 : Box := [((mkRat (711397) 1000000), (mkRat (932017) 1000000)), ((mkRat (453223) 1000000), (mkRat (691543) 1000000)), ((mkRat (134481) 1000000), (mkRat (399943) 1000000)), ((mkRat (48373) 500000), (mkRat (33429) 125000)), ((mkRat (132187) 1000000), (mkRat (78749) 250000)), ((mkRat (101263) 250000), (mkRat (625377) 1000000)), ((mkRat (141881) 250000), (mkRat (379683) 500000)), ((mkRat (194809) 1000000), (mkRat (105443) 250000)), ((mkRat (879873) 1000000), 1), ((mkRat (273497) 500000), (mkRat (13476) 15625)), ((mkRat (562567) 1000000), (mkRat (193233) 250000)), ((mkRat (394673) 500000), 1), ((mkRat (413943) 1000000), (mkRat (125933) 200000)), ((mkRat (116611) 200000), (mkRat (796119) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox6 bittt_node_rmpppmmmmpppmmmmpStage1CutData7 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData8 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox8 : Box := [((mkRat (711397) 1000000), (mkRat (932017) 1000000)), ((mkRat (453223) 1000000), (mkRat (665809) 1000000)), ((mkRat (134481) 1000000), (mkRat (399943) 1000000)), ((mkRat (99783) 1000000), (mkRat (33429) 125000)), ((mkRat (132187) 1000000), (mkRat (78749) 250000)), ((mkRat (101263) 250000), (mkRat (625377) 1000000)), ((mkRat (141881) 250000), (mkRat (379683) 500000)), ((mkRat (194809) 1000000), (mkRat (105443) 250000)), ((mkRat (905507) 1000000), 1), ((mkRat (273497) 500000), (mkRat (13476) 15625)), ((mkRat (562567) 1000000), (mkRat (183829) 250000)), ((mkRat (413591) 500000), 1), ((mkRat (413943) 1000000), (mkRat (125933) 200000)), ((mkRat (116611) 200000), (mkRat (796119) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox7 bittt_node_rmpppmmmmpppmmmmpStage1CutData8 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData9 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox9 : Box := [((mkRat (711397) 1000000), (mkRat (932017) 1000000)), ((mkRat (453223) 1000000), (mkRat (665809) 1000000)), ((mkRat (134481) 1000000), (mkRat (381949) 1000000)), ((mkRat (99783) 1000000), (mkRat (263471) 1000000)), ((mkRat (132187) 1000000), (mkRat (78749) 250000)), ((mkRat (101263) 250000), (mkRat (625377) 1000000)), ((mkRat (141881) 250000), (mkRat (379683) 500000)), ((mkRat (194809) 1000000), (mkRat (105443) 250000)), ((mkRat (905507) 1000000), 1), ((mkRat (277621) 500000), (mkRat (13476) 15625)), ((mkRat (141401) 250000), (mkRat (183829) 250000)), ((mkRat (413591) 500000), 1), ((mkRat (413943) 1000000), (mkRat (125933) 200000)), ((mkRat (116611) 200000), (mkRat (796119) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox8 bittt_node_rmpppmmmmpppmmmmpStage1CutData9 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData10 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox10 : Box := [((mkRat (711397) 1000000), (mkRat (899401) 1000000)), ((mkRat (453223) 1000000), (mkRat (665809) 1000000)), ((mkRat (134481) 1000000), (mkRat (381949) 1000000)), ((mkRat (99783) 1000000), (mkRat (263471) 1000000)), ((mkRat (132187) 1000000), (mkRat (52511) 200000)), ((mkRat (101263) 250000), (mkRat (290579) 500000)), ((mkRat (141881) 250000), (mkRat (379683) 500000)), ((mkRat (101169) 500000), (mkRat (105443) 250000)), ((mkRat (905507) 1000000), 1), ((mkRat (277621) 500000), (mkRat (853667) 1000000)), ((mkRat (141401) 250000), (mkRat (183829) 250000)), ((mkRat (413591) 500000), 1), ((mkRat (413943) 1000000), (mkRat (125933) 200000)), ((mkRat (116611) 200000), (mkRat (796119) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox9 bittt_node_rmpppmmmmpppmmmmpStage1CutData10 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData11 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox11 : Box := [((mkRat (711397) 1000000), (mkRat (899401) 1000000)), ((mkRat (453223) 1000000), (mkRat (665809) 1000000)), ((mkRat (134481) 1000000), (mkRat (381949) 1000000)), ((mkRat (99783) 1000000), (mkRat (263471) 1000000)), ((mkRat (132187) 1000000), (mkRat (52511) 200000)), ((mkRat (101263) 250000), (mkRat (290579) 500000)), ((mkRat (141881) 250000), (mkRat (379683) 500000)), ((mkRat (101169) 500000), (mkRat (205557) 500000)), ((mkRat (905507) 1000000), 1), ((mkRat (277621) 500000), (mkRat (853667) 1000000)), ((mkRat (22759) 40000), (mkRat (183829) 250000)), ((mkRat (413591) 500000), 1), ((mkRat (108213) 250000), (mkRat (125933) 200000)), ((mkRat (11877) 20000), (mkRat (783077) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox10 bittt_node_rmpppmmmmpppmmmmpStage1CutData11 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData12 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox12 : Box := [((mkRat (711397) 1000000), (mkRat (899401) 1000000)), ((mkRat (453223) 1000000), (mkRat (665809) 1000000)), ((mkRat (134481) 1000000), (mkRat (381949) 1000000)), ((mkRat (99783) 1000000), (mkRat (263471) 1000000)), ((mkRat (66791) 500000), (mkRat (52511) 200000)), ((mkRat (25419) 62500), (mkRat (290579) 500000)), ((mkRat (142411) 250000), (mkRat (11304) 15625)), ((mkRat (101169) 500000), (mkRat (18703) 50000)), ((mkRat (905507) 1000000), 1), ((mkRat (277621) 500000), (mkRat (853667) 1000000)), ((mkRat (22759) 40000), (mkRat (183829) 250000)), ((mkRat (413591) 500000), 1), ((mkRat (108213) 250000), (mkRat (125933) 200000)), ((mkRat (11877) 20000), (mkRat (783077) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox11 bittt_node_rmpppmmmmpppmmmmpStage1CutData12 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData13 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox13 : Box := [((mkRat (711397) 1000000), (mkRat (899401) 1000000)), ((mkRat (453223) 1000000), (mkRat (658843) 1000000)), ((mkRat (139679) 1000000), (mkRat (381949) 1000000)), ((mkRat (51701) 500000), (mkRat (263471) 1000000)), ((mkRat (66791) 500000), (mkRat (52511) 200000)), ((mkRat (25419) 62500), (mkRat (290579) 500000)), ((mkRat (142411) 250000), (mkRat (11304) 15625)), ((mkRat (101169) 500000), (mkRat (18703) 50000)), ((mkRat (909967) 1000000), 1), ((mkRat (277621) 500000), (mkRat (853667) 1000000)), ((mkRat (22759) 40000), (mkRat (183829) 250000)), ((mkRat (413591) 500000), 1), ((mkRat (108213) 250000), (mkRat (614201) 1000000)), ((mkRat (11877) 20000), (mkRat (783077) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox12 bittt_node_rmpppmmmmpppmmmmpStage1CutData13 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData14 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox14 : Box := [((mkRat (711397) 1000000), (mkRat (899401) 1000000)), ((mkRat (453223) 1000000), (mkRat (658843) 1000000)), ((mkRat (139679) 1000000), (mkRat (381949) 1000000)), ((mkRat (51701) 500000), (mkRat (52303) 200000)), ((mkRat (66791) 500000), (mkRat (52511) 200000)), ((mkRat (25419) 62500), (mkRat (290579) 500000)), ((mkRat (142411) 250000), (mkRat (11304) 15625)), ((mkRat (101169) 500000), (mkRat (18703) 50000)), ((mkRat (909967) 1000000), 1), ((mkRat (576729) 1000000), (mkRat (853667) 1000000)), ((mkRat (569223) 1000000), (mkRat (365563) 500000)), ((mkRat (835339) 1000000), 1), ((mkRat (108213) 250000), (mkRat (614201) 1000000)), ((mkRat (11877) 20000), (mkRat (783077) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox13 bittt_node_rmpppmmmmpppmmmmpStage1CutData14 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData15 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox15 : Box := [((mkRat (711397) 1000000), (mkRat (893423) 1000000)), ((mkRat (453223) 1000000), (mkRat (658843) 1000000)), ((mkRat (139679) 1000000), (mkRat (374261) 1000000)), ((mkRat (51701) 500000), (mkRat (52303) 200000)), ((mkRat (66791) 500000), (mkRat (254831) 1000000)), ((mkRat (25419) 62500), (mkRat (290579) 500000)), ((mkRat (142411) 250000), (mkRat (11304) 15625)), ((mkRat (101169) 500000), (mkRat (18703) 50000)), ((mkRat (909967) 1000000), 1), ((mkRat (576729) 1000000), (mkRat (425923) 500000)), ((mkRat (569223) 1000000), (mkRat (365563) 500000)), ((mkRat (167153) 200000), 1), ((mkRat (108213) 250000), (mkRat (614201) 1000000)), ((mkRat (11877) 20000), (mkRat (783077) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox14 bittt_node_rmpppmmmmpppmmmmpStage1CutData15 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData16 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 75).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox16 : Box := [((mkRat (711397) 1000000), (mkRat (893423) 1000000)), ((mkRat (453223) 1000000), (mkRat (658843) 1000000)), ((mkRat (139679) 1000000), (mkRat (374261) 1000000)), ((mkRat (51701) 500000), (mkRat (4073) 15625)), ((mkRat (66791) 500000), (mkRat (254831) 1000000)), ((mkRat (25419) 62500), (mkRat (571123) 1000000)), ((mkRat (142411) 250000), (mkRat (11304) 15625)), ((mkRat (102239) 500000), (mkRat (18703) 50000)), ((mkRat (909967) 1000000), 1), ((mkRat (576729) 1000000), (mkRat (425923) 500000)), ((mkRat (17933) 31250), (mkRat (365563) 500000)), ((mkRat (167153) 200000), 1), ((mkRat (108213) 250000), (mkRat (614201) 1000000)), ((mkRat (11877) 20000), (mkRat (780379) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut16_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox15 bittt_node_rmpppmmmmpppmmmmpStage1CutData16 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox16 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData17 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 80).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox17 : Box := [((mkRat (711397) 1000000), (mkRat (893423) 1000000)), ((mkRat (453223) 1000000), (mkRat (658843) 1000000)), ((mkRat (139679) 1000000), (mkRat (374261) 1000000)), ((mkRat (51701) 500000), (mkRat (4073) 15625)), ((mkRat (27029) 200000), (mkRat (254831) 1000000)), ((mkRat (203793) 500000), (mkRat (571123) 1000000)), ((mkRat (142411) 250000), (mkRat (11304) 15625)), ((mkRat (102239) 500000), (mkRat (182353) 500000)), ((mkRat (909967) 1000000), 1), ((mkRat (576729) 1000000), (mkRat (425923) 500000)), ((mkRat (17933) 31250), (mkRat (365563) 500000)), ((mkRat (167153) 200000), 1), ((mkRat (220191) 500000), (mkRat (614201) 1000000)), ((mkRat (613593) 1000000), (mkRat (780379) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut17_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox16 bittt_node_rmpppmmmmpppmmmmpStage1CutData17 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox17 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpStage1CutData18 : List Cut := (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates.drop 85).take 5
def bittt_node_rmpppmmmmpppmmmmpStage1CutBox18 : Box := [((mkRat (711397) 1000000), (mkRat (893423) 1000000)), ((mkRat (453223) 1000000), (mkRat (129401) 200000)), ((mkRat (139679) 1000000), (mkRat (374261) 1000000)), ((mkRat (51701) 500000), (mkRat (4073) 15625)), ((mkRat (27029) 200000), (mkRat (254831) 1000000)), ((mkRat (203793) 500000), (mkRat (571123) 1000000)), ((mkRat (570889) 1000000), (mkRat (713327) 1000000)), ((mkRat (102239) 500000), (mkRat (182353) 500000)), ((mkRat (909967) 1000000), 1), ((mkRat (576729) 1000000), (mkRat (425923) 500000)), ((mkRat (17933) 31250), (mkRat (365563) 500000)), ((mkRat (167153) 200000), 1), ((mkRat (222557) 500000), (mkRat (302823) 500000)), ((mkRat (613593) 1000000), (mkRat (780379) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmpStage1Cut18_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1CutBox17 bittt_node_rmpppmmmmpppmmmmpStage1CutData18 = some bittt_node_rmpppmmmmpppmmmmpStage1CutBox18 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates = some bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmmmpStage1CutData1 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData2 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData3 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData4 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData5 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData6 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData7 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData8 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData9 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData10 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData11 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData12 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData13 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData14 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData15 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData16 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData17 ++ (bittt_node_rmpppmmmmpppmmmmpStage1CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmmmpStage1CutBox18 = bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1Input updates = some bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut15_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut16_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmpStage1Cut17_checked (bittt_node_rmpppmmmmpppmmmmpStage1Cut18_checked)))))))))))))))))))

theorem bittt_node_rmpppmmmmpppmmmmpStage1Coordinate_checked :
    bittt_node_rmpppmmmmpppmmmmpStage1.coordinate.check .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input bittt_node_rmpppmmmmpppmmmmpStage1Facts6 bittt_node_rmpppmmmmpppmmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmmmpStage1Factors_checked bittt_node_rmpppmmmmpppmmmmpStage1Cuts_checked

theorem bittt_node_rmpppmmmmpppmmmmpStage1_checked : bittt_node_rmpppmmmmpppmmmmpStage1.check .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmmmpStage1Signs_checked bittt_node_rmpppmmmmpppmmmmpStage1Area_checked (bittt_node_rmpppmmmmpppmmmmpStage1Records_eq ▸ bittt_node_rmpppmmmmpppmmmmpStage1Coordinate_checked)

def bittt_node_rmpppmmmmpppmmmmpEndInput : Box := [((mkRat (711397) 1000000), (mkRat (893423) 1000000)), ((mkRat (453223) 1000000), (mkRat (129401) 200000)), ((mkRat (139679) 1000000), (mkRat (374261) 1000000)), ((mkRat (51701) 500000), (mkRat (4073) 15625)), ((mkRat (27029) 200000), (mkRat (254831) 1000000)), ((mkRat (203793) 500000), (mkRat (571123) 1000000)), ((mkRat (570889) 1000000), (mkRat (713327) 1000000)), ((mkRat (102239) 500000), (mkRat (182353) 500000)), ((mkRat (909967) 1000000), 1), ((mkRat (576729) 1000000), (mkRat (425923) 500000)), ((mkRat (17933) 31250), (mkRat (365563) 500000)), ((mkRat (167153) 200000), 1), ((mkRat (222557) 500000), (mkRat (302823) 500000)), ((mkRat (613593) 1000000), (mkRat (780379) 1000000))]

def bittt_node_rmpppmmmmpppmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))

def bittt_node_rmpppmmmmpppmmmmpEndSignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmmpEndFacts1 : List SFact := bittt_node_rmpppmmmmpppmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpEndFacts0
theorem bittt_node_rmpppmmmmpppmmmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts0 bittt_node_rmpppmmmmpppmmmmpEndSignData1 = some bittt_node_rmpppmmmmpppmmmmpEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpEndSignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmmpEndFacts2 : List SFact := bittt_node_rmpppmmmmpppmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpEndFacts1
theorem bittt_node_rmpppmmmmpppmmmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts1 bittt_node_rmpppmmmmpppmmmmpEndSignData2 = some bittt_node_rmpppmmmmpppmmmmpEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpEndSignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmmpEndFacts3 : List SFact := bittt_node_rmpppmmmmpppmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpEndFacts2
theorem bittt_node_rmpppmmmmpppmmmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts2 bittt_node_rmpppmmmmpppmmmmpEndSignData3 = some bittt_node_rmpppmmmmpppmmmmpEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpEndSignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmmpEndFacts4 : List SFact := bittt_node_rmpppmmmmpppmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpEndFacts3
theorem bittt_node_rmpppmmmmpppmmmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts3 bittt_node_rmpppmmmmpppmmmmpEndSignData4 = some bittt_node_rmpppmmmmpppmmmmpEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpEndSignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpEnd.signs.drop 32).take 8
def bittt_node_rmpppmmmmpppmmmmpEndFacts5 : List SFact := bittt_node_rmpppmmmmpppmmmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpEndFacts4
theorem bittt_node_rmpppmmmmpppmmmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts4 bittt_node_rmpppmmmmpppmmmmpEndSignData5 = some bittt_node_rmpppmmmmpppmmmmpEndFacts5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmpEndSignData6 : List SignStep := (bittt_node_rmpppmmmmpppmmmmpEnd.signs.drop 40).take 2
def bittt_node_rmpppmmmmpppmmmmpEndFacts6 : List SFact := bittt_node_rmpppmmmmpppmmmmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmpEndFacts5
theorem bittt_node_rmpppmmmmpppmmmmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts5 bittt_node_rmpppmmmmpppmmmmpEndSignData6 = some bittt_node_rmpppmmmmpppmmmmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts0 bittt_node_rmpppmmmmpppmmmmpEnd.signs = some bittt_node_rmpppmmmmpppmmmmpEndFacts6 := by
  let chunks := bittt_node_rmpppmmmmpppmmmmpEndSignData1 ++ (bittt_node_rmpppmmmmpppmmmmpEndSignData2 ++ (bittt_node_rmpppmmmmpppmmmmpEndSignData3 ++ (bittt_node_rmpppmmmmpppmmmmpEndSignData4 ++ (bittt_node_rmpppmmmmpppmmmmpEndSignData5 ++ (bittt_node_rmpppmmmmpppmmmmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts0 steps = some bittt_node_rmpppmmmmpppmmmmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmmpEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmpEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmpEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmpEndSigns4_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmpEndSigns5_checked (bittt_node_rmpppmmmmpppmmmmpEndSigns6_checked))))))

theorem bittt_node_rmpppmmmmpppmmmmpEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndSeeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndSeeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndSeeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndSeeds9_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpEnd.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndSeeds10_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpEnd.area.seeds (80,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndSeeds11_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpEnd.area.seeds (88,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndSeeds12_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmpEnd.area.seeds (96,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndSeeds_checked : bittt_node_rmpppmmmmpppmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 8), (88, 8), (96, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmpEndSeeds0_checked, bittt_node_rmpppmmmmpppmmmmpEndSeeds1_checked, bittt_node_rmpppmmmmpppmmmmpEndSeeds2_checked, bittt_node_rmpppmmmmpppmmmmpEndSeeds3_checked, bittt_node_rmpppmmmmpppmmmmpEndSeeds4_checked, bittt_node_rmpppmmmmpppmmmmpEndSeeds5_checked, bittt_node_rmpppmmmmpppmmmmpEndSeeds6_checked, bittt_node_rmpppmmmmpppmmmmpEndSeeds7_checked, bittt_node_rmpppmmmmpppmmmmpEndSeeds8_checked, bittt_node_rmpppmmmmpppmmmmpEndSeeds9_checked, bittt_node_rmpppmmmmpppmmmmpEndSeeds10_checked, bittt_node_rmpppmmmmpppmmmmpEndSeeds11_checked, bittt_node_rmpppmmmmpppmmmmpEndSeeds12_checked]

def bittt_node_rmpppmmmmpppmmmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (711397) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (12757482401) 31250000000))⟩,
    ⟨19, true, ((mkRat (158326382129) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (453223) 1000000))⟩,
    ⟨25, true, ((mkRat (92363674839) 500000000000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨29, true, ((mkRat (278094460239) 1000000000000))⟩,
    ⟨34, true, ((mkRat (14100634947) 15625000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (193461661197) 500000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (7434693087) 15625000000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (34936992317) 250000000000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (34149259541) 100000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨128, true, ((mkRat (29037867181) 62500000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (115514032187) 1000000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (406957607107) 1000000000000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨259, true, ((mkRat (117100706049) 1000000000000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (254252711737) 1000000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (10365515599) 100000000000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (4197419199) 31250000000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (279) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (115609829623) 200000000000))⟩,
    ⟨13, false, ((mkRat (893423) 1000000))⟩,
    ⟨18, false, ((mkRat (326602392149) 500000000000))⟩,
    ⟨19, false, ((mkRat (270549033129) 500000000000))⟩,
    ⟨23, false, ((mkRat (48429747661) 200000000000))⟩,
    ⟨24, false, ((mkRat (129401) 200000))⟩,
    ⟨26, false, ((mkRat (23596660553) 100000000000))⟩,
    ⟨28, false, ((mkRat (129401) 200000))⟩,
    ⟨34, false, ((mkRat (492778456021) 500000000000))⟩,
    ⟨35, false, ((mkRat (110449216309) 200000000000))⟩,
    ⟨38, false, ((mkRat (28745136493) 31250000000))⟩,
    ⟨45, false, ((mkRat (53171448107) 250000000000))⟩,
    ⟨46, false, ((mkRat (173045891461) 250000000000))⟩,
    ⟨47, false, ((mkRat (470182533971) 500000000000))⟩,
    ⟨49, false, ((mkRat (271099628307) 500000000000))⟩,
    ⟨68, false, ((mkRat (2328070597) 3906250000))⟩,
    ⟨78, false, ((mkRat (20907518843) 31250000000))⟩,
    ⟨123, false, ((mkRat (329063420437) 500000000000))⟩,
    ⟨127, false, ((mkRat (874579347329) 1000000000000))⟩,
    ⟨128, false, ((mkRat (722160636183) 1000000000000))⟩,
    ⟨137, false, ((mkRat (712167) 1000000))⟩,
    ⟨157, false, ((mkRat (96043615267) 200000000000))⟩,
    ⟨178, false, ((mkRat (48382784521) 125000000000))⟩,
    ⟨234, false, ((mkRat (677701357281) 1000000000000))⟩,
    ⟨235, false, ((mkRat (431321110929) 1000000000000))⟩,
    ⟨238, false, ((mkRat (529927103193) 1000000000000))⟩,
    ⟨239, false, ((mkRat (107432042733) 250000000000))⟩,
    ⟨247, false, ((mkRat (422385309783) 500000000000))⟩,
    ⟨248, false, ((mkRat (156931) 250000))⟩,
    ⟨257, false, ((mkRat (127525891389) 200000000000))⟩,
    ⟨258, false, ((mkRat (559903437883) 1000000000000))⟩,
    ⟨278, false, ((mkRat (477204450543) 1000000000000))⟩,
    ⟨347, false, ((mkRat (319263753933) 500000000000))⟩,
    ⟨348, false, ((mkRat (135011034851) 250000000000))⟩,
    ⟨358, false, ((mkRat (672019691737) 1000000000000))⟩,
    ⟨367, false, ((mkRat (305598693537) 1000000000000))⟩,
    ⟨478, false, ((mkRat (66424341301) 250000000000))⟩,
    ⟨578, false, ((mkRat (438147315297) 1000000000000))⟩,
    ⟨28, true, ((mkRat (232047) 500000))⟩,
    ⟨29, false, ((mkRat (92201) 200000))⟩,
    ⟨35, true, ((mkRat (325747) 1000000))⟩,
    ⟨48, true, ((mkRat (320317) 1000000))⟩,
    ⟨238, true, ((mkRat (57931) 200000))⟩,
    ⟨258, true, ((mkRat (3031) 10000))⟩,
    ⟨678, false, ((mkRat (58241) 200000))⟩,
    ⟨15, true, ((mkRat (97867) 1000000))⟩,
    ⟨147, true, ((mkRat (112049) 1000000))⟩,
    ⟨124, true, ((mkRat (156101) 1000000))⟩,
    ⟨278, true, ((mkRat (29287) 100000))⟩,
    ⟨26, true, ((mkRat (144817) 1000000))⟩,
    ⟨257, true, ((mkRat (307349) 1000000))⟩,
    ⟨126, true, ((mkRat (112897) 500000))⟩,
    ⟨246, true, ((mkRat (189623) 1000000))⟩,
    ⟨256, true, ((mkRat (118967) 1000000))⟩,
    ⟨346, true, ((mkRat (19479) 100000))⟩,
    ⟨357, true, ((mkRat (164191) 1000000))⟩,
    ⟨368, true, ((mkRat (10241) 62500))⟩,
    ⟨134, true, ((mkRat (170741) 1000000))⟩,
    ⟨147, true, ((mkRat (62973) 500000))⟩,
    ⟨57, true, ((mkRat (157961) 1000000))⟩,
    ⟨567, true, ((mkRat (27889) 250000))⟩,
    ⟨256, true, ((mkRat (15591) 125000))⟩,
    ⟨79, true, ((mkRat (2578) 15625))⟩,
    ⟨479, true, ((mkRat (4559) 40000))⟩,
    ⟨189, true, ((mkRat (62731) 500000))⟩,
    ⟨389, true, ((mkRat (141389) 1000000))⟩,
    ⟨489, true, ((mkRat (93519) 1000000))⟩,
    ⟨789, true, ((mkRat (94987) 1000000))⟩,
    ⟨245, true, ((mkRat (80267) 500000))⟩,
    ⟨135, true, ((mkRat (43781) 200000))⟩,
    ⟨156, true, ((mkRat (118777) 1000000))⟩,
    ⟨159, true, ((mkRat (108457) 1000000))⟩,
    ⟨345, true, ((mkRat (144049) 500000))⟩,
    ⟨137, true, ((mkRat (45463) 125000))⟩,
    ⟨249, true, ((mkRat (193111) 1000000))⟩,
    ⟨139, true, ((mkRat (14303) 100000))⟩,
    ⟨56, true, ((mkRat (95903) 500000))⟩,
    ⟨379, true, ((mkRat (28429) 200000))⟩,
    ⟨347, true, ((mkRat (326447) 1000000))⟩,
    ⟨68, true, ((mkRat (316853) 1000000))⟩,
    ⟨29, true, ((mkRat (305409) 1000000))⟩,
    ⟨348, true, ((mkRat (89443) 250000))⟩,
    ⟨69, true, ((mkRat (60879) 250000))⟩,
    ⟨259, true, ((mkRat (17189) 100000))⟩,
    ⟨678, true, ((mkRat (178073) 1000000))⟩,
    ⟨679, true, ((mkRat (17219) 125000))⟩,
    ⟨569, true, ((mkRat (131203) 1000000))⟩,
    ⟨136, true, ((mkRat (155479) 1000000))⟩,
    ⟨139, true, ((mkRat (9083) 62500))⟩,
    ⟨459, true, ((mkRat (22491) 200000))⟩,
    ⟨567, true, ((mkRat (37483) 200000))⟩,
    ⟨389, true, ((mkRat (79993) 500000))⟩,
    ⟨37, true, ((mkRat (144261) 500000))⟩,
    ⟨48, true, ((mkRat (21273) 62500))⟩,
    ⟨39, true, ((mkRat (453241) 1000000))⟩,
    ⟨35, true, ((mkRat (188903) 500000))⟩,
    ⟨38, true, ((mkRat (706227) 1000000))⟩,
    ⟨49, true, ((mkRat (59691) 200000))⟩,
    ⟨68, true, ((mkRat (107379) 250000))⟩,
    ⟨123, true, ((mkRat (474273) 1000000))⟩,
    ⟨167, false, ((mkRat (277893) 500000))⟩,
    ⟨137, false, ((mkRat (352953) 500000))⟩,
    ⟨137, true, ((mkRat (380473) 1000000))⟩,
    ⟨138, true, ((mkRat (53847) 125000))⟩,
    ⟨157, true, ((mkRat (294457) 1000000))⟩,
    ⟨234, true, ((mkRat (477413) 1000000))⟩,
    ⟨235, true, ((mkRat (38841) 125000))⟩,
    ⟨238, true, ((mkRat (10933) 31250))⟩,
    ⟨248, true, ((mkRat (37963) 100000))⟩,
    ⟨257, true, ((mkRat (405143) 1000000))⟩,
    ⟨258, true, ((mkRat (35789) 100000))⟩,
    ⟨278, true, ((mkRat (364073) 1000000))⟩,
    ⟨279, true, ((mkRat (40469) 125000))⟩,
    ⟨347, true, ((mkRat (1091) 3125))⟩,
    ⟨359, false, ((mkRat (209517) 500000))⟩,
    ⟨457, true, ((mkRat (31943) 100000))⟩,
    ⟨568, true, ((mkRat (317203) 1000000))⟩,
    ⟨578, true, ((mkRat (280987) 1000000))⟩,
    ⟨129, true, ((mkRat (137523) 500000))⟩,
    ⟨159, true, ((mkRat (64619) 500000))⟩,
    ⟨178, true, ((mkRat (29817) 200000))⟩,
    ⟨158, true, ((mkRat (84171) 500000))⟩,
    ⟨345, true, ((mkRat (170191) 500000))⟩,
    ⟨359, true, ((mkRat (108749) 500000))⟩,
    ⟨456, true, ((mkRat (186029) 1000000))⟩,
    ⟨458, true, ((mkRat (182613) 1000000))⟩,
    ⟨459, true, ((mkRat (7167) 50000))⟩,
    ⟨256, true, ((mkRat (128199) 1000000))⟩,
    ⟨358, true, ((mkRat (220269) 500000))⟩,
    ⟨149, true, ((mkRat (10207) 100000))⟩,
    ⟨239, false, ((mkRat (412391) 1000000))⟩,
    ⟨249, false, ((mkRat (382121) 1000000))⟩,
    ⟨35, false, ((mkRat (22087) 40000))⟩,
    ⟨46, false, ((mkRat (344697) 500000))⟩,
    ⟨136, true, ((mkRat (31337) 200000))⟩,
    ⟨169, true, ((mkRat (20799) 125000))⟩,
    ⟨346, true, ((mkRat (104661) 500000))⟩,
    ⟨368, true, ((mkRat (193143) 1000000))⟩,
    ⟨369, true, ((mkRat (112969) 1000000))⟩,
    ⟨469, true, ((mkRat (68041) 500000))⟩,
    ⟨258, false, ((mkRat (270907) 500000))⟩,
    ⟨49, false, ((mkRat (526639) 1000000))⟩,
    ⟨379, true, ((mkRat (37683) 250000))⟩,
    ⟨479, true, ((mkRat (6021) 50000))⟩,
    ⟨489, true, ((mkRat (63941) 500000))⟩,
    ⟨259, true, ((mkRat (192339) 1000000))⟩,
    ⟨126, false, ((mkRat (354269) 1000000))⟩,
    ⟨167, true, ((mkRat (406171) 1000000))⟩,
    ⟨467, true, ((mkRat (204509) 500000))⟩,
    ⟨678, true, ((mkRat (9599) 50000))⟩,
    ⟨679, true, ((mkRat (159913) 1000000))⟩,
    ⟨456, true, ((mkRat (195971) 1000000))⟩,
    ⟨146, true, ((mkRat (132357) 1000000))⟩,
    ⟨149, true, ((mkRat (103831) 1000000))⟩,
    ⟨789, true, ((mkRat (110721) 1000000))⟩,
    ⟨68, false, ((mkRat (52979) 100000))⟩,
    ⟨136, false, ((mkRat (243509) 1000000))⟩,
    ⟨156, true, ((mkRat (146943) 1000000))⟩,
    ⟨167, false, ((mkRat (504641) 1000000))⟩,
    ⟨168, false, ((mkRat (516117) 1000000))⟩,
    ⟨246, true, ((mkRat (104617) 500000))⟩,
    ⟨256, true, ((mkRat (148703) 1000000))⟩,
    ⟨346, false, ((mkRat (17237) 62500))⟩,
    ⟨467, false, ((mkRat (497381) 1000000))⟩,
    ⟨468, false, ((mkRat (434837) 1000000))⟩,
    ⟨567, false, ((mkRat (334341) 1000000))⟩,
    ⟨568, false, ((mkRat (20801) 50000))⟩,
    ⟨169, true, ((mkRat (7073) 40000))⟩,
    ⟨259, true, ((mkRat (115043) 500000))⟩,
    ⟨569, true, ((mkRat (81057) 500000))⟩,
    ⟨129, true, ((mkRat (320141) 1000000))⟩,
    ⟨159, true, ((mkRat (80589) 500000))⟩,
    ⟨249, true, ((mkRat (240533) 1000000))⟩,
    ⟨129, false, ((mkRat (457693) 1000000))⟩,
    ⟨369, true, ((mkRat (7141) 62500))⟩,
    ⟨46, false, ((mkRat (136647) 200000))⟩,
    ⟨38, true, ((mkRat (715659) 1000000))⟩,
    ⟨69, false, ((mkRat (34379) 100000))⟩,
    ⟨123, true, ((mkRat (475479) 1000000))⟩,
    ⟨127, true, ((mkRat (736893) 1000000))⟩,
    ⟨137, true, ((mkRat (19453) 50000))⟩,
    ⟨157, true, ((mkRat (173589) 500000))⟩,
    ⟨167, true, ((mkRat (214869) 500000))⟩,
    ⟨234, true, ((mkRat (127889) 250000))⟩,
    ⟨235, true, ((mkRat (334703) 1000000))⟩,
    ⟨238, true, ((mkRat (379143) 1000000))⟩,
    ⟨239, true, ((mkRat (9383) 31250))⟩,
    ⟨247, true, ((mkRat (177813) 250000))⟩,
    ⟨248, true, ((mkRat (92283) 200000))⟩,
    ⟨258, true, ((mkRat (208043) 500000))⟩,
    ⟨278, true, ((mkRat (18899) 50000))⟩,
    ⟨279, true, ((mkRat (345913) 1000000))⟩,
    ⟨347, true, ((mkRat (45519) 125000))⟩,
    ⟨358, true, ((mkRat (117621) 250000))⟩,
    ⟨467, true, ((mkRat (83283) 200000))⟩,
    ⟨468, true, ((mkRat (89241) 250000))⟩,
    ⟨568, true, ((mkRat (174057) 500000))⟩,
    ⟨124, true, ((mkRat (167099) 1000000))⟩,
    ⟨246, true, ((mkRat (45707) 200000))⟩,
    ⟨35, true, ((mkRat (419093) 1000000))⟩,
    ⟨357, true, ((mkRat (7953) 31250))⟩,
    ⟨367, true, ((mkRat (95641) 1000000))⟩,
    ⟨368, true, ((mkRat (7991) 40000))⟩,
    ⟨134, true, ((mkRat (97173) 500000))⟩,
    ⟨147, true, ((mkRat (130131) 1000000))⟩,
    ⟨249, true, ((mkRat (124963) 500000))⟩,
    ⟨136, true, ((mkRat (161569) 1000000))⟩,
    ⟨567, true, ((mkRat (221837) 1000000))⟩,
    ⟨236, true, ((mkRat (11793) 125000))⟩,
    ⟨246, true, ((mkRat (61747) 250000))⟩,
    ⟨256, true, ((mkRat (182021) 1000000))⟩,
    ⟨139, true, ((mkRat (159501) 1000000))⟩,
    ⟨479, true, ((mkRat (16157) 125000))⟩,
    ⟨245, true, ((mkRat (182003) 1000000))⟩,
    ⟨135, true, ((mkRat (246171) 1000000))⟩,
    ⟨679, true, ((mkRat (81219) 500000))⟩,
    ⟨146, true, ((mkRat (138387) 1000000))⟩,
    ⟨156, true, ((mkRat (78793) 500000))⟩,
    ⟨159, true, ((mkRat (166311) 1000000))⟩,
    ⟨56, true, ((mkRat (239909) 1000000))⟩,
    ⟨139, true, ((mkRat (86067) 500000))⟩,
    ⟨136, true, ((mkRat (83183) 500000))⟩,
    ⟨359, true, ((mkRat (43639) 200000))⟩,
    ⟨479, true, ((mkRat (32631) 250000))⟩,
    ⟨69, true, ((mkRat (13271) 50000))⟩,
    ⟨348, true, ((mkRat (416937) 1000000))⟩,
    ⟨347, true, ((mkRat (400557) 1000000))⟩,
    ⟨678, true, ((mkRat (29727) 125000))⟩,
    ⟨679, true, ((mkRat (22063) 125000))⟩,
    ⟨15, true, ((mkRat (118821) 1000000))⟩,
    ⟨25, true, ((mkRat (123009) 500000))⟩,
    ⟨129, true, ((mkRat (344037) 1000000))⟩,
    ⟨489, true, ((mkRat (130899) 1000000))⟩,
    ⟨459, true, ((mkRat (180023) 1000000))⟩,
    ⟨479, true, ((mkRat (135613) 1000000))⟩,
    ⟨379, true, ((mkRat (99417) 500000))⟩,
    ⟨679, true, ((mkRat (44709) 250000))⟩,
    ⟨389, true, ((mkRat (169147) 1000000))⟩,
    ⟨35, true, ((mkRat (425909) 1000000))⟩,
    ⟨39, true, ((mkRat (118169) 250000))⟩,
    ⟨38, true, ((mkRat (734823) 1000000))⟩,
    ⟨49, true, ((mkRat (366023) 1000000))⟩,
    ⟨68, true, ((mkRat (22571) 50000))⟩,
    ⟨234, true, ((mkRat (275327) 500000))⟩,
    ⟨238, true, ((mkRat (387119) 1000000))⟩,
    ⟨279, true, ((mkRat (91209) 250000))⟩,
    ⟨345, true, ((mkRat (381509) 1000000))⟩,
    ⟨358, true, ((mkRat (248133) 500000))⟩,
    ⟨35, false, ((mkRat (63881) 125000))⟩,
    ⟨368, true, ((mkRat (7001) 31250))⟩,
    ⟨469, true, ((mkRat (3963) 25000))⟩,
    ⟨146, true, ((mkRat (8921) 62500))⟩,
    ⟨469, false, ((mkRat (151199) 1000000))⟩]
theorem bittt_node_rmpppmmmmpppmmmmpEndRecords_eq : bittt_node_rmpppmmmmpppmmmmpEndRecords = bittt_node_rmpppmmmmpppmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmmpEndArea0_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea1_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea2_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea3_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea4_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea5_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea6_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea7_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea8_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea9_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea10_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea11_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea12_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea13_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea14_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea15_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea16_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea17_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 bittt_node_rmpppmmmmpppmmmmpEndRecords (204,11) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmpEndArea_checked :
    bittt_node_rmpppmmmmpppmmmmpEnd.area.check .bittt bittt_node_rmpppmmmmpppmmmmpEndInput bittt_node_rmpppmmmmpppmmmmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 11)] bittt_node_rmpppmmmmpppmmmmpEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmpEndArea0_checked, bittt_node_rmpppmmmmpppmmmmpEndArea1_checked, bittt_node_rmpppmmmmpppmmmmpEndArea2_checked, bittt_node_rmpppmmmmpppmmmmpEndArea3_checked, bittt_node_rmpppmmmmpppmmmmpEndArea4_checked, bittt_node_rmpppmmmmpppmmmmpEndArea5_checked, bittt_node_rmpppmmmmpppmmmmpEndArea6_checked, bittt_node_rmpppmmmmpppmmmmpEndArea7_checked, bittt_node_rmpppmmmmpppmmmmpEndArea8_checked, bittt_node_rmpppmmmmpppmmmmpEndArea9_checked, bittt_node_rmpppmmmmpppmmmmpEndArea10_checked, bittt_node_rmpppmmmmpppmmmmpEndArea11_checked, bittt_node_rmpppmmmmpppmmmmpEndArea12_checked, bittt_node_rmpppmmmmpppmmmmpEndArea13_checked, bittt_node_rmpppmmmmpppmmmmpEndArea14_checked, bittt_node_rmpppmmmmpppmmmmpEndArea15_checked, bittt_node_rmpppmmmmpppmmmmpEndArea16_checked, bittt_node_rmpppmmmmpppmmmmpEndArea17_checked]

theorem bittt_node_rmpppmmmmpppmmmmpEnd_checked : bittt_node_rmpppmmmmpppmmmmpEnd.check .bittt bittt_node_rmpppmmmmpppmmmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppmmmmpppmmmmpEndSigns_checked bittt_node_rmpppmmmmpppmmmmpEndArea_checked
  rw [← bittt_node_rmpppmmmmpppmmmmpEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmp : Branch :=
  .refine bittt_node_rmpppmmmmpppmmmmpStage0 (.refine bittt_node_rmpppmmmmpppmmmmpStage1 (.area bittt_node_rmpppmmmmpppmmmmpEnd))

theorem bittt_node_rmpppmmmmpppmmmmp_checked : bittt_node_rmpppmmmmpppmmmmp.check .bittt [((mkRat (347) 500), (mkRat (978187) 1000000)), ((mkRat (31849) 100000), (mkRat (960471) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (152163) 500000)), ((mkRat (120629) 1000000), (mkRat (284287) 500000)), ((mkRat (290673) 1000000), (mkRat (758511) 1000000)), ((mkRat (312399) 1000000), (mkRat (907) 1000)), ((mkRat (7703) 62500), (mkRat (622603) 1000000)), ((mkRat (81549) 100000), 1), ((mkRat (25321) 62500), (mkRat (881751) 1000000)), ((mkRat (431651) 1000000), (mkRat (440763) 500000)), ((mkRat (735793) 1000000), 1), ((mkRat (348349) 1000000), (mkRat (220381) 250000)), ((mkRat (158921) 500000), (mkRat (106247) 125000))] (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  change bittt_node_rmpppmmmmpppmmmmpStage0.check .bittt bittt_node_rmpppmmmmpppmmmmpStage0Input (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) && (bittt_node_rmpppmmmmpppmmmmpStage1.check .bittt bittt_node_rmpppmmmmpppmmmmpStage1Input (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) && (bittt_node_rmpppmmmmpppmmmmpEnd.check .bittt bittt_node_rmpppmmmmpppmmmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))) = true
  rw [bittt_node_rmpppmmmmpppmmmmpStage0_checked, bittt_node_rmpppmmmmpppmmmmpStage1_checked, bittt_node_rmpppmmmmpppmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
