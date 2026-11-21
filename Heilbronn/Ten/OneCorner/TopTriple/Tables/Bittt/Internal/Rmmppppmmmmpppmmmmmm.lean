module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmpppmmmmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-18353418267) 100000000000)),
    .box (0, 3, 6) true ((mkRat (-15208228627) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-295347973693) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-27915319777) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-25931421501) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-9704739111) 250000000000)),
    .box (1, 3, 5) false ((mkRat (-2057853723) 25000000000)),
    .box (1, 5, 6) true ((mkRat (387231637) 25000000000)),
    .box (1, 5, 7) true ((mkRat (-192392687) 1562500000)),
    .box (1, 5, 8) true ((mkRat (-503236033) 3906250000)),
    .box (1, 5, 9) true ((mkRat (-172375739) 4000000000)),
    .box (1, 6, 7) true ((mkRat (24097404163) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-5040017323) 31250000000)),
    .box (1, 8, 9) false ((mkRat (-946412371) 125000000000)),
    .box (2, 4, 5) true ((mkRat (-6963780359) 100000000000)),
    .box (2, 5, 6) false ((mkRat (900332361) 12500000000)),
    .box (2, 5, 7) false ((mkRat (-3140169519) 15625000000)),
    .box (2, 5, 8) false ((mkRat (-11535852121) 50000000000)),
    .box (2, 5, 9) false ((mkRat (-10312224111) 100000000000)),
    .box (3, 4, 5) true ((mkRat (-182893589951) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-42087763027) 100000000000)),
    .box (3, 5, 9) false ((mkRat (-3184295777) 62500000000)),
    .box (3, 6, 8) false ((mkRat (8080252691) 200000000000)),
    .box (4, 5, 7) true ((mkRat (-14460101487) 50000000000)),
    .box (4, 5, 9) true ((mkRat (-23112386457) 250000000000)),
    .box (4, 6, 7) true ((mkRat (6461797363) 250000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (169880393363) 250000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (37826123) 125000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (43783) 100000))),
    (.floor (0, 2, 6) true, ((mkRat (2667304143) 25000000000))),
    (.floor (0, 2, 8) true, ((mkRat (39940735269) 100000000000))),
    (.floor (0, 3, 4) true, ((mkRat (469413071677) 500000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (145105450347) 200000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (17545704647) 125000000000))),
    (.floor (1, 3, 4) true, ((mkRat (179055420179) 1000000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (36953688971) 100000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (182893589951) 500000000000))),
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
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (111473) 125000))),
    (.cap (0, 1, 5) false .box, ((mkRat (2271931213) 12500000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (111473) 125000))),
    (.cap (0, 1, 8) false .box, ((mkRat (19599294333) 25000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (41993) 50000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247113521273) 250000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (29993416403) 62500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (98393573233) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (23577619777) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (475464148803) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (783986334633) 1000000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (146430137831) 250000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (40937690757) 50000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (165896161369) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (193709) 250000))),
    (.cap (3, 4, 5) true .box, ((mkRat (175723452883) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (689034801633) 1000000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (169880393363) 250000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (385756318501) 500000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (292681611983) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (691075153943) 1000000000000)))], #[⟨.relation (.plucker ⟨0, 1, 5, 7, 8⟩), [3, 15, 2, 18, 57], ⟨areaIndex (0, 5, 7), true, ((mkRat (115423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [6, 15, 8, 12, 64], ⟨areaIndex (0, 2, 5), true, ((mkRat (24829) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 15, 11, 12, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (197433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 15, 11, 12, 60], ⟨areaIndex (0, 4, 8), true, ((mkRat (322539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 10, 23, 9, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (58289) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [79, 77, 38, 9, 69], ⟨areaIndex (0, 3, 6), true, ((mkRat (156961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [39, 23, 38, 24, 65], ⟨areaIndex (3, 6, 8), true, ((mkRat (168867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [33, 26, 46, 20, 68], ⟨areaIndex (1, 4, 7), true, ((mkRat (20029) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [35, 15, 39, 12, 60], ⟨areaIndex (4, 5, 8), true, ((mkRat (102689) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [22, 78, 39, 1, 24, 12, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (191103) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [49, 80, 43, 14, 39, 17, 71], ⟨areaIndex (0, 6, 8), true, ((mkRat (34431) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [22, 17, 38, 3, 23, 75, 61], ⟨areaIndex (1, 5, 6), true, ((mkRat (64297) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [35, 17, 38, 13, 79, 75, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (71153) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [22, 48, 39, 27, 84, 37, 66], ⟨areaIndex (4, 5, 9), true, ((mkRat (132227) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [77, 53, 15, 44, 11, 50, 72], ⟨areaIndex (0, 7, 9), true, ((mkRat (61233) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [86, 2, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (157297) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [59, 77, 12], ⟨areaIndex (3, 4, 5), false, ((mkRat (349011) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [41, 80, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (342961) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [83, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (195689) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [88, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (318227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [89, 19, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (154233) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [38, 23, 86], ⟨areaIndex (1, 3, 5), true, ((mkRat (157297) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [96, 73], ⟨areaIndex (1, 5, 9), true, ((mkRat (67291) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [49, 67], ⟨areaIndex (1, 7, 8), true, ((mkRat (49011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [54, 96, 77, 2, 9, 21], ⟨areaIndex (3, 4, 5), true, ((mkRat (37083) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [54, 96, 77, 2, 93, 26, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (43531) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 96, 77, 2, 94, 27, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (172453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [54, 23, 80, 90, 9, 21], ⟨areaIndex (3, 4, 6), true, ((mkRat (6471) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 29, 89, 4, 93, 26, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (31029) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [57, 84, 15, 2, 3, 95], ⟨areaIndex (0, 5, 7), true, ((mkRat (118919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [58, 34, 85, 7, 92, 31, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (60339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [61, 105, 17, 80, 15, 39, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (25137) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [61, 105, 17, 80, 16, 40, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (4599) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [62, 81, 85, 80, 1, 21, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (27177) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [64, 100, 15, 12, 56, 82, 98], ⟨areaIndex (1, 5, 7), false, ((mkRat (328351) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [109, 50, 29, 97, 55, 56], ⟨areaIndex (0, 1, 9), false, ((mkRat (664941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [91, 87, 38, 102, 5, 6, 76], ⟨areaIndex (0, 2, 6), true, ((mkRat (140113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [91, 87, 38, 102, 9, 77], ⟨areaIndex (0, 3, 6), true, ((mkRat (161689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [91, 87, 38, 102, 43, 46, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (63743) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [70, 47, 44, 37, 23, 108, 28], ⟨areaIndex (1, 6, 9), true, ((mkRat (3757) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [72, 106, 81, 38, 9, 12, 93], ⟨areaIndex (0, 4, 6), true, ((mkRat (349433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [72, 106, 81, 38, 21, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (11543) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [72, 51, 45, 40, 21, 25, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (103373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [74, 50, 47, 101, 115, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (31877) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (40937690757) 50000000000))⟩, ⟨.seed (.cost (1, 3, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (60662692197) 100000000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [39, 65], ⟨areaIndex (1, 3, 8), true, ((mkRat (94753) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [42, 112, 118], ⟨areaIndex (0, 3, 9), true, ((mkRat (382197) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [100, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (80731) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [101, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (358453) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 114, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (19139) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 45, 103], ⟨areaIndex (3, 4, 8), true, ((mkRat (77529) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [38, 42, 107], ⟨areaIndex (3, 5, 9), true, ((mkRat (12039) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 112, 23, 9, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (13037) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 21, 120, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (134529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [126, 77, 38, 9, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (161957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [46, 3, 82, 95, 63], ⟨areaIndex (1, 7, 8), true, ((mkRat (50179) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [96, 17, 38, 3, 23, 104, 61], ⟨areaIndex (1, 5, 6), true, ((mkRat (133213) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [99, 17, 38, 13, 126, 104, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (145503) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 2, 122, 96, 120, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (158793) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [17, 39, 113, 77, 95, 38, 71], ⟨areaIndex (0, 6, 8), true, ((mkRat (174239) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [130, 2, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (319213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [132, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (344793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [34, 111, 133], ⟨areaIndex (0, 2, 8), true, ((mkRat (50919) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [105, 128, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (75127) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [38, 23, 130], ⟨areaIndex (1, 3, 5), true, ((mkRat (319213) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [44, 127, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (320529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [54, 138, 77, 2, 9, 21], ⟨areaIndex (3, 4, 5), true, ((mkRat (93923) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [54, 138, 77, 2, 121, 26, 124], ⟨areaIndex (4, 5, 8), true, ((mkRat (5671) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 138, 77, 2, 122, 117, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (38063) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [54, 23, 128, 134, 9, 21], ⟨areaIndex (3, 4, 6), true, ((mkRat (16303) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 29, 89, 135, 121, 26, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (31349) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [110, 132, 16, 2, 17, 123, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (122821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [58, 34, 133, 111, 137, 31, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (15537) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [61, 146, 17, 128, 15, 39, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (50569) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [61, 146, 17, 128, 16, 125, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (117571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 2, false⟩, [64, 141, 15, 12, 6, 136], ⟨areaIndex (0, 2, 5), true, ((mkRat (100259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [64, 141, 15, 12, 56, 82, 129], ⟨areaIndex (1, 5, 7), false, ((mkRat (26257) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [150, 50, 29, 132, 55, 56], ⟨areaIndex (0, 1, 9), false, ((mkRat (132969) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [91, 131, 38, 143, 5, 6, 149], ⟨areaIndex (0, 2, 6), true, ((mkRat (140299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [91, 131, 38, 143, 9, 77], ⟨areaIndex (0, 3, 6), true, ((mkRat (161973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [91, 131, 38, 143, 124, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (17099) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [91, 131, 38, 143, 43, 46, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (127753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [70, 47, 44, 37, 23, 116, 123], ⟨areaIndex (1, 6, 9), true, ((mkRat (62403) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [72, 147, 154, 38, 9, 12, 121], ⟨areaIndex (0, 4, 6), true, ((mkRat (176103) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [72, 147, 154, 38, 21, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (57781) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [74, 50, 47, 142, 157, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (63941) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [42, 153, 159], ⟨areaIndex (0, 3, 9), true, ((mkRat (76571) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [141, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (10321) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [142, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (75263) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 156, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (155403) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 45, 144], ⟨areaIndex (3, 4, 8), true, ((mkRat (77849) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [38, 146, 145], ⟨areaIndex (3, 5, 7), true, ((mkRat (340117) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [38, 42, 148], ⟨areaIndex (3, 5, 9), true, ((mkRat (303571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 153, 23, 9, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (130427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 21, 160, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (16831) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [167, 77, 38, 9, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (80987) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [164, 38, 167, 39, 91], ⟨areaIndex (3, 6, 8), true, ((mkRat (171163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [165, 29, 139, 50, 150], ⟨areaIndex (3, 7, 9), true, ((mkRat (46799) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [138, 161, 39, 1, 119, 12, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (117139) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [138, 17, 38, 3, 23, 104, 61], ⟨areaIndex (1, 5, 6), true, ((mkRat (133759) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [140, 17, 38, 13, 167, 104, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (73043) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 2, 162, 138, 160, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (166299) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [17, 39, 155, 77, 95, 38, 71], ⟨areaIndex (0, 6, 8), true, ((mkRat (43579) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [77, 53, 15, 171, 11, 50, 72], ⟨areaIndex (0, 7, 9), true, ((mkRat (61269) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [175, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (352299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [34, 152, 176], ⟨areaIndex (0, 2, 8), true, ((mkRat (81523) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [146, 169, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (37927) 100000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [177, 19, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (154269) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [38, 23, 173], ⟨areaIndex (1, 3, 5), true, ((mkRat (319759) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [171, 168, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (160623) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [30, 32, 167], ⟨areaIndex (2, 3, 4), true, ((mkRat (316427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [54, 182, 77, 2, 161, 26, 164], ⟨areaIndex (4, 5, 8), true, ((mkRat (230457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 182, 77, 2, 162, 117, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (98441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 29, 177, 178, 161, 26, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (63177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [57, 172, 15, 2, 3, 181], ⟨areaIndex (0, 5, 7), true, ((mkRat (118927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [151, 175, 16, 2, 17, 163, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (123467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [58, 34, 176, 152, 180, 31, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (124699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [61, 190, 17, 169, 15, 39, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (5057) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [61, 190, 17, 169, 16, 166, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (58939) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 2, false⟩, [64, 185, 15, 12, 6, 179], ⟨areaIndex (0, 2, 5), true, ((mkRat (10029) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [150, 50, 29, 175, 183, 165], ⟨areaIndex (3, 7, 9), true, ((mkRat (93699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [91, 174, 38, 167, 5, 6, 193], ⟨areaIndex (0, 2, 6), true, ((mkRat (28061) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [91, 174, 38, 167, 43, 46, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (63877) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [70, 47, 194, 37, 23, 158, 163], ⟨areaIndex (1, 6, 9), true, ((mkRat (25093) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [72, 191, 170, 38, 9, 12, 161], ⟨areaIndex (0, 4, 6), true, ((mkRat (176659) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [74, 50, 47, 186, 198, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (128031) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [190, 169, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (379673) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [42, 169, 199], ⟨areaIndex (0, 3, 9), true, ((mkRat (76601) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [185, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (416457) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [186, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (191441) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [194, 168, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (321347) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 197, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (62293) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 45, 187], ⟨areaIndex (3, 4, 8), true, ((mkRat (156177) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [38, 190, 189], ⟨areaIndex (3, 5, 7), true, ((mkRat (170583) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [38, 42, 192], ⟨areaIndex (3, 5, 9), true, ((mkRat (151939) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 21, 201, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (33669) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [206, 38, 167, 39, 91], ⟨areaIndex (3, 6, 8), true, ((mkRat (171291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [46, 3, 82, 181, 63], ⟨areaIndex (1, 7, 8), true, ((mkRat (20073) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [207, 29, 204, 50, 150], ⟨areaIndex (3, 7, 9), true, ((mkRat (46931) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [182, 202, 39, 1, 119, 12, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (235677) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [182, 17, 38, 3, 23, 188, 61], ⟨areaIndex (1, 5, 6), true, ((mkRat (2091) 15625))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 2, 203, 182, 201, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (33729) 200000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [17, 39, 196, 77, 181, 38, 71], ⟨areaIndex (0, 6, 8), true, ((mkRat (87163) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [77, 53, 15, 212, 11, 50, 72], ⟨areaIndex (0, 7, 9), true, ((mkRat (12257) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [215, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (70929) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [217, 19, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (30857) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [38, 23, 214], ⟨areaIndex (1, 3, 5), true, ((mkRat (19989) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [212, 209, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (160769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [54, 220, 77, 2, 202, 26, 206], ⟨areaIndex (4, 5, 8), true, ((mkRat (115939) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 220, 77, 2, 203, 117, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (99629) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 29, 217, 218, 202, 26, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (126731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [57, 213, 15, 2, 3, 219], ⟨areaIndex (0, 5, 7), true, ((mkRat (118931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [151, 215, 16, 2, 17, 205, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (123559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [58, 34, 216, 195, 200, 31, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (15593) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [61, 227, 17, 169, 16, 208, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (58957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [64, 222, 15, 12, 56, 82, 211], ⟨areaIndex (1, 5, 7), false, ((mkRat (82053) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [229, 50, 29, 215, 221, 207], ⟨areaIndex (3, 7, 9), true, ((mkRat (93889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [70, 47, 230, 37, 23, 158, 205], ⟨areaIndex (1, 6, 9), true, ((mkRat (3139) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [72, 191, 210, 38, 9, 12, 202], ⟨areaIndex (0, 4, 6), true, ((mkRat (176877) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [74, 50, 47, 223, 232, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (12809) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [227, 169, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (189859) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [42, 169, 233], ⟨areaIndex (0, 3, 9), true, ((mkRat (47883) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [222, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (208939) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [223, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (192629) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [230, 209, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (64313) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 231, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (7789) 25000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 45, 224], ⟨areaIndex (3, 4, 8), true, ((mkRat (312731) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [38, 227, 226], ⟨areaIndex (3, 5, 7), true, ((mkRat (341303) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [38, 42, 228], ⟨areaIndex (3, 5, 9), true, ((mkRat (151957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 21, 235, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (67343) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [240, 38, 167, 39, 91], ⟨areaIndex (3, 6, 8), true, ((mkRat (171341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [241, 29, 238, 50, 229], ⟨areaIndex (3, 7, 9), true, ((mkRat (11739) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [220, 236, 39, 1, 119, 12, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (59041) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [220, 17, 38, 3, 23, 225, 61], ⟨areaIndex (1, 5, 6), true, ((mkRat (16729) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 2, 237, 220, 235, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (33889) 200000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [17, 39, 196, 77, 219, 38, 71], ⟨areaIndex (0, 6, 8), true, ((mkRat (174331) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [77, 53, 15, 245, 11, 50, 72], ⟨areaIndex (0, 7, 9), true, ((mkRat (7661) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [248, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (71089) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [250, 19, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (9643) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [38, 23, 247], ⟨areaIndex (1, 3, 5), true, ((mkRat (39979) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [245, 243, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (160799) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [54, 253, 77, 2, 236, 26, 240], ⟨areaIndex (4, 5, 8), true, ((mkRat (232429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 253, 77, 2, 237, 117, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (12507) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 29, 250, 251, 236, 26, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (793) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [57, 246, 15, 2, 3, 252], ⟨areaIndex (0, 5, 7), true, ((mkRat (29733) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [151, 248, 16, 2, 17, 239, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (30893) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [58, 34, 249, 195, 234, 31, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (124749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [61, 260, 17, 169, 16, 242, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (117919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [229, 50, 29, 248, 254, 241], ⟨areaIndex (3, 7, 9), true, ((mkRat (93917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [70, 47, 262, 37, 23, 158, 239], ⟨areaIndex (1, 6, 9), true, ((mkRat (62787) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [72, 191, 244, 38, 9, 12, 236], ⟨areaIndex (0, 4, 6), true, ((mkRat (14157) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [74, 50, 47, 256, 264, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (128113) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [260, 169, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (379723) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [42, 169, 265], ⟨areaIndex (0, 3, 9), true, ((mkRat (383087) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [255, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (418429) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [256, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (6033) 15625))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [262, 243, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (321603) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 263, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (155787) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 45, 257], ⟨areaIndex (3, 4, 8), true, ((mkRat (3911) 12500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [38, 260, 259], ⟨areaIndex (3, 5, 7), true, ((mkRat (341321) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [38, 42, 261], ⟨areaIndex (3, 5, 9), true, ((mkRat (303919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [272, 38, 167, 39, 91], ⟨areaIndex (3, 6, 8), true, ((mkRat (171361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [273, 29, 270, 50, 229], ⟨areaIndex (3, 7, 9), true, ((mkRat (587) 6250))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [253, 17, 38, 3, 23, 258, 61], ⟨areaIndex (1, 5, 6), true, ((mkRat (133833) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 2, 269, 253, 267, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (84863) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [77, 53, 15, 276, 11, 50, 72], ⟨areaIndex (0, 7, 9), true, ((mkRat (122577) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [278, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (177863) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [38, 23, 277], ⟨areaIndex (1, 3, 5), true, ((mkRat (319833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [54, 281, 77, 2, 268, 26, 272], ⟨areaIndex (4, 5, 8), true, ((mkRat (232643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 281, 77, 2, 269, 117, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (200419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 29, 279, 280, 268, 26, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (126937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [151, 278, 16, 2, 17, 271, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (61787) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [72, 191, 275, 38, 9, 12, 268], ⟨areaIndex (0, 4, 6), true, ((mkRat (353991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [74, 50, 47, 283, 286, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (64061) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [42, 169, 287], ⟨areaIndex (0, 3, 9), true, ((mkRat (47887) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [282, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (418643) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [283, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (386419) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 45, 284], ⟨areaIndex (3, 4, 8), true, ((mkRat (312937) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [38, 260, 285], ⟨areaIndex (3, 5, 7), true, ((mkRat (341323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [291, 38, 167, 39, 91], ⟨areaIndex (3, 6, 8), true, ((mkRat (171369) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 2, 290, 281, 288, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (169827) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [294, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (355827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [54, 281, 77, 2, 289, 26, 291], ⟨areaIndex (4, 5, 8), true, ((mkRat (116363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 281, 77, 2, 290, 117, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (200529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 29, 279, 295, 289, 26, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (126959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [72, 191, 293, 38, 9, 12, 289], ⟨areaIndex (0, 4, 6), true, ((mkRat (354017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [74, 50, 47, 297, 299, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (41) 320))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [42, 169, 300], ⟨areaIndex (0, 3, 9), true, ((mkRat (383099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [296, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (209363) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [297, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (386529) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 45, 298], ⟨areaIndex (3, 4, 8), true, ((mkRat (312959) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 2, 303, 281, 301, 25, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (169863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [305, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (355863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [54, 281, 77, 2, 302, 26, 304], ⟨areaIndex (4, 5, 8), true, ((mkRat (116379) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 281, 77, 2, 303, 117, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (25071) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 29, 279, 306, 302, 26, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (15871) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [307, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (209379) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [308, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (48321) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 45, 309], ⟨areaIndex (3, 4, 8), true, ((mkRat (39121) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [312, 38, 167, 39, 91], ⟨areaIndex (3, 6, 8), true, ((mkRat (171373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [54, 281, 77, 2, 310, 26, 312], ⟨areaIndex (4, 5, 8), true, ((mkRat (23277) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 281, 77, 2, 311, 117, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (100291) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [314, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (41877) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [315, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (193291) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [72, 191, 313, 38, 9, 12, 316], ⟨areaIndex (0, 4, 6), true, ((mkRat (354033) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 266 (0, 3, 7) true, [((mkRat (-379723) 1000000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 316 (0, 4, 8) false, [((mkRat (-41877) 100000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 184 (2, 3, 4) true, [((mkRat (683573) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 33 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 292 (3, 5, 7) false, [((mkRat (-341323) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 38 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 12 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 15 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 34 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 318 (0, 4, 6) false, [((mkRat (-354033) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 317 (0, 4, 9) false, [((mkRat (-193291) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 281 (1, 3, 5) false, [((mkRat (-319833) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 39 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 274 (3, 5, 9) false, [((mkRat (-303919) 1000000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 23 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩],
    [⟨0, 1, true, ((mkRat (437867) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (472549) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (16059) 31250))⟩,
    ⟨3, 3, true, ((mkRat (20857) 200000))⟩,
    ⟨4, 1, false, ((mkRat (839789) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (838323) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (497121) 1000000))⟩,
    ⟨7, 7, true, ((mkRat (2437) 10000))⟩,
    ⟨8, 4, true, ((mkRat (58327) 500000))⟩,
    ⟨9, 5, true, ((mkRat (5671) 25000))⟩,
    ⟨10, 6, false, ((mkRat (384033) 500000))⟩,
    ⟨11, 6, true, ((mkRat (379447) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (218059) 500000))⟩,
    ⟨13, 5, false, ((mkRat (246349) 500000))⟩,
    ⟨14, 2, false, ((mkRat (212371) 1000000))⟩,
    ⟨14, 4, false, ((mkRat (203799) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (912271) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (475041) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (54739) 125000))⟩,
    ⟨0, 2, true, ((mkRat (55371) 500000))⟩,
    ⟨2, 10, true, ((mkRat (256953) 500000))⟩,
    ⟨4, 1, false, ((mkRat (839769) 1000000))⟩,
    ⟨5, 3, false, ((mkRat (36001) 125000))⟩,
    ⟨6, 9, true, ((mkRat (497139) 1000000))⟩,
    ⟨7, 7, true, ((mkRat (123253) 500000))⟩,
    ⟨16, 7, false, ((mkRat (540983) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (15361) 20000))⟩,
    ⟨11, 6, true, ((mkRat (379739) 1000000))⟩,
    ⟨16, 7, false, ((mkRat (108157) 200000))⟩],
    [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379739) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (108157) 200000)), ((mkRat (838323) 1000000), 1), ((mkRat (497139) 1000000), (mkRat (35199) 40000)), ((mkRat (256953) 500000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (218059) 500000), (mkRat (845899) 1000000)), ((mkRat (475041) 1000000), (mkRat (198409) 250000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-183559002571) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-1667889069) 20000000000)),
    .box (0, 3, 9) true ((mkRat (-295396583471) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-5599714843) 25000000000)),
    .box (0, 4, 9) false ((mkRat (-6485765091) 31250000000)),
    .box (1, 2, 9) true ((mkRat (-7791040429) 200000000000)),
    .box (1, 3, 5) false ((mkRat (-41217301429) 500000000000)),
    .box (1, 5, 6) true ((mkRat (1844576191) 125000000000)),
    .box (1, 5, 7) true ((mkRat (-128636021607) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-64456245423) 500000000000)),
    .box (1, 5, 9) true ((mkRat (-8633560079) 200000000000)),
    .box (1, 6, 7) true ((mkRat (4551086521) 200000000000)),
    .box (1, 6, 8) true ((mkRat (-161624119059) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-3800703099) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-34867822177) 500000000000)),
    .box (2, 5, 6) false ((mkRat (1747136003) 25000000000)),
    .box (2, 5, 7) false ((mkRat (-207215933947) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-230812979583) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-25808446093) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-182952195159) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-210497903581) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-6383345907) 125000000000)),
    .box (3, 6, 8) false ((mkRat (5781667623) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-57856617071) 200000000000)),
    .box (4, 5, 9) true ((mkRat (-5782137831) 62500000000)),
    .box (4, 6, 7) true ((mkRat (-659945701) 200000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (339749446809) 500000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (75666473) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (54739) 125000))),
    (.floor (0, 2, 6) true, ((mkRat (6746745967) 62500000000))),
    (.floor (0, 2, 8) true, ((mkRat (49936802269) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (117354431629) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (145114918409) 200000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (17548597429) 125000000000))),
    (.floor (1, 3, 4) true, ((mkRat (35813716941) 200000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (184820708589) 500000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (182952195159) 500000000000))),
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
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (111473) 125000))),
    (.cap (0, 1, 5) false .box, ((mkRat (22718085927) 125000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (111473) 125000))),
    (.cap (0, 1, 8) false .box, ((mkRat (19599294333) 25000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (839769) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (98845127053) 100000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (119944875683) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (393568717167) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (235772255437) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (189631171877) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (156793763753) 200000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (292843877949) 500000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (81874502409) 100000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (331783216457) 500000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (38741) 50000))),
    (.cap (3, 4, 5) true .box, ((mkRat (175715412513) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (137802707319) 200000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (339749446809) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (385743414779) 500000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (292670432713) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (27641856807) 40000000000)))], #[⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [6, 15, 8, 12, 62], ⟨areaIndex (0, 2, 5), true, ((mkRat (99339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 15, 11, 12, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (49361) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 15, 11, 12, 58], ⟨areaIndex (0, 4, 8), true, ((mkRat (322627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [13, 15, 12, 18, 62], ⟨areaIndex (0, 5, 7), true, ((mkRat (3607) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 10, 23, 9, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (116581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [77, 74, 36, 9, 67], ⟨areaIndex (0, 3, 6), true, ((mkRat (39243) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [37, 23, 36, 24, 63], ⟨areaIndex (3, 6, 8), true, ((mkRat (168893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [31, 26, 44, 20, 66], ⟨areaIndex (1, 4, 7), true, ((mkRat (100149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [33, 15, 37, 12, 58], ⟨areaIndex (4, 5, 8), true, ((mkRat (4109) 20000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [22, 75, 37, 1, 24, 12, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (95569) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [47, 78, 41, 14, 37, 17, 69], ⟨areaIndex (0, 6, 8), true, ((mkRat (34433) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [22, 17, 36, 3, 23, 76, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (32149) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [33, 17, 36, 13, 77, 76, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (71161) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [22, 46, 37, 27, 82, 35, 64], ⟨areaIndex (4, 5, 9), true, ((mkRat (16529) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [74, 51, 15, 42, 11, 48, 70], ⟨areaIndex (0, 7, 9), true, ((mkRat (122477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [84, 2, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (78649) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [57, 74, 12], ⟨areaIndex (3, 4, 5), false, ((mkRat (87251) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [39, 78, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (85743) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [81, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (7829) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [86, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (39779) 125000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [87, 19, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (308477) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [36, 23, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (78649) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [94, 71], ⟨areaIndex (1, 5, 9), true, ((mkRat (13459) 100000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [47, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (98027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [52, 94, 74, 2, 9, 21], ⟨areaIndex (3, 4, 5), true, ((mkRat (9271) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 94, 74, 2, 91, 26, 34], ⟨areaIndex (4, 5, 8), true, ((mkRat (217681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [52, 94, 74, 2, 92, 27, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (34491) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [52, 23, 78, 88, 9, 21], ⟨areaIndex (3, 4, 6), true, ((mkRat (64713) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 87, 4, 91, 26, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (124123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [56, 32, 83, 7, 90, 30, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (120683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [59, 102, 17, 78, 15, 37, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (2011) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [60, 79, 83, 78, 1, 21, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (13589) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [62, 98, 15, 12, 13, 93], ⟨areaIndex (0, 5, 7), true, ((mkRat (118921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [62, 98, 15, 12, 54, 80, 96], ⟨areaIndex (1, 5, 7), false, ((mkRat (82087) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [106, 48, 29, 95, 53, 54], ⟨areaIndex (0, 1, 9), false, ((mkRat (664937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [89, 85, 36, 100, 5, 6, 73], ⟨areaIndex (0, 2, 6), true, ((mkRat (14013) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [89, 85, 36, 100, 9, 74], ⟨areaIndex (0, 3, 6), true, ((mkRat (161697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [89, 85, 36, 100, 41, 44, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (1992) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [68, 45, 42, 35, 23, 104, 28], ⟨areaIndex (1, 6, 9), true, ((mkRat (60113) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [70, 103, 79, 36, 9, 12, 91], ⟨areaIndex (0, 4, 6), true, ((mkRat (349457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [70, 103, 79, 36, 21, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (23087) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [70, 49, 43, 38, 21, 25, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (827) 8000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [72, 48, 45, 99, 112, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (127513) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (81874502409) 100000000000))⟩, ⟨.seed (.cost (1, 3, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (75826238463) 125000000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [37, 63], ⟨areaIndex (1, 3, 8), true, ((mkRat (37903) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [40, 109, 115], ⟨areaIndex (0, 3, 9), true, ((mkRat (38221) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [98, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (403681) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [99, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (71691) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 111, 50], ⟨areaIndex (1, 6, 7), true, ((mkRat (153113) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 43, 101], ⟨areaIndex (3, 4, 8), true, ((mkRat (310123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 109, 23, 9, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (1043) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 21, 117, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (134537) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [122, 74, 36, 9, 89], ⟨areaIndex (0, 3, 6), true, ((mkRat (32393) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [44, 3, 80, 93, 61], ⟨areaIndex (1, 7, 8), true, ((mkRat (100653) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [94, 17, 36, 3, 23, 105, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (26643) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [97, 17, 36, 13, 122, 105, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (145507) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [35, 2, 119, 94, 117, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (39699) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [17, 37, 110, 74, 93, 36, 69], ⟨areaIndex (0, 6, 8), true, ((mkRat (174249) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [126, 2, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (63843) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [128, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (86199) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [32, 108, 129], ⟨areaIndex (0, 2, 8), true, ((mkRat (407379) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [102, 124, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (11739) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [36, 23, 126], ⟨areaIndex (1, 3, 5), true, ((mkRat (63843) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [42, 123, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (320537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [52, 134, 74, 2, 9, 21], ⟨areaIndex (3, 4, 5), true, ((mkRat (375703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 134, 74, 2, 118, 26, 121], ⟨areaIndex (4, 5, 8), true, ((mkRat (226851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [52, 134, 74, 2, 119, 114, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (47579) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [52, 23, 124, 130, 9, 21], ⟨areaIndex (3, 4, 6), true, ((mkRat (130429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 87, 131, 118, 26, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (125399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [107, 128, 16, 2, 17, 120, 50], ⟨areaIndex (5, 6, 7), true, ((mkRat (61411) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [56, 32, 129, 108, 133, 30, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (124301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [59, 142, 17, 124, 15, 37, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (5057) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 2, false⟩, [62, 137, 15, 12, 6, 132], ⟨areaIndex (0, 2, 5), true, ((mkRat (50137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [62, 137, 15, 12, 54, 80, 125], ⟨areaIndex (1, 5, 7), false, ((mkRat (10256) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [145, 48, 29, 128, 53, 54], ⟨areaIndex (0, 1, 9), false, ((mkRat (66483) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [89, 127, 36, 139, 5, 6, 144], ⟨areaIndex (0, 2, 6), true, ((mkRat (70157) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [89, 127, 36, 139, 9, 74], ⟨areaIndex (0, 3, 6), true, ((mkRat (161981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [89, 127, 36, 139, 121, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (170999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [89, 127, 36, 139, 41, 44, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (25551) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [68, 45, 42, 35, 23, 113, 120], ⟨areaIndex (1, 6, 9), true, ((mkRat (15601) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [70, 143, 149, 36, 9, 12, 118], ⟨areaIndex (0, 4, 6), true, ((mkRat (14089) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [70, 143, 149, 36, 21, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (57783) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [72, 48, 45, 138, 152, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (63943) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [142, 148, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (189641) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [40, 148, 154], ⟨areaIndex (0, 3, 9), true, ((mkRat (382867) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [137, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (412851) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [138, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (94079) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 151, 50], ⟨areaIndex (1, 6, 7), true, ((mkRat (38851) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 43, 140], ⟨areaIndex (3, 4, 8), true, ((mkRat (311399) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [36, 142, 141], ⟨areaIndex (3, 5, 7), true, ((mkRat (340123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 148, 23, 9, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (2038) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 21, 156, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (2104) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [160, 36, 162, 37, 89], ⟨areaIndex (3, 6, 8), true, ((mkRat (42793) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [161, 29, 135, 48, 145], ⟨areaIndex (3, 7, 9), true, ((mkRat (18721) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [134, 157, 37, 1, 116, 12, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (46857) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [134, 17, 36, 3, 23, 105, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (133761) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [136, 17, 36, 13, 162, 105, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (14609) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [35, 2, 158, 134, 156, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (166301) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [17, 37, 150, 74, 93, 36, 69], ⟨areaIndex (0, 6, 8), true, ((mkRat (87163) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [74, 51, 15, 165, 11, 48, 70], ⟨areaIndex (0, 7, 9), true, ((mkRat (2451) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [169, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (352301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [32, 147, 170], ⟨areaIndex (0, 2, 8), true, ((mkRat (10191) 25000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [171, 19, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (6171) 20000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [36, 23, 167], ⟨areaIndex (1, 3, 5), true, ((mkRat (319761) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [165, 163, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (321261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [52, 175, 74, 2, 9, 21], ⟨areaIndex (3, 4, 5), true, ((mkRat (188139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 175, 74, 2, 157, 26, 160], ⟨areaIndex (4, 5, 8), true, ((mkRat (115231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [52, 175, 74, 2, 158, 114, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (196883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 171, 172, 157, 26, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (25271) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [55, 166, 15, 2, 3, 174], ⟨areaIndex (0, 5, 7), true, ((mkRat (118929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [146, 169, 16, 2, 17, 159, 50], ⟨areaIndex (5, 6, 7), true, ((mkRat (30867) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [56, 32, 170, 147, 155, 30, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (3897) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [59, 183, 17, 148, 15, 37, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (202283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 2, false⟩, [62, 178, 15, 12, 6, 173], ⟨areaIndex (0, 2, 5), true, ((mkRat (20061) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [145, 48, 29, 169, 176, 161], ⟨areaIndex (3, 7, 9), true, ((mkRat (23427) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [89, 168, 36, 162, 5, 6, 185], ⟨areaIndex (0, 2, 6), true, ((mkRat (140319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [89, 168, 36, 162, 41, 44, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (31939) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [68, 45, 186, 35, 23, 153, 159], ⟨areaIndex (1, 6, 9), true, ((mkRat (125467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [70, 184, 164, 36, 9, 12, 157], ⟨areaIndex (0, 4, 6), true, ((mkRat (176667) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [70, 184, 164, 36, 21, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (115567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [72, 48, 45, 179, 190, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (25607) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [183, 148, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (75937) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [40, 148, 192], ⟨areaIndex (0, 3, 9), true, ((mkRat (47877) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [178, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (208231) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [179, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (382883) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [186, 163, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (80341) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 189, 50], ⟨areaIndex (1, 6, 7), true, ((mkRat (311467) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 43, 180], ⟨areaIndex (3, 4, 8), true, ((mkRat (62471) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [36, 183, 182], ⟨areaIndex (3, 5, 7), true, ((mkRat (85293) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 21, 194, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (134683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [199, 36, 162, 37, 89], ⟨areaIndex (3, 6, 8), true, ((mkRat (1713) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [44, 3, 80, 174, 61], ⟨areaIndex (1, 7, 8), true, ((mkRat (100661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [200, 29, 197, 48, 145], ⟨areaIndex (3, 7, 9), true, ((mkRat (93871) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [175, 195, 37, 1, 116, 12, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (235681) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [175, 17, 36, 3, 23, 181, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (66913) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [177, 17, 36, 13, 162, 181, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (146159) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [35, 2, 196, 175, 194, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (21081) 125000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [17, 37, 188, 74, 174, 36, 69], ⟨areaIndex (0, 6, 8), true, ((mkRat (174337) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [74, 51, 15, 204, 11, 48, 70], ⟨areaIndex (0, 7, 9), true, ((mkRat (61291) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [208, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (44331) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [32, 187, 209], ⟨areaIndex (0, 2, 8), true, ((mkRat (50957) 125000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [210, 19, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (154291) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [36, 23, 206], ⟨areaIndex (1, 3, 5), true, ((mkRat (159913) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [204, 201, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (160777) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 214, 74, 2, 195, 26, 199], ⟨areaIndex (4, 5, 8), true, ((mkRat (5797) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [52, 214, 74, 2, 196, 114, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (199259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 210, 211, 195, 26, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (31683) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [55, 205, 15, 2, 3, 213], ⟨areaIndex (0, 5, 7), true, ((mkRat (118933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [146, 208, 16, 2, 17, 198, 50], ⟨areaIndex (5, 6, 7), true, ((mkRat (3089) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [56, 32, 209, 187, 193, 30, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (31187) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 2, false⟩, [62, 216, 15, 12, 6, 212], ⟨areaIndex (0, 2, 5), true, ((mkRat (100307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [62, 216, 15, 12, 54, 80, 203], ⟨areaIndex (1, 5, 7), false, ((mkRat (656383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [223, 48, 29, 208, 53, 54], ⟨areaIndex (0, 1, 9), false, ((mkRat (664829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [223, 48, 29, 208, 215, 200], ⟨areaIndex (3, 7, 9), true, ((mkRat (46949) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [89, 207, 36, 162, 5, 6, 222], ⟨areaIndex (0, 2, 6), true, ((mkRat (877) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [68, 45, 225, 35, 23, 191, 198], ⟨areaIndex (1, 6, 9), true, ((mkRat (125563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [70, 184, 202, 36, 9, 12, 195], ⟨areaIndex (0, 4, 6), true, ((mkRat (353769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [72, 48, 45, 217, 228, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (128093) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [221, 148, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (379729) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [40, 148, 229], ⟨areaIndex (0, 3, 9), true, ((mkRat (191537) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [216, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (10447) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [217, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (385259) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [225, 201, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (321581) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [29, 227, 50], ⟨areaIndex (1, 6, 7), true, ((mkRat (311563) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 43, 218], ⟨areaIndex (3, 4, 8), true, ((mkRat (78183) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [36, 221, 220], ⟨areaIndex (3, 5, 7), true, ((mkRat (85327) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 21, 231, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (67347) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [236, 36, 162, 37, 89], ⟨areaIndex (3, 6, 8), true, ((mkRat (3427) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [237, 29, 234, 48, 223], ⟨areaIndex (3, 7, 9), true, ((mkRat (93921) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [214, 17, 36, 3, 23, 219, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (26767) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [35, 2, 233, 214, 231, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (169447) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [17, 37, 188, 74, 213, 36, 69], ⟨areaIndex (0, 6, 8), true, ((mkRat (174341) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [74, 51, 15, 240, 11, 48, 70], ⟨areaIndex (0, 7, 9), true, ((mkRat (30647) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [242, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (355447) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [244, 19, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (77147) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [36, 23, 241], ⟨areaIndex (1, 3, 5), true, ((mkRat (63967) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [240, 238, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (64323) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 247, 74, 2, 232, 26, 236], ⟨areaIndex (4, 5, 8), true, ((mkRat (232431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [52, 247, 74, 2, 233, 114, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (100057) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 244, 245, 232, 26, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (793) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [224, 242, 16, 2, 17, 235, 50], ⟨areaIndex (5, 6, 7), true, ((mkRat (123573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [56, 32, 243, 226, 230, 30, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (124753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [62, 249, 15, 12, 13, 246], ⟨areaIndex (0, 5, 7), true, ((mkRat (59467) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [223, 48, 29, 242, 248, 237], ⟨areaIndex (3, 7, 9), true, ((mkRat (46963) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [70, 184, 239, 36, 9, 12, 232], ⟨areaIndex (0, 4, 6), true, ((mkRat (17697) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [72, 48, 45, 250, 256, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (32029) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [40, 148, 257], ⟨areaIndex (0, 3, 9), true, ((mkRat (383097) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [249, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (418431) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [250, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (193057) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [255, 238, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (16081) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 43, 251], ⟨areaIndex (3, 4, 8), true, ((mkRat (3911) 12500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [36, 253, 252], ⟨areaIndex (3, 5, 7), true, ((mkRat (170663) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [262, 36, 162, 37, 89], ⟨areaIndex (3, 6, 8), true, ((mkRat (17137) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [263, 29, 261, 48, 223], ⟨areaIndex (3, 7, 9), true, ((mkRat (93929) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [247, 17, 36, 3, 23, 254, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (33459) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [35, 2, 260, 247, 258, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (169729) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [74, 51, 15, 265, 11, 48, 70], ⟨areaIndex (0, 7, 9), true, ((mkRat (122589) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [267, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (355729) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [36, 23, 266], ⟨areaIndex (1, 3, 5), true, ((mkRat (79959) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 270, 74, 2, 259, 26, 262], ⟨areaIndex (4, 5, 8), true, ((mkRat (46529) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [52, 270, 74, 2, 260, 114, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (200421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 268, 269, 259, 26, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (126937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [70, 184, 264, 36, 9, 12, 259], ⟨areaIndex (0, 4, 6), true, ((mkRat (177003) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [72, 48, 45, 272, 274, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (41) 320))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [40, 148, 275], ⟨areaIndex (0, 3, 9), true, ((mkRat (191553) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [271, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (83729) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [272, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (386421) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 43, 273], ⟨areaIndex (3, 4, 8), true, ((mkRat (312937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [279, 36, 162, 37, 89], ⟨areaIndex (3, 6, 8), true, ((mkRat (171377) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [35, 2, 278, 270, 276, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (16983) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [281, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (35583) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 270, 74, 2, 277, 26, 279], ⟨areaIndex (4, 5, 8), true, ((mkRat (232727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [52, 270, 74, 2, 278, 114, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (200531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 268, 282, 277, 26, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (1587) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [70, 184, 280, 36, 9, 12, 277], ⟨areaIndex (0, 4, 6), true, ((mkRat (22127) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [72, 48, 45, 284, 286, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (128129) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [40, 148, 287], ⟨areaIndex (0, 3, 9), true, ((mkRat (38311) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [283, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (418727) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [284, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (386531) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 43, 285], ⟨areaIndex (3, 4, 8), true, ((mkRat (978) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [291, 36, 162, 37, 89], ⟨areaIndex (3, 6, 8), true, ((mkRat (8569) 50000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [35, 2, 290, 270, 288, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (84933) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [293, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (177933) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 270, 74, 2, 289, 26, 291], ⟨areaIndex (4, 5, 8), true, ((mkRat (232759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [52, 270, 74, 2, 290, 114, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (200571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 268, 294, 289, 26, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (15871) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [70, 184, 292, 36, 9, 12, 289], ⟨areaIndex (0, 4, 6), true, ((mkRat (177021) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [72, 48, 45, 296, 298, 14, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (12813) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [40, 148, 299], ⟨areaIndex (0, 3, 9), true, ((mkRat (383111) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [295, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (418759) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [296, 12, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (386571) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 43, 297], ⟨areaIndex (3, 4, 8), true, ((mkRat (39121) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [35, 2, 302, 270, 300, 25, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (169879) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [304, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (355879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [52, 270, 74, 2, 301, 26, 303], ⟨areaIndex (4, 5, 8), true, ((mkRat (58193) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [54, 29, 268, 305, 301, 26, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (126971) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [306, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (104693) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 43, 307], ⟨areaIndex (3, 4, 8), true, ((mkRat (312971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [309, 36, 162, 37, 89], ⟨areaIndex (3, 6, 8), true, ((mkRat (85691) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [70, 184, 310, 36, 9, 12, 308], ⟨areaIndex (0, 4, 6), true, ((mkRat (354047) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 311 (0, 4, 6) false, [((mkRat (-354047) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 23 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩],
    [⟨0, 6, true, ((mkRat (379753) 1000000))⟩,
    ⟨1, 7, false, ((mkRat (21631) 40000))⟩],
    [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379753) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (838323) 1000000), 1), ((mkRat (497139) 1000000), (mkRat (35199) 40000)), ((mkRat (256953) 500000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (218059) 500000), (mkRat (845899) 1000000)), ((mkRat (475041) 1000000), (mkRat (198409) 250000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmmmStage0Input : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (43783) 100000), (mkRat (41993) 50000)), ((mkRat (27683) 250000), (mkRat (212393) 1000000)), ((mkRat (104269) 1000000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (20381) 100000)), ((mkRat (113411) 500000), (mkRat (49281) 100000)), ((mkRat (47399) 125000), (mkRat (157861) 200000)), ((mkRat (60921) 250000), (mkRat (135293) 250000)), ((mkRat (419149) 500000), 1), ((mkRat (235313) 500000), (mkRat (35199) 40000)), ((mkRat (51381) 100000), (mkRat (175821) 200000)), ((mkRat (912243) 1000000), 1), ((mkRat (109009) 250000), (mkRat (845899) 1000000)), ((mkRat (475011) 1000000), (mkRat (198409) 250000))]

def bittt_node_rmmppppmmmmpppmmmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmStage0Facts0
theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmmStage0SignData1 = some bittt_node_rmmppppmmmmpppmmmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmStage0Facts1
theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts1 bittt_node_rmmppppmmmmpppmmmmmmStage0SignData2 = some bittt_node_rmmppppmmmmpppmmmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmStage0Facts2
theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts2 bittt_node_rmmppppmmmmpppmmmmmmStage0SignData3 = some bittt_node_rmmppppmmmmpppmmmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmStage0Facts3
theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts3 bittt_node_rmmppppmmmmpppmmmmmmStage0SignData4 = some bittt_node_rmmppppmmmmpppmmmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmStage0Facts4
theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts4 bittt_node_rmmppppmmmmpppmmmmmmStage0SignData5 = some bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmmStage0.signs = some bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmStage0Signs4_checked (bittt_node_rmmppppmmmmpppmmmmmmStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds9_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage0.area.seeds (72,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds_checked : bittt_node_rmmppppmmmmpppmmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds0_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds1_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds2_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds3_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds4_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds5_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds6_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds7_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds8_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds9_checked]

def bittt_node_rmmppppmmmmpppmmmmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (37826123) 125000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (43783) 100000))⟩,
    ⟨26, true, ((mkRat (2667304143) 25000000000))⟩,
    ⟨28, true, ((mkRat (39940735269) 100000000000))⟩,
    ⟨34, true, ((mkRat (469413071677) 500000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (145105450347) 200000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (17545704647) 125000000000))⟩,
    ⟨134, true, ((mkRat (179055420179) 1000000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (36953688971) 100000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (182893589951) 500000000000))⟩,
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
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (111473) 125000))⟩,
    ⟨15, false, ((mkRat (2271931213) 12500000000))⟩,
    ⟨17, false, ((mkRat (111473) 125000))⟩,
    ⟨18, false, ((mkRat (19599294333) 25000000000))⟩,
    ⟨28, false, ((mkRat (41993) 50000))⟩,
    ⟨34, false, ((mkRat (247113521273) 250000000000))⟩,
    ⟨35, false, ((mkRat (29993416403) 62500000000))⟩,
    ⟨37, false, ((mkRat (98393573233) 125000000000))⟩,
    ⟨38, false, ((mkRat (23577619777) 25000000000))⟩,
    ⟨47, false, ((mkRat (475464148803) 500000000000))⟩,
    ⟨48, false, ((mkRat (783986334633) 1000000000000))⟩,
    ⟨135, false, ((mkRat (146430137831) 250000000000))⟩,
    ⟨138, false, ((mkRat (40937690757) 50000000000))⟩,
    ⟨157, false, ((mkRat (165896161369) 250000000000))⟩,
    ⟨248, false, ((mkRat (193709) 250000))⟩,
    ⟨345, false, ((mkRat (175723452883) 250000000000))⟩,
    ⟨347, false, ((mkRat (689034801633) 1000000000000))⟩,
    ⟨357, false, ((mkRat (169880393363) 250000000000))⟩,
    ⟨358, false, ((mkRat (385756318501) 500000000000))⟩,
    ⟨359, false, ((mkRat (292681611983) 500000000000))⟩,
    ⟨457, false, ((mkRat (691075153943) 1000000000000))⟩,
    ⟨57, true, ((mkRat (115423) 1000000))⟩,
    ⟨25, true, ((mkRat (24829) 250000))⟩,
    ⟨35, true, ((mkRat (197433) 1000000))⟩,
    ⟨48, true, ((mkRat (322539) 1000000))⟩,
    ⟨346, true, ((mkRat (58289) 500000))⟩,
    ⟨36, true, ((mkRat (156961) 1000000))⟩,
    ⟨368, true, ((mkRat (168867) 1000000))⟩,
    ⟨147, true, ((mkRat (20029) 200000))⟩,
    ⟨458, true, ((mkRat (102689) 500000))⟩,
    ⟨158, true, ((mkRat (191103) 1000000))⟩,
    ⟨68, true, ((mkRat (34431) 200000))⟩,
    ⟨156, true, ((mkRat (64297) 500000))⟩,
    ⟨456, true, ((mkRat (71153) 500000))⟩,
    ⟨459, true, ((mkRat (132227) 1000000))⟩,
    ⟨79, true, ((mkRat (61233) 500000))⟩,
    ⟨16, true, ((mkRat (157297) 500000))⟩,
    ⟨345, false, ((mkRat (349011) 500000))⟩,
    ⟨37, true, ((mkRat (342961) 1000000))⟩,
    ⟨48, true, ((mkRat (195689) 500000))⟩,
    ⟨49, true, ((mkRat (318227) 1000000))⟩,
    ⟨78, true, ((mkRat (154233) 500000))⟩,
    ⟨135, true, ((mkRat (157297) 500000))⟩,
    ⟨159, true, ((mkRat (67291) 500000))⟩,
    ⟨178, true, ((mkRat (49011) 500000))⟩,
    ⟨345, true, ((mkRat (37083) 100000))⟩,
    ⟨458, true, ((mkRat (43531) 200000))⟩,
    ⟨459, true, ((mkRat (172453) 1000000))⟩,
    ⟨346, true, ((mkRat (6471) 50000))⟩,
    ⟨489, true, ((mkRat (31029) 250000))⟩,
    ⟨57, true, ((mkRat (118919) 1000000))⟩,
    ⟨367, true, ((mkRat (60339) 500000))⟩,
    ⟨568, true, ((mkRat (25137) 125000))⟩,
    ⟨569, true, ((mkRat (4599) 40000))⟩,
    ⟨146, true, ((mkRat (27177) 250000))⟩,
    ⟨157, false, ((mkRat (328351) 500000))⟩,
    ⟨19, false, ((mkRat (664941) 1000000))⟩,
    ⟨26, true, ((mkRat (140113) 1000000))⟩,
    ⟨36, true, ((mkRat (161689) 1000000))⟩,
    ⟨678, true, ((mkRat (63743) 500000))⟩,
    ⟨169, true, ((mkRat (3757) 31250))⟩,
    ⟨46, true, ((mkRat (349433) 1000000))⟩,
    ⟨146, true, ((mkRat (11543) 100000))⟩,
    ⟨149, true, ((mkRat (103373) 1000000))⟩,
    ⟨69, true, ((mkRat (31877) 250000))⟩,
    ⟨138, true, ((mkRat (94753) 250000))⟩,
    ⟨39, true, ((mkRat (382197) 1000000))⟩,
    ⟨48, true, ((mkRat (80731) 200000))⟩,
    ⟨49, true, ((mkRat (358453) 1000000))⟩,
    ⟨167, true, ((mkRat (19139) 62500))⟩,
    ⟨348, true, ((mkRat (77529) 250000))⟩,
    ⟨359, true, ((mkRat (12039) 40000))⟩,
    ⟨346, true, ((mkRat (13037) 100000))⟩,
    ⟨139, true, ((mkRat (134529) 1000000))⟩,
    ⟨36, true, ((mkRat (161957) 1000000))⟩,
    ⟨178, true, ((mkRat (50179) 500000))⟩,
    ⟨156, true, ((mkRat (133213) 1000000))⟩,
    ⟨456, true, ((mkRat (145503) 1000000))⟩,
    ⟨159, true, ((mkRat (158793) 1000000))⟩,
    ⟨68, true, ((mkRat (174239) 1000000))⟩,
    ⟨16, true, ((mkRat (319213) 1000000))⟩,
    ⟨19, true, ((mkRat (344793) 1000000))⟩,
    ⟨28, true, ((mkRat (50919) 125000))⟩,
    ⟨37, true, ((mkRat (75127) 200000))⟩,
    ⟨135, true, ((mkRat (319213) 1000000))⟩,
    ⟨137, true, ((mkRat (320529) 1000000))⟩,
    ⟨345, true, ((mkRat (93923) 250000))⟩,
    ⟨458, true, ((mkRat (5671) 25000))⟩,
    ⟨459, true, ((mkRat (38063) 200000))⟩,
    ⟨346, true, ((mkRat (16303) 125000))⟩,
    ⟨489, true, ((mkRat (31349) 250000))⟩,
    ⟨567, true, ((mkRat (122821) 1000000))⟩,
    ⟨367, true, ((mkRat (15537) 125000))⟩,
    ⟨568, true, ((mkRat (50569) 250000))⟩,
    ⟨569, true, ((mkRat (117571) 1000000))⟩,
    ⟨25, true, ((mkRat (100259) 1000000))⟩,
    ⟨157, false, ((mkRat (26257) 40000))⟩,
    ⟨19, false, ((mkRat (132969) 200000))⟩,
    ⟨26, true, ((mkRat (140299) 1000000))⟩,
    ⟨36, true, ((mkRat (161973) 1000000))⟩,
    ⟨368, true, ((mkRat (17099) 100000))⟩,
    ⟨678, true, ((mkRat (127753) 1000000))⟩,
    ⟨169, true, ((mkRat (62403) 500000))⟩,
    ⟨46, true, ((mkRat (176103) 500000))⟩,
    ⟨146, true, ((mkRat (57781) 500000))⟩,
    ⟨69, true, ((mkRat (63941) 500000))⟩,
    ⟨39, true, ((mkRat (76571) 200000))⟩,
    ⟨48, true, ((mkRat (10321) 25000))⟩,
    ⟨49, true, ((mkRat (75263) 200000))⟩,
    ⟨167, true, ((mkRat (155403) 500000))⟩,
    ⟨348, true, ((mkRat (77849) 250000))⟩,
    ⟨357, true, ((mkRat (340117) 1000000))⟩,
    ⟨359, true, ((mkRat (303571) 1000000))⟩,
    ⟨346, true, ((mkRat (130427) 1000000))⟩,
    ⟨139, true, ((mkRat (16831) 125000))⟩,
    ⟨36, true, ((mkRat (80987) 500000))⟩,
    ⟨368, true, ((mkRat (171163) 1000000))⟩,
    ⟨379, true, ((mkRat (46799) 500000))⟩,
    ⟨158, true, ((mkRat (117139) 500000))⟩,
    ⟨156, true, ((mkRat (133759) 1000000))⟩,
    ⟨456, true, ((mkRat (73043) 500000))⟩,
    ⟨159, true, ((mkRat (166299) 1000000))⟩,
    ⟨68, true, ((mkRat (43579) 250000))⟩,
    ⟨79, true, ((mkRat (61269) 500000))⟩,
    ⟨19, true, ((mkRat (352299) 1000000))⟩,
    ⟨28, true, ((mkRat (81523) 200000))⟩,
    ⟨37, true, ((mkRat (37927) 100000))⟩,
    ⟨78, true, ((mkRat (154269) 500000))⟩,
    ⟨135, true, ((mkRat (319759) 1000000))⟩,
    ⟨137, true, ((mkRat (160623) 500000))⟩,
    ⟨234, true, ((mkRat (316427) 1000000))⟩,
    ⟨458, true, ((mkRat (230457) 1000000))⟩,
    ⟨459, true, ((mkRat (98441) 500000))⟩,
    ⟨489, true, ((mkRat (63177) 500000))⟩,
    ⟨57, true, ((mkRat (118927) 1000000))⟩,
    ⟨567, true, ((mkRat (123467) 1000000))⟩,
    ⟨367, true, ((mkRat (124699) 1000000))⟩,
    ⟨568, true, ((mkRat (5057) 25000))⟩,
    ⟨569, true, ((mkRat (58939) 500000))⟩,
    ⟨25, true, ((mkRat (10029) 100000))⟩,
    ⟨379, true, ((mkRat (93699) 1000000))⟩,
    ⟨26, true, ((mkRat (28061) 200000))⟩,
    ⟨678, true, ((mkRat (63877) 500000))⟩,
    ⟨169, true, ((mkRat (25093) 200000))⟩,
    ⟨46, true, ((mkRat (176659) 500000))⟩,
    ⟨69, true, ((mkRat (128031) 1000000))⟩,
    ⟨37, true, ((mkRat (379673) 1000000))⟩,
    ⟨39, true, ((mkRat (76601) 200000))⟩,
    ⟨48, true, ((mkRat (416457) 1000000))⟩,
    ⟨49, true, ((mkRat (191441) 500000))⟩,
    ⟨137, true, ((mkRat (321347) 1000000))⟩,
    ⟨167, true, ((mkRat (62293) 200000))⟩,
    ⟨348, true, ((mkRat (156177) 500000))⟩,
    ⟨357, true, ((mkRat (170583) 500000))⟩,
    ⟨359, true, ((mkRat (151939) 500000))⟩,
    ⟨139, true, ((mkRat (33669) 250000))⟩,
    ⟨368, true, ((mkRat (171291) 1000000))⟩,
    ⟨178, true, ((mkRat (20073) 200000))⟩,
    ⟨379, true, ((mkRat (46931) 500000))⟩,
    ⟨158, true, ((mkRat (235677) 1000000))⟩,
    ⟨156, true, ((mkRat (2091) 15625))⟩,
    ⟨159, true, ((mkRat (33729) 200000))⟩,
    ⟨68, true, ((mkRat (87163) 500000))⟩,
    ⟨79, true, ((mkRat (12257) 100000))⟩,
    ⟨19, true, ((mkRat (70929) 200000))⟩,
    ⟨78, true, ((mkRat (30857) 100000))⟩,
    ⟨135, true, ((mkRat (19989) 62500))⟩,
    ⟨137, true, ((mkRat (160769) 500000))⟩,
    ⟨458, true, ((mkRat (115939) 500000))⟩,
    ⟨459, true, ((mkRat (99629) 500000))⟩,
    ⟨489, true, ((mkRat (126731) 1000000))⟩,
    ⟨57, true, ((mkRat (118931) 1000000))⟩,
    ⟨567, true, ((mkRat (123559) 1000000))⟩,
    ⟨367, true, ((mkRat (15593) 125000))⟩,
    ⟨569, true, ((mkRat (58957) 500000))⟩,
    ⟨157, false, ((mkRat (82053) 125000))⟩,
    ⟨379, true, ((mkRat (93889) 1000000))⟩,
    ⟨169, true, ((mkRat (3139) 25000))⟩,
    ⟨46, true, ((mkRat (176877) 500000))⟩,
    ⟨69, true, ((mkRat (12809) 100000))⟩,
    ⟨37, true, ((mkRat (189859) 500000))⟩,
    ⟨39, true, ((mkRat (47883) 125000))⟩,
    ⟨48, true, ((mkRat (208939) 500000))⟩,
    ⟨49, true, ((mkRat (192629) 500000))⟩,
    ⟨137, true, ((mkRat (64313) 200000))⟩,
    ⟨167, true, ((mkRat (7789) 25000))⟩,
    ⟨348, true, ((mkRat (312731) 1000000))⟩,
    ⟨357, true, ((mkRat (341303) 1000000))⟩,
    ⟨359, true, ((mkRat (151957) 500000))⟩,
    ⟨139, true, ((mkRat (67343) 500000))⟩,
    ⟨368, true, ((mkRat (171341) 1000000))⟩,
    ⟨379, true, ((mkRat (11739) 125000))⟩,
    ⟨158, true, ((mkRat (59041) 250000))⟩,
    ⟨156, true, ((mkRat (16729) 125000))⟩,
    ⟨159, true, ((mkRat (33889) 200000))⟩,
    ⟨68, true, ((mkRat (174331) 1000000))⟩,
    ⟨79, true, ((mkRat (7661) 62500))⟩,
    ⟨19, true, ((mkRat (71089) 200000))⟩,
    ⟨78, true, ((mkRat (9643) 31250))⟩,
    ⟨135, true, ((mkRat (39979) 125000))⟩,
    ⟨137, true, ((mkRat (160799) 500000))⟩,
    ⟨458, true, ((mkRat (232429) 1000000))⟩,
    ⟨459, true, ((mkRat (12507) 62500))⟩,
    ⟨489, true, ((mkRat (793) 6250))⟩,
    ⟨57, true, ((mkRat (29733) 250000))⟩,
    ⟨567, true, ((mkRat (30893) 250000))⟩,
    ⟨367, true, ((mkRat (124749) 1000000))⟩,
    ⟨569, true, ((mkRat (117919) 1000000))⟩,
    ⟨379, true, ((mkRat (93917) 1000000))⟩,
    ⟨169, true, ((mkRat (62787) 500000))⟩,
    ⟨46, true, ((mkRat (14157) 40000))⟩,
    ⟨69, true, ((mkRat (128113) 1000000))⟩,
    ⟨37, true, ((mkRat (379723) 1000000))⟩,
    ⟨39, true, ((mkRat (383087) 1000000))⟩,
    ⟨48, true, ((mkRat (418429) 1000000))⟩,
    ⟨49, true, ((mkRat (6033) 15625))⟩,
    ⟨137, true, ((mkRat (321603) 1000000))⟩,
    ⟨167, true, ((mkRat (155787) 500000))⟩,
    ⟨348, true, ((mkRat (3911) 12500))⟩,
    ⟨357, true, ((mkRat (341321) 1000000))⟩,
    ⟨359, true, ((mkRat (303919) 1000000))⟩,
    ⟨368, true, ((mkRat (171361) 1000000))⟩,
    ⟨379, true, ((mkRat (587) 6250))⟩,
    ⟨156, true, ((mkRat (133833) 1000000))⟩,
    ⟨159, true, ((mkRat (84863) 500000))⟩,
    ⟨79, true, ((mkRat (122577) 1000000))⟩,
    ⟨19, true, ((mkRat (177863) 500000))⟩,
    ⟨135, true, ((mkRat (319833) 1000000))⟩,
    ⟨458, true, ((mkRat (232643) 1000000))⟩,
    ⟨459, true, ((mkRat (200419) 1000000))⟩,
    ⟨489, true, ((mkRat (126937) 1000000))⟩,
    ⟨567, true, ((mkRat (61787) 500000))⟩,
    ⟨46, true, ((mkRat (353991) 1000000))⟩,
    ⟨69, true, ((mkRat (64061) 500000))⟩,
    ⟨39, true, ((mkRat (47887) 125000))⟩,
    ⟨48, true, ((mkRat (418643) 1000000))⟩,
    ⟨49, true, ((mkRat (386419) 1000000))⟩,
    ⟨348, true, ((mkRat (312937) 1000000))⟩,
    ⟨357, true, ((mkRat (341323) 1000000))⟩,
    ⟨368, true, ((mkRat (171369) 1000000))⟩,
    ⟨159, true, ((mkRat (169827) 1000000))⟩,
    ⟨19, true, ((mkRat (355827) 1000000))⟩,
    ⟨458, true, ((mkRat (116363) 500000))⟩,
    ⟨459, true, ((mkRat (200529) 1000000))⟩,
    ⟨489, true, ((mkRat (126959) 1000000))⟩,
    ⟨46, true, ((mkRat (354017) 1000000))⟩,
    ⟨69, true, ((mkRat (41) 320))⟩,
    ⟨39, true, ((mkRat (383099) 1000000))⟩,
    ⟨48, true, ((mkRat (209363) 500000))⟩,
    ⟨49, true, ((mkRat (386529) 1000000))⟩,
    ⟨348, true, ((mkRat (312959) 1000000))⟩,
    ⟨159, true, ((mkRat (169863) 1000000))⟩,
    ⟨19, true, ((mkRat (355863) 1000000))⟩,
    ⟨458, true, ((mkRat (116379) 500000))⟩,
    ⟨459, true, ((mkRat (25071) 125000))⟩,
    ⟨489, true, ((mkRat (15871) 125000))⟩,
    ⟨48, true, ((mkRat (209379) 500000))⟩,
    ⟨49, true, ((mkRat (48321) 125000))⟩,
    ⟨348, true, ((mkRat (39121) 125000))⟩,
    ⟨368, true, ((mkRat (171373) 1000000))⟩,
    ⟨458, true, ((mkRat (23277) 100000))⟩,
    ⟨459, true, ((mkRat (100291) 500000))⟩,
    ⟨48, true, ((mkRat (41877) 100000))⟩,
    ⟨49, true, ((mkRat (193291) 500000))⟩,
    ⟨46, true, ((mkRat (354033) 1000000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Records_eq : bittt_node_rmmppppmmmmpppmmmmmmStage0Records = bittt_node_rmmppppmmmmpppmmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area0_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area1_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area2_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area3_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area4_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area5_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area6_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area7_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area8_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area9_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area10_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area11_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area12_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area13_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area14_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area15_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area16_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area17_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area18_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area19_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area20_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records (240,4) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Area_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 4)] bittt_node_rmmppppmmmmpppmmmmmmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmStage0Area0_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area1_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area2_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area3_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area4_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area5_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area6_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area7_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area8_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area9_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area10_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area11_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area12_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area13_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area14_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area15_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area16_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area17_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area18_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area19_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Area20_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.factors (16,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Factors_checked : bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmStage0Factors0_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Factors1_checked, bittt_node_rmmppppmmmmpppmmmmmmStage0Factors2_checked]

def bittt_node_rmmppppmmmmpppmmmmmmStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (437867) 1000000), (mkRat (839789) 1000000)), ((mkRat (27683) 250000), (mkRat (212393) 1000000)), ((mkRat (20857) 200000), (mkRat (144011) 500000)), ((mkRat (29159) 250000), (mkRat (20381) 100000)), ((mkRat (113411) 500000), (mkRat (49281) 100000)), ((mkRat (47399) 125000), (mkRat (157861) 200000)), ((mkRat (60921) 250000), (mkRat (135293) 250000)), ((mkRat (419149) 500000), 1), ((mkRat (472549) 1000000), (mkRat (35199) 40000)), ((mkRat (16059) 31250), (mkRat (175821) 200000)), ((mkRat (912243) 1000000), 1), ((mkRat (109009) 250000), (mkRat (845899) 1000000)), ((mkRat (475011) 1000000), (mkRat (198409) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0CutData1 = some bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (437867) 1000000), (mkRat (839789) 1000000)), ((mkRat (27683) 250000), (mkRat (212393) 1000000)), ((mkRat (20857) 200000), (mkRat (144011) 500000)), ((mkRat (58327) 500000), (mkRat (20381) 100000)), ((mkRat (5671) 25000), (mkRat (49281) 100000)), ((mkRat (47399) 125000), (mkRat (157861) 200000)), ((mkRat (2437) 10000), (mkRat (135293) 250000)), ((mkRat (838323) 1000000), 1), ((mkRat (497121) 1000000), (mkRat (35199) 40000)), ((mkRat (16059) 31250), (mkRat (175821) 200000)), ((mkRat (912243) 1000000), 1), ((mkRat (109009) 250000), (mkRat (845899) 1000000)), ((mkRat (475011) 1000000), (mkRat (198409) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox1 bittt_node_rmmppppmmmmpppmmmmmmStage0CutData2 = some bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (437867) 1000000), (mkRat (839789) 1000000)), ((mkRat (27683) 250000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (144011) 500000)), ((mkRat (58327) 500000), (mkRat (20381) 100000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379447) 1000000), (mkRat (384033) 500000)), ((mkRat (2437) 10000), (mkRat (135293) 250000)), ((mkRat (838323) 1000000), 1), ((mkRat (497121) 1000000), (mkRat (35199) 40000)), ((mkRat (16059) 31250), (mkRat (175821) 200000)), ((mkRat (912243) 1000000), 1), ((mkRat (218059) 500000), (mkRat (845899) 1000000)), ((mkRat (475011) 1000000), (mkRat (198409) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox2 bittt_node_rmmppppmmmmpppmmmmmmStage0CutData3 = some bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (839789) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (144011) 500000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379447) 1000000), (mkRat (384033) 500000)), ((mkRat (2437) 10000), (mkRat (135293) 250000)), ((mkRat (838323) 1000000), 1), ((mkRat (497121) 1000000), (mkRat (35199) 40000)), ((mkRat (16059) 31250), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (218059) 500000), (mkRat (845899) 1000000)), ((mkRat (475041) 1000000), (mkRat (198409) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox3 bittt_node_rmmppppmmmmpppmmmmmmStage0CutData4 = some bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379447) 1000000), (mkRat (384033) 500000)), ((mkRat (123253) 500000), (mkRat (135293) 250000)), ((mkRat (838323) 1000000), 1), ((mkRat (497139) 1000000), (mkRat (35199) 40000)), ((mkRat (256953) 500000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (218059) 500000), (mkRat (845899) 1000000)), ((mkRat (475041) 1000000), (mkRat (198409) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox4 bittt_node_rmmppppmmmmpppmmmmmmStage0CutData5 = some bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.updates.drop 25).take 4
def bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379739) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (108157) 200000)), ((mkRat (838323) 1000000), 1), ((mkRat (497139) 1000000), (mkRat (35199) 40000)), ((mkRat (256953) 500000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (218059) 500000), (mkRat (845899) 1000000)), ((mkRat (475041) 1000000), (mkRat (198409) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox5 bittt_node_rmmppppmmmmpppmmmmmmStage0CutData6 = some bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox6 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmStage0CutData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmStage0CutData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmStage0CutData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmStage0CutData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmStage0CutData5 ++ (bittt_node_rmmppppmmmmpppmmmmmmStage0CutData6)))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmmmmStage0CutBox6 = bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmStage0Input updates = some bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmStage0Cut5_checked (bittt_node_rmmppppmmmmpppmmmmmmStage0Cut6_checked)))))))

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmStage0Factors_checked bittt_node_rmmppppmmmmpppmmmmmmStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmStage0_checked : bittt_node_rmmppppmmmmpppmmmmmmStage0.check .bittt bittt_node_rmmppppmmmmpppmmmmmmStage0Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmStage0Signs_checked bittt_node_rmmppppmmmmpppmmmmmmStage0Area_checked (bittt_node_rmmppppmmmmpppmmmmmmStage0Records_eq ▸ bittt_node_rmmppppmmmmpppmmmmmmStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmmmmmmStage1Input : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379739) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (108157) 200000)), ((mkRat (838323) 1000000), 1), ((mkRat (497139) 1000000), (mkRat (35199) 40000)), ((mkRat (256953) 500000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (218059) 500000), (mkRat (845899) 1000000)), ((mkRat (475041) 1000000), (mkRat (198409) 250000))]

def bittt_node_rmmppppmmmmpppmmmmmmStage1Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmStage1Facts0
theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts0 bittt_node_rmmppppmmmmpppmmmmmmStage1SignData1 = some bittt_node_rmmppppmmmmpppmmmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmStage1Facts1
theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts1 bittt_node_rmmppppmmmmpppmmmmmmStage1SignData2 = some bittt_node_rmmppppmmmmpppmmmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmStage1Facts2
theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts2 bittt_node_rmmppppmmmmpppmmmmmmStage1SignData3 = some bittt_node_rmmppppmmmmpppmmmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmStage1Facts3
theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts3 bittt_node_rmmppppmmmmpppmmmmmmStage1SignData4 = some bittt_node_rmmppppmmmmpppmmmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmStage1Facts4
theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts4 bittt_node_rmmppppmmmmpppmmmmmmStage1SignData5 = some bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts0 bittt_node_rmmppppmmmmpppmmmmmmStage1.signs = some bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmStage1SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmStage1SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmStage1SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmStage1SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmStage1Signs4_checked (bittt_node_rmmppppmmmmpppmmmmmmStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage1.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds9_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage1.area.seeds (72,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds_checked : bittt_node_rmmppppmmmmpppmmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds0_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds1_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds2_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds3_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds4_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds5_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds6_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds7_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds8_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds9_checked]

def bittt_node_rmmppppmmmmpppmmmmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (75666473) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (54739) 125000))⟩,
    ⟨26, true, ((mkRat (6746745967) 62500000000))⟩,
    ⟨28, true, ((mkRat (49936802269) 125000000000))⟩,
    ⟨34, true, ((mkRat (117354431629) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (145114918409) 200000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (17548597429) 125000000000))⟩,
    ⟨134, true, ((mkRat (35813716941) 200000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (184820708589) 500000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (182952195159) 500000000000))⟩,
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
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (111473) 125000))⟩,
    ⟨15, false, ((mkRat (22718085927) 125000000000))⟩,
    ⟨17, false, ((mkRat (111473) 125000))⟩,
    ⟨18, false, ((mkRat (19599294333) 25000000000))⟩,
    ⟨28, false, ((mkRat (839769) 1000000))⟩,
    ⟨34, false, ((mkRat (98845127053) 100000000000))⟩,
    ⟨35, false, ((mkRat (119944875683) 250000000000))⟩,
    ⟨37, false, ((mkRat (393568717167) 500000000000))⟩,
    ⟨38, false, ((mkRat (235772255437) 250000000000))⟩,
    ⟨47, false, ((mkRat (189631171877) 200000000000))⟩,
    ⟨48, false, ((mkRat (156793763753) 200000000000))⟩,
    ⟨135, false, ((mkRat (292843877949) 500000000000))⟩,
    ⟨138, false, ((mkRat (81874502409) 100000000000))⟩,
    ⟨157, false, ((mkRat (331783216457) 500000000000))⟩,
    ⟨248, false, ((mkRat (38741) 50000))⟩,
    ⟨345, false, ((mkRat (175715412513) 250000000000))⟩,
    ⟨347, false, ((mkRat (137802707319) 200000000000))⟩,
    ⟨357, false, ((mkRat (339749446809) 500000000000))⟩,
    ⟨358, false, ((mkRat (385743414779) 500000000000))⟩,
    ⟨359, false, ((mkRat (292670432713) 500000000000))⟩,
    ⟨457, false, ((mkRat (27641856807) 40000000000))⟩,
    ⟨25, true, ((mkRat (99339) 1000000))⟩,
    ⟨35, true, ((mkRat (49361) 250000))⟩,
    ⟨48, true, ((mkRat (322627) 1000000))⟩,
    ⟨57, true, ((mkRat (3607) 31250))⟩,
    ⟨346, true, ((mkRat (116581) 1000000))⟩,
    ⟨36, true, ((mkRat (39243) 250000))⟩,
    ⟨368, true, ((mkRat (168893) 1000000))⟩,
    ⟨147, true, ((mkRat (100149) 1000000))⟩,
    ⟨458, true, ((mkRat (4109) 20000))⟩,
    ⟨158, true, ((mkRat (95569) 500000))⟩,
    ⟨68, true, ((mkRat (34433) 200000))⟩,
    ⟨156, true, ((mkRat (32149) 250000))⟩,
    ⟨456, true, ((mkRat (71161) 500000))⟩,
    ⟨459, true, ((mkRat (16529) 125000))⟩,
    ⟨79, true, ((mkRat (122477) 1000000))⟩,
    ⟨16, true, ((mkRat (78649) 250000))⟩,
    ⟨345, false, ((mkRat (87251) 125000))⟩,
    ⟨37, true, ((mkRat (85743) 250000))⟩,
    ⟨48, true, ((mkRat (7829) 20000))⟩,
    ⟨49, true, ((mkRat (39779) 125000))⟩,
    ⟨78, true, ((mkRat (308477) 1000000))⟩,
    ⟨135, true, ((mkRat (78649) 250000))⟩,
    ⟨159, true, ((mkRat (13459) 100000))⟩,
    ⟨178, true, ((mkRat (98027) 1000000))⟩,
    ⟨345, true, ((mkRat (9271) 25000))⟩,
    ⟨458, true, ((mkRat (217681) 1000000))⟩,
    ⟨459, true, ((mkRat (34491) 200000))⟩,
    ⟨346, true, ((mkRat (64713) 500000))⟩,
    ⟨489, true, ((mkRat (124123) 1000000))⟩,
    ⟨367, true, ((mkRat (120683) 1000000))⟩,
    ⟨568, true, ((mkRat (2011) 10000))⟩,
    ⟨146, true, ((mkRat (13589) 125000))⟩,
    ⟨57, true, ((mkRat (118921) 1000000))⟩,
    ⟨157, false, ((mkRat (82087) 125000))⟩,
    ⟨19, false, ((mkRat (664937) 1000000))⟩,
    ⟨26, true, ((mkRat (14013) 100000))⟩,
    ⟨36, true, ((mkRat (161697) 1000000))⟩,
    ⟨678, true, ((mkRat (1992) 15625))⟩,
    ⟨169, true, ((mkRat (60113) 500000))⟩,
    ⟨46, true, ((mkRat (349457) 1000000))⟩,
    ⟨146, true, ((mkRat (23087) 200000))⟩,
    ⟨149, true, ((mkRat (827) 8000))⟩,
    ⟨69, true, ((mkRat (127513) 1000000))⟩,
    ⟨138, true, ((mkRat (37903) 100000))⟩,
    ⟨39, true, ((mkRat (38221) 100000))⟩,
    ⟨48, true, ((mkRat (403681) 1000000))⟩,
    ⟨49, true, ((mkRat (71691) 200000))⟩,
    ⟨167, true, ((mkRat (153113) 500000))⟩,
    ⟨348, true, ((mkRat (310123) 1000000))⟩,
    ⟨346, true, ((mkRat (1043) 8000))⟩,
    ⟨139, true, ((mkRat (134537) 1000000))⟩,
    ⟨36, true, ((mkRat (32393) 200000))⟩,
    ⟨178, true, ((mkRat (100653) 1000000))⟩,
    ⟨156, true, ((mkRat (26643) 200000))⟩,
    ⟨456, true, ((mkRat (145507) 1000000))⟩,
    ⟨159, true, ((mkRat (39699) 250000))⟩,
    ⟨68, true, ((mkRat (174249) 1000000))⟩,
    ⟨16, true, ((mkRat (63843) 200000))⟩,
    ⟨19, true, ((mkRat (86199) 250000))⟩,
    ⟨28, true, ((mkRat (407379) 1000000))⟩,
    ⟨37, true, ((mkRat (11739) 31250))⟩,
    ⟨135, true, ((mkRat (63843) 200000))⟩,
    ⟨137, true, ((mkRat (320537) 1000000))⟩,
    ⟨345, true, ((mkRat (375703) 1000000))⟩,
    ⟨458, true, ((mkRat (226851) 1000000))⟩,
    ⟨459, true, ((mkRat (47579) 250000))⟩,
    ⟨346, true, ((mkRat (130429) 1000000))⟩,
    ⟨489, true, ((mkRat (125399) 1000000))⟩,
    ⟨567, true, ((mkRat (61411) 500000))⟩,
    ⟨367, true, ((mkRat (124301) 1000000))⟩,
    ⟨568, true, ((mkRat (5057) 25000))⟩,
    ⟨25, true, ((mkRat (50137) 500000))⟩,
    ⟨157, false, ((mkRat (10256) 15625))⟩,
    ⟨19, false, ((mkRat (66483) 100000))⟩,
    ⟨26, true, ((mkRat (70157) 500000))⟩,
    ⟨36, true, ((mkRat (161981) 1000000))⟩,
    ⟨368, true, ((mkRat (170999) 1000000))⟩,
    ⟨678, true, ((mkRat (25551) 200000))⟩,
    ⟨169, true, ((mkRat (15601) 125000))⟩,
    ⟨46, true, ((mkRat (14089) 40000))⟩,
    ⟨146, true, ((mkRat (57783) 500000))⟩,
    ⟨69, true, ((mkRat (63943) 500000))⟩,
    ⟨37, true, ((mkRat (189641) 500000))⟩,
    ⟨39, true, ((mkRat (382867) 1000000))⟩,
    ⟨48, true, ((mkRat (412851) 1000000))⟩,
    ⟨49, true, ((mkRat (94079) 250000))⟩,
    ⟨167, true, ((mkRat (38851) 125000))⟩,
    ⟨348, true, ((mkRat (311399) 1000000))⟩,
    ⟨357, true, ((mkRat (340123) 1000000))⟩,
    ⟨346, true, ((mkRat (2038) 15625))⟩,
    ⟨139, true, ((mkRat (2104) 15625))⟩,
    ⟨368, true, ((mkRat (42793) 250000))⟩,
    ⟨379, true, ((mkRat (18721) 200000))⟩,
    ⟨158, true, ((mkRat (46857) 200000))⟩,
    ⟨156, true, ((mkRat (133761) 1000000))⟩,
    ⟨456, true, ((mkRat (14609) 100000))⟩,
    ⟨159, true, ((mkRat (166301) 1000000))⟩,
    ⟨68, true, ((mkRat (87163) 500000))⟩,
    ⟨79, true, ((mkRat (2451) 20000))⟩,
    ⟨19, true, ((mkRat (352301) 1000000))⟩,
    ⟨28, true, ((mkRat (10191) 25000))⟩,
    ⟨78, true, ((mkRat (6171) 20000))⟩,
    ⟨135, true, ((mkRat (319761) 1000000))⟩,
    ⟨137, true, ((mkRat (321261) 1000000))⟩,
    ⟨345, true, ((mkRat (188139) 500000))⟩,
    ⟨458, true, ((mkRat (115231) 500000))⟩,
    ⟨459, true, ((mkRat (196883) 1000000))⟩,
    ⟨489, true, ((mkRat (25271) 200000))⟩,
    ⟨57, true, ((mkRat (118929) 1000000))⟩,
    ⟨567, true, ((mkRat (30867) 250000))⟩,
    ⟨367, true, ((mkRat (3897) 31250))⟩,
    ⟨568, true, ((mkRat (202283) 1000000))⟩,
    ⟨25, true, ((mkRat (20061) 200000))⟩,
    ⟨379, true, ((mkRat (23427) 250000))⟩,
    ⟨26, true, ((mkRat (140319) 1000000))⟩,
    ⟨678, true, ((mkRat (31939) 250000))⟩,
    ⟨169, true, ((mkRat (125467) 1000000))⟩,
    ⟨46, true, ((mkRat (176667) 500000))⟩,
    ⟨146, true, ((mkRat (115567) 1000000))⟩,
    ⟨69, true, ((mkRat (25607) 200000))⟩,
    ⟨37, true, ((mkRat (75937) 200000))⟩,
    ⟨39, true, ((mkRat (47877) 125000))⟩,
    ⟨48, true, ((mkRat (208231) 500000))⟩,
    ⟨49, true, ((mkRat (382883) 1000000))⟩,
    ⟨137, true, ((mkRat (80341) 250000))⟩,
    ⟨167, true, ((mkRat (311467) 1000000))⟩,
    ⟨348, true, ((mkRat (62471) 200000))⟩,
    ⟨357, true, ((mkRat (85293) 250000))⟩,
    ⟨139, true, ((mkRat (134683) 1000000))⟩,
    ⟨368, true, ((mkRat (1713) 10000))⟩,
    ⟨178, true, ((mkRat (100661) 1000000))⟩,
    ⟨379, true, ((mkRat (93871) 1000000))⟩,
    ⟨158, true, ((mkRat (235681) 1000000))⟩,
    ⟨156, true, ((mkRat (66913) 500000))⟩,
    ⟨456, true, ((mkRat (146159) 1000000))⟩,
    ⟨159, true, ((mkRat (21081) 125000))⟩,
    ⟨68, true, ((mkRat (174337) 1000000))⟩,
    ⟨79, true, ((mkRat (61291) 500000))⟩,
    ⟨19, true, ((mkRat (44331) 125000))⟩,
    ⟨28, true, ((mkRat (50957) 125000))⟩,
    ⟨78, true, ((mkRat (154291) 500000))⟩,
    ⟨135, true, ((mkRat (159913) 500000))⟩,
    ⟨137, true, ((mkRat (160777) 500000))⟩,
    ⟨458, true, ((mkRat (5797) 25000))⟩,
    ⟨459, true, ((mkRat (199259) 1000000))⟩,
    ⟨489, true, ((mkRat (31683) 250000))⟩,
    ⟨57, true, ((mkRat (118933) 1000000))⟩,
    ⟨567, true, ((mkRat (3089) 25000))⟩,
    ⟨367, true, ((mkRat (31187) 250000))⟩,
    ⟨25, true, ((mkRat (100307) 1000000))⟩,
    ⟨157, false, ((mkRat (656383) 1000000))⟩,
    ⟨19, false, ((mkRat (664829) 1000000))⟩,
    ⟨379, true, ((mkRat (46949) 500000))⟩,
    ⟨26, true, ((mkRat (877) 6250))⟩,
    ⟨169, true, ((mkRat (125563) 1000000))⟩,
    ⟨46, true, ((mkRat (353769) 1000000))⟩,
    ⟨69, true, ((mkRat (128093) 1000000))⟩,
    ⟨37, true, ((mkRat (379729) 1000000))⟩,
    ⟨39, true, ((mkRat (191537) 500000))⟩,
    ⟨48, true, ((mkRat (10447) 25000))⟩,
    ⟨49, true, ((mkRat (385259) 1000000))⟩,
    ⟨137, true, ((mkRat (321581) 1000000))⟩,
    ⟨167, true, ((mkRat (311563) 1000000))⟩,
    ⟨348, true, ((mkRat (78183) 250000))⟩,
    ⟨357, true, ((mkRat (85327) 250000))⟩,
    ⟨139, true, ((mkRat (67347) 500000))⟩,
    ⟨368, true, ((mkRat (3427) 20000))⟩,
    ⟨379, true, ((mkRat (93921) 1000000))⟩,
    ⟨156, true, ((mkRat (26767) 200000))⟩,
    ⟨159, true, ((mkRat (169447) 1000000))⟩,
    ⟨68, true, ((mkRat (174341) 1000000))⟩,
    ⟨79, true, ((mkRat (30647) 250000))⟩,
    ⟨19, true, ((mkRat (355447) 1000000))⟩,
    ⟨78, true, ((mkRat (77147) 250000))⟩,
    ⟨135, true, ((mkRat (63967) 200000))⟩,
    ⟨137, true, ((mkRat (64323) 200000))⟩,
    ⟨458, true, ((mkRat (232431) 1000000))⟩,
    ⟨459, true, ((mkRat (100057) 500000))⟩,
    ⟨489, true, ((mkRat (793) 6250))⟩,
    ⟨567, true, ((mkRat (123573) 1000000))⟩,
    ⟨367, true, ((mkRat (124753) 1000000))⟩,
    ⟨57, true, ((mkRat (59467) 500000))⟩,
    ⟨379, true, ((mkRat (46963) 500000))⟩,
    ⟨46, true, ((mkRat (17697) 50000))⟩,
    ⟨69, true, ((mkRat (32029) 250000))⟩,
    ⟨39, true, ((mkRat (383097) 1000000))⟩,
    ⟨48, true, ((mkRat (418431) 1000000))⟩,
    ⟨49, true, ((mkRat (193057) 500000))⟩,
    ⟨137, true, ((mkRat (16081) 50000))⟩,
    ⟨348, true, ((mkRat (3911) 12500))⟩,
    ⟨357, true, ((mkRat (170663) 500000))⟩,
    ⟨368, true, ((mkRat (17137) 100000))⟩,
    ⟨379, true, ((mkRat (93929) 1000000))⟩,
    ⟨156, true, ((mkRat (33459) 250000))⟩,
    ⟨159, true, ((mkRat (169729) 1000000))⟩,
    ⟨79, true, ((mkRat (122589) 1000000))⟩,
    ⟨19, true, ((mkRat (355729) 1000000))⟩,
    ⟨135, true, ((mkRat (79959) 250000))⟩,
    ⟨458, true, ((mkRat (46529) 200000))⟩,
    ⟨459, true, ((mkRat (200421) 1000000))⟩,
    ⟨489, true, ((mkRat (126937) 1000000))⟩,
    ⟨46, true, ((mkRat (177003) 500000))⟩,
    ⟨69, true, ((mkRat (41) 320))⟩,
    ⟨39, true, ((mkRat (191553) 500000))⟩,
    ⟨48, true, ((mkRat (83729) 200000))⟩,
    ⟨49, true, ((mkRat (386421) 1000000))⟩,
    ⟨348, true, ((mkRat (312937) 1000000))⟩,
    ⟨368, true, ((mkRat (171377) 1000000))⟩,
    ⟨159, true, ((mkRat (16983) 100000))⟩,
    ⟨19, true, ((mkRat (35583) 100000))⟩,
    ⟨458, true, ((mkRat (232727) 1000000))⟩,
    ⟨459, true, ((mkRat (200531) 1000000))⟩,
    ⟨489, true, ((mkRat (1587) 12500))⟩,
    ⟨46, true, ((mkRat (22127) 62500))⟩,
    ⟨69, true, ((mkRat (128129) 1000000))⟩,
    ⟨39, true, ((mkRat (38311) 100000))⟩,
    ⟨48, true, ((mkRat (418727) 1000000))⟩,
    ⟨49, true, ((mkRat (386531) 1000000))⟩,
    ⟨348, true, ((mkRat (978) 3125))⟩,
    ⟨368, true, ((mkRat (8569) 50000))⟩,
    ⟨159, true, ((mkRat (84933) 500000))⟩,
    ⟨19, true, ((mkRat (177933) 500000))⟩,
    ⟨458, true, ((mkRat (232759) 1000000))⟩,
    ⟨459, true, ((mkRat (200571) 1000000))⟩,
    ⟨489, true, ((mkRat (15871) 125000))⟩,
    ⟨46, true, ((mkRat (177021) 500000))⟩,
    ⟨69, true, ((mkRat (12813) 100000))⟩,
    ⟨39, true, ((mkRat (383111) 1000000))⟩,
    ⟨48, true, ((mkRat (418759) 1000000))⟩,
    ⟨49, true, ((mkRat (386571) 1000000))⟩,
    ⟨348, true, ((mkRat (39121) 125000))⟩,
    ⟨159, true, ((mkRat (169879) 1000000))⟩,
    ⟨19, true, ((mkRat (355879) 1000000))⟩,
    ⟨458, true, ((mkRat (58193) 250000))⟩,
    ⟨489, true, ((mkRat (126971) 1000000))⟩,
    ⟨48, true, ((mkRat (104693) 250000))⟩,
    ⟨348, true, ((mkRat (312971) 1000000))⟩,
    ⟨368, true, ((mkRat (85691) 500000))⟩,
    ⟨46, true, ((mkRat (354047) 1000000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Records_eq : bittt_node_rmmppppmmmmpppmmmmmmStage1Records = bittt_node_rmmppppmmmmpppmmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area0_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area1_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area2_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area3_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area4_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area5_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area6_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area7_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area8_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area9_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area10_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area11_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area12_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area13_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area14_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area15_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area16_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area17_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area18_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area19_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records (228,11) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Area_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 11)] bittt_node_rmmppppmmmmpppmmmmmmStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmStage1Area0_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area1_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area2_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area3_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area4_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area5_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area6_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area7_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area8_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area9_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area10_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area11_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area12_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area13_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area14_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area15_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area16_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area17_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area18_checked, bittt_node_rmmppppmmmmpppmmmmmmStage1Area19_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmStage1.coordinate.factors (0,2)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Factors_checked : bittt_node_rmmppppmmmmpppmmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmStage1Factors0_checked]

def bittt_node_rmmppppmmmmpppmmmmmmStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmStage1.coordinate.updates.drop 0).take 2
def bittt_node_rmmppppmmmmpppmmmmmmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (54739) 125000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379753) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (838323) 1000000), 1), ((mkRat (497139) 1000000), (mkRat (35199) 40000)), ((mkRat (256953) 500000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (218059) 500000), (mkRat (845899) 1000000)), ((mkRat (475041) 1000000), (mkRat (198409) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1CutData1 = some bittt_node_rmmppppmmmmpppmmmmmmStage1CutBox1 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmmmStage1.coordinate.final := by
  exact bittt_node_rmmppppmmmmpppmmmmmmStage1Cut1_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmmmStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmStage1Factors_checked bittt_node_rmmppppmmmmpppmmmmmmStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmStage1_checked : bittt_node_rmmppppmmmmpppmmmmmmStage1.check .bittt bittt_node_rmmppppmmmmpppmmmmmmStage1Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmStage1Signs_checked bittt_node_rmmppppmmmmpppmmmmmmStage1Area_checked (bittt_node_rmmppppmmmmpppmmmmmmStage1Records_eq ▸ bittt_node_rmmppppmmmmpppmmmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
