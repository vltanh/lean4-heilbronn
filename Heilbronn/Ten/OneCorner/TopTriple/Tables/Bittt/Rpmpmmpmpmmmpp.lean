module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpmpmmmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmpmmmppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-34401781361) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 5) false ((mkRat (16881646899) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-97455392217) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-1461) 40000)),
    .box (1, 8, 9) false ((mkRat (92773793861) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (20313659119) 226750000000)),
    .box (2, 6, 7) false ((mkRat (18553629803) 250000000000)),
    .box (3, 5, 8) false ((mkRat (7730037161) 500000000000)),
    .box (4, 5, 7) true ((mkRat (29982771363) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (42681028399) 500000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(5, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [9], 6, ((5, 6, 7), false)⟩ false ((mkRat (321641887) 500000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (353477) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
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
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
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
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (813404077) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (953333623) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (477343619) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (813272341) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (377755669187) 500000000000))),
    (.cap (0, 8, 9) false .box, ((mkRat (724902861391) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (1, 3, 8) true .box, ((mkRat (438151913729) 500000000000))),
    (.cap (1, 8, 9) false .box, ((mkRat (302851848663) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (77784387157) 113375000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (321641887) 500000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (20146707043) 31250000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [63, 46, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (290667) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [69, 24, 31], ⟨areaIndex (3, 6, 7), false, ((mkRat (15079) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [7, 14, 8, 13, 67], ⟨areaIndex (0, 3, 5), true, ((mkRat (119771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 15, 11, 14, 68], ⟨areaIndex (0, 4, 5), true, ((mkRat (124829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [23, 32, 25, 29, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (51631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [34, 0, 25, 4, 62], ⟨areaIndex (1, 2, 3), true, ((mkRat (59881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [35, 6, 39, 4, 77], ⟨areaIndex (2, 3, 4), true, ((mkRat (148947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [39, 8, 46, 6, 74], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 8, 9⟩), [39, 26, 46, 23, 74], ⟨areaIndex (1, 3, 9), true, ((mkRat (126423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [37, 80, 47, 6, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (130521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [44, 81, 52, 25, 73], ⟨areaIndex (1, 7, 8), true, ((mkRat (25897) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [39, 21, 46, 11, 77], ⟨areaIndex (4, 8, 9), true, ((mkRat (155657) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 6 7), [24, 13, 31, 79, 25, 12, 78], ⟨areaIndex (0, 1, 5), true, ((mkRat (139813) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 8 9), [26, 15, 46, 89, 85, 14, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (29487) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [42, 20, 46, 16, 43, 19, 62], ⟨areaIndex (6, 8, 9), true, ((mkRat (95697) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [48, 20, 88, 13, 49, 19, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (123877) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [82, 14, 33, 3, 22, 8, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (50813) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [36, 17, 47, 8, 37, 14, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (1219) 10000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 7), [12, 25, 16, 93, 13, 24, 57], ⟨areaIndex (5, 6, 7), true, ((mkRat (12693) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 8), [13, 26, 19, 93, 14, 25, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (157437) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 27, 83, 89, 6, 22, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (107413) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 46, 20, 38, 11, 44, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (162619) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [97, 90, 89], ⟨areaIndex (0, 1, 3), true, ((mkRat (394661) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [94, 90, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (72467) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [45, 84, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (192531) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [46, 63, 84], ⟨areaIndex (0, 8, 9), false, ((mkRat (82659) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [50, 86, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (316521) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 96], ⟨areaIndex (0, 7, 8), true, ((mkRat (343437) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 92], ⟨areaIndex (0, 8, 9), true, ((mkRat (309877) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 94, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (3079) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 45, 98], ⟨areaIndex (3, 4, 7), true, ((mkRat (348619) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 46, 88], ⟨areaIndex (3, 4, 8), true, ((mkRat (341657) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [46, 40, 92], ⟨areaIndex (3, 5, 8), true, ((mkRat (309877) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [46, 43, 91], ⟨areaIndex (3, 6, 8), true, ((mkRat (281697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [56, 22, 5, 89, 84, 85, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (26493) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [61, 37, 86, 100, 9, 107], ⟨areaIndex (4, 6, 7), true, ((mkRat (27751) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [63, 109, 14, 90, 6, 103], ⟨areaIndex (0, 4, 5), true, ((mkRat (26141) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 46, 105, 84, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (550457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [66, 49, 15, 113, 4, 83, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (99099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [66, 49, 15, 113, 104, 52, 55], ⟨areaIndex (5, 7, 8), true, ((mkRat (2733) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 51, 18, 86, 104, 52, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (7519) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [67, 116, 14, 13, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (44199) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [67, 116, 14, 13, 64, 52], ⟨areaIndex (4, 5, 7), false, ((mkRat (141641) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [102, 92, 15, 14, 103, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (142117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [102, 92, 15, 14, 61, 108, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (651379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [69, 41, 31, 24, 26, 87], ⟨areaIndex (1, 6, 8), true, ((mkRat (93993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [69, 41, 31, 24, 29, 108, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (122303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [121, 47, 94, 37, 6, 120], ⟨areaIndex (0, 4, 6), true, ((mkRat (139943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [121, 47, 94, 37, 74, 118], ⟨areaIndex (3, 6, 8), false, ((mkRat (306173) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [74, 88, 46, 39, 61, 65], ⟨areaIndex (0, 4, 9), false, ((mkRat (419703) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [75, 54, 45, 111, 108, 48, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (77919) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [75, 54, 45, 111, 110, 53, 117], ⟨areaIndex (6, 8, 9), true, ((mkRat (62389) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [125, 128, 46, 43, 63, 17], ⟨areaIndex (0, 8, 9), false, ((mkRat (129927) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 1, true⟩, [119, 95, 112, 47, 1, 89, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (179259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [119, 95, 112, 47, 74, 118, 44], ⟨areaIndex (3, 6, 8), false, ((mkRat (304107) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [76, 53, 123, 47, 98, 54, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (51521) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [122, 130, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (91563) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [123, 124, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (177623) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 116], ⟨areaIndex (0, 7, 8), true, ((mkRat (22557) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 46, 127], ⟨areaIndex (3, 4, 8), true, ((mkRat (170919) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [45, 43, 132], ⟨areaIndex (3, 6, 7), true, ((mkRat (144521) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 128], ⟨areaIndex (3, 6, 8), true, ((mkRat (155389) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [47, 123, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (308303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [134, 15, 11, 14, 129], ⟨areaIndex (0, 4, 5), true, ((mkRat (150207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [23, 87, 25, 29, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (106633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [34, 99, 25, 4, 62], ⟨areaIndex (1, 2, 3), true, ((mkRat (124471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [35, 6, 39, 4, 114], ⟨areaIndex (2, 3, 4), true, ((mkRat (78651) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [37, 140, 47, 6, 121], ⟨areaIndex (0, 4, 6), true, ((mkRat (70549) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [52, 2, 141, 135, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (107917) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [39, 105, 46, 11, 114], ⟨areaIndex (4, 8, 9), true, ((mkRat (33921) 200000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 6 7), [24, 13, 31, 90, 25, 12, 78], ⟨areaIndex (0, 1, 5), true, ((mkRat (72039) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 8 9), [26, 15, 46, 147, 85, 14, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (148089) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [139, 20, 146, 13, 49, 135, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (38007) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [142, 14, 115, 133, 22, 8, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (112413) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [106, 17, 47, 8, 37, 14, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (31301) 250000))⟩⟩,
    ⟨.relation (.six 1 3 5 6 7 8), [117, 150, 116, 24, 53, 25, 70], ⟨areaIndex (5, 6, 7), true, ((mkRat (1682) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [25, 5, 101, 22, 2, 115, 57], ⟨areaIndex (2, 5, 7), true, ((mkRat (169127) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 136, 135, 106, 14, 107, 61], ⟨areaIndex (5, 7, 8), true, ((mkRat (176867) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 46, 20, 136, 11, 44, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (168749) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [25, 123, 44, 28, 145, 37, 70], ⟨areaIndex (4, 6, 7), true, ((mkRat (59091) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [150, 148, 147], ⟨areaIndex (0, 1, 3), true, ((mkRat (20229) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [151, 148, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (366293) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [123, 144, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (356401) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 154], ⟨areaIndex (0, 7, 8), true, ((mkRat (362867) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 149], ⟨areaIndex (0, 8, 9), true, ((mkRat (84507) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 151, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (77801) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 46, 146], ⟨areaIndex (3, 4, 8), true, ((mkRat (71121) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [61, 37, 144, 158, 58, 59], ⟨areaIndex (0, 2, 6), false, ((mkRat (51321) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 46, 161, 84, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (261153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [126, 49, 15, 140, 4, 143, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (25031) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 49, 15, 140, 160, 52, 55], ⟨areaIndex (5, 7, 8), true, ((mkRat (182697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [126, 51, 18, 144, 160, 52, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (122899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [129, 149, 15, 14, 159, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (37593) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [129, 149, 15, 14, 61, 163, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (160823) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [69, 137, 31, 24, 26, 145], ⟨areaIndex (1, 6, 8), true, ((mkRat (94503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [69, 137, 31, 24, 22, 166, 153], ⟨areaIndex (2, 5, 6), true, ((mkRat (10281) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [69, 137, 31, 24, 29, 163, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (123947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [170, 47, 151, 37, 6, 169], ⟨areaIndex (0, 4, 6), true, ((mkRat (8931) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [170, 47, 151, 37, 73, 75], ⟨areaIndex (3, 6, 7), false, ((mkRat (150453) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [75, 54, 45, 111, 138, 53, 168], ⟨areaIndex (6, 8, 9), true, ((mkRat (129409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [131, 176, 46, 43, 63, 17], ⟨areaIndex (0, 8, 9), false, ((mkRat (161893) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 1, true⟩, [119, 152, 156, 47, 1, 147, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (36089) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [119, 152, 156, 47, 74, 118, 44], ⟨areaIndex (3, 6, 8), false, ((mkRat (608127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [76, 53, 173, 47, 155, 54, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (103927) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [171, 178, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (91987) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [173, 174, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (359843) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 167], ⟨areaIndex (0, 7, 8), true, ((mkRat (368697) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [45, 43, 180], ⟨areaIndex (3, 6, 7), true, ((mkRat (289927) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 176], ⟨areaIndex (3, 6, 8), true, ((mkRat (315409) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [47, 173, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (309947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [182, 15, 11, 14, 177], ⟨areaIndex (0, 4, 5), true, ((mkRat (30269) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [23, 145, 25, 29, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (108011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [34, 157, 25, 4, 62], ⟨areaIndex (1, 2, 3), true, ((mkRat (25121) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [35, 6, 39, 4, 165], ⟨areaIndex (2, 3, 4), true, ((mkRat (8289) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [37, 187, 47, 6, 170], ⟨areaIndex (0, 4, 6), true, ((mkRat (35759) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [52, 2, 188, 183, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (54659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [39, 161, 46, 11, 165], ⟨areaIndex (4, 8, 9), true, ((mkRat (183759) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 6 7), [24, 13, 31, 148, 25, 12, 175], ⟨areaIndex (0, 1, 5), true, ((mkRat (72251) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 8 9), [26, 15, 46, 194, 85, 14, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (74077) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [186, 20, 193, 13, 49, 183, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (77921) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [189, 14, 166, 181, 22, 8, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (113063) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [162, 17, 47, 8, 37, 14, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (62791) 500000))⟩⟩,
    ⟨.relation (.six 1 3 5 6 7 8), [168, 197, 167, 24, 53, 25, 70], ⟨areaIndex (5, 6, 7), true, ((mkRat (54449) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [25, 5, 101, 22, 2, 166, 57], ⟨areaIndex (2, 5, 7), true, ((mkRat (84919) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 46, 20, 163, 11, 44, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (42523) 250000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [25, 173, 44, 28, 192, 37, 70], ⟨areaIndex (4, 6, 7), true, ((mkRat (7477) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [197, 195, 194], ⟨areaIndex (0, 1, 3), true, ((mkRat (405719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [198, 195, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (22921) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [173, 191, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (359983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 196], ⟨areaIndex (0, 8, 9), true, ((mkRat (170921) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 198, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (155791) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 46, 193], ⟨areaIndex (3, 4, 8), true, ((mkRat (369759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [164, 172, 12, 5, 84, 35, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (106279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [61, 37, 191, 204, 58, 59], ⟨areaIndex (0, 2, 6), false, ((mkRat (12812) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 46, 206, 84, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (129623) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [126, 49, 15, 187, 4, 190, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (101063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 49, 15, 187, 183, 52, 55], ⟨areaIndex (5, 7, 8), true, ((mkRat (36927) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [126, 51, 18, 191, 183, 52, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (24709) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [177, 196, 15, 14, 205, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (75683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [177, 196, 15, 14, 61, 208, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (640151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [69, 184, 31, 24, 26, 192], ⟨areaIndex (1, 6, 8), true, ((mkRat (23667) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [69, 184, 31, 24, 22, 212, 200], ⟨areaIndex (2, 5, 6), true, ((mkRat (20601) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [69, 184, 31, 24, 29, 208, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (25123) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [216, 47, 198, 37, 6, 215], ⟨areaIndex (0, 4, 6), true, ((mkRat (143741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [216, 47, 198, 37, 73, 75], ⟨areaIndex (3, 6, 7), false, ((mkRat (601253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [75, 54, 45, 209, 185, 53, 214], ⟨areaIndex (6, 8, 9), true, ((mkRat (651) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [179, 222, 46, 43, 63, 17], ⟨areaIndex (0, 8, 9), false, ((mkRat (80941) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 1, true⟩, [119, 199, 202, 47, 1, 194, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (180621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [119, 199, 202, 47, 74, 118, 44], ⟨areaIndex (3, 6, 8), false, ((mkRat (608109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [76, 53, 219, 47, 201, 54, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (2603) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [217, 224, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (368289) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [219, 220, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (90589) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 213], ⟨areaIndex (0, 7, 8), true, ((mkRat (74127) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [45, 43, 226], ⟨areaIndex (3, 6, 7), true, ((mkRat (7253) 25000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 222], ⟨areaIndex (3, 6, 8), true, ((mkRat (1581) 5000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [47, 219, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (62323) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [228, 15, 11, 14, 223], ⟨areaIndex (0, 4, 5), true, ((mkRat (151717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [23, 192, 25, 29, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (108457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [34, 203, 25, 4, 62], ⟨areaIndex (1, 2, 3), true, ((mkRat (25147) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [35, 6, 39, 4, 211], ⟨areaIndex (2, 3, 4), true, ((mkRat (167) 1000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [37, 233, 47, 6, 216], ⟨areaIndex (0, 4, 6), true, ((mkRat (8987) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [52, 2, 234, 229, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (109711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [39, 206, 46, 11, 211], ⟨areaIndex (4, 8, 9), true, ((mkRat (37159) 200000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 6 7), [24, 13, 31, 195, 25, 12, 221], ⟨areaIndex (0, 1, 5), true, ((mkRat (72323) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 8 9), [26, 15, 46, 240, 85, 14, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (148177) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [232, 20, 239, 13, 49, 229, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (156769) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [235, 14, 212, 227, 22, 8, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (22691) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [207, 17, 47, 8, 37, 14, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (201) 1600))⟩⟩,
    ⟨.relation (.six 1 3 5 6 7 8), [214, 243, 213, 24, 53, 25, 70], ⟨areaIndex (5, 6, 7), true, ((mkRat (54621) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [25, 5, 101, 22, 2, 212, 57], ⟨areaIndex (2, 5, 7), true, ((mkRat (17049) 100000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 46, 20, 208, 11, 44, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (171473) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [25, 219, 44, 28, 238, 37, 70], ⟨areaIndex (4, 6, 7), true, ((mkRat (24199) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [243, 241, 240], ⟨areaIndex (0, 1, 3), true, ((mkRat (203139) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [244, 241, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (183401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [219, 237, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (362407) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 242], ⟨areaIndex (0, 8, 9), true, ((mkRat (342769) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 244, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (2493) 8000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 46, 239], ⟨areaIndex (3, 4, 8), true, ((mkRat (74359) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [210, 218, 12, 5, 84, 35, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (106323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [61, 37, 237, 250, 58, 59], ⟨areaIndex (0, 2, 6), false, ((mkRat (102439) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 46, 252, 84, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (103513) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [126, 49, 15, 233, 4, 236, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (50599) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 49, 15, 233, 229, 52, 55], ⟨areaIndex (5, 7, 8), true, ((mkRat (185279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [126, 51, 18, 237, 229, 52, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (123759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [223, 242, 15, 14, 251, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (37931) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [223, 242, 15, 14, 61, 254, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (319917) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [69, 230, 31, 24, 26, 238], ⟨areaIndex (1, 6, 8), true, ((mkRat (47357) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [69, 230, 31, 24, 22, 258, 246], ⟨areaIndex (2, 5, 6), true, ((mkRat (51549) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [69, 230, 31, 24, 29, 254, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (25171) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [262, 47, 244, 37, 6, 261], ⟨areaIndex (0, 4, 6), true, ((mkRat (17983) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [262, 47, 244, 37, 73, 75], ⟨areaIndex (3, 6, 7), false, ((mkRat (150299) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [75, 54, 45, 255, 231, 53, 260], ⟨areaIndex (6, 8, 9), true, ((mkRat (8147) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [225, 268, 46, 43, 63, 17], ⟨areaIndex (0, 8, 9), false, ((mkRat (647519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 1, true⟩, [119, 245, 248, 47, 1, 240, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (36149) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [119, 245, 248, 47, 74, 118, 44], ⟨areaIndex (3, 6, 8), false, ((mkRat (608093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [76, 53, 265, 47, 247, 54, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (326) 3125))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [263, 270, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (368459) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [265, 266, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (362719) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 259], ⟨areaIndex (0, 7, 8), true, ((mkRat (371279) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [45, 43, 272], ⟨areaIndex (3, 6, 7), true, ((mkRat (3629) 12500))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 268], ⟨areaIndex (3, 6, 8), true, ((mkRat (4943) 15625))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [47, 265, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (62371) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [274, 15, 11, 14, 269], ⟨areaIndex (0, 4, 5), true, ((mkRat (151771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [23, 238, 25, 29, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (54291) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [34, 249, 25, 4, 62], ⟨areaIndex (1, 2, 3), true, ((mkRat (125799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [35, 6, 39, 4, 257], ⟨areaIndex (2, 3, 4), true, ((mkRat (167299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [37, 279, 47, 6, 262], ⟨areaIndex (0, 4, 6), true, ((mkRat (143871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [52, 2, 280, 275, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (109833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [39, 252, 46, 11, 257], ⟨areaIndex (4, 8, 9), true, ((mkRat (93147) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 6 7), [24, 13, 31, 241, 25, 12, 267], ⟨areaIndex (0, 1, 5), true, ((mkRat (18083) 125000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 8 9), [26, 15, 46, 286, 85, 14, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (148179) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [278, 20, 285, 13, 49, 275, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (15703) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [281, 14, 258, 273, 22, 8, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (14191) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [253, 17, 47, 8, 37, 14, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (12563) 100000))⟩⟩,
    ⟨.relation (.six 1 3 5 6 7 8), [260, 289, 259, 24, 53, 25, 70], ⟨areaIndex (5, 6, 7), true, ((mkRat (109349) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [25, 5, 101, 22, 2, 258, 57], ⟨areaIndex (2, 5, 7), true, ((mkRat (21323) 125000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 46, 20, 254, 11, 44, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (21459) 125000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [25, 265, 44, 28, 284, 37, 70], ⟨areaIndex (4, 6, 7), true, ((mkRat (60599) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [289, 287, 286], ⟨areaIndex (0, 1, 3), true, ((mkRat (406371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [290, 287, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (366809) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [265, 283, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (181363) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 288], ⟨areaIndex (0, 8, 9), true, ((mkRat (34303) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 290, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (31163) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 46, 285], ⟨areaIndex (3, 4, 8), true, ((mkRat (186147) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [256, 264, 12, 5, 84, 35, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (106343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [61, 37, 283, 296, 58, 59], ⟨areaIndex (0, 2, 6), false, ((mkRat (163893) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 46, 298, 84, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (64663) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [126, 49, 15, 279, 4, 282, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (101231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 49, 15, 279, 275, 52, 55], ⟨areaIndex (5, 7, 8), true, ((mkRat (185493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [126, 51, 18, 283, 275, 52, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (123831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [269, 288, 15, 14, 297, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (37943) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [269, 288, 15, 14, 61, 300, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (319879) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [69, 276, 31, 24, 26, 284], ⟨areaIndex (1, 6, 8), true, ((mkRat (94729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [69, 276, 31, 24, 22, 304, 292], ⟨areaIndex (2, 5, 6), true, ((mkRat (103113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [69, 276, 31, 24, 29, 300, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (125913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [308, 47, 290, 37, 6, 307], ⟨areaIndex (0, 4, 6), true, ((mkRat (8993) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [308, 47, 290, 37, 73, 75], ⟨areaIndex (3, 6, 7), false, ((mkRat (300591) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [75, 54, 45, 301, 277, 53, 306], ⟨areaIndex (6, 8, 9), true, ((mkRat (65193) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [271, 314, 46, 43, 63, 17], ⟨areaIndex (0, 8, 9), false, ((mkRat (647511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 1, true⟩, [119, 291, 294, 47, 1, 286, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (180763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [119, 291, 294, 47, 74, 118, 44], ⟨areaIndex (3, 6, 8), false, ((mkRat (60809) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [76, 53, 311, 47, 293, 54, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (26087) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [309, 316, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (92123) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [311, 312, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (362801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 305], ⟨areaIndex (0, 7, 8), true, ((mkRat (371493) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [45, 43, 318], ⟨areaIndex (3, 6, 7), true, ((mkRat (72587) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 314], ⟨areaIndex (3, 6, 8), true, ((mkRat (158193) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [47, 311, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (311913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [320, 15, 11, 14, 315], ⟨areaIndex (0, 4, 5), true, ((mkRat (30357) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [23, 284, 25, 29, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (108621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [34, 295, 25, 4, 62], ⟨areaIndex (1, 2, 3), true, ((mkRat (12581) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [35, 6, 39, 4, 303], ⟨areaIndex (2, 3, 4), true, ((mkRat (167383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [37, 325, 47, 6, 308], ⟨areaIndex (0, 4, 6), true, ((mkRat (14389) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [52, 2, 326, 321, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (6867) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [39, 298, 46, 11, 303], ⟨areaIndex (4, 8, 9), true, ((mkRat (37287) 200000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 6 7), [24, 13, 31, 287, 25, 12, 313], ⟨areaIndex (0, 1, 5), true, ((mkRat (144667) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 8 9), [26, 15, 46, 332, 85, 14, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (7409) 50000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [324, 20, 331, 13, 49, 321, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (19639) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [327, 14, 304, 319, 22, 8, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (22709) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [299, 17, 47, 8, 37, 14, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (125631) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 5 6 7 8), [306, 335, 305, 24, 53, 25, 70], ⟨areaIndex (5, 6, 7), true, ((mkRat (109383) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [25, 5, 101, 22, 2, 304, 57], ⟨areaIndex (2, 5, 7), true, ((mkRat (170607) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 46, 20, 300, 11, 44, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (4293) 25000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [25, 311, 44, 28, 330, 37, 70], ⟨areaIndex (4, 6, 7), true, ((mkRat (3789) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [335, 333, 332], ⟨areaIndex (0, 1, 3), true, ((mkRat (50799) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [336, 333, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (366811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 334], ⟨areaIndex (0, 8, 9), true, ((mkRat (42889) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 336, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (311631) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 46, 331], ⟨areaIndex (3, 4, 8), true, ((mkRat (74487) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [302, 310, 12, 5, 84, 35, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (21269) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [61, 37, 329, 342, 58, 59], ⟨areaIndex (0, 2, 6), false, ((mkRat (819453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 46, 343, 84, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (258611) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [126, 49, 15, 325, 4, 328, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (101241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 49, 15, 325, 321, 52, 55], ⟨areaIndex (5, 7, 8), true, ((mkRat (46391) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [126, 51, 18, 329, 321, 52, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (61927) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [315, 334, 15, 14, 61, 345, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (639733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [69, 322, 31, 24, 26, 330], ⟨areaIndex (1, 6, 8), true, ((mkRat (94733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [69, 322, 31, 24, 22, 349, 338], ⟨areaIndex (2, 5, 6), true, ((mkRat (25779) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [69, 322, 31, 24, 29, 345, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (12593) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [352, 47, 336, 37, 6, 325], ⟨areaIndex (0, 4, 6), true, ((mkRat (17987) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [352, 47, 336, 37, 73, 75], ⟨areaIndex (3, 6, 7), false, ((mkRat (300589) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [75, 54, 45, 346, 323, 53, 351], ⟨areaIndex (6, 8, 9), true, ((mkRat (26079) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [317, 358, 46, 43, 63, 17], ⟨areaIndex (0, 8, 9), false, ((mkRat (647509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 1, true⟩, [119, 337, 340, 47, 1, 332, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (180767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [76, 53, 355, 47, 339, 54, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (20871) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [353, 360, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (737) 2000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [355, 356, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (181413) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 350], ⟨areaIndex (0, 7, 8), true, ((mkRat (92891) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [45, 43, 361], ⟨areaIndex (3, 6, 7), true, ((mkRat (58071) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 358], ⟨areaIndex (3, 6, 8), true, ((mkRat (63279) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [47, 355, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (31193) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [363, 15, 11, 14, 359], ⟨areaIndex (0, 4, 5), true, ((mkRat (151789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [23, 330, 25, 29, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (108633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [34, 341, 25, 4, 62], ⟨areaIndex (1, 2, 3), true, ((mkRat (31453) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [35, 6, 39, 4, 348], ⟨areaIndex (2, 3, 4), true, ((mkRat (16741) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [37, 368, 47, 6, 352], ⟨areaIndex (0, 4, 6), true, ((mkRat (143897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [52, 2, 369, 364, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (21977) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [39, 343, 46, 11, 348], ⟨areaIndex (4, 8, 9), true, ((mkRat (186479) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 6 7), [24, 13, 31, 333, 25, 12, 357], ⟨areaIndex (0, 1, 5), true, ((mkRat (36167) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [367, 20, 374, 13, 49, 364, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (78569) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [370, 14, 349, 362, 22, 8, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (113549) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 5 6 7 8), [351, 377, 350, 24, 53, 25, 70], ⟨areaIndex (5, 6, 7), true, ((mkRat (54697) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 46, 20, 345, 11, 44, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (85867) 500000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [25, 355, 44, 28, 373, 37, 70], ⟨areaIndex (4, 6, 7), true, ((mkRat (121263) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [377, 333, 375], ⟨areaIndex (0, 1, 3), true, ((mkRat (406397) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 376], ⟨areaIndex (0, 8, 9), true, ((mkRat (171569) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 46, 374], ⟨areaIndex (3, 4, 8), true, ((mkRat (372479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [347, 354, 12, 5, 84, 35, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (53173) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 46, 382, 84, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (129299) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [126, 49, 15, 368, 4, 371, 35], ⟨areaIndex (2, 3, 5), true, ((mkRat (25311) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 49, 15, 368, 364, 52, 55], ⟨areaIndex (5, 7, 8), true, ((mkRat (46397) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [126, 51, 18, 372, 364, 52, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (61931) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [359, 376, 15, 14, 61, 383, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (319863) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [69, 365, 31, 24, 26, 373], ⟨areaIndex (1, 6, 8), true, ((mkRat (18947) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [69, 365, 31, 24, 29, 383, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (25187) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [389, 47, 336, 37, 6, 368], ⟨areaIndex (0, 4, 6), true, ((mkRat (71949) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [389, 47, 336, 37, 73, 75], ⟨areaIndex (3, 6, 7), false, ((mkRat (601177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [75, 54, 45, 384, 366, 53, 388], ⟨areaIndex (6, 8, 9), true, ((mkRat (65199) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 1, true⟩, [119, 378, 380, 47, 1, 375, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (5649) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [76, 53, 391, 47, 379, 54, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (104357) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [390, 395, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (368503) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [391, 392, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (362833) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 387], ⟨areaIndex (0, 7, 8), true, ((mkRat (92897) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [45, 43, 396], ⟨areaIndex (3, 6, 7), true, ((mkRat (290357) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 394], ⟨areaIndex (3, 6, 8), true, ((mkRat (158199) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [47, 391, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (62387) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [398, 15, 11, 14, 359], ⟨areaIndex (0, 4, 5), true, ((mkRat (15179) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [23, 373, 25, 29, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (54319) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [34, 381, 25, 4, 62], ⟨areaIndex (1, 2, 3), true, ((mkRat (125813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [52, 2, 404, 399, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (109889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [39, 382, 46, 11, 385], ⟨areaIndex (4, 8, 9), true, ((mkRat (186493) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 6 7), [24, 13, 31, 333, 25, 12, 393], ⟨areaIndex (0, 1, 5), true, ((mkRat (144669) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [402, 20, 407, 13, 49, 399, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (157147) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [405, 14, 386, 397, 22, 8, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (113551) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 5 6 7 8), [388, 410, 387, 24, 53, 25, 70], ⟨areaIndex (5, 6, 7), true, ((mkRat (54699) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [23, 5, 6, 22, 1, 386, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (56651) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 46, 20, 383, 11, 44, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (85869) 500000))⟩⟩,
    ⟨.relation (.six 4 6 1 3 7 8), [25, 391, 44, 28, 406, 37, 70], ⟨areaIndex (4, 6, 7), true, ((mkRat (121267) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [410, 333, 408], ⟨areaIndex (0, 1, 3), true, ((mkRat (254) 625))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [412, 5, 403], ⟨areaIndex (0, 2, 4), true, ((mkRat (89523) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 409], ⟨areaIndex (0, 8, 9), true, ((mkRat (343147) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 46, 407], ⟨areaIndex (3, 4, 8), true, ((mkRat (372493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 46, 417, 84, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (517187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 49, 15, 403, 399, 52, 55], ⟨areaIndex (5, 7, 8), true, ((mkRat (46399) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [126, 51, 18, 392, 399, 52, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (24773) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [359, 409, 15, 14, 61, 418, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (159931) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [69, 400, 31, 24, 29, 418, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (125937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [422, 47, 336, 37, 6, 403], ⟨areaIndex (0, 4, 6), true, ((mkRat (143899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [75, 54, 45, 384, 401, 53, 421], ⟨areaIndex (6, 8, 9), true, ((mkRat (130399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 1, true⟩, [119, 411, 414, 47, 1, 408, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (180769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [76, 53, 423, 47, 413, 54, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (52179) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 420], ⟨areaIndex (0, 7, 8), true, ((mkRat (92899) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [45, 43, 427], ⟨areaIndex (3, 6, 7), true, ((mkRat (145179) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 425], ⟨areaIndex (3, 6, 8), true, ((mkRat (316399) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [47, 423, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (311937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [23, 406, 25, 29, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (108639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [52, 2, 432, 428, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (109891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [39, 417, 46, 11, 419], ⟨areaIndex (4, 8, 9), true, ((mkRat (93249) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [431, 20, 434, 13, 49, 428, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (3143) 20000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 46, 20, 418, 11, 44, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (8587) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 435], ⟨areaIndex (0, 8, 9), true, ((mkRat (6863) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 45, 436], ⟨areaIndex (3, 4, 7), true, ((mkRat (17887) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 46, 437, 84, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (8081) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 49, 15, 403, 428, 52, 55], ⟨areaIndex (5, 7, 8), true, ((mkRat (185599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [126, 51, 18, 424, 428, 52, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (61933) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [69, 429, 31, 24, 26, 433], ⟨areaIndex (1, 6, 8), true, ((mkRat (5921) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [442, 426, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (73701) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 440], ⟨areaIndex (0, 7, 8), true, ((mkRat (371599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [46, 443, 26, 437, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (35719) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [39, 437, 46, 11, 439], ⟨areaIndex (4, 8, 9), true, ((mkRat (373) 2000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [431, 20, 446, 13, 49, 444, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (157151) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 5 6 7 8), [441, 410, 440, 24, 53, 25, 70], ⟨areaIndex (5, 6, 7), true, ((mkRat (547) 5000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [13, 12, 448], ⟨areaIndex (0, 6, 7), true, ((mkRat (1477) 5000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 447], ⟨areaIndex (0, 8, 9), true, ((mkRat (343151) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [30, 31, 448], ⟨areaIndex (1, 5, 7), true, ((mkRat (1477) 5000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 46, 446], ⟨areaIndex (3, 4, 8), true, ((mkRat (149) 400))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [46, 384, 447], ⟨areaIndex (3, 5, 8), true, ((mkRat (356497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 46, 450, 84, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (517183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [69, 429, 31, 24, 29, 452, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (62969) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 416 (0, 2, 4) true, [((mkRat (-89523) 250000), []), (1, [1])]⟩,
    ⟨.endpoint 415 (0, 1, 3) false, [((mkRat (-254) 625), []), (1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 7) false, [((mkRat (-347) 500), []), (1, [0, 8])]⟩,
    ⟨.endpoint 438 (3, 4, 7) false, [((mkRat (-67887) 50000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 25 (1, 3, 7) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 452 (3, 4, 8) false, [((mkRat (-549) 400), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 26 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 52 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 432 (1, 4, 7) false, [((mkRat (-108639) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 29 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 22 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 431 (4, 5, 8) true, [((mkRat (-311937) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 455 (4, 6, 8) true, [((mkRat (-62969) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 55 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 35 (2, 3, 9) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 46 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 47 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 13 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 14 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 24 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 31 (1, 6, 7) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 454 (0, 3, 9) true, [((mkRat (517183) 1000000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.endpoint 445 (1, 8, 9) false, [((mkRat (-35719) 125000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 453 (3, 5, 8) false, [((mkRat (-356497) 1000000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 430 (3, 6, 8) false, [((mkRat (-316399) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 344 (3, 4, 5) true, [((mkRat (688369) 1000000), []), (-1, [2, 3]), (1, [2, 4]), (1, [3, 5]), (-1, [4]), (-1, [5])]⟩,
    ⟨.endpoint 451 (1, 5, 7) true, [((mkRat (-1477) 5000), []), (-1, [0, 4]), (1, [0, 8]), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 449 (0, 6, 7) false, [((mkRat (-1477) 5000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 7, 8, 6) [5] false), [((mkRat (-449) 1000), []), (-1, [6, 11]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.relation (.quad (2, 3, 4, 5) [6] false), [((mkRat (551) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 3]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 444 (0, 7, 8) true, [((mkRat (-371599) 1000000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 9 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 39 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 11 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩],
    [⟨0, 1, true, ((mkRat (89523) 250000))⟩,
    ⟨1, 0, true, ((mkRat (254) 625))⟩,
    ⟨2, 0, true, ((mkRat (347) 500))⟩,
    ⟨3, 9, true, ((mkRat (487421) 1000000))⟩,
    ⟨4, 2, false, ((mkRat (588) 3125))⟩,
    ⟨4, 8, true, ((mkRat (841663) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (787) 1000))⟩,
    ⟨5, 10, true, ((mkRat (251847) 500000))⟩,
    ⟨6, 10, true, ((mkRat (64559) 100000))⟩,
    ⟨6, 11, true, ((mkRat (34313) 40000))⟩,
    ⟨7, 11, true, ((mkRat (899701) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (24041) 25000))⟩,
    ⟨9, 0, false, ((mkRat (893973) 1000000))⟩,
    ⟨10, 1, true, ((mkRat (5676) 15625))⟩,
    ⟨10, 5, false, ((mkRat (635723) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (7559) 12500))⟩,
    ⟨12, 7, false, ((mkRat (420207) 500000))⟩,
    ⟨13, 13, false, ((mkRat (355903) 500000))⟩,
    ⟨14, 1, false, ((mkRat (921881) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (868831) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (224781) 1000000))⟩,
    ⟨17, 5, true, ((mkRat (59619) 250000))⟩,
    ⟨18, 4, true, ((mkRat (246957) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (419421) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (399159) 500000))⟩,
    ⟨21, 13, false, ((mkRat (680663) 1000000))⟩,
    ⟨22, 13, false, ((mkRat (337237) 500000))⟩,
    ⟨23, 4, false, ((mkRat (36753) 62500))⟩,
    ⟨24, 6, false, ((mkRat (152187) 250000))⟩,
    ⟨25, 4, false, ((mkRat (289553) 500000))⟩,
    ⟨26, 5, false, ((mkRat (74457) 125000))⟩,
    ⟨27, 7, true, ((mkRat (236151) 500000))⟩,
    ⟨28, 1, false, ((mkRat (893973) 1000000))⟩,
    ⟨29, 6, false, ((mkRat (112197) 200000))⟩,
    ⟨30, 5, false, ((mkRat (293551) 500000))⟩,
    ⟨31, 4, false, ((mkRat (142587) 250000))⟩,
    ⟨32, 11, true, ((mkRat (904847) 1000000))⟩,
    ⟨33, 1, true, ((mkRat (24713) 50000))⟩,
    ⟨33, 2, true, ((mkRat (104029) 1000000))⟩,
    ⟨34, 8, true, ((mkRat (439839) 500000))⟩,
    ⟨34, 10, false, ((mkRat (798477) 1000000))⟩,
    ⟨35, 3, false, ((mkRat (388819) 1000000))⟩,
    ⟨36, 3, true, ((mkRat (104029) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (798029) 1000000))⟩,
    ⟨5, 3, false, ((mkRat (382727) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (657659) 1000000))⟩,
    ⟨6, 11, true, ((mkRat (916921) 1000000))⟩,
    ⟨7, 3, false, ((mkRat (67603) 200000))⟩,
    ⟨7, 9, false, ((mkRat (866081) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (14673) 15625))⟩,
    ⟨9, 0, false, ((mkRat (109401) 125000))⟩,
    ⟨10, 4, false, ((mkRat (136031) 250000))⟩,
    ⟨10, 5, false, ((mkRat (105881) 200000))⟩,
    ⟨37, 13, true, ((mkRat (84749) 250000))⟩,
    ⟨15, 12, false, ((mkRat (212001) 250000))⟩,
    ⟨16, 6, true, ((mkRat (52801) 200000))⟩,
    ⟨17, 5, true, ((mkRat (145039) 500000))⟩,
    ⟨18, 4, true, ((mkRat (70943) 250000))⟩,
    ⟨20, 7, false, ((mkRat (779799) 1000000))⟩,
    ⟨38, 12, true, ((mkRat (145853) 200000))⟩,
    ⟨22, 13, false, ((mkRat (661109) 1000000))⟩,
    ⟨25, 4, false, ((mkRat (266519) 500000))⟩,
    ⟨27, 7, true, ((mkRat (506083) 1000000))⟩,
    ⟨28, 1, false, ((mkRat (109401) 125000))⟩,
    ⟨29, 6, false, ((mkRat (539011) 1000000))⟩,
    ⟨30, 5, false, ((mkRat (504821) 1000000))⟩,
    ⟨33, 2, true, ((mkRat (5313) 50000))⟩,
    ⟨34, 8, true, ((mkRat (896429) 1000000))⟩,
    ⟨34, 10, false, ((mkRat (393721) 500000))⟩,
    ⟨36, 3, true, ((mkRat (5313) 50000))⟩,
    ⟨4, 2, false, ((mkRat (172081) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (40013) 50000))⟩,
    ⟨6, 10, true, ((mkRat (132031) 200000))⟩,
    ⟨7, 3, false, ((mkRat (321837) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (863473) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (472753) 500000))⟩,
    ⟨9, 0, false, ((mkRat (435987) 500000))⟩,
    ⟨10, 1, true, ((mkRat (18283) 31250))⟩,
    ⟨10, 4, false, ((mkRat (2387) 5000))⟩,
    ⟨10, 5, false, ((mkRat (482991) 1000000))⟩,
    ⟨37, 13, true, ((mkRat (362313) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (838831) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (1827) 6250))⟩,
    ⟨17, 5, true, ((mkRat (320091) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (304309) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (776489) 1000000))⟩,
    ⟨38, 12, true, ((mkRat (732499) 1000000))⟩,
    ⟨22, 13, false, ((mkRat (164271) 250000))⟩,
    ⟨27, 7, true, ((mkRat (132333) 250000))⟩,
    ⟨28, 1, false, ((mkRat (435987) 500000))⟩,
    ⟨29, 6, false, ((mkRat (133827) 250000))⟩,
    ⟨30, 5, false, ((mkRat (237691) 500000))⟩],
    [((mkRat (347) 500), (mkRat (435987) 500000)), ((mkRat (18283) 31250), (mkRat (435987) 500000)), ((mkRat (5313) 50000), (mkRat (172081) 1000000)), ((mkRat (5313) 50000), (mkRat (321837) 1000000)), ((mkRat (304309) 1000000), (mkRat (2387) 5000)), ((mkRat (320091) 1000000), (mkRat (237691) 500000)), ((mkRat (1827) 6250), (mkRat (133827) 250000)), ((mkRat (132333) 250000), (mkRat (776489) 1000000)), ((mkRat (896429) 1000000), 1), ((mkRat (40013) 50000), (mkRat (863473) 1000000)), ((mkRat (132031) 200000), (mkRat (393721) 500000)), ((mkRat (472753) 500000), 1), ((mkRat (732499) 1000000), (mkRat (838831) 1000000)), ((mkRat (362313) 1000000), (mkRat (164271) 250000))]⟩⟩

def bittt_node_rpmpmmpmpmmmppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-109303916013) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-217966122689) 1000000000000)),
    .box (0, 4, 5) false ((mkRat (-75656741633) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-42417109707) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-130256264173) 250000000000)),
    .box (0, 6, 7) false ((mkRat (-1535568843) 125000000000)),
    .box (0, 6, 9) false ((mkRat (-8998209699) 250000000000)),
    .box (0, 8, 9) false ((mkRat (-87583330183) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-48577235553) 250000000000)),
    .box (1, 3, 5) false ((mkRat (15492269) 250000000)),
    .box (1, 3, 9) true ((mkRat (-3009922607) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (595568967) 12500000000)),
    .box (1, 5, 7) true ((mkRat (-114155694731) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-27607163143) 125000000000)),
    .box (1, 5, 9) true ((mkRat (-895046291) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-4282465391) 500000000000)),
    .box (1, 7, 9) false ((mkRat (-3466497397) 31250000000)),
    .box (1, 8, 9) false ((mkRat (-97861412209) 500000000000)),
    .box (2, 4, 9) false ((mkRat (-59846786881) 1000000000000)),
    .box (2, 5, 6) false ((mkRat (513597871) 6250000000)),
    .box (2, 5, 7) false ((mkRat (-185820485503) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-25165581589) 200000000000)),
    .box (2, 5, 9) false ((mkRat (-19163846303) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-51157756829) 250000000000)),
    .box (2, 6, 8) false ((mkRat (-21697334089) 250000000000)),
    .box (2, 6, 9) false ((mkRat (-13677665183) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-3429235693) 25000000000)),
    .box (3, 5, 8) false ((mkRat (-60223315331) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-18281922399) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-7699968667) 50000000000)),
    .box (3, 6, 9) false ((mkRat (9160056983) 125000000000)),
    .box (4, 5, 7) true ((mkRat (-67592288059) 250000000000)),
    .box (4, 5, 9) true ((mkRat (-45932549261) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-21447233743) 250000000000)),
    .box (5, 6, 7) false ((mkRat (57703758909) 1000000000000)),
    .box (5, 7, 9) false ((mkRat (53621910069) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (-55060757379) 1000000000000)),
    .box (6, 7, 9) false ((mkRat (371298071) 62500000000)),
    .box (6, 8, 9) false ((mkRat (-24117993641) 500000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (45814757) 100000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 7) true, ((mkRat (731557679) 1562500000))),
    (.floor (0, 2, 8) true, ((mkRat (8643343099) 15625000000))),
    (.floor (0, 3, 4) true, ((mkRat (944617967203) 1000000000000))),
    (.floor (0, 3, 7) true, ((mkRat (628179) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (405001096599) 500000000000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 8) false, ((mkRat (169159) 500000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (4537650031) 25000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 8) true, ((mkRat (37830791521) 62500000000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (9324177881) 50000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (190084664169) 250000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (435987) 500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (435987) 500000))),
    (.cap (0, 1, 9) false .box, ((mkRat (365719411197) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (435987) 500000))),
    (.cap (0, 2, 8) true .box, ((mkRat (435987) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (2471772031) 2500000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (22152306283) 50000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (38410922723) 50000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (9298519297) 10000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (2287410931) 2500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (17174313311) 25000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (40016581031) 50000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (4717043597) 10000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (757213) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (19220279027) 25000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (2358519297) 10000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (476754601887) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (15219990017) 25000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (526786269183) 1000000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (51467010397) 200000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (231570886219) 500000000000))),
    (.cap (4, 5, 9) true .box, ((mkRat (86033489031) 200000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (3401482317) 25000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [60, 43, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (139463) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [64, 14, 15], ⟨areaIndex (5, 7, 8), false, ((mkRat (57141) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [68, 38, 44], ⟨areaIndex (3, 5, 6), false, ((mkRat (58151) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 8⟩), [2, 15, 3, 14, 64], ⟨areaIndex (0, 1, 5), true, ((mkRat (113577) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 8⟩), [5, 15, 6, 14, 64], ⟨areaIndex (0, 2, 5), true, ((mkRat (20137) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 15, 9, 14, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (70887) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 15, 9, 14, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (301889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [10, 15, 11, 14, 64], ⟨areaIndex (0, 4, 5), true, ((mkRat (203529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [39, 9, 43, 7, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (53607) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 8, 9⟩), [39, 28, 43, 25, 69], ⟨areaIndex (1, 3, 9), true, ((mkRat (29727) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [42, 84, 43, 27, 66], ⟨areaIndex (3, 7, 9), true, ((mkRat (10193) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [38, 82, 44, 7, 68], ⟨areaIndex (0, 4, 6), true, ((mkRat (223967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [38, 48, 40, 44, 77], ⟨areaIndex (4, 6, 8), true, ((mkRat (59493) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [42, 31, 47, 28, 67], ⟨areaIndex (3, 4, 8), true, ((mkRat (155163) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [39, 21, 43, 12, 75], ⟨areaIndex (4, 8, 9), true, ((mkRat (162209) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [23, 9, 32, 4, 24, 80, 52], ⟨areaIndex (2, 5, 8), true, ((mkRat (12519) 40000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [22, 15, 35, 3, 23, 9, 56], ⟨areaIndex (1, 3, 5), true, ((mkRat (38653) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [37, 18, 44, 9, 38, 15, 62], ⟨areaIndex (3, 5, 6), true, ((mkRat (32003) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 7), [13, 27, 17, 91, 14, 26, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (133407) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 8), [14, 28, 81, 91, 15, 27, 52], ⟨areaIndex (5, 7, 8), true, ((mkRat (40313) 200000))⟩⟩,
    ⟨.relation (.six 1 3 5 7 8 9), [94, 84, 50, 91, 49, 28, 65], ⟨areaIndex (5, 8, 9), true, ((mkRat (143791) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 29, 34, 78, 7, 23, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (79623) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [39, 78, 12, 96, 83, 29, 57], ⟨areaIndex (1, 5, 9), true, ((mkRat (158357) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 43, 20, 88, 12, 42, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (169859) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 3 6 8 9), [40, 49, 43, 93, 41, 94, 70], ⟨areaIndex (6, 8, 9), true, ((mkRat (108391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 8)), [28, 60, 0], ⟨areaIndex (0, 1, 8), true, ((mkRat (114537) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [90, 79, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (121469) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [38, 57, 86], ⟨areaIndex (0, 3, 6), false, ((mkRat (335871) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [92, 80, 13], ⟨areaIndex (0, 3, 6), true, ((mkRat (536563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [60, 80, 15], ⟨areaIndex (3, 5, 8), false, ((mkRat (69163) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [87, 86, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (435953) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [14, 15, 94], ⟨areaIndex (0, 7, 8), true, ((mkRat (77513) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 16, 95], ⟨areaIndex (0, 8, 9), true, ((mkRat (329791) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 8)), [104, 28, 96], ⟨areaIndex (1, 5, 8), true, ((mkRat (149971) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [38, 92, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (69203) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 85, 98], ⟨areaIndex (3, 4, 7), true, ((mkRat (364789) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 43, 89], ⟨areaIndex (3, 4, 8), true, ((mkRat (348209) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 41, 99], ⟨areaIndex (3, 6, 8), true, ((mkRat (294391) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [44, 87, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (152493) 500000))⟩⟩,
    ⟨.support (.relation (.supportQuad (3, 1, 8, 7) [6, 9] false 2)) ⟨areaIndex (1, 3, 7), areaIndex (1, 3, 8), areaIndex (3, 7, 8), (mkRat (897) 1000)⟩, [27, 66], ⟨areaIndex (3, 7, 8), true, ((mkRat (49589) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 7, 8, 4) true)) ⟨areaIndex (4, 5, 9), areaIndex (4, 5, 8), areaIndex (5, 8, 9), (mkRat (1023) 1000)⟩, [45, 72], ⟨areaIndex (5, 8, 9), true, ((mkRat (9543) 62500))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 8, 7, 9, 5) false)) ⟨areaIndex (4, 5, 8), areaIndex (4, 5, 9), areaIndex (4, 8, 9), (mkRat (1023) 1000)⟩, [113, 73], ⟨areaIndex (4, 8, 9), true, ((mkRat (8837) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [51, 23, 79, 78, 83, 84, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (129143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [54, 97, 16, 78, 4, 22, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (104253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [57, 109, 82, 80, 57], ⟨areaIndex (0, 4, 5), false, ((mkRat (179573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 8, false⟩, [57, 109, 82, 80, 9, 111], ⟨areaIndex (3, 5, 8), true, ((mkRat (76667) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [102, 92, 13, 80, 1, 25, 30], ⟨areaIndex (1, 4, 5), true, ((mkRat (19) 160))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [60, 120, 15, 80, 7, 105], ⟨areaIndex (0, 4, 5), true, ((mkRat (45483) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [60, 43, 107, 83, 60], ⟨areaIndex (0, 3, 9), false, ((mkRat (507061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [60, 43, 107, 83, 100, 28], ⟨areaIndex (1, 8, 9), true, ((mkRat (291963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [63, 46, 19, 86, 106, 47, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (31807) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 2, false⟩, [64, 94, 15, 14, 5, 101], ⟨areaIndex (0, 2, 5), true, ((mkRat (212051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 1, 3, false⟩, [64, 94, 15, 14, 52, 27, 28], ⟨areaIndex (1, 3, 5), false, ((mkRat (31811) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [64, 94, 15, 14, 57, 110, 111], ⟨areaIndex (3, 4, 5), false, ((mkRat (229137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 7, true⟩, [64, 94, 15, 14, 59, 71], ⟨areaIndex (3, 5, 7), false, ((mkRat (103207) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [64, 94, 15, 14, 60, 114], ⟨areaIndex (3, 5, 8), false, ((mkRat (135911) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [64, 94, 15, 14, 61, 47], ⟨areaIndex (4, 5, 7), false, ((mkRat (107169) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 8, false⟩, [64, 94, 15, 14, 62, 74], ⟨areaIndex (4, 5, 8), false, ((mkRat (88583) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 7, false⟩, [66, 43, 124, 84, 27, 114], ⟨areaIndex (3, 7, 9), true, ((mkRat (25781) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [128, 44, 92, 38, 7, 122], ⟨areaIndex (0, 4, 6), true, ((mkRat (118923) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [128, 44, 92, 38, 128], ⟨areaIndex (3, 5, 6), false, ((mkRat (136137) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [128, 44, 92, 38, 111, 113], ⟨areaIndex (4, 6, 8), true, ((mkRat (33139) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [69, 116, 43, 39, 57, 62], ⟨areaIndex (0, 4, 9), false, ((mkRat (791581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [129, 49, 133, 117, 111, 113, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (45339) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [129, 49, 133, 117, 112, 48, 125], ⟨areaIndex (6, 8, 9), true, ((mkRat (6893) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [130, 115, 43, 117, 128, 132], ⟨areaIndex (4, 5, 9), false, ((mkRat (37623) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 8, true⟩, [132, 48, 136, 44, 69, 130], ⟨areaIndex (3, 6, 8), false, ((mkRat (461469) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [90, 126, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (309013) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [57, 38, 134], ⟨areaIndex (0, 3, 6), false, ((mkRat (657863) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [136, 134, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (231701) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 138], ⟨areaIndex (3, 4, 8), true, ((mkRat (91839) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [43, 41, 139], ⟨areaIndex (3, 6, 8), true, ((mkRat (16193) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [44, 136, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (79639) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 8⟩), [5, 15, 142, 14, 64], ⟨areaIndex (0, 2, 5), true, ((mkRat (53539) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [7, 13, 80, 134, 143], ⟨areaIndex (0, 4, 5), true, ((mkRat (59013) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [12, 14, 149, 20, 61], ⟨areaIndex (0, 5, 9), true, ((mkRat (94533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [144, 20, 12, 106, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (341069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [36, 7, 39, 4, 123], ⟨areaIndex (2, 3, 4), true, ((mkRat (190309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 6, 8, 9⟩), [43, 103, 41, 9, 141], ⟨areaIndex (0, 3, 9), true, ((mkRat (271373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 8, 9⟩), [43, 26, 41, 28, 141], ⟨areaIndex (1, 3, 9), true, ((mkRat (39651) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [114, 154, 43, 27, 66], ⟨areaIndex (3, 7, 9), true, ((mkRat (10441) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [38, 149, 44, 7, 128], ⟨areaIndex (0, 4, 6), true, ((mkRat (239599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 9⟩), [45, 13, 44, 150, 119], ⟨areaIndex (5, 6, 9), true, ((mkRat (3869) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [38, 48, 146, 44, 135], ⟨areaIndex (4, 6, 8), true, ((mkRat (28477) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [27, 106, 67, 59, 53], ⟨areaIndex (3, 7, 8), true, ((mkRat (100673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [39, 151, 43, 12, 123], ⟨areaIndex (4, 8, 9), true, ((mkRat (189841) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [23, 9, 108, 4, 24, 80, 52], ⟨areaIndex (2, 5, 8), true, ((mkRat (315209) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [22, 149, 118, 1, 23, 7, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (80501) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [109, 106, 147, 8, 145, 14, 61], ⟨areaIndex (3, 5, 8), true, ((mkRat (201307) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [109, 18, 44, 9, 38, 15, 62], ⟨areaIndex (3, 5, 6), true, ((mkRat (169087) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 8), [14, 28, 106, 162, 15, 27, 52], ⟨areaIndex (5, 7, 8), true, ((mkRat (54899) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 121, 152, 78, 7, 23, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (162989) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [25, 148, 7, 23, 1, 118, 52], ⟨areaIndex (2, 4, 5), true, ((mkRat (180389) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 4 7 8), [47, 150, 106, 45, 144, 49, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (17489) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 50, 145, 20, 144, 155, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (45813) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [161, 148, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (124473) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [38, 57, 156], ⟨areaIndex (0, 3, 6), false, ((mkRat (65611) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [164, 80, 13], ⟨areaIndex (0, 3, 6), true, ((mkRat (109127) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [158, 156, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (59373) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [74, 61, 106], ⟨areaIndex (0, 4, 8), false, ((mkRat (663459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [150, 13, 157], ⟨areaIndex (0, 6, 9), true, ((mkRat (142129) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [14, 15, 165], ⟨areaIndex (0, 7, 8), true, ((mkRat (101399) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 150, 168], ⟨areaIndex (0, 8, 9), true, ((mkRat (362423) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 8)), [130, 28, 166], ⟨areaIndex (1, 5, 8), true, ((mkRat (62669) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [38, 164, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (355087) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 155, 169], ⟨areaIndex (3, 4, 7), true, ((mkRat (190331) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 43, 160], ⟨areaIndex (3, 4, 8), true, ((mkRat (375841) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [44, 158, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (65677) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [44, 46, 157], ⟨areaIndex (4, 5, 9), true, ((mkRat (11309) 40000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 8)), [74, 182, 165], ⟨areaIndex (4, 5, 7), true, ((mkRat (411921) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 8, 7, 9, 5) false)) ⟨areaIndex (4, 5, 8), areaIndex (4, 5, 9), areaIndex (4, 8, 9), (mkRat (1023) 1000)⟩, [182, 140], ⟨areaIndex (4, 8, 9), true, ((mkRat (103807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [51, 23, 148, 78, 153, 154, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (26659) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [171, 164, 13, 80, 1, 25, 30], ⟨areaIndex (1, 4, 5), true, ((mkRat (29841) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [60, 163, 15, 80, 7, 173], ⟨areaIndex (0, 4, 5), true, ((mkRat (239317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [60, 43, 177, 153, 60], ⟨areaIndex (0, 3, 9), false, ((mkRat (474429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [60, 43, 177, 153, 100, 28], ⟨areaIndex (1, 8, 9), true, ((mkRat (158159) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 9, false⟩, [61, 184, 14, 188, 12, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (18973) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [137, 183, 191, 188, 4, 152, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (104661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [137, 46, 175, 156, 176, 47, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (5189) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 2, false⟩, [64, 165, 15, 14, 5, 170], ⟨areaIndex (0, 2, 5), true, ((mkRat (53753) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [64, 165, 15, 14, 57, 180, 181], ⟨areaIndex (3, 4, 5), false, ((mkRat (449697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [64, 165, 15, 14, 60, 159], ⟨areaIndex (3, 5, 8), false, ((mkRat (10867) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 8, false⟩, [64, 165, 15, 14, 174, 74], ⟨areaIndex (4, 5, 8), false, ((mkRat (428673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 7, false⟩, [66, 43, 190, 154, 27, 159], ⟨areaIndex (3, 7, 9), true, ((mkRat (104719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [195, 44, 164, 38, 7, 188], ⟨areaIndex (0, 4, 6), true, ((mkRat (61211) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [195, 44, 164, 38, 181, 182], ⟨areaIndex (4, 6, 8), true, ((mkRat (72819) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [129, 49, 198, 186, 146, 48, 193], ⟨areaIndex (6, 8, 9), true, ((mkRat (144091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [196, 168, 43, 186, 195, 197], ⟨areaIndex (4, 5, 9), false, ((mkRat (36757) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 8, true⟩, [197, 48, 200, 44, 69, 196], ⟨areaIndex (3, 6, 8), false, ((mkRat (227243) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [197, 48, 200, 44, 197], ⟨areaIndex (4, 6, 8), false, ((mkRat (242673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 5, 9, false⟩, [197, 48, 200, 44, 183, 168], ⟨areaIndex (5, 6, 9), true, ((mkRat (49639) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [167, 194, 188], ⟨areaIndex (0, 2, 4), true, ((mkRat (317359) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [161, 194, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (623221) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [184, 188, 14], ⟨areaIndex (0, 4, 7), true, ((mkRat (372119) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [200, 199, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (241741) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [15, 191, 168], ⟨areaIndex (0, 8, 9), true, ((mkRat (72551) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 185], ⟨areaIndex (3, 4, 8), true, ((mkRat (196807) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [43, 41, 201], ⟨areaIndex (3, 6, 8), true, ((mkRat (330091) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [44, 200, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (165819) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [44, 46, 205], ⟨areaIndex (4, 5, 9), true, ((mkRat (142639) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 208, 206, 8, 57], ⟨areaIndex (0, 2, 7), true, ((mkRat (236637) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 8⟩), [215, 15, 207, 14, 64], ⟨areaIndex (0, 2, 5), true, ((mkRat (108091) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [208, 15, 209, 14, 64], ⟨areaIndex (0, 4, 5), true, ((mkRat (121027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [12, 14, 217, 20, 61], ⟨areaIndex (0, 5, 9), true, ((mkRat (95143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [36, 7, 39, 4, 189], ⟨areaIndex (2, 3, 4), true, ((mkRat (203399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 6, 8, 9⟩), [43, 172, 41, 9, 203], ⟨areaIndex (0, 3, 9), true, ((mkRat (277399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 8, 9⟩), [43, 26, 41, 28, 203], ⟨areaIndex (1, 3, 9), true, ((mkRat (161041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [159, 221, 43, 27, 66], ⟨areaIndex (3, 7, 9), true, ((mkRat (52519) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [38, 217, 44, 7, 195], ⟨areaIndex (0, 4, 6), true, ((mkRat (24541) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [211, 44, 38, 213, 195], ⟨areaIndex (4, 6, 8), true, ((mkRat (74993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [27, 176, 67, 59, 53], ⟨areaIndex (3, 7, 8), true, ((mkRat (115023) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [23, 9, 178, 4, 24, 80, 52], ⟨areaIndex (2, 5, 8), true, ((mkRat (158319) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [179, 176, 213, 8, 211, 14, 61], ⟨areaIndex (3, 5, 8), true, ((mkRat (85021) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [179, 18, 44, 9, 38, 15, 174], ⟨areaIndex (3, 5, 6), true, ((mkRat (176351) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [44, 210, 46, 15, 214, 18, 174], ⟨areaIndex (5, 6, 9), true, ((mkRat (103873) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 8), [14, 28, 176, 166, 15, 27, 52], ⟨areaIndex (5, 7, 8), true, ((mkRat (4477) 20000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 187, 219, 78, 7, 23, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (33293) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [25, 216, 7, 23, 1, 192, 52], ⟨areaIndex (2, 4, 5), true, ((mkRat (4527) 25000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [208, 43, 20, 211, 12, 225, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (199651) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 4 7 8), [47, 218, 176, 214, 209, 49, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (92637) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [226, 216, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (31291) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [38, 57, 223], ⟨areaIndex (0, 3, 6), false, ((mkRat (650299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [228, 80, 13], ⟨areaIndex (0, 3, 6), true, ((mkRat (552899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [224, 223, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (122099) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [74, 238, 176], ⟨areaIndex (0, 4, 7), true, ((mkRat (189483) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [74, 61, 176], ⟨areaIndex (0, 4, 8), false, ((mkRat (161357) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [218, 13, 229], ⟨areaIndex (0, 6, 9), true, ((mkRat (18251) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [14, 15, 230], ⟨areaIndex (0, 7, 8), true, ((mkRat (8197) 20000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 218, 234], ⟨areaIndex (0, 8, 9), true, ((mkRat (373417) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 8)), [196, 28, 231], ⟨areaIndex (1, 5, 8), true, ((mkRat (63423) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [38, 228, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (362351) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 6, 8)), [38, 203, 204], ⟨areaIndex (3, 4, 8), false, ((mkRat (604159) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 222, 233], ⟨areaIndex (3, 4, 7), true, ((mkRat (397689) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [44, 224, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (167993) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [44, 46, 229], ⟨areaIndex (4, 5, 9), true, ((mkRat (289873) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 8)), [74, 248, 230], ⟨areaIndex (4, 5, 7), true, ((mkRat (13243) 31250))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 8, 7, 9, 5) false)) ⟨areaIndex (4, 5, 8), areaIndex (4, 5, 9), areaIndex (4, 8, 9), (mkRat (1023) 1000)⟩, [248, 202], ⟨areaIndex (4, 8, 9), true, ((mkRat (6727) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [51, 23, 216, 78, 220, 221, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (1349) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [236, 228, 13, 80, 1, 25, 30], ⟨areaIndex (1, 4, 5), true, ((mkRat (299) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [60, 227, 15, 80, 7, 238], ⟨areaIndex (0, 4, 5), true, ((mkRat (243407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [60, 43, 243, 220, 60], ⟨areaIndex (0, 3, 9), false, ((mkRat (92687) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [60, 43, 243, 220, 57, 240], ⟨areaIndex (0, 4, 9), false, ((mkRat (787413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [60, 43, 243, 220, 100, 28], ⟨areaIndex (1, 8, 9), true, ((mkRat (324523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 9, false⟩, [61, 250, 14, 254, 12, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (95281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [256, 249, 258, 254, 4, 219, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (53179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [256, 46, 241, 223, 242, 47, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (65211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 2, false⟩, [64, 230, 15, 14, 215, 235], ⟨areaIndex (0, 2, 5), true, ((mkRat (108347) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 4, true⟩, [64, 230, 15, 14, 239, 238], ⟨areaIndex (0, 4, 5), true, ((mkRat (122861) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [64, 230, 15, 14, 57, 247, 211], ⟨areaIndex (3, 4, 5), false, ((mkRat (110709) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [64, 230, 15, 14, 60, 225], ⟨areaIndex (3, 5, 8), false, ((mkRat (13513) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 8, false⟩, [64, 230, 15, 14, 240, 74], ⟨areaIndex (4, 5, 8), false, ((mkRat (52219) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 7, false⟩, [66, 43, 257, 221, 27, 225], ⟨areaIndex (3, 7, 9), true, ((mkRat (108043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [263, 44, 228, 38, 0, 1, 78], ⟨areaIndex (0, 1, 6), true, ((mkRat (247389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [263, 44, 228, 38, 7, 262], ⟨areaIndex (0, 4, 6), true, ((mkRat (249983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [263, 44, 228, 38, 211, 248], ⟨areaIndex (4, 6, 8), true, ((mkRat (153223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [246, 251, 43, 39, 57, 240], ⟨areaIndex (0, 4, 9), false, ((mkRat (97959) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [129, 49, 266, 252, 212, 48, 260], ⟨areaIndex (6, 8, 9), true, ((mkRat (145511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [264, 234, 43, 252, 263, 265], ⟨areaIndex (4, 5, 9), false, ((mkRat (360383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 8, true⟩, [265, 48, 269, 44, 246, 264], ⟨areaIndex (3, 6, 8), false, ((mkRat (5579) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [265, 48, 269, 44, 265], ⟨areaIndex (4, 6, 8), false, ((mkRat (28969) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 5, 9, false⟩, [265, 48, 269, 44, 249, 234], ⟨areaIndex (5, 6, 9), true, ((mkRat (105777) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [232, 261, 262], ⟨areaIndex (0, 2, 4), true, ((mkRat (80437) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [226, 261, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (156583) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [250, 262, 14], ⟨areaIndex (0, 4, 7), true, ((mkRat (381249) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [269, 268, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (248103) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [15, 258, 234], ⟨areaIndex (0, 8, 9), true, ((mkRat (74711) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 251], ⟨areaIndex (3, 4, 8), true, ((mkRat (25079) 62500))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [43, 41, 271], ⟨areaIndex (3, 6, 8), true, ((mkRat (331511) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [44, 269, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (339223) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [44, 46, 275], ⟨areaIndex (4, 5, 9), true, ((mkRat (291777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 278, 276, 8, 57], ⟨areaIndex (0, 2, 7), true, ((mkRat (480569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 8⟩), [285, 15, 277, 14, 64], ⟨areaIndex (0, 2, 5), true, ((mkRat (218233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [278, 15, 279, 14, 64], ⟨areaIndex (0, 4, 5), true, ((mkRat (124081) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [12, 14, 287, 20, 61], ⟨areaIndex (0, 5, 9), true, ((mkRat (23941) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [36, 7, 39, 4, 255], ⟨areaIndex (2, 3, 4), true, ((mkRat (6507) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 6, 8, 9⟩), [43, 237, 41, 9, 273], ⟨areaIndex (0, 3, 9), true, ((mkRat (70997) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 8, 9⟩), [43, 26, 41, 28, 273], ⟨areaIndex (1, 3, 9), true, ((mkRat (163987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [225, 291, 43, 27, 66], ⟨areaIndex (3, 7, 9), true, ((mkRat (27121) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [38, 287, 44, 7, 263], ⟨areaIndex (0, 4, 6), true, ((mkRat (50099) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [281, 44, 38, 283, 263], ⟨areaIndex (4, 6, 8), true, ((mkRat (155509) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [250, 15, 283, 14, 76], ⟨areaIndex (0, 4, 5), true, ((mkRat (62091) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 4⟩), [259, 253, 245, 23, 127], ⟨areaIndex (2, 4, 5), true, ((mkRat (182401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [27, 242, 67, 59, 53], ⟨areaIndex (3, 7, 8), true, ((mkRat (118409) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [23, 9, 244, 4, 24, 80, 52], ⟨areaIndex (2, 5, 8), true, ((mkRat (3963) 12500))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [245, 242, 283, 8, 281, 14, 61], ⟨areaIndex (3, 5, 8), true, ((mkRat (217997) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [245, 18, 44, 9, 38, 15, 240], ⟨areaIndex (3, 5, 6), true, ((mkRat (7293) 40000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [44, 280, 46, 15, 284, 18, 240], ⟨areaIndex (5, 6, 9), true, ((mkRat (27317) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 8), [14, 28, 242, 231, 15, 27, 52], ⟨areaIndex (5, 7, 8), true, ((mkRat (226279) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 253, 289, 78, 7, 23, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (167747) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [47, 267, 242, 30, 279, 33, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (117239) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [250, 43, 49, 281, 284, 297, 264], ⟨areaIndex (4, 7, 9), true, ((mkRat (205871) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 4 7 8), [47, 288, 242, 284, 279, 49, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (47717) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [298, 286, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (628273) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [38, 57, 293], ⟨areaIndex (0, 3, 6), false, ((mkRat (322607) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [299, 80, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (406271) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [294, 293, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (124751) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [74, 310, 242], ⟨areaIndex (0, 4, 7), true, ((mkRat (386397) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [74, 61, 242], ⟨areaIndex (0, 4, 8), false, ((mkRat (320587) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [288, 13, 301], ⟨areaIndex (0, 6, 9), true, ((mkRat (18627) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [14, 15, 302], ⟨areaIndex (0, 7, 8), true, ((mkRat (412279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 288, 306], ⟨areaIndex (0, 8, 9), true, ((mkRat (23727) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 8)), [264, 28, 303], ⟨areaIndex (1, 5, 8), true, ((mkRat (321227) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [38, 300, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (14733) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 6, 8)), [38, 273, 274], ⟨areaIndex (3, 4, 8), false, ((mkRat (36567) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 292, 305], ⟨areaIndex (3, 4, 7), true, ((mkRat (81471) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [44, 294, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (341509) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [44, 46, 301], ⟨areaIndex (4, 5, 9), true, ((mkRat (73817) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 8)), [74, 320, 302], ⟨areaIndex (4, 5, 7), true, ((mkRat (26983) 62500))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 8, 7, 9, 5) false)) ⟨areaIndex (4, 5, 8), areaIndex (4, 5, 9), areaIndex (4, 8, 9), (mkRat (1023) 1000)⟩, [320, 272], ⟨areaIndex (4, 8, 9), true, ((mkRat (110601) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [51, 23, 286, 78, 290, 291, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (27347) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [308, 300, 13, 80, 1, 25, 30], ⟨areaIndex (1, 4, 5), true, ((mkRat (119809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [60, 43, 315, 290, 60], ⟨areaIndex (0, 3, 9), false, ((mkRat (22861) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [60, 43, 315, 290, 100, 28], ⟨areaIndex (1, 8, 9), true, ((mkRat (164581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 9, false⟩, [61, 322, 14, 295, 12, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (11973) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [270, 321, 328, 295, 4, 289, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (107083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [270, 46, 313, 293, 314, 47, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (130889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 2, false⟩, [64, 302, 15, 14, 285, 307], ⟨areaIndex (0, 2, 5), true, ((mkRat (27327) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 3, false⟩, [64, 302, 15, 14, 8, 309], ⟨areaIndex (0, 3, 5), true, ((mkRat (17753) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 4, true⟩, [64, 302, 15, 14, 311, 310], ⟨areaIndex (0, 4, 5), true, ((mkRat (31343) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [64, 302, 15, 14, 57, 319, 281], ⟨areaIndex (3, 4, 5), false, ((mkRat (219711) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [64, 302, 15, 14, 60, 297], ⟨areaIndex (3, 5, 8), false, ((mkRat (539853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 8, false⟩, [64, 302, 15, 14, 312, 74], ⟨areaIndex (4, 5, 8), false, ((mkRat (16607) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 7, false⟩, [66, 43, 327, 291, 27, 297], ⟨areaIndex (3, 7, 9), true, ((mkRat (54603) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [334, 44, 300, 38, 0, 1, 78], ⟨areaIndex (0, 1, 6), true, ((mkRat (248589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [334, 44, 300, 38, 7, 333], ⟨areaIndex (0, 4, 6), true, ((mkRat (63247) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [334, 44, 300, 38, 281, 320], ⟨areaIndex (4, 6, 8), true, ((mkRat (157201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [318, 323, 43, 39, 57, 312], ⟨areaIndex (0, 4, 9), false, ((mkRat (776307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [129, 49, 337, 324, 282, 48, 330], ⟨areaIndex (6, 8, 9), true, ((mkRat (18253) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [335, 306, 43, 324, 334, 336], ⟨areaIndex (4, 5, 9), false, ((mkRat (178791) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 8, true⟩, [336, 48, 340, 44, 318, 335], ⟨areaIndex (3, 6, 8), false, ((mkRat (218447) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [336, 48, 340, 44, 336], ⟨areaIndex (4, 6, 8), false, ((mkRat (9167) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [304, 338, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (114707) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [296, 331, 333], ⟨areaIndex (0, 2, 4), true, ((mkRat (651761) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [298, 331, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (39291) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [300, 332, 13], ⟨areaIndex (0, 3, 6), true, ((mkRat (559373) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [299, 332, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (406521) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [322, 333, 14], ⟨areaIndex (0, 4, 7), true, ((mkRat (48467) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [340, 339, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (503189) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [15, 328, 306], ⟨areaIndex (0, 8, 9), true, ((mkRat (94913) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 323], ⟨areaIndex (3, 4, 8), true, ((mkRat (203601) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [43, 41, 342], ⟨areaIndex (3, 6, 8), true, ((mkRat (41503) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [44, 340, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (343201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 8⟩), [2, 15, 346, 14, 64], ⟨areaIndex (0, 1, 5), true, ((mkRat (28411) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 351, 347, 8, 57], ⟨areaIndex (0, 2, 7), true, ((mkRat (1522) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 8⟩), [358, 15, 348, 14, 64], ⟨areaIndex (0, 2, 5), true, ((mkRat (219967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 15, 350, 14, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (284147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [351, 15, 352, 14, 64], ⟨areaIndex (0, 4, 5), true, ((mkRat (252097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [12, 14, 361, 20, 61], ⟨areaIndex (0, 5, 9), true, ((mkRat (24041) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [36, 7, 39, 4, 326], ⟨areaIndex (2, 3, 4), true, ((mkRat (105527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 6, 8, 9⟩), [43, 349, 41, 350, 344], ⟨areaIndex (0, 3, 9), true, ((mkRat (14607) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [354, 27, 297, 25, 66], ⟨areaIndex (3, 4, 7), true, ((mkRat (102637) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 8, 9⟩), [43, 26, 41, 28, 344], ⟨areaIndex (1, 3, 9), true, ((mkRat (6701) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [38, 361, 44, 7, 334], ⟨areaIndex (0, 4, 6), true, ((mkRat (126637) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [354, 44, 38, 356, 334], ⟨areaIndex (4, 6, 8), true, ((mkRat (4963) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [322, 15, 356, 14, 76], ⟨areaIndex (0, 4, 5), true, ((mkRat (252247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 4⟩), [329, 325, 317, 23, 127], ⟨areaIndex (2, 4, 5), true, ((mkRat (185013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [27, 314, 67, 59, 53], ⟨areaIndex (3, 7, 8), true, ((mkRat (60171) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [23, 350, 316, 4, 24, 360, 52], ⟨areaIndex (2, 5, 8), true, ((mkRat (318219) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [317, 314, 356, 8, 354, 14, 61], ⟨areaIndex (3, 5, 8), true, ((mkRat (442983) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [317, 18, 44, 350, 38, 15, 312], ⟨areaIndex (3, 5, 6), true, ((mkRat (92421) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [44, 353, 46, 15, 321, 18, 312], ⟨areaIndex (5, 6, 9), true, ((mkRat (13923) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 325, 363, 357, 7, 23, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (168539) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [47, 338, 314, 30, 352, 33, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (59159) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [14, 354, 314, 317, 15, 365, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (115253) 500000))⟩⟩,
    ⟨.relation (.six 5 9 0 4 7 8), [47, 362, 314, 321, 352, 49, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (96983) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [377, 338, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (459907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [372, 359, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (315593) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [38, 57, 367], ⟨areaIndex (0, 3, 6), false, ((mkRat (128487) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [57, 8, 351], ⟨areaIndex (3, 4, 7), true, ((mkRat (207471) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [373, 360, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (82013) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [368, 367, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (50509) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [74, 385, 314], ⟨areaIndex (0, 4, 7), true, ((mkRat (781309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [74, 61, 314], ⟨areaIndex (0, 4, 8), false, ((mkRat (127749) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [362, 13, 375], ⟨areaIndex (0, 6, 9), true, ((mkRat (75137) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [14, 15, 378], ⟨areaIndex (0, 7, 8), true, ((mkRat (208253) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 362, 379], ⟨areaIndex (0, 8, 9), true, ((mkRat (38313) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [38, 374, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (185421) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 6, 8)), [38, 344, 345], ⟨areaIndex (3, 4, 8), false, ((mkRat (573069) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [44, 368, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (21551) 62500))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [44, 46, 375], ⟨areaIndex (4, 5, 9), true, ((mkRat (37173) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 8)), [74, 393, 378], ⟨areaIndex (4, 5, 7), true, ((mkRat (219631) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 8, 7, 9, 5) false)) ⟨areaIndex (4, 5, 8), areaIndex (4, 5, 9), areaIndex (4, 8, 9), (mkRat (1023) 1000)⟩, [393, 343], ⟨areaIndex (4, 8, 9), true, ((mkRat (7009) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [51, 23, 359, 357, 364, 366, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (138917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [382, 374, 13, 360, 1, 25, 30], ⟨areaIndex (1, 4, 5), true, ((mkRat (4797) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [60, 43, 390, 364, 60], ⟨areaIndex (0, 3, 9), false, ((mkRat (226861) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [60, 43, 390, 364, 380, 28], ⟨areaIndex (1, 8, 9), true, ((mkRat (331949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 9, false⟩, [61, 395, 14, 369, 12, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (96179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [341, 394, 401, 369, 4, 363, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (53813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [341, 46, 388, 367, 389, 47, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (26351) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 1, true⟩, [64, 378, 15, 14, 2, 380], ⟨areaIndex (0, 1, 5), true, ((mkRat (227501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 2, false⟩, [64, 378, 15, 14, 358, 381], ⟨areaIndex (0, 2, 5), true, ((mkRat (110233) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 3, false⟩, [64, 378, 15, 14, 8, 384], ⟨areaIndex (0, 3, 5), true, ((mkRat (35693) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 4, true⟩, [64, 378, 15, 14, 386, 385], ⟨areaIndex (0, 4, 5), true, ((mkRat (253623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [64, 378, 15, 14, 57, 383, 354], ⟨areaIndex (3, 4, 5), false, ((mkRat (87351) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [64, 378, 15, 14, 60, 371], ⟨areaIndex (3, 5, 8), false, ((mkRat (33717) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 8, false⟩, [64, 378, 15, 14, 387, 74], ⟨areaIndex (4, 5, 8), false, ((mkRat (51713) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 7, false⟩, [66, 43, 400, 366, 27, 371], ⟨areaIndex (3, 7, 9), true, ((mkRat (110173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [408, 44, 374, 38, 0, 1, 404], ⟨areaIndex (0, 1, 6), true, ((mkRat (249613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [408, 44, 374, 38, 7, 407], ⟨areaIndex (0, 4, 6), true, ((mkRat (127573) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [408, 44, 374, 38, 354, 393], ⟨areaIndex (4, 6, 8), true, ((mkRat (16013) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [392, 396, 43, 39, 57, 387], ⟨areaIndex (0, 4, 9), false, ((mkRat (96433) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [129, 49, 411, 397, 355, 48, 403], ⟨areaIndex (6, 8, 9), true, ((mkRat (146509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [409, 379, 43, 397, 408, 410], ⟨areaIndex (4, 5, 9), false, ((mkRat (355527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 8, true⟩, [410, 48, 414, 44, 392, 409], ⟨areaIndex (3, 6, 8), false, ((mkRat (10781) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [410, 48, 414, 44, 410], ⟨areaIndex (4, 6, 8), false, ((mkRat (28463) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [377, 412, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (460931) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [370, 405, 407], ⟨areaIndex (0, 2, 4), true, ((mkRat (329551) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [372, 405, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (126337) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [374, 406, 13], ⟨areaIndex (0, 3, 6), true, ((mkRat (281693) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [373, 406, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (821527) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [395, 407, 14], ⟨areaIndex (0, 4, 7), true, ((mkRat (157177) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [414, 413, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (127069) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [15, 401, 379], ⟨areaIndex (0, 8, 9), true, ((mkRat (76629) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 396], ⟨areaIndex (3, 4, 8), true, ((mkRat (25643) 62500))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [43, 41, 416], ⟨areaIndex (3, 6, 8), true, ((mkRat (332509) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [44, 414, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (34613) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 8⟩), [2, 15, 420, 14, 64], ⟨areaIndex (0, 1, 5), true, ((mkRat (227703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 425, 421, 8, 57], ⟨areaIndex (0, 2, 7), true, ((mkRat (123171) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 8⟩), [432, 15, 422, 14, 64], ⟨areaIndex (0, 2, 5), true, ((mkRat (221677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 15, 424, 14, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (14291) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [425, 15, 426, 14, 64], ⟨areaIndex (0, 4, 5), true, ((mkRat (255153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [12, 14, 435, 20, 61], ⟨areaIndex (0, 5, 9), true, ((mkRat (3859) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [36, 7, 39, 4, 399], ⟨areaIndex (2, 3, 4), true, ((mkRat (212681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 6, 8, 9⟩), [43, 423, 41, 424, 418], ⟨areaIndex (0, 3, 9), true, ((mkRat (149333) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 8, 9⟩), [43, 26, 41, 28, 418], ⟨areaIndex (1, 3, 9), true, ((mkRat (84861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [38, 435, 44, 7, 408], ⟨areaIndex (0, 4, 6), true, ((mkRat (15967) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [428, 44, 38, 430, 408], ⟨areaIndex (4, 6, 8), true, ((mkRat (161067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [395, 15, 430, 14, 76], ⟨areaIndex (0, 4, 5), true, ((mkRat (255653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 4⟩), [402, 398, 391, 23, 127], ⟨areaIndex (2, 4, 5), true, ((mkRat (93119) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [27, 389, 67, 59, 53], ⟨areaIndex (3, 7, 8), true, ((mkRat (123707) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [391, 389, 430, 8, 428, 14, 61], ⟨areaIndex (3, 5, 8), true, ((mkRat (89631) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [391, 18, 44, 424, 38, 15, 387], ⟨areaIndex (3, 5, 6), true, ((mkRat (187147) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [44, 427, 46, 15, 394, 18, 387], ⟨areaIndex (5, 6, 9), true, ((mkRat (7039) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 8), [14, 28, 389, 376, 15, 27, 76], ⟨areaIndex (0, 1, 3), true, ((mkRat (697507) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 398, 437, 431, 7, 23, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (42269) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [47, 412, 389, 30, 426, 33, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (119369) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [28, 433, 424, 23, 420, 402, 52], ⟨areaIndex (2, 5, 8), true, ((mkRat (320943) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [14, 428, 389, 391, 15, 383, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (58461) 250000))⟩⟩,
    ⟨.relation (.six 5 9 0 4 7 8), [47, 436, 389, 394, 426, 49, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (98421) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [450, 412, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (230991) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [451, 433, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (31781) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [38, 57, 440], ⟨areaIndex (0, 3, 6), false, ((mkRat (640237) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [57, 8, 425], ⟨areaIndex (3, 4, 7), true, ((mkRat (85071) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [445, 434, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (33079) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [441, 440, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (509539) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [74, 459, 389], ⟨areaIndex (0, 4, 7), true, ((mkRat (157997) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [74, 61, 389], ⟨areaIndex (0, 4, 8), false, ((mkRat (317259) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [14, 15, 452], ⟨areaIndex (0, 7, 8), true, ((mkRat (104961) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 436, 453], ⟨areaIndex (0, 8, 9), true, ((mkRat (386317) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [38, 446, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (373147) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 6, 8)), [38, 418, 419], ⟨areaIndex (3, 4, 8), false, ((mkRat (70743) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [44, 441, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (347067) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [44, 46, 447], ⟨areaIndex (4, 5, 9), true, ((mkRat (4666) 15625))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 8)), [74, 466, 452], ⟨areaIndex (4, 5, 7), true, ((mkRat (444851) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 8, 7, 9, 5) false)) ⟨areaIndex (4, 5, 8), areaIndex (4, 5, 9), areaIndex (4, 8, 9), (mkRat (1023) 1000)⟩, [466, 417], ⟨areaIndex (4, 8, 9), true, ((mkRat (226449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [51, 23, 433, 431, 438, 439, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (35131) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [456, 446, 13, 434, 1, 25, 30], ⟨areaIndex (1, 4, 5), true, ((mkRat (60009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [60, 43, 463, 438, 60], ⟨areaIndex (0, 3, 9), false, ((mkRat (90107) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [60, 43, 463, 438, 18, 429], ⟨areaIndex (6, 8, 9), true, ((mkRat (29489) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 9, false⟩, [61, 468, 14, 442, 12, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (3861) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [415, 467, 474, 442, 4, 437, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (53987) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 1, true⟩, [64, 452, 15, 14, 2, 454], ⟨areaIndex (0, 1, 5), true, ((mkRat (22791) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 2, false⟩, [64, 452, 15, 14, 432, 455], ⟨areaIndex (0, 2, 5), true, ((mkRat (222453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 3, false⟩, [64, 452, 15, 14, 8, 458], ⟨areaIndex (0, 3, 5), true, ((mkRat (143447) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 4, true⟩, [64, 452, 15, 14, 460, 459], ⟨areaIndex (0, 4, 5), true, ((mkRat (25621) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [64, 452, 15, 14, 57, 457, 428], ⟨areaIndex (3, 4, 5), false, ((mkRat (217047) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [64, 452, 15, 14, 60, 444], ⟨areaIndex (3, 5, 8), false, ((mkRat (67351) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 8, false⟩, [64, 452, 15, 14, 461, 74], ⟨areaIndex (4, 5, 8), false, ((mkRat (51393) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [480, 44, 446, 38, 448, 1, 476], ⟨areaIndex (0, 1, 6), true, ((mkRat (62853) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [480, 44, 446, 38, 7, 479], ⟨areaIndex (0, 4, 6), true, ((mkRat (16079) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [480, 44, 446, 38, 428, 466], ⟨areaIndex (4, 6, 8), true, ((mkRat (32451) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [465, 469, 43, 39, 57, 461], ⟨areaIndex (0, 4, 9), false, ((mkRat (384017) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [481, 453, 43, 470, 480, 482], ⟨areaIndex (4, 5, 9), false, ((mkRat (353183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 8, true⟩, [482, 48, 485, 44, 465, 481], ⟨areaIndex (3, 6, 8), false, ((mkRat (21361) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [482, 48, 485, 44, 482], ⟨areaIndex (4, 6, 8), false, ((mkRat (28143) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [450, 483, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (463781) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [443, 477, 479], ⟨areaIndex (0, 2, 4), true, ((mkRat (664901) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [451, 477, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (159099) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [446, 478, 13], ⟨areaIndex (0, 3, 6), true, ((mkRat (567041) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [445, 478, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (828049) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [468, 479, 14], ⟨areaIndex (0, 4, 7), true, ((mkRat (794061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [485, 484, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (512519) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [15, 474, 453], ⟨areaIndex (0, 8, 9), true, ((mkRat (386367) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 469], ⟨areaIndex (3, 4, 8), true, ((mkRat (412449) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [43, 41, 473], ⟨areaIndex (3, 6, 8), true, ((mkRat (66689) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [44, 485, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (69651) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 8⟩), [2, 15, 490, 14, 64], ⟨areaIndex (0, 1, 5), true, ((mkRat (45653) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 495, 491, 8, 57], ⟨areaIndex (0, 2, 7), true, ((mkRat (497137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 8⟩), [502, 15, 492, 14, 64], ⟨areaIndex (0, 2, 5), true, ((mkRat (55871) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 15, 494, 14, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (143553) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [495, 15, 496, 14, 64], ⟨areaIndex (0, 4, 5), true, ((mkRat (257601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [12, 14, 505, 20, 61], ⟨areaIndex (0, 5, 9), true, ((mkRat (96723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [36, 7, 39, 4, 472], ⟨areaIndex (2, 3, 4), true, ((mkRat (107093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 6, 8, 9⟩), [43, 493, 41, 494, 488], ⟨areaIndex (0, 3, 9), true, ((mkRat (75923) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [38, 505, 44, 7, 480], ⟨areaIndex (0, 4, 6), true, ((mkRat (128781) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [498, 44, 38, 500, 480], ⟨areaIndex (4, 6, 8), true, ((mkRat (40743) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [468, 15, 500, 14, 76], ⟨areaIndex (0, 4, 5), true, ((mkRat (64541) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 4⟩), [475, 471, 464, 23, 127], ⟨areaIndex (2, 4, 5), true, ((mkRat (187283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [27, 462, 67, 59, 53], ⟨areaIndex (3, 7, 8), true, ((mkRat (126363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [43, 18, 499, 497, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (36963) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [464, 462, 500, 8, 498, 14, 61], ⟨areaIndex (3, 5, 8), true, ((mkRat (113061) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [464, 18, 44, 494, 38, 15, 461], ⟨areaIndex (3, 5, 6), true, ((mkRat (189687) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [44, 497, 46, 15, 467, 18, 461], ⟨areaIndex (5, 6, 9), true, ((mkRat (28507) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 8), [14, 28, 462, 449, 15, 27, 76], ⟨areaIndex (0, 1, 3), true, ((mkRat (350133) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 471, 507, 501, 7, 23, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (169617) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [47, 483, 462, 30, 496, 33, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (60161) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [28, 503, 494, 23, 490, 475, 52], ⟨areaIndex (2, 5, 8), true, ((mkRat (323613) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [14, 498, 462, 464, 15, 457, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (118629) 500000))⟩⟩,
    ⟨.relation (.six 5 9 0 4 7 8), [47, 506, 462, 467, 496, 49, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (198953) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [520, 483, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (232367) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [521, 503, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (640097) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [38, 57, 509], ⟨areaIndex (0, 3, 6), false, ((mkRat (638147) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [57, 8, 495], ⟨areaIndex (3, 4, 7), true, ((mkRat (433531) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [515, 504, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (16647) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [71, 60, 462], ⟨areaIndex (0, 3, 7), false, ((mkRat (767343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [510, 509, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (256767) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [74, 530, 462], ⟨areaIndex (0, 4, 7), true, ((mkRat (398659) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [74, 61, 462], ⟨areaIndex (0, 4, 8), false, ((mkRat (31559) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [14, 15, 522], ⟨areaIndex (0, 7, 8), true, ((mkRat (211629) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 506, 523], ⟨areaIndex (0, 8, 9), true, ((mkRat (97169) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [38, 516, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (375687) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 6, 8)), [38, 488, 489], ⟨areaIndex (3, 4, 8), false, ((mkRat (139841) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 41, 514], ⟨areaIndex (3, 6, 8), true, ((mkRat (83463) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [44, 510, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (87243) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [44, 46, 517], ⟨areaIndex (4, 5, 9), true, ((mkRat (75007) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 8)), [74, 538, 522], ⟨areaIndex (4, 5, 7), true, ((mkRat (45017) 100000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 8, 7, 9, 5) false)) ⟨areaIndex (4, 5, 8), areaIndex (4, 5, 9), areaIndex (4, 8, 9), (mkRat (1023) 1000)⟩, [538, 487], ⟨areaIndex (4, 8, 9), true, ((mkRat (57123) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [57, 535, 511, 504, 508, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (142401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [526, 516, 13, 504, 1, 25, 30], ⟨areaIndex (1, 4, 5), true, ((mkRat (60053) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [60, 43, 534, 508, 60], ⟨areaIndex (0, 3, 9), false, ((mkRat (28011) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [60, 43, 534, 508, 18, 537], ⟨areaIndex (6, 8, 9), true, ((mkRat (2977) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 9, false⟩, [61, 540, 14, 511, 12, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (96781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [486, 539, 546, 511, 4, 507, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (10827) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 1, true⟩, [64, 522, 15, 14, 2, 524], ⟨areaIndex (0, 1, 5), true, ((mkRat (57113) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 2, false⟩, [64, 522, 15, 14, 502, 525], ⟨areaIndex (0, 2, 5), true, ((mkRat (112107) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 3, false⟩, [64, 522, 15, 14, 8, 528], ⟨areaIndex (0, 3, 5), true, ((mkRat (143977) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 4, true⟩, [64, 522, 15, 14, 531, 530], ⟨areaIndex (0, 4, 5), true, ((mkRat (64611) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [64, 522, 15, 14, 57, 527, 498], ⟨areaIndex (3, 4, 5), false, ((mkRat (54007) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [64, 522, 15, 14, 60, 513], ⟨areaIndex (3, 5, 8), false, ((mkRat (107657) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 8, false⟩, [64, 522, 15, 14, 532, 74], ⟨areaIndex (4, 5, 8), false, ((mkRat (204561) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [552, 44, 516, 38, 518, 1, 548], ⟨areaIndex (0, 1, 6), true, ((mkRat (252869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [552, 44, 516, 38, 7, 551], ⟨areaIndex (0, 4, 6), true, ((mkRat (129479) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [552, 44, 516, 38, 498, 538], ⟨areaIndex (4, 6, 8), true, ((mkRat (32779) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [536, 541, 43, 39, 57, 532], ⟨areaIndex (0, 4, 9), false, ((mkRat (191221) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [553, 523, 43, 542, 552, 554], ⟨areaIndex (4, 5, 9), false, ((mkRat (351343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 8, true⟩, [554, 48, 557, 44, 536, 553], ⟨areaIndex (3, 6, 8), false, ((mkRat (52971) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [554, 48, 557, 44, 554], ⟨areaIndex (4, 6, 8), false, ((mkRat (111561) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [520, 555, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (466191) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [512, 549, 551], ⟨areaIndex (0, 2, 4), true, ((mkRat (669941) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [521, 549, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (640827) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [516, 550, 13], ⟨areaIndex (0, 3, 6), true, ((mkRat (570641) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [515, 550, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (416599) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [540, 551, 14], ⟨areaIndex (0, 4, 7), true, ((mkRat (400807) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [557, 556, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (515853) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [15, 546, 523], ⟨areaIndex (0, 8, 9), true, ((mkRat (194367) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 541], ⟨areaIndex (3, 4, 8), true, ((mkRat (103623) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [43, 41, 545], ⟨areaIndex (3, 6, 8), true, ((mkRat (6697) 20000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [44, 557, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (69979) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 8⟩), [2, 15, 562, 14, 64], ⟨areaIndex (0, 1, 5), true, ((mkRat (11437) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 567, 563, 8, 57], ⟨areaIndex (0, 2, 7), true, ((mkRat (10021) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 8⟩), [574, 15, 564, 14, 64], ⟨areaIndex (0, 2, 5), true, ((mkRat (225129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 15, 566, 14, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (288121) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [567, 15, 568, 14, 64], ⟨areaIndex (0, 4, 5), true, ((mkRat (64937) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [36, 7, 39, 4, 544], ⟨areaIndex (2, 3, 4), true, ((mkRat (215313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 6, 8, 9⟩), [43, 565, 41, 566, 560], ⟨areaIndex (0, 3, 9), true, ((mkRat (154043) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [38, 577, 44, 7, 552], ⟨areaIndex (0, 4, 6), true, ((mkRat (259239) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [570, 44, 38, 572, 552], ⟨areaIndex (4, 6, 8), true, ((mkRat (82267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [540, 15, 572, 14, 76], ⟨areaIndex (0, 4, 5), true, ((mkRat (260429) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 9⟩), [539, 14, 582, 49, 131], ⟨areaIndex (0, 5, 9), true, ((mkRat (97271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 4⟩), [547, 543, 535, 23, 127], ⟨areaIndex (2, 4, 5), true, ((mkRat (188389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [27, 533, 67, 529, 53], ⟨areaIndex (3, 7, 8), true, ((mkRat (129317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [43, 18, 571, 569, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (18661) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [535, 533, 572, 8, 570, 14, 61], ⟨areaIndex (3, 5, 8), true, ((mkRat (91229) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [535, 18, 44, 566, 38, 15, 532], ⟨areaIndex (3, 5, 6), true, ((mkRat (191823) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [44, 569, 46, 15, 539, 18, 532], ⟨areaIndex (5, 6, 9), true, ((mkRat (115187) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 8), [14, 28, 533, 519, 15, 27, 76], ⟨areaIndex (0, 1, 3), true, ((mkRat (703087) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 543, 578, 573, 7, 23, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (170039) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [47, 555, 533, 30, 568, 33, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (30289) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [28, 575, 566, 23, 562, 547, 52], ⟨areaIndex (2, 5, 8), true, ((mkRat (40741) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [14, 570, 533, 535, 15, 527, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (48119) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 7 8), [8, 48, 585, 13, 533, 588, 60], ⟨areaIndex (5, 6, 7), true, ((mkRat (163077) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 4 7 8), [47, 583, 533, 539, 568, 49, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (201111) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 8)), [28, 60, 590], ⟨areaIndex (0, 1, 8), true, ((mkRat (93447) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [593, 575, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (644057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [38, 57, 580], ⟨areaIndex (0, 3, 6), false, ((mkRat (63647) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [57, 8, 567], ⟨areaIndex (3, 4, 7), true, ((mkRat (110271) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [587, 576, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (418633) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [71, 60, 533], ⟨areaIndex (0, 3, 7), false, ((mkRat (763929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [74, 61, 533], ⟨areaIndex (0, 4, 8), false, ((mkRat (313883) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 13, 595], ⟨areaIndex (0, 6, 7), true, ((mkRat (349077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [14, 15, 594], ⟨areaIndex (0, 7, 8), true, ((mkRat (85319) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 583, 596], ⟨areaIndex (0, 8, 9), true, ((mkRat (195691) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [38, 588, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (377823) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 6, 8)), [38, 560, 561], ⟨areaIndex (3, 4, 8), false, ((mkRat (55389) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 41, 586], ⟨areaIndex (3, 6, 8), true, ((mkRat (41911) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [44, 581, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (175267) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [44, 46, 589], ⟨areaIndex (4, 5, 9), true, ((mkRat (301187) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 8)), [74, 610, 594], ⟨areaIndex (4, 5, 7), true, ((mkRat (455069) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 8, 7, 9, 5) false)) ⟨areaIndex (4, 5, 8), areaIndex (4, 5, 9), areaIndex (4, 8, 9), (mkRat (1023) 1000)⟩, [610, 559], ⟨areaIndex (4, 8, 9), true, ((mkRat (46029) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [57, 607, 582, 576, 579, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (2263) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [599, 588, 13, 576, 1, 25, 30], ⟨areaIndex (1, 4, 5), true, ((mkRat (60089) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [60, 43, 606, 579, 60], ⟨areaIndex (0, 3, 9), false, ((mkRat (44547) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [60, 43, 606, 579, 18, 609], ⟨areaIndex (6, 8, 9), true, ((mkRat (75213) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [558, 611, 583, 582, 4, 578, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (54277) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 1, true⟩, [64, 594, 15, 14, 2, 597], ⟨areaIndex (0, 1, 5), true, ((mkRat (114473) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 2, false⟩, [64, 594, 15, 14, 574, 598], ⟨areaIndex (0, 2, 5), true, ((mkRat (112883) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 3, false⟩, [64, 594, 15, 14, 8, 601], ⟨areaIndex (0, 3, 5), true, ((mkRat (288923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [64, 594, 15, 14, 57, 600, 570], ⟨areaIndex (3, 4, 5), false, ((mkRat (107541) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [64, 594, 15, 14, 60, 585], ⟨areaIndex (3, 5, 8), false, ((mkRat (268851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 8, false⟩, [64, 594, 15, 14, 603, 74], ⟨areaIndex (4, 5, 8), false, ((mkRat (203527) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [622, 44, 588, 38, 590, 1, 619], ⟨areaIndex (0, 1, 6), true, ((mkRat (254289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [622, 44, 588, 38, 7, 582], ⟨areaIndex (0, 4, 6), true, ((mkRat (260527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [622, 44, 588, 38, 570, 610], ⟨areaIndex (4, 6, 8), true, ((mkRat (41349) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [608, 613, 43, 39, 57, 603], ⟨areaIndex (0, 4, 9), false, ((mkRat (381049) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [623, 596, 43, 614, 622, 624], ⟨areaIndex (4, 5, 9), false, ((mkRat (349539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 8, true⟩, [624, 48, 627, 44, 608, 623], ⟨areaIndex (3, 6, 8), false, ((mkRat (84153) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [624, 48, 627, 44, 624], ⟨areaIndex (4, 6, 8), false, ((mkRat (110527) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [33, 625, 604], ⟨areaIndex (0, 1, 7), true, ((mkRat (348183) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [592, 625, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (93689) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [584, 620, 582], ⟨areaIndex (0, 2, 4), true, ((mkRat (84323) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [593, 620, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (322347) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [588, 621, 13], ⟨areaIndex (0, 3, 6), true, ((mkRat (286873) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [587, 621, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (209517) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [612, 582, 14], ⟨areaIndex (0, 4, 7), true, ((mkRat (404249) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [627, 626, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (518923) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 613], ⟨areaIndex (3, 4, 8), true, ((mkRat (83229) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [43, 41, 617], ⟨areaIndex (3, 6, 8), true, ((mkRat (168213) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [44, 627, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (87849) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 8⟩), [632, 15, 633, 14, 64], ⟨areaIndex (0, 1, 5), true, ((mkRat (229651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 638, 634, 8, 57], ⟨areaIndex (0, 2, 7), true, ((mkRat (504647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 8⟩), [644, 15, 635, 14, 64], ⟨areaIndex (0, 2, 5), true, ((mkRat (226601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 15, 637, 14, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (289081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [638, 15, 639, 14, 64], ⟨areaIndex (0, 4, 5), true, ((mkRat (26171) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [36, 7, 39, 4, 616], ⟨areaIndex (2, 3, 4), true, ((mkRat (216621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 6, 8, 9⟩), [43, 636, 41, 637, 630], ⟨areaIndex (0, 3, 9), true, ((mkRat (312047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [38, 647, 44, 7, 622], ⟨areaIndex (0, 4, 6), true, ((mkRat (65201) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [640, 44, 38, 642, 622], ⟨areaIndex (4, 6, 8), true, ((mkRat (165939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [612, 15, 642, 14, 76], ⟨areaIndex (0, 4, 5), true, ((mkRat (16407) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 9⟩), [611, 14, 652, 49, 131], ⟨areaIndex (0, 5, 9), true, ((mkRat (48917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 4⟩), [618, 615, 607, 23, 127], ⟨areaIndex (2, 4, 5), true, ((mkRat (94667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [27, 605, 67, 602, 53], ⟨areaIndex (3, 7, 8), true, ((mkRat (132897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [43, 18, 641, 606, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (30181) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [607, 605, 642, 8, 640, 14, 61], ⟨areaIndex (3, 5, 8), true, ((mkRat (45971) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [607, 18, 44, 637, 38, 15, 603], ⟨areaIndex (3, 5, 6), true, ((mkRat (12119) 62500))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [44, 606, 46, 15, 611, 18, 603], ⟨areaIndex (5, 6, 9), true, ((mkRat (116377) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 8), [14, 28, 605, 591, 15, 27, 76], ⟨areaIndex (0, 1, 3), true, ((mkRat (705699) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 615, 648, 643, 7, 23, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (21327) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [47, 625, 605, 30, 639, 33, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (3811) 31250))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [28, 645, 637, 23, 633, 618, 52], ⟨areaIndex (2, 5, 8), true, ((mkRat (82013) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [14, 640, 605, 607, 15, 600, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (4873) 20000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 7 8), [8, 48, 655, 13, 605, 658, 60], ⟨areaIndex (5, 6, 7), true, ((mkRat (82539) 500000))⟩⟩,
    ⟨.relation (.six 5 9 0 4 7 8), [47, 653, 605, 611, 639, 49, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (40623) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 8)), [28, 60, 660], ⟨areaIndex (0, 1, 8), true, ((mkRat (469847) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [663, 645, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (647653) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [38, 57, 650], ⟨areaIndex (0, 3, 6), false, ((mkRat (126981) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [57, 8, 638], ⟨areaIndex (3, 4, 7), true, ((mkRat (13999) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [657, 646, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (841791) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [71, 60, 605], ⟨areaIndex (0, 3, 7), false, ((mkRat (47537) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [74, 61, 605], ⟨areaIndex (0, 4, 8), false, ((mkRat (624429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 13, 665], ⟨areaIndex (0, 6, 7), true, ((mkRat (175539) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [14, 15, 664], ⟨areaIndex (0, 7, 8), true, ((mkRat (8593) 20000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 653, 666], ⟨areaIndex (0, 8, 9), true, ((mkRat (393949) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [38, 658, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (5936) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 6, 8)), [38, 630, 631], ⟨areaIndex (3, 4, 8), false, ((mkRat (548819) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 41, 656], ⟨areaIndex (3, 6, 8), true, ((mkRat (67381) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [44, 651, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (351939) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [44, 46, 659], ⟨areaIndex (4, 5, 9), true, ((mkRat (302377) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 8)), [74, 680, 664], ⟨areaIndex (4, 5, 7), true, ((mkRat (459529) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 8, 7, 9, 5) false)) ⟨areaIndex (4, 5, 8), areaIndex (4, 5, 9), areaIndex (4, 8, 9), (mkRat (1023) 1000)⟩, [680, 629], ⟨areaIndex (4, 8, 9), true, ((mkRat (28961) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [57, 677, 652, 646, 649, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (147093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [669, 658, 13, 646, 1, 25, 30], ⟨areaIndex (1, 4, 5), true, ((mkRat (24049) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [60, 43, 676, 649, 18, 679], ⟨areaIndex (6, 8, 9), true, ((mkRat (152037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [628, 681, 653, 652, 4, 648, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (108869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 1, true⟩, [64, 664, 15, 14, 632, 667], ⟨areaIndex (0, 1, 5), true, ((mkRat (229927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 2, false⟩, [64, 664, 15, 14, 644, 668], ⟨areaIndex (0, 2, 5), true, ((mkRat (14199) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 3, false⟩, [64, 664, 15, 14, 8, 671], ⟨areaIndex (0, 3, 5), true, ((mkRat (57963) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [64, 664, 15, 14, 57, 670, 640], ⟨areaIndex (3, 4, 5), false, ((mkRat (428481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [64, 664, 15, 14, 60, 655], ⟨areaIndex (3, 5, 8), false, ((mkRat (134249) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 8, false⟩, [64, 664, 15, 14, 673, 74], ⟨areaIndex (4, 5, 8), false, ((mkRat (405033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [691, 44, 658, 38, 660, 1, 688], ⟨areaIndex (0, 1, 6), true, ((mkRat (255703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [691, 44, 658, 38, 7, 652], ⟨areaIndex (0, 4, 6), true, ((mkRat (131001) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [691, 44, 658, 38, 640, 680], ⟨areaIndex (4, 6, 8), true, ((mkRat (166709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [692, 666, 43, 684, 691, 693], ⟨areaIndex (4, 5, 9), false, ((mkRat (86963) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 8, true⟩, [693, 48, 696, 44, 678, 692], ⟨areaIndex (3, 6, 8), false, ((mkRat (208969) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [33, 694, 674], ⟨areaIndex (0, 1, 7), true, ((mkRat (699781) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [662, 694, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (94131) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [654, 689, 652], ⟨areaIndex (0, 2, 4), true, ((mkRat (67903) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [663, 689, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (162059) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [658, 690, 13], ⟨areaIndex (0, 3, 6), true, ((mkRat (576719) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [657, 690, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (33701) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [682, 652, 14], ⟨areaIndex (0, 4, 7), true, ((mkRat (815041) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [696, 695, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (521711) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 683], ⟨areaIndex (3, 4, 8), true, ((mkRat (52211) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [43, 41, 686], ⟨areaIndex (3, 6, 8), true, ((mkRat (338037) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [44, 696, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (352709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 705, 701, 8, 57], ⟨areaIndex (0, 2, 7), true, ((mkRat (63511) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 8⟩), [710, 15, 702, 14, 64], ⟨areaIndex (0, 2, 5), true, ((mkRat (227977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 15, 704, 14, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (7249) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [705, 15, 706, 14, 64], ⟨areaIndex (0, 4, 5), true, ((mkRat (5271) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 6, 8, 9⟩), [43, 703, 41, 704, 698], ⟨areaIndex (0, 3, 9), true, ((mkRat (315811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [38, 713, 44, 7, 691], ⟨areaIndex (0, 4, 6), true, ((mkRat (262227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [707, 44, 38, 709, 691], ⟨areaIndex (4, 6, 8), true, ((mkRat (167211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [682, 15, 709, 14, 76], ⟨areaIndex (0, 4, 5), true, ((mkRat (33049) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 9⟩), [681, 14, 717, 49, 131], ⟨areaIndex (0, 5, 9), true, ((mkRat (98367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 4⟩), [687, 685, 677, 23, 127], ⟨areaIndex (2, 4, 5), true, ((mkRat (2973) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [27, 675, 67, 672, 53], ⟨areaIndex (3, 7, 8), true, ((mkRat (136231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [43, 18, 708, 676, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (152517) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 8), [677, 675, 709, 8, 707, 14, 61], ⟨areaIndex (3, 5, 8), true, ((mkRat (463007) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [677, 18, 44, 704, 38, 15, 673], ⟨areaIndex (3, 5, 6), true, ((mkRat (97957) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [44, 676, 46, 15, 681, 18, 673], ⟨areaIndex (5, 6, 9), true, ((mkRat (117559) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 8), [14, 28, 675, 661, 15, 27, 76], ⟨areaIndex (0, 1, 3), true, ((mkRat (141677) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [28, 711, 704, 23, 700, 687, 52], ⟨areaIndex (2, 5, 8), true, ((mkRat (330067) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [14, 707, 675, 677, 15, 670, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (49303) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 7 8), [8, 48, 720, 13, 675, 723, 60], ⟨areaIndex (5, 6, 7), true, ((mkRat (166977) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 4 7 8), [47, 718, 675, 681, 706, 49, 61], ⟨areaIndex (5, 8, 9), true, ((mkRat (205017) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 8)), [28, 60, 725], ⟨areaIndex (0, 1, 8), true, ((mkRat (472533) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [719, 711, 717], ⟨areaIndex (0, 2, 4), true, ((mkRat (682641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [726, 711, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (162761) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [57, 8, 705], ⟨areaIndex (3, 4, 7), true, ((mkRat (454511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [723, 712, 13], ⟨areaIndex (0, 3, 6), true, ((mkRat (289437) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [722, 712, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (845967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [682, 717, 14], ⟨areaIndex (0, 4, 7), true, ((mkRat (816921) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [716, 715, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (261219) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [74, 61, 675], ⟨areaIndex (0, 4, 8), false, ((mkRat (310687) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 13, 728], ⟨areaIndex (0, 6, 7), true, ((mkRat (352977) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [14, 15, 727], ⟨areaIndex (0, 7, 8), true, ((mkRat (86503) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [15, 718, 729], ⟨areaIndex (0, 8, 9), true, ((mkRat (12387) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [38, 723, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (190957) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 41, 721], ⟨areaIndex (3, 6, 8), true, ((mkRat (338517) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [44, 716, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (353211) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 8, 7, 9, 5) false)) ⟨areaIndex (4, 5, 8), areaIndex (4, 5, 9), areaIndex (4, 8, 9), (mkRat (1023) 1000)⟩, [744, 697], ⟨areaIndex (4, 8, 9), true, ((mkRat (58277) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [57, 742, 717, 712, 57], ⟨areaIndex (0, 3, 5), false, ((mkRat (342403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [60, 43, 741, 714, 60], ⟨areaIndex (0, 3, 9), false, ((mkRat (110117) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [60, 43, 741, 714, 18, 743], ⟨areaIndex (6, 8, 9), true, ((mkRat (76803) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 1, true⟩, [64, 727, 15, 14, 699, 730], ⟨areaIndex (0, 1, 5), true, ((mkRat (23113) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 0, 3, false⟩, [64, 727, 15, 14, 8, 735], ⟨areaIndex (0, 3, 5), true, ((mkRat (145319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [64, 727, 15, 14, 57, 733, 707], ⟨areaIndex (3, 4, 5), false, ((mkRat (213443) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 8, false⟩, [64, 727, 15, 14, 738, 74], ⟨areaIndex (4, 5, 8), false, ((mkRat (403183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [751, 44, 723, 38, 725, 1, 749], ⟨areaIndex (0, 1, 6), true, ((mkRat (128579) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [751, 44, 723, 38, 57, 746], ⟨areaIndex (0, 3, 6), false, ((mkRat (63251) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [751, 44, 723, 38, 7, 717], ⟨areaIndex (0, 4, 6), true, ((mkRat (26339) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [751, 44, 723, 38, 751], ⟨areaIndex (3, 5, 6), false, ((mkRat (120443) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [751, 44, 723, 38, 707, 744], ⟨areaIndex (4, 6, 8), true, ((mkRat (33589) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 3, false⟩, [698, 748, 43, 41, 734, 735], ⟨areaIndex (0, 3, 9), true, ((mkRat (317057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [752, 48, 757, 44, 752], ⟨areaIndex (4, 6, 8), false, ((mkRat (217183) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 710 (0, 2, 7) true, [((mkRat (-63511) 125000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 732 (0, 2, 8) true, [((mkRat (-162761) 250000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 731 (0, 2, 4) true, [((mkRat (-682641) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 725 (0, 1, 3) false, [((mkRat (-141677) 200000), []), (1, [0])]⟩,
    ⟨.endpoint 740 (0, 7, 8) true, [((mkRat (-86503) 200000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 736 (0, 4, 7) false, [((mkRat (-816921) 1000000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 737 (0, 4, 8) false, [((mkRat (-261219) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 27 (1, 3, 7) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 28 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 47 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 23 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 744 (4, 5, 8) true, [((mkRat (-353211) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 38 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 757 (4, 6, 8) true, [((mkRat (-33589) 200000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 759 (4, 6, 8) true, [((mkRat (217183) 1000000), []), (-1, [3, 7]), (1, [3, 11]), (1, [6]), (-1, [6, 11]), (1, [7, 10]), (-1, [10])]⟩,
    ⟨.endpoint 753 (0, 1, 6) false, [((mkRat (-128579) 500000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 745 (4, 8, 9) false, [((mkRat (-58277) 250000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 39 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 43 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 723 (3, 5, 6) false, [((mkRat (-97957) 500000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 48 (5, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 11]), (1, [5, 6]), (-1, [5, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 724 (5, 6, 9) false, [((mkRat (-117559) 1000000), []), (-1, [4, 7]), (1, [4, 13]), (1, [5, 6]), (-1, [5, 12]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 750 (0, 3, 5) true, [((mkRat (-145319) 500000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 746 (0, 3, 5) true, [((mkRat (342403) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 14 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 15 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 18 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 734 (0, 3, 6) true, [((mkRat (-289437) 500000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 754 (0, 3, 6) true, [((mkRat (63251) 100000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 758 (0, 3, 9) true, [((mkRat (-317057) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 747 (0, 3, 9) true, [((mkRat (110117) 250000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.endpoint 755 (0, 4, 6) false, [((mkRat (-26339) 100000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 12 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 739 (0, 6, 7) false, [((mkRat (-352977) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 742 (3, 4, 5) true, [((mkRat (309043) 500000), []), (-1, [2, 3]), (1, [2, 4]), (1, [3, 5]), (-1, [4]), (-1, [5])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 13 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 756 (3, 5, 6) false, [((mkRat (120443) 500000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 44 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩],
    [⟨0, 2, true, ((mkRat (53327) 500000))⟩,
    ⟨1, 1, true, ((mkRat (588423) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (162761) 250000))⟩,
    ⟨3, 1, true, ((mkRat (682641) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (141677) 200000))⟩,
    ⟨5, 8, true, ((mkRat (96081) 100000))⟩,
    ⟨5, 9, false, ((mkRat (107453) 125000))⟩,
    ⟨5, 10, false, ((mkRat (354563) 500000))⟩,
    ⟨5, 11, true, ((mkRat (96081) 100000))⟩,
    ⟨6, 3, false, ((mkRat (9151) 40000))⟩,
    ⟨7, 3, false, ((mkRat (194303) 1000000))⟩,
    ⟨8, 3, true, ((mkRat (53327) 500000))⟩,
    ⟨9, 2, false, ((mkRat (20703) 125000))⟩,
    ⟨9, 9, true, ((mkRat (400327) 500000))⟩,
    ⟨10, 0, false, ((mkRat (791989) 1000000))⟩,
    ⟨10, 2, false, ((mkRat (35237) 250000))⟩,
    ⟨10, 10, true, ((mkRat (83589) 125000))⟩,
    ⟨10, 11, true, ((mkRat (975681) 1000000))⟩,
    ⟨11, 9, false, ((mkRat (211409) 250000))⟩,
    ⟨12, 1, true, ((mkRat (707799) 1000000))⟩,
    ⟨12, 4, false, ((mkRat (402131) 1000000))⟩,
    ⟨12, 5, false, ((mkRat (20447) 50000))⟩,
    ⟨13, 3, false, ((mkRat (189629) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (525367) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (388189) 500000))⟩,
    ⟨15, 7, false, ((mkRat (721241) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (264813) 500000))⟩,
    ⟨17, 6, true, ((mkRat (162349) 500000))⟩,
    ⟨18, 13, false, ((mkRat (613081) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (185963) 500000))⟩,
    ⟨20, 12, false, ((mkRat (813533) 1000000))⟩,
    ⟨20, 13, false, ((mkRat (305623) 500000))⟩,
    ⟨21, 7, true, ((mkRat (533881) 1000000))⟩,
    ⟨22, 6, false, ((mkRat (224061) 500000))⟩,
    ⟨23, 7, true, ((mkRat (275521) 500000))⟩,
    ⟨24, 5, true, ((mkRat (323093) 1000000))⟩,
    ⟨25, 5, false, ((mkRat (399083) 1000000))⟩,
    ⟨26, 4, false, ((mkRat (95573) 250000))⟩,
    ⟨26, 5, true, ((mkRat (168323) 500000))⟩,
    ⟨27, 4, true, ((mkRat (318119) 1000000))⟩,
    ⟨28, 6, false, ((mkRat (428881) 1000000))⟩,
    ⟨28, 7, true, ((mkRat (72237) 125000))⟩,
    ⟨29, 7, true, ((mkRat (9586) 15625))⟩,
    ⟨30, 7, false, ((mkRat (4331) 6250))⟩,
    ⟨31, 13, true, ((mkRat (19759) 50000))⟩,
    ⟨32, 13, false, ((mkRat (277567) 500000))⟩,
    ⟨33, 6, true, ((mkRat (164411) 500000))⟩,
    ⟨34, 12, true, ((mkRat (736147) 1000000))⟩,
    ⟨35, 6, false, ((mkRat (53079) 125000))⟩,
    ⟨35, 7, true, ((mkRat (616249) 1000000))⟩,
    ⟨36, 4, false, ((mkRat (5794) 15625))⟩,
    ⟨36, 5, false, ((mkRat (392509) 1000000))⟩,
    ⟨37, 1, false, ((mkRat (791989) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (4697) 40000))⟩,
    ⟨5, 8, true, ((mkRat (967921) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (708777) 1000000))⟩,
    ⟨8, 3, true, ((mkRat (4697) 40000))⟩,
    ⟨9, 9, true, ((mkRat (32457) 40000))⟩,
    ⟨10, 0, false, ((mkRat (764953) 1000000))⟩,
    ⟨10, 2, false, ((mkRat (35167) 250000))⟩,
    ⟨10, 10, true, ((mkRat (6809) 10000))⟩,
    ⟨10, 11, true, ((mkRat (491763) 500000))⟩,
    ⟨11, 9, false, ((mkRat (421367) 500000))⟩,
    ⟨12, 0, true, ((mkRat (758899) 1000000))⟩,
    ⟨12, 1, true, ((mkRat (196323) 250000))⟩,
    ⟨12, 4, false, ((mkRat (321869) 1000000))⟩,
    ⟨12, 5, false, ((mkRat (85067) 250000))⟩,
    ⟨13, 3, false, ((mkRat (35263) 200000))⟩,
    ⟨17, 6, true, ((mkRat (168087) 500000))⟩,
    ⟨19, 13, true, ((mkRat (81853) 200000))⟩,
    ⟨20, 12, false, ((mkRat (800751) 1000000))⟩,
    ⟨38, 6, false, ((mkRat (386289) 1000000))⟩,
    ⟨38, 7, true, ((mkRat (128109) 200000))⟩,
    ⟨39, 7, false, ((mkRat (345639) 500000))⟩,
    ⟨40, 6, true, ((mkRat (351023) 1000000))⟩],
    [((mkRat (758899) 1000000), (mkRat (764953) 1000000)), ((mkRat (196323) 250000), (mkRat (791989) 1000000)), ((mkRat (4697) 40000), (mkRat (35167) 250000)), ((mkRat (4697) 40000), (mkRat (35263) 200000)), ((mkRat (318119) 1000000), (mkRat (321869) 1000000)), ((mkRat (168323) 500000), (mkRat (85067) 250000)), ((mkRat (351023) 1000000), (mkRat (386289) 1000000)), ((mkRat (128109) 200000), (mkRat (345639) 500000)), ((mkRat (967921) 1000000), 1), ((mkRat (32457) 40000), (mkRat (421367) 500000)), ((mkRat (6809) 10000), (mkRat (708777) 1000000)), ((mkRat (491763) 500000), 1), ((mkRat (736147) 1000000), (mkRat (800751) 1000000)), ((mkRat (81853) 200000), (mkRat (277567) 500000))]⟩⟩

def bittt_node_rpmpmmpmpmmmppEnd : CoordinateLeaf := ⟨bittt_node_rpmpmmpmpmmmppStage1, 26⟩

def bittt_node_rpmpmmpmpmmmppStage0Input : Box := [((mkRat (353477) 1000000), 1), ((mkRat (353477) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (599747) 1000000)), ((mkRat (11441) 62500), (mkRat (644351) 1000000)), ((mkRat (217793) 1000000), (mkRat (611611) 1000000)), ((mkRat (198921) 500000), (mkRat (225621) 250000)), ((mkRat (739311) 1000000), 1), ((mkRat (243617) 500000), (mkRat (11027) 12500)), ((mkRat (501789) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (728967) 1000000))]

def bittt_node_rpmpmmpmpmmmppStage0Facts0 : List SFact := (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpmpmmmppStage0SignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmppStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmppStage0Facts1 : List SFact := bittt_node_rpmpmmpmpmmmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmppStage0Facts0
theorem bittt_node_rpmpmmpmpmmmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts0 bittt_node_rpmpmmpmpmmmppStage0SignData1 = some bittt_node_rpmpmmpmpmmmppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0SignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmppStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmppStage0Facts2 : List SFact := bittt_node_rpmpmmpmpmmmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmppStage0Facts1
theorem bittt_node_rpmpmmpmpmmmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts1 bittt_node_rpmpmmpmpmmmppStage0SignData2 = some bittt_node_rpmpmmpmpmmmppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0SignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmppStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmppStage0Facts3 : List SFact := bittt_node_rpmpmmpmpmmmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmppStage0Facts2
theorem bittt_node_rpmpmmpmpmmmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts2 bittt_node_rpmpmmpmpmmmppStage0SignData3 = some bittt_node_rpmpmmpmpmmmppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0SignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmppStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmppStage0Facts4 : List SFact := bittt_node_rpmpmmpmpmmmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmppStage0Facts3
theorem bittt_node_rpmpmmpmpmmmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts3 bittt_node_rpmpmmpmpmmmppStage0SignData4 = some bittt_node_rpmpmmpmpmmmppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0SignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmppStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmppStage0Facts5 : List SFact := bittt_node_rpmpmmpmpmmmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmppStage0Facts4
theorem bittt_node_rpmpmmpmpmmmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts4 bittt_node_rpmpmmpmpmmmppStage0SignData5 = some bittt_node_rpmpmmpmpmmmppStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0SignData6 : List SignStep := (bittt_node_rpmpmmpmpmmmppStage0.signs.drop 40).take 1
def bittt_node_rpmpmmpmpmmmppStage0Facts6 : List SFact := bittt_node_rpmpmmpmpmmmppStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmppStage0Facts5
theorem bittt_node_rpmpmmpmpmmmppStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts5 bittt_node_rpmpmmpmpmmmppStage0SignData6 = some bittt_node_rpmpmmpmpmmmppStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts0 bittt_node_rpmpmmpmpmmmppStage0.signs = some bittt_node_rpmpmmpmpmmmppStage0Facts6 := by
  let chunks := bittt_node_rpmpmmpmpmmmppStage0SignData1 ++ (bittt_node_rpmpmmpmpmmmppStage0SignData2 ++ (bittt_node_rpmpmmpmpmmmppStage0SignData3 ++ (bittt_node_rpmpmmpmpmmmppStage0SignData4 ++ (bittt_node_rpmpmmpmpmmmppStage0SignData5 ++ (bittt_node_rpmpmmpmpmmmppStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts0 steps = some bittt_node_rpmpmmpmpmmmppStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmppStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmppStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmppStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmppStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmppStage0Signs5_checked (bittt_node_rpmpmmpmpmmmppStage0Signs6_checked))))))

theorem bittt_node_rpmpmmpmpmmmppStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Seeds8_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Seeds9_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage0.area.seeds (72,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Seeds_checked : bittt_node_rpmpmmpmpmmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmppStage0Seeds0_checked, bittt_node_rpmpmmpmpmmmppStage0Seeds1_checked, bittt_node_rpmpmmpmpmmmppStage0Seeds2_checked, bittt_node_rpmpmmpmpmmmppStage0Seeds3_checked, bittt_node_rpmpmmpmpmmmppStage0Seeds4_checked, bittt_node_rpmpmmpmpmmmppStage0Seeds5_checked, bittt_node_rpmpmmpmpmmmppStage0Seeds6_checked, bittt_node_rpmpmmpmpmmmppStage0Seeds7_checked, bittt_node_rpmpmmpmpmmmppStage0Seeds8_checked, bittt_node_rpmpmmpmpmmmppStage0Seeds9_checked]

def bittt_node_rpmpmmpmpmmmppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (353477) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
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
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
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
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨28, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (813404077) 1000000000))⟩,
    ⟨38, false, ((mkRat (953333623) 1000000000))⟩,
    ⟨47, false, ((mkRat (477343619) 500000000))⟩,
    ⟨48, false, ((mkRat (813272341) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨78, false, ((mkRat (377755669187) 500000000000))⟩,
    ⟨89, false, ((mkRat (724902861391) 1000000000000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨138, false, ((mkRat (438151913729) 500000000000))⟩,
    ⟨189, false, ((mkRat (302851848663) 500000000000))⟩,
    ⟨345, false, ((mkRat (77784387157) 113375000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨357, false, ((mkRat (321641887) 500000000))⟩,
    ⟨458, false, ((mkRat (20146707043) 31250000000))⟩,
    ⟨39, false, ((mkRat (290667) 500000))⟩,
    ⟨367, false, ((mkRat (15079) 25000))⟩,
    ⟨35, true, ((mkRat (119771) 1000000))⟩,
    ⟨45, true, ((mkRat (124829) 1000000))⟩,
    ⟨147, true, ((mkRat (51631) 500000))⟩,
    ⟨123, true, ((mkRat (59881) 500000))⟩,
    ⟨234, true, ((mkRat (148947) 1000000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨139, true, ((mkRat (126423) 1000000))⟩,
    ⟨46, true, ((mkRat (130521) 1000000))⟩,
    ⟨178, true, ((mkRat (25897) 250000))⟩,
    ⟨489, true, ((mkRat (155657) 1000000))⟩,
    ⟨15, true, ((mkRat (139813) 1000000))⟩,
    ⟨35, true, ((mkRat (29487) 200000))⟩,
    ⟨689, true, ((mkRat (95697) 1000000))⟩,
    ⟨589, true, ((mkRat (123877) 1000000))⟩,
    ⟨135, true, ((mkRat (50813) 500000))⟩,
    ⟨356, true, ((mkRat (1219) 10000))⟩,
    ⟨567, true, ((mkRat (12693) 125000))⟩,
    ⟨578, true, ((mkRat (157437) 1000000))⟩,
    ⟨135, true, ((mkRat (107413) 1000000))⟩,
    ⟨479, true, ((mkRat (162619) 1000000))⟩,
    ⟨13, true, ((mkRat (394661) 1000000))⟩,
    ⟨36, true, ((mkRat (72467) 200000))⟩,
    ⟨37, true, ((mkRat (192531) 500000))⟩,
    ⟨89, false, ((mkRat (82659) 125000))⟩,
    ⟨48, true, ((mkRat (316521) 1000000))⟩,
    ⟨78, true, ((mkRat (343437) 1000000))⟩,
    ⟨89, true, ((mkRat (309877) 1000000))⟩,
    ⟨345, true, ((mkRat (3079) 10000))⟩,
    ⟨347, true, ((mkRat (348619) 1000000))⟩,
    ⟨348, true, ((mkRat (341657) 1000000))⟩,
    ⟨358, true, ((mkRat (309877) 1000000))⟩,
    ⟨368, true, ((mkRat (281697) 1000000))⟩,
    ⟨359, true, ((mkRat (26493) 250000))⟩,
    ⟨467, true, ((mkRat (27751) 250000))⟩,
    ⟨45, true, ((mkRat (26141) 200000))⟩,
    ⟨39, false, ((mkRat (550457) 1000000))⟩,
    ⟨235, true, ((mkRat (99099) 1000000))⟩,
    ⟨578, true, ((mkRat (2733) 15625))⟩,
    ⟨678, true, ((mkRat (7519) 62500))⟩,
    ⟨358, false, ((mkRat (44199) 62500))⟩,
    ⟨457, false, ((mkRat (141641) 200000))⟩,
    ⟨45, true, ((mkRat (142117) 1000000))⟩,
    ⟨345, false, ((mkRat (651379) 1000000))⟩,
    ⟨168, true, ((mkRat (93993) 1000000))⟩,
    ⟨468, true, ((mkRat (122303) 1000000))⟩,
    ⟨46, true, ((mkRat (139943) 1000000))⟩,
    ⟨368, false, ((mkRat (306173) 500000))⟩,
    ⟨49, false, ((mkRat (419703) 500000))⟩,
    ⟨489, true, ((mkRat (77919) 500000))⟩,
    ⟨689, true, ((mkRat (62389) 500000))⟩,
    ⟨89, false, ((mkRat (129927) 200000))⟩,
    ⟨16, true, ((mkRat (179259) 1000000))⟩,
    ⟨368, false, ((mkRat (304107) 500000))⟩,
    ⟨679, true, ((mkRat (51521) 500000))⟩,
    ⟨18, true, ((mkRat (91563) 250000))⟩,
    ⟨48, true, ((mkRat (177623) 500000))⟩,
    ⟨78, true, ((mkRat (22557) 62500))⟩,
    ⟨348, true, ((mkRat (170919) 500000))⟩,
    ⟨367, true, ((mkRat (144521) 500000))⟩,
    ⟨368, true, ((mkRat (155389) 500000))⟩,
    ⟨458, true, ((mkRat (308303) 1000000))⟩,
    ⟨45, true, ((mkRat (150207) 1000000))⟩,
    ⟨147, true, ((mkRat (106633) 1000000))⟩,
    ⟨123, true, ((mkRat (124471) 1000000))⟩,
    ⟨234, true, ((mkRat (78651) 500000))⟩,
    ⟨46, true, ((mkRat (70549) 500000))⟩,
    ⟨178, true, ((mkRat (107917) 1000000))⟩,
    ⟨489, true, ((mkRat (33921) 200000))⟩,
    ⟨15, true, ((mkRat (72039) 500000))⟩,
    ⟨35, true, ((mkRat (148089) 1000000))⟩,
    ⟨589, true, ((mkRat (38007) 250000))⟩,
    ⟨135, true, ((mkRat (112413) 1000000))⟩,
    ⟨356, true, ((mkRat (31301) 250000))⟩,
    ⟨567, true, ((mkRat (1682) 15625))⟩,
    ⟨257, true, ((mkRat (169127) 1000000))⟩,
    ⟨578, true, ((mkRat (176867) 1000000))⟩,
    ⟨479, true, ((mkRat (168749) 1000000))⟩,
    ⟨467, true, ((mkRat (59091) 500000))⟩,
    ⟨13, true, ((mkRat (20229) 50000))⟩,
    ⟨36, true, ((mkRat (366293) 1000000))⟩,
    ⟨48, true, ((mkRat (356401) 1000000))⟩,
    ⟨78, true, ((mkRat (362867) 1000000))⟩,
    ⟨89, true, ((mkRat (84507) 250000))⟩,
    ⟨345, true, ((mkRat (77801) 250000))⟩,
    ⟨348, true, ((mkRat (71121) 200000))⟩,
    ⟨26, false, ((mkRat (51321) 62500))⟩,
    ⟨39, false, ((mkRat (261153) 500000))⟩,
    ⟨235, true, ((mkRat (25031) 250000))⟩,
    ⟨578, true, ((mkRat (182697) 1000000))⟩,
    ⟨678, true, ((mkRat (122899) 1000000))⟩,
    ⟨45, true, ((mkRat (37593) 250000))⟩,
    ⟨345, false, ((mkRat (160823) 250000))⟩,
    ⟨168, true, ((mkRat (94503) 1000000))⟩,
    ⟨256, true, ((mkRat (10281) 100000))⟩,
    ⟨468, true, ((mkRat (123947) 1000000))⟩,
    ⟨46, true, ((mkRat (8931) 62500))⟩,
    ⟨367, false, ((mkRat (150453) 250000))⟩,
    ⟨689, true, ((mkRat (129409) 1000000))⟩,
    ⟨89, false, ((mkRat (161893) 250000))⟩,
    ⟨16, true, ((mkRat (36089) 200000))⟩,
    ⟨368, false, ((mkRat (608127) 1000000))⟩,
    ⟨679, true, ((mkRat (103927) 1000000))⟩,
    ⟨18, true, ((mkRat (91987) 250000))⟩,
    ⟨48, true, ((mkRat (359843) 1000000))⟩,
    ⟨78, true, ((mkRat (368697) 1000000))⟩,
    ⟨367, true, ((mkRat (289927) 1000000))⟩,
    ⟨368, true, ((mkRat (315409) 1000000))⟩,
    ⟨458, true, ((mkRat (309947) 1000000))⟩,
    ⟨45, true, ((mkRat (30269) 200000))⟩,
    ⟨147, true, ((mkRat (108011) 1000000))⟩,
    ⟨123, true, ((mkRat (25121) 200000))⟩,
    ⟨234, true, ((mkRat (8289) 50000))⟩,
    ⟨46, true, ((mkRat (35759) 250000))⟩,
    ⟨178, true, ((mkRat (54659) 500000))⟩,
    ⟨489, true, ((mkRat (183759) 1000000))⟩,
    ⟨15, true, ((mkRat (72251) 500000))⟩,
    ⟨35, true, ((mkRat (74077) 500000))⟩,
    ⟨589, true, ((mkRat (77921) 500000))⟩,
    ⟨135, true, ((mkRat (113063) 1000000))⟩,
    ⟨356, true, ((mkRat (62791) 500000))⟩,
    ⟨567, true, ((mkRat (54449) 500000))⟩,
    ⟨257, true, ((mkRat (84919) 500000))⟩,
    ⟨479, true, ((mkRat (42523) 250000))⟩,
    ⟨467, true, ((mkRat (7477) 62500))⟩,
    ⟨13, true, ((mkRat (405719) 1000000))⟩,
    ⟨36, true, ((mkRat (22921) 62500))⟩,
    ⟨48, true, ((mkRat (359983) 1000000))⟩,
    ⟨89, true, ((mkRat (170921) 500000))⟩,
    ⟨345, true, ((mkRat (155791) 500000))⟩,
    ⟨348, true, ((mkRat (369759) 1000000))⟩,
    ⟨359, true, ((mkRat (106279) 1000000))⟩,
    ⟨26, false, ((mkRat (12812) 15625))⟩,
    ⟨39, false, ((mkRat (129623) 250000))⟩,
    ⟨235, true, ((mkRat (101063) 1000000))⟩,
    ⟨578, true, ((mkRat (36927) 200000))⟩,
    ⟨678, true, ((mkRat (24709) 200000))⟩,
    ⟨45, true, ((mkRat (75683) 500000))⟩,
    ⟨345, false, ((mkRat (640151) 1000000))⟩,
    ⟨168, true, ((mkRat (23667) 250000))⟩,
    ⟨256, true, ((mkRat (20601) 200000))⟩,
    ⟨468, true, ((mkRat (25123) 200000))⟩,
    ⟨46, true, ((mkRat (143741) 1000000))⟩,
    ⟨367, false, ((mkRat (601253) 1000000))⟩,
    ⟨689, true, ((mkRat (651) 5000))⟩,
    ⟨89, false, ((mkRat (80941) 125000))⟩,
    ⟨16, true, ((mkRat (180621) 1000000))⟩,
    ⟨368, false, ((mkRat (608109) 1000000))⟩,
    ⟨679, true, ((mkRat (2603) 25000))⟩,
    ⟨18, true, ((mkRat (368289) 1000000))⟩,
    ⟨48, true, ((mkRat (90589) 250000))⟩,
    ⟨78, true, ((mkRat (74127) 200000))⟩,
    ⟨367, true, ((mkRat (7253) 25000))⟩,
    ⟨368, true, ((mkRat (1581) 5000))⟩,
    ⟨458, true, ((mkRat (62323) 200000))⟩,
    ⟨45, true, ((mkRat (151717) 1000000))⟩,
    ⟨147, true, ((mkRat (108457) 1000000))⟩,
    ⟨123, true, ((mkRat (25147) 200000))⟩,
    ⟨234, true, ((mkRat (167) 1000))⟩,
    ⟨46, true, ((mkRat (8987) 62500))⟩,
    ⟨178, true, ((mkRat (109711) 1000000))⟩,
    ⟨489, true, ((mkRat (37159) 200000))⟩,
    ⟨15, true, ((mkRat (72323) 500000))⟩,
    ⟨35, true, ((mkRat (148177) 1000000))⟩,
    ⟨589, true, ((mkRat (156769) 1000000))⟩,
    ⟨135, true, ((mkRat (22691) 200000))⟩,
    ⟨356, true, ((mkRat (201) 1600))⟩,
    ⟨567, true, ((mkRat (54621) 500000))⟩,
    ⟨257, true, ((mkRat (17049) 100000))⟩,
    ⟨479, true, ((mkRat (171473) 1000000))⟩,
    ⟨467, true, ((mkRat (24199) 200000))⟩,
    ⟨13, true, ((mkRat (203139) 500000))⟩,
    ⟨36, true, ((mkRat (183401) 500000))⟩,
    ⟨48, true, ((mkRat (362407) 1000000))⟩,
    ⟨89, true, ((mkRat (342769) 1000000))⟩,
    ⟨345, true, ((mkRat (2493) 8000))⟩,
    ⟨348, true, ((mkRat (74359) 200000))⟩,
    ⟨359, true, ((mkRat (106323) 1000000))⟩,
    ⟨26, false, ((mkRat (102439) 125000))⟩,
    ⟨39, false, ((mkRat (103513) 200000))⟩,
    ⟨235, true, ((mkRat (50599) 500000))⟩,
    ⟨578, true, ((mkRat (185279) 1000000))⟩,
    ⟨678, true, ((mkRat (123759) 1000000))⟩,
    ⟨45, true, ((mkRat (37931) 250000))⟩,
    ⟨345, false, ((mkRat (319917) 500000))⟩,
    ⟨168, true, ((mkRat (47357) 500000))⟩,
    ⟨256, true, ((mkRat (51549) 500000))⟩,
    ⟨468, true, ((mkRat (25171) 200000))⟩,
    ⟨46, true, ((mkRat (17983) 125000))⟩,
    ⟨367, false, ((mkRat (150299) 250000))⟩,
    ⟨689, true, ((mkRat (8147) 62500))⟩,
    ⟨89, false, ((mkRat (647519) 1000000))⟩,
    ⟨16, true, ((mkRat (36149) 200000))⟩,
    ⟨368, false, ((mkRat (608093) 1000000))⟩,
    ⟨679, true, ((mkRat (326) 3125))⟩,
    ⟨18, true, ((mkRat (368459) 1000000))⟩,
    ⟨48, true, ((mkRat (362719) 1000000))⟩,
    ⟨78, true, ((mkRat (371279) 1000000))⟩,
    ⟨367, true, ((mkRat (3629) 12500))⟩,
    ⟨368, true, ((mkRat (4943) 15625))⟩,
    ⟨458, true, ((mkRat (62371) 200000))⟩,
    ⟨45, true, ((mkRat (151771) 1000000))⟩,
    ⟨147, true, ((mkRat (54291) 500000))⟩,
    ⟨123, true, ((mkRat (125799) 1000000))⟩,
    ⟨234, true, ((mkRat (167299) 1000000))⟩,
    ⟨46, true, ((mkRat (143871) 1000000))⟩,
    ⟨178, true, ((mkRat (109833) 1000000))⟩,
    ⟨489, true, ((mkRat (93147) 500000))⟩,
    ⟨15, true, ((mkRat (18083) 125000))⟩,
    ⟨35, true, ((mkRat (148179) 1000000))⟩,
    ⟨589, true, ((mkRat (15703) 100000))⟩,
    ⟨135, true, ((mkRat (14191) 125000))⟩,
    ⟨356, true, ((mkRat (12563) 100000))⟩,
    ⟨567, true, ((mkRat (109349) 1000000))⟩,
    ⟨257, true, ((mkRat (21323) 125000))⟩,
    ⟨479, true, ((mkRat (21459) 125000))⟩,
    ⟨467, true, ((mkRat (60599) 500000))⟩,
    ⟨13, true, ((mkRat (406371) 1000000))⟩,
    ⟨36, true, ((mkRat (366809) 1000000))⟩,
    ⟨48, true, ((mkRat (181363) 500000))⟩,
    ⟨89, true, ((mkRat (34303) 100000))⟩,
    ⟨345, true, ((mkRat (31163) 100000))⟩,
    ⟨348, true, ((mkRat (186147) 500000))⟩,
    ⟨359, true, ((mkRat (106343) 1000000))⟩,
    ⟨26, false, ((mkRat (163893) 200000))⟩,
    ⟨39, false, ((mkRat (64663) 125000))⟩,
    ⟨235, true, ((mkRat (101231) 1000000))⟩,
    ⟨578, true, ((mkRat (185493) 1000000))⟩,
    ⟨678, true, ((mkRat (123831) 1000000))⟩,
    ⟨45, true, ((mkRat (37943) 250000))⟩,
    ⟨345, false, ((mkRat (319879) 500000))⟩,
    ⟨168, true, ((mkRat (94729) 1000000))⟩,
    ⟨256, true, ((mkRat (103113) 1000000))⟩,
    ⟨468, true, ((mkRat (125913) 1000000))⟩,
    ⟨46, true, ((mkRat (8993) 62500))⟩,
    ⟨367, false, ((mkRat (300591) 500000))⟩,
    ⟨689, true, ((mkRat (65193) 500000))⟩,
    ⟨89, false, ((mkRat (647511) 1000000))⟩,
    ⟨16, true, ((mkRat (180763) 1000000))⟩,
    ⟨368, false, ((mkRat (60809) 100000))⟩,
    ⟨679, true, ((mkRat (26087) 250000))⟩,
    ⟨18, true, ((mkRat (92123) 250000))⟩,
    ⟨48, true, ((mkRat (362801) 1000000))⟩,
    ⟨78, true, ((mkRat (371493) 1000000))⟩,
    ⟨367, true, ((mkRat (72587) 250000))⟩,
    ⟨368, true, ((mkRat (158193) 500000))⟩,
    ⟨458, true, ((mkRat (311913) 1000000))⟩,
    ⟨45, true, ((mkRat (30357) 200000))⟩,
    ⟨147, true, ((mkRat (108621) 1000000))⟩,
    ⟨123, true, ((mkRat (12581) 100000))⟩,
    ⟨234, true, ((mkRat (167383) 1000000))⟩,
    ⟨46, true, ((mkRat (14389) 100000))⟩,
    ⟨178, true, ((mkRat (6867) 62500))⟩,
    ⟨489, true, ((mkRat (37287) 200000))⟩,
    ⟨15, true, ((mkRat (144667) 1000000))⟩,
    ⟨35, true, ((mkRat (7409) 50000))⟩,
    ⟨589, true, ((mkRat (19639) 125000))⟩,
    ⟨135, true, ((mkRat (22709) 200000))⟩,
    ⟨356, true, ((mkRat (125631) 1000000))⟩,
    ⟨567, true, ((mkRat (109383) 1000000))⟩,
    ⟨257, true, ((mkRat (170607) 1000000))⟩,
    ⟨479, true, ((mkRat (4293) 25000))⟩,
    ⟨467, true, ((mkRat (3789) 31250))⟩,
    ⟨13, true, ((mkRat (50799) 125000))⟩,
    ⟨36, true, ((mkRat (366811) 1000000))⟩,
    ⟨89, true, ((mkRat (42889) 125000))⟩,
    ⟨345, true, ((mkRat (311631) 1000000))⟩,
    ⟨348, true, ((mkRat (74487) 200000))⟩,
    ⟨359, true, ((mkRat (21269) 200000))⟩,
    ⟨26, false, ((mkRat (819453) 1000000))⟩,
    ⟨39, false, ((mkRat (258611) 500000))⟩,
    ⟨235, true, ((mkRat (101241) 1000000))⟩,
    ⟨578, true, ((mkRat (46391) 250000))⟩,
    ⟨678, true, ((mkRat (61927) 500000))⟩,
    ⟨345, false, ((mkRat (639733) 1000000))⟩,
    ⟨168, true, ((mkRat (94733) 1000000))⟩,
    ⟨256, true, ((mkRat (25779) 250000))⟩,
    ⟨468, true, ((mkRat (12593) 100000))⟩,
    ⟨46, true, ((mkRat (17987) 125000))⟩,
    ⟨367, false, ((mkRat (300589) 500000))⟩,
    ⟨689, true, ((mkRat (26079) 200000))⟩,
    ⟨89, false, ((mkRat (647509) 1000000))⟩,
    ⟨16, true, ((mkRat (180767) 1000000))⟩,
    ⟨679, true, ((mkRat (20871) 200000))⟩,
    ⟨18, true, ((mkRat (737) 2000))⟩,
    ⟨48, true, ((mkRat (181413) 500000))⟩,
    ⟨78, true, ((mkRat (92891) 250000))⟩,
    ⟨367, true, ((mkRat (58071) 200000))⟩,
    ⟨368, true, ((mkRat (63279) 200000))⟩,
    ⟨458, true, ((mkRat (31193) 100000))⟩,
    ⟨45, true, ((mkRat (151789) 1000000))⟩,
    ⟨147, true, ((mkRat (108633) 1000000))⟩,
    ⟨123, true, ((mkRat (31453) 250000))⟩,
    ⟨234, true, ((mkRat (16741) 100000))⟩,
    ⟨46, true, ((mkRat (143897) 1000000))⟩,
    ⟨178, true, ((mkRat (21977) 200000))⟩,
    ⟨489, true, ((mkRat (186479) 1000000))⟩,
    ⟨15, true, ((mkRat (36167) 250000))⟩,
    ⟨589, true, ((mkRat (78569) 500000))⟩,
    ⟨135, true, ((mkRat (113549) 1000000))⟩,
    ⟨567, true, ((mkRat (54697) 500000))⟩,
    ⟨479, true, ((mkRat (85867) 500000))⟩,
    ⟨467, true, ((mkRat (121263) 1000000))⟩,
    ⟨13, true, ((mkRat (406397) 1000000))⟩,
    ⟨89, true, ((mkRat (171569) 500000))⟩,
    ⟨348, true, ((mkRat (372479) 1000000))⟩,
    ⟨359, true, ((mkRat (53173) 500000))⟩,
    ⟨39, false, ((mkRat (129299) 250000))⟩,
    ⟨235, true, ((mkRat (25311) 250000))⟩,
    ⟨578, true, ((mkRat (46397) 250000))⟩,
    ⟨678, true, ((mkRat (61931) 500000))⟩,
    ⟨345, false, ((mkRat (319863) 500000))⟩,
    ⟨168, true, ((mkRat (18947) 200000))⟩,
    ⟨468, true, ((mkRat (25187) 200000))⟩,
    ⟨46, true, ((mkRat (71949) 500000))⟩,
    ⟨367, false, ((mkRat (601177) 1000000))⟩,
    ⟨689, true, ((mkRat (65199) 500000))⟩,
    ⟨16, true, ((mkRat (5649) 31250))⟩,
    ⟨679, true, ((mkRat (104357) 1000000))⟩,
    ⟨18, true, ((mkRat (368503) 1000000))⟩,
    ⟨48, true, ((mkRat (362833) 1000000))⟩,
    ⟨78, true, ((mkRat (92897) 250000))⟩,
    ⟨367, true, ((mkRat (290357) 1000000))⟩,
    ⟨368, true, ((mkRat (158199) 500000))⟩,
    ⟨458, true, ((mkRat (62387) 200000))⟩,
    ⟨45, true, ((mkRat (15179) 100000))⟩,
    ⟨147, true, ((mkRat (54319) 500000))⟩,
    ⟨123, true, ((mkRat (125813) 1000000))⟩,
    ⟨178, true, ((mkRat (109889) 1000000))⟩,
    ⟨489, true, ((mkRat (186493) 1000000))⟩,
    ⟨15, true, ((mkRat (144669) 1000000))⟩,
    ⟨589, true, ((mkRat (157147) 1000000))⟩,
    ⟨135, true, ((mkRat (113551) 1000000))⟩,
    ⟨567, true, ((mkRat (54699) 500000))⟩,
    ⟨245, true, ((mkRat (56651) 500000))⟩,
    ⟨479, true, ((mkRat (85869) 500000))⟩,
    ⟨467, true, ((mkRat (121267) 1000000))⟩,
    ⟨13, true, ((mkRat (254) 625))⟩,
    ⟨24, true, ((mkRat (89523) 250000))⟩,
    ⟨89, true, ((mkRat (343147) 1000000))⟩,
    ⟨348, true, ((mkRat (372493) 1000000))⟩,
    ⟨39, false, ((mkRat (517187) 1000000))⟩,
    ⟨578, true, ((mkRat (46399) 250000))⟩,
    ⟨678, true, ((mkRat (24773) 200000))⟩,
    ⟨345, false, ((mkRat (159931) 250000))⟩,
    ⟨468, true, ((mkRat (125937) 1000000))⟩,
    ⟨46, true, ((mkRat (143899) 1000000))⟩,
    ⟨689, true, ((mkRat (130399) 1000000))⟩,
    ⟨16, true, ((mkRat (180769) 1000000))⟩,
    ⟨679, true, ((mkRat (52179) 500000))⟩,
    ⟨78, true, ((mkRat (92899) 250000))⟩,
    ⟨367, true, ((mkRat (145179) 500000))⟩,
    ⟨368, true, ((mkRat (316399) 1000000))⟩,
    ⟨458, true, ((mkRat (311937) 1000000))⟩,
    ⟨147, true, ((mkRat (108639) 1000000))⟩,
    ⟨178, true, ((mkRat (109891) 1000000))⟩,
    ⟨489, true, ((mkRat (93249) 500000))⟩,
    ⟨589, true, ((mkRat (3143) 20000))⟩,
    ⟨479, true, ((mkRat (8587) 50000))⟩,
    ⟨89, true, ((mkRat (6863) 20000))⟩,
    ⟨347, true, ((mkRat (17887) 50000))⟩,
    ⟨39, false, ((mkRat (8081) 15625))⟩,
    ⟨578, true, ((mkRat (185599) 1000000))⟩,
    ⟨678, true, ((mkRat (61933) 500000))⟩,
    ⟨168, true, ((mkRat (5921) 62500))⟩,
    ⟨18, true, ((mkRat (73701) 200000))⟩,
    ⟨78, true, ((mkRat (371599) 1000000))⟩,
    ⟨189, true, ((mkRat (35719) 125000))⟩,
    ⟨489, true, ((mkRat (373) 2000))⟩,
    ⟨589, true, ((mkRat (157151) 1000000))⟩,
    ⟨567, true, ((mkRat (547) 5000))⟩,
    ⟨67, true, ((mkRat (1477) 5000))⟩,
    ⟨89, true, ((mkRat (343151) 1000000))⟩,
    ⟨157, true, ((mkRat (1477) 5000))⟩,
    ⟨348, true, ((mkRat (149) 400))⟩,
    ⟨358, true, ((mkRat (356497) 1000000))⟩,
    ⟨39, false, ((mkRat (517183) 1000000))⟩,
    ⟨468, true, ((mkRat (62969) 500000))⟩]
theorem bittt_node_rpmpmmpmpmmmppStage0Records_eq : bittt_node_rpmpmmpmpmmmppStage0Records = bittt_node_rpmpmmpmpmmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmmppStage0Area0_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area1_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area2_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area3_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area4_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area5_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area6_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area7_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area8_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area9_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area10_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area11_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area12_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area13_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area14_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area15_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area16_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area17_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area18_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area19_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area20_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area21_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area22_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area23_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area24_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area25_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area26_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area27_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area28_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area29_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area30_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area31_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records (372,7) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Area_checked :
    bittt_node_rpmpmmpmpmmmppStage0.area.check .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 7)] bittt_node_rpmpmmpmpmmmppStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmppStage0Area0_checked, bittt_node_rpmpmmpmpmmmppStage0Area1_checked, bittt_node_rpmpmmpmpmmmppStage0Area2_checked, bittt_node_rpmpmmpmpmmmppStage0Area3_checked, bittt_node_rpmpmmpmpmmmppStage0Area4_checked, bittt_node_rpmpmmpmpmmmppStage0Area5_checked, bittt_node_rpmpmmpmpmmmppStage0Area6_checked, bittt_node_rpmpmmpmpmmmppStage0Area7_checked, bittt_node_rpmpmmpmpmmmppStage0Area8_checked, bittt_node_rpmpmmpmpmmmppStage0Area9_checked, bittt_node_rpmpmmpmpmmmppStage0Area10_checked, bittt_node_rpmpmmpmpmmmppStage0Area11_checked, bittt_node_rpmpmmpmpmmmppStage0Area12_checked, bittt_node_rpmpmmpmpmmmppStage0Area13_checked, bittt_node_rpmpmmpmpmmmppStage0Area14_checked, bittt_node_rpmpmmpmpmmmppStage0Area15_checked, bittt_node_rpmpmmpmpmmmppStage0Area16_checked, bittt_node_rpmpmmpmpmmmppStage0Area17_checked, bittt_node_rpmpmmpmpmmmppStage0Area18_checked, bittt_node_rpmpmmpmpmmmppStage0Area19_checked, bittt_node_rpmpmmpmpmmmppStage0Area20_checked, bittt_node_rpmpmmpmpmmmppStage0Area21_checked, bittt_node_rpmpmmpmpmmmppStage0Area22_checked, bittt_node_rpmpmmpmpmmmppStage0Area23_checked, bittt_node_rpmpmmpmpmmmppStage0Area24_checked, bittt_node_rpmpmmpmpmmmppStage0Area25_checked, bittt_node_rpmpmmpmpmmmppStage0Area26_checked, bittt_node_rpmpmmpmpmmmppStage0Area27_checked, bittt_node_rpmpmmpmpmmmppStage0Area28_checked, bittt_node_rpmpmmpmpmmmppStage0Area29_checked, bittt_node_rpmpmmpmpmmmppStage0Area30_checked, bittt_node_rpmpmmpmpmmmppStage0Area31_checked]

theorem bittt_node_rpmpmmpmpmmmppStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors (32,7)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Factors_checked : bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmppStage0Factors0_checked, bittt_node_rpmpmmpmpmmmppStage0Factors1_checked, bittt_node_rpmpmmpmpmmmppStage0Factors2_checked, bittt_node_rpmpmmpmpmmmppStage0Factors3_checked, bittt_node_rpmpmmpmpmmmppStage0Factors4_checked]

def bittt_node_rpmpmmpmpmmmppStage0CutData1 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (89523) 250000), 1), ((mkRat (93) 1000), (mkRat (588) 3125)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (599747) 1000000)), ((mkRat (11441) 62500), (mkRat (644351) 1000000)), ((mkRat (217793) 1000000), (mkRat (611611) 1000000)), ((mkRat (198921) 500000), (mkRat (225621) 250000)), ((mkRat (739311) 1000000), 1), ((mkRat (487421) 1000000), (mkRat (11027) 12500)), ((mkRat (501789) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (728967) 1000000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0CutData1 = some bittt_node_rpmpmmpmpmmmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData2 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (89523) 250000), 1), ((mkRat (93) 1000), (mkRat (588) 3125)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (599747) 1000000)), ((mkRat (11441) 62500), (mkRat (644351) 1000000)), ((mkRat (217793) 1000000), (mkRat (611611) 1000000)), ((mkRat (198921) 500000), (mkRat (225621) 250000)), ((mkRat (841663) 1000000), 1), ((mkRat (787) 1000), (mkRat (11027) 12500)), ((mkRat (64559) 100000), (mkRat (441077) 500000)), ((mkRat (34313) 40000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (728967) 1000000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox1 bittt_node_rpmpmmpmpmmmppStage0CutData2 = some bittt_node_rpmpmmpmpmmmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData3 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (893973) 1000000)), ((mkRat (5676) 15625), 1), ((mkRat (93) 1000), (mkRat (588) 3125)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (599747) 1000000)), ((mkRat (11441) 62500), (mkRat (635723) 1000000)), ((mkRat (217793) 1000000), (mkRat (611611) 1000000)), ((mkRat (198921) 500000), (mkRat (225621) 250000)), ((mkRat (841663) 1000000), 1), ((mkRat (787) 1000), (mkRat (11027) 12500)), ((mkRat (64559) 100000), (mkRat (441077) 500000)), ((mkRat (899701) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (728967) 1000000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox2 bittt_node_rpmpmmpmpmmmppStage0CutData3 = some bittt_node_rpmpmmpmpmmmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData4 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (893973) 1000000)), ((mkRat (5676) 15625), (mkRat (921881) 1000000)), ((mkRat (93) 1000), (mkRat (588) 3125)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (599747) 1000000)), ((mkRat (11441) 62500), (mkRat (7559) 12500)), ((mkRat (217793) 1000000), (mkRat (611611) 1000000)), ((mkRat (198921) 500000), (mkRat (420207) 500000)), ((mkRat (841663) 1000000), 1), ((mkRat (787) 1000), (mkRat (11027) 12500)), ((mkRat (64559) 100000), (mkRat (441077) 500000)), ((mkRat (899701) 1000000), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (355903) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox3 bittt_node_rpmpmmpmpmmmppStage0CutData4 = some bittt_node_rpmpmmpmpmmmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData5 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (893973) 1000000)), ((mkRat (5676) 15625), (mkRat (921881) 1000000)), ((mkRat (93) 1000), (mkRat (588) 3125)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (246957) 1000000), (mkRat (599747) 1000000)), ((mkRat (59619) 250000), (mkRat (7559) 12500)), ((mkRat (224781) 1000000), (mkRat (611611) 1000000)), ((mkRat (419421) 1000000), (mkRat (399159) 500000)), ((mkRat (841663) 1000000), 1), ((mkRat (787) 1000), (mkRat (11027) 12500)), ((mkRat (64559) 100000), (mkRat (441077) 500000)), ((mkRat (899701) 1000000), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (355903) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox4 bittt_node_rpmpmmpmpmmmppStage0CutData5 = some bittt_node_rpmpmmpmpmmmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData6 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (893973) 1000000)), ((mkRat (5676) 15625), (mkRat (921881) 1000000)), ((mkRat (93) 1000), (mkRat (588) 3125)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (246957) 1000000), (mkRat (289553) 500000)), ((mkRat (59619) 250000), (mkRat (7559) 12500)), ((mkRat (224781) 1000000), (mkRat (152187) 250000)), ((mkRat (419421) 1000000), (mkRat (399159) 500000)), ((mkRat (841663) 1000000), 1), ((mkRat (787) 1000), (mkRat (11027) 12500)), ((mkRat (64559) 100000), (mkRat (441077) 500000)), ((mkRat (899701) 1000000), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (337237) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox5 bittt_node_rpmpmmpmpmmmppStage0CutData6 = some bittt_node_rpmpmmpmpmmmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData7 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (893973) 1000000)), ((mkRat (5676) 15625), (mkRat (893973) 1000000)), ((mkRat (93) 1000), (mkRat (588) 3125)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (246957) 1000000), (mkRat (289553) 500000)), ((mkRat (59619) 250000), (mkRat (293551) 500000)), ((mkRat (224781) 1000000), (mkRat (112197) 200000)), ((mkRat (236151) 500000), (mkRat (399159) 500000)), ((mkRat (841663) 1000000), 1), ((mkRat (787) 1000), (mkRat (11027) 12500)), ((mkRat (64559) 100000), (mkRat (441077) 500000)), ((mkRat (899701) 1000000), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (337237) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox6 bittt_node_rpmpmmpmpmmmppStage0CutData7 = some bittt_node_rpmpmmpmpmmmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData8 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (893973) 1000000)), ((mkRat (24713) 50000), (mkRat (893973) 1000000)), ((mkRat (104029) 1000000), (mkRat (588) 3125)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (246957) 1000000), (mkRat (142587) 250000)), ((mkRat (59619) 250000), (mkRat (293551) 500000)), ((mkRat (224781) 1000000), (mkRat (112197) 200000)), ((mkRat (236151) 500000), (mkRat (399159) 500000)), ((mkRat (439839) 500000), 1), ((mkRat (787) 1000), (mkRat (11027) 12500)), ((mkRat (64559) 100000), (mkRat (441077) 500000)), ((mkRat (904847) 1000000), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (337237) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox7 bittt_node_rpmpmmpmpmmmppStage0CutData8 = some bittt_node_rpmpmmpmpmmmppStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData9 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (893973) 1000000)), ((mkRat (24713) 50000), (mkRat (893973) 1000000)), ((mkRat (104029) 1000000), (mkRat (588) 3125)), ((mkRat (104029) 1000000), (mkRat (382727) 1000000)), ((mkRat (246957) 1000000), (mkRat (142587) 250000)), ((mkRat (59619) 250000), (mkRat (293551) 500000)), ((mkRat (224781) 1000000), (mkRat (112197) 200000)), ((mkRat (236151) 500000), (mkRat (399159) 500000)), ((mkRat (439839) 500000), 1), ((mkRat (798029) 1000000), (mkRat (11027) 12500)), ((mkRat (64559) 100000), (mkRat (798477) 1000000)), ((mkRat (904847) 1000000), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (337237) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox8 bittt_node_rpmpmmpmpmmmppStage0CutData9 = some bittt_node_rpmpmmpmpmmmppStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData10 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (893973) 1000000)), ((mkRat (24713) 50000), (mkRat (893973) 1000000)), ((mkRat (104029) 1000000), (mkRat (588) 3125)), ((mkRat (104029) 1000000), (mkRat (67603) 200000)), ((mkRat (246957) 1000000), (mkRat (142587) 250000)), ((mkRat (59619) 250000), (mkRat (293551) 500000)), ((mkRat (224781) 1000000), (mkRat (112197) 200000)), ((mkRat (236151) 500000), (mkRat (399159) 500000)), ((mkRat (439839) 500000), 1), ((mkRat (798029) 1000000), (mkRat (866081) 1000000)), ((mkRat (657659) 1000000), (mkRat (798477) 1000000)), ((mkRat (14673) 15625), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (337237) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox9 bittt_node_rpmpmmpmpmmmppStage0CutData10 = some bittt_node_rpmpmmpmpmmmppStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData11 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (109401) 125000)), ((mkRat (24713) 50000), (mkRat (893973) 1000000)), ((mkRat (104029) 1000000), (mkRat (588) 3125)), ((mkRat (104029) 1000000), (mkRat (67603) 200000)), ((mkRat (246957) 1000000), (mkRat (136031) 250000)), ((mkRat (59619) 250000), (mkRat (105881) 200000)), ((mkRat (224781) 1000000), (mkRat (112197) 200000)), ((mkRat (236151) 500000), (mkRat (399159) 500000)), ((mkRat (439839) 500000), 1), ((mkRat (798029) 1000000), (mkRat (866081) 1000000)), ((mkRat (657659) 1000000), (mkRat (798477) 1000000)), ((mkRat (14673) 15625), 1), ((mkRat (90393) 125000), (mkRat (212001) 250000)), ((mkRat (84749) 250000), (mkRat (337237) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox10 bittt_node_rpmpmmpmpmmmppStage0CutData11 = some bittt_node_rpmpmmpmpmmmppStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData12 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (109401) 125000)), ((mkRat (24713) 50000), (mkRat (893973) 1000000)), ((mkRat (104029) 1000000), (mkRat (588) 3125)), ((mkRat (104029) 1000000), (mkRat (67603) 200000)), ((mkRat (70943) 250000), (mkRat (136031) 250000)), ((mkRat (145039) 500000), (mkRat (105881) 200000)), ((mkRat (52801) 200000), (mkRat (112197) 200000)), ((mkRat (236151) 500000), (mkRat (779799) 1000000)), ((mkRat (439839) 500000), 1), ((mkRat (798029) 1000000), (mkRat (866081) 1000000)), ((mkRat (657659) 1000000), (mkRat (798477) 1000000)), ((mkRat (14673) 15625), 1), ((mkRat (145853) 200000), (mkRat (212001) 250000)), ((mkRat (84749) 250000), (mkRat (337237) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox11 bittt_node_rpmpmmpmpmmmppStage0CutData12 = some bittt_node_rpmpmmpmpmmmppStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData13 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (109401) 125000)), ((mkRat (24713) 50000), (mkRat (109401) 125000)), ((mkRat (104029) 1000000), (mkRat (588) 3125)), ((mkRat (104029) 1000000), (mkRat (67603) 200000)), ((mkRat (70943) 250000), (mkRat (266519) 500000)), ((mkRat (145039) 500000), (mkRat (105881) 200000)), ((mkRat (52801) 200000), (mkRat (539011) 1000000)), ((mkRat (506083) 1000000), (mkRat (779799) 1000000)), ((mkRat (439839) 500000), 1), ((mkRat (798029) 1000000), (mkRat (866081) 1000000)), ((mkRat (657659) 1000000), (mkRat (798477) 1000000)), ((mkRat (14673) 15625), 1), ((mkRat (145853) 200000), (mkRat (212001) 250000)), ((mkRat (84749) 250000), (mkRat (661109) 1000000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox12 bittt_node_rpmpmmpmpmmmppStage0CutData13 = some bittt_node_rpmpmmpmpmmmppStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData14 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (109401) 125000)), ((mkRat (24713) 50000), (mkRat (109401) 125000)), ((mkRat (5313) 50000), (mkRat (588) 3125)), ((mkRat (5313) 50000), (mkRat (67603) 200000)), ((mkRat (70943) 250000), (mkRat (266519) 500000)), ((mkRat (145039) 500000), (mkRat (504821) 1000000)), ((mkRat (52801) 200000), (mkRat (539011) 1000000)), ((mkRat (506083) 1000000), (mkRat (779799) 1000000)), ((mkRat (896429) 1000000), 1), ((mkRat (798029) 1000000), (mkRat (866081) 1000000)), ((mkRat (657659) 1000000), (mkRat (393721) 500000)), ((mkRat (14673) 15625), 1), ((mkRat (145853) 200000), (mkRat (212001) 250000)), ((mkRat (84749) 250000), (mkRat (661109) 1000000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox13 bittt_node_rpmpmmpmpmmmppStage0CutData14 = some bittt_node_rpmpmmpmpmmmppStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData15 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (109401) 125000)), ((mkRat (24713) 50000), (mkRat (109401) 125000)), ((mkRat (5313) 50000), (mkRat (172081) 1000000)), ((mkRat (5313) 50000), (mkRat (321837) 1000000)), ((mkRat (70943) 250000), (mkRat (266519) 500000)), ((mkRat (145039) 500000), (mkRat (504821) 1000000)), ((mkRat (52801) 200000), (mkRat (539011) 1000000)), ((mkRat (506083) 1000000), (mkRat (779799) 1000000)), ((mkRat (896429) 1000000), 1), ((mkRat (40013) 50000), (mkRat (863473) 1000000)), ((mkRat (132031) 200000), (mkRat (393721) 500000)), ((mkRat (14673) 15625), 1), ((mkRat (145853) 200000), (mkRat (212001) 250000)), ((mkRat (84749) 250000), (mkRat (661109) 1000000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox14 bittt_node_rpmpmmpmpmmmppStage0CutData15 = some bittt_node_rpmpmmpmpmmmppStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData16 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (435987) 500000)), ((mkRat (18283) 31250), (mkRat (109401) 125000)), ((mkRat (5313) 50000), (mkRat (172081) 1000000)), ((mkRat (5313) 50000), (mkRat (321837) 1000000)), ((mkRat (70943) 250000), (mkRat (2387) 5000)), ((mkRat (145039) 500000), (mkRat (482991) 1000000)), ((mkRat (52801) 200000), (mkRat (539011) 1000000)), ((mkRat (506083) 1000000), (mkRat (779799) 1000000)), ((mkRat (896429) 1000000), 1), ((mkRat (40013) 50000), (mkRat (863473) 1000000)), ((mkRat (132031) 200000), (mkRat (393721) 500000)), ((mkRat (472753) 500000), 1), ((mkRat (145853) 200000), (mkRat (212001) 250000)), ((mkRat (84749) 250000), (mkRat (661109) 1000000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox15 bittt_node_rpmpmmpmpmmmppStage0CutData16 = some bittt_node_rpmpmmpmpmmmppStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData17 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 80).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox17 : Box := [((mkRat (347) 500), (mkRat (435987) 500000)), ((mkRat (18283) 31250), (mkRat (109401) 125000)), ((mkRat (5313) 50000), (mkRat (172081) 1000000)), ((mkRat (5313) 50000), (mkRat (321837) 1000000)), ((mkRat (304309) 1000000), (mkRat (2387) 5000)), ((mkRat (320091) 1000000), (mkRat (482991) 1000000)), ((mkRat (1827) 6250), (mkRat (539011) 1000000)), ((mkRat (506083) 1000000), (mkRat (779799) 1000000)), ((mkRat (896429) 1000000), 1), ((mkRat (40013) 50000), (mkRat (863473) 1000000)), ((mkRat (132031) 200000), (mkRat (393721) 500000)), ((mkRat (472753) 500000), 1), ((mkRat (145853) 200000), (mkRat (838831) 1000000)), ((mkRat (362313) 1000000), (mkRat (661109) 1000000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut17_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox16 bittt_node_rpmpmmpmpmmmppStage0CutData17 = some bittt_node_rpmpmmpmpmmmppStage0CutBox17 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData18 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 85).take 5
def bittt_node_rpmpmmpmpmmmppStage0CutBox18 : Box := [((mkRat (347) 500), (mkRat (435987) 500000)), ((mkRat (18283) 31250), (mkRat (435987) 500000)), ((mkRat (5313) 50000), (mkRat (172081) 1000000)), ((mkRat (5313) 50000), (mkRat (321837) 1000000)), ((mkRat (304309) 1000000), (mkRat (2387) 5000)), ((mkRat (320091) 1000000), (mkRat (482991) 1000000)), ((mkRat (1827) 6250), (mkRat (539011) 1000000)), ((mkRat (132333) 250000), (mkRat (776489) 1000000)), ((mkRat (896429) 1000000), 1), ((mkRat (40013) 50000), (mkRat (863473) 1000000)), ((mkRat (132031) 200000), (mkRat (393721) 500000)), ((mkRat (472753) 500000), 1), ((mkRat (732499) 1000000), (mkRat (838831) 1000000)), ((mkRat (362313) 1000000), (mkRat (164271) 250000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut18_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox17 bittt_node_rpmpmmpmpmmmppStage0CutData18 = some bittt_node_rpmpmmpmpmmmppStage0CutBox18 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage0CutData19 : List Cut := (bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates.drop 90).take 2
def bittt_node_rpmpmmpmpmmmppStage0CutBox19 : Box := [((mkRat (347) 500), (mkRat (435987) 500000)), ((mkRat (18283) 31250), (mkRat (435987) 500000)), ((mkRat (5313) 50000), (mkRat (172081) 1000000)), ((mkRat (5313) 50000), (mkRat (321837) 1000000)), ((mkRat (304309) 1000000), (mkRat (2387) 5000)), ((mkRat (320091) 1000000), (mkRat (237691) 500000)), ((mkRat (1827) 6250), (mkRat (133827) 250000)), ((mkRat (132333) 250000), (mkRat (776489) 1000000)), ((mkRat (896429) 1000000), 1), ((mkRat (40013) 50000), (mkRat (863473) 1000000)), ((mkRat (132031) 200000), (mkRat (393721) 500000)), ((mkRat (472753) 500000), 1), ((mkRat (732499) 1000000), (mkRat (838831) 1000000)), ((mkRat (362313) 1000000), (mkRat (164271) 250000))]
theorem bittt_node_rpmpmmpmpmmmppStage0Cut19_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0CutBox18 bittt_node_rpmpmmpmpmmmppStage0CutData19 = some bittt_node_rpmpmmpmpmmmppStage0CutBox19 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates = some bittt_node_rpmpmmpmpmmmppStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmmmppStage0CutData1 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData2 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData3 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData4 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData5 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData6 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData7 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData8 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData9 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData10 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData11 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData12 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData13 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData14 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData15 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData16 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData17 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData18 ++ (bittt_node_rpmpmmpmpmmmppStage0CutData19))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpmmmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmmmppStage0CutBox19 = bittt_node_rpmpmmpmpmmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0Input updates = some bittt_node_rpmpmmpmpmmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut16_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut17_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage0Cut18_checked (bittt_node_rpmpmmpmpmmmppStage0Cut19_checked))))))))))))))))))))

theorem bittt_node_rpmpmmpmpmmmppStage0Coordinate_checked :
    bittt_node_rpmpmmpmpmmmppStage0.coordinate.check .bittt bittt_node_rpmpmmpmpmmmppStage0Input bittt_node_rpmpmmpmpmmmppStage0Facts6 bittt_node_rpmpmmpmpmmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmmmppStage0Factors_checked bittt_node_rpmpmmpmpmmmppStage0Cuts_checked

theorem bittt_node_rpmpmmpmpmmmppStage0_checked : bittt_node_rpmpmmpmpmmmppStage0.check .bittt bittt_node_rpmpmmpmpmmmppStage0Input (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmmmppStage0Signs_checked bittt_node_rpmpmmpmpmmmppStage0Area_checked (bittt_node_rpmpmmpmpmmmppStage0Records_eq ▸ bittt_node_rpmpmmpmpmmmppStage0Coordinate_checked)

def bittt_node_rpmpmmpmpmmmppStage1Input : Box := [((mkRat (347) 500), (mkRat (435987) 500000)), ((mkRat (18283) 31250), (mkRat (435987) 500000)), ((mkRat (5313) 50000), (mkRat (172081) 1000000)), ((mkRat (5313) 50000), (mkRat (321837) 1000000)), ((mkRat (304309) 1000000), (mkRat (2387) 5000)), ((mkRat (320091) 1000000), (mkRat (237691) 500000)), ((mkRat (1827) 6250), (mkRat (133827) 250000)), ((mkRat (132333) 250000), (mkRat (776489) 1000000)), ((mkRat (896429) 1000000), 1), ((mkRat (40013) 50000), (mkRat (863473) 1000000)), ((mkRat (132031) 200000), (mkRat (393721) 500000)), ((mkRat (472753) 500000), 1), ((mkRat (732499) 1000000), (mkRat (838831) 1000000)), ((mkRat (362313) 1000000), (mkRat (164271) 250000))]

def bittt_node_rpmpmmpmpmmmppStage1Facts0 : List SFact := (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpmpmmmppStage1SignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmppStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmppStage1Facts1 : List SFact := bittt_node_rpmpmmpmpmmmppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmppStage1Facts0
theorem bittt_node_rpmpmmpmpmmmppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts0 bittt_node_rpmpmmpmpmmmppStage1SignData1 = some bittt_node_rpmpmmpmpmmmppStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1SignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmppStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmppStage1Facts2 : List SFact := bittt_node_rpmpmmpmpmmmppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmppStage1Facts1
theorem bittt_node_rpmpmmpmpmmmppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts1 bittt_node_rpmpmmpmpmmmppStage1SignData2 = some bittt_node_rpmpmmpmpmmmppStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1SignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmppStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmppStage1Facts3 : List SFact := bittt_node_rpmpmmpmpmmmppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmppStage1Facts2
theorem bittt_node_rpmpmmpmpmmmppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts2 bittt_node_rpmpmmpmpmmmppStage1SignData3 = some bittt_node_rpmpmmpmpmmmppStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1SignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmppStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmppStage1Facts4 : List SFact := bittt_node_rpmpmmpmpmmmppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmppStage1Facts3
theorem bittt_node_rpmpmmpmpmmmppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts3 bittt_node_rpmpmmpmpmmmppStage1SignData4 = some bittt_node_rpmpmmpmpmmmppStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1SignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmppStage1.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmppStage1Facts5 : List SFact := bittt_node_rpmpmmpmpmmmppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmppStage1Facts4
theorem bittt_node_rpmpmmpmpmmmppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts4 bittt_node_rpmpmmpmpmmmppStage1SignData5 = some bittt_node_rpmpmmpmpmmmppStage1Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1SignData6 : List SignStep := (bittt_node_rpmpmmpmpmmmppStage1.signs.drop 40).take 1
def bittt_node_rpmpmmpmpmmmppStage1Facts6 : List SFact := bittt_node_rpmpmmpmpmmmppStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmppStage1Facts5
theorem bittt_node_rpmpmmpmpmmmppStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts5 bittt_node_rpmpmmpmpmmmppStage1SignData6 = some bittt_node_rpmpmmpmpmmmppStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts0 bittt_node_rpmpmmpmpmmmppStage1.signs = some bittt_node_rpmpmmpmpmmmppStage1Facts6 := by
  let chunks := bittt_node_rpmpmmpmpmmmppStage1SignData1 ++ (bittt_node_rpmpmmpmpmmmppStage1SignData2 ++ (bittt_node_rpmpmmpmpmmmppStage1SignData3 ++ (bittt_node_rpmpmmpmpmmmppStage1SignData4 ++ (bittt_node_rpmpmmpmpmmmppStage1SignData5 ++ (bittt_node_rpmpmmpmpmmmppStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts0 steps = some bittt_node_rpmpmmpmpmmmppStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmppStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmppStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmppStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmppStage1Signs4_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmppStage1Signs5_checked (bittt_node_rpmpmmpmpmmmppStage1Signs6_checked))))))

theorem bittt_node_rpmpmmpmpmmmppStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Seeds8_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Seeds9_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.area.seeds (72,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Seeds_checked : bittt_node_rpmpmmpmpmmmppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmppStage1Seeds0_checked, bittt_node_rpmpmmpmpmmmppStage1Seeds1_checked, bittt_node_rpmpmmpmpmmmppStage1Seeds2_checked, bittt_node_rpmpmmpmpmmmppStage1Seeds3_checked, bittt_node_rpmpmmpmpmmmppStage1Seeds4_checked, bittt_node_rpmpmmpmpmmmppStage1Seeds5_checked, bittt_node_rpmpmmpmpmmmppStage1Seeds6_checked, bittt_node_rpmpmmpmpmmmppStage1Seeds7_checked, bittt_node_rpmpmmpmpmmmppStage1Seeds8_checked, bittt_node_rpmpmmpmpmmmppStage1Seeds9_checked]

def bittt_node_rpmpmmpmpmmmppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (45814757) 100000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (731557679) 1562500000))⟩,
    ⟨28, true, ((mkRat (8643343099) 15625000000))⟩,
    ⟨34, true, ((mkRat (944617967203) 1000000000000))⟩,
    ⟨37, true, ((mkRat (628179) 1000000))⟩,
    ⟨38, true, ((mkRat (405001096599) 500000000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (169159) 500000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (4537650031) 25000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (37830791521) 62500000000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨158, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (9324177881) 50000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (190084664169) 250000000000))⟩,
    ⟨13, false, ((mkRat (435987) 500000))⟩,
    ⟨17, false, ((mkRat (435987) 500000))⟩,
    ⟨19, false, ((mkRat (365719411197) 500000000000))⟩,
    ⟨24, false, ((mkRat (435987) 500000))⟩,
    ⟨28, false, ((mkRat (435987) 500000))⟩,
    ⟨34, false, ((mkRat (2471772031) 2500000000))⟩,
    ⟨35, false, ((mkRat (22152306283) 50000000000))⟩,
    ⟨37, false, ((mkRat (38410922723) 50000000000))⟩,
    ⟨38, false, ((mkRat (9298519297) 10000000000))⟩,
    ⟨47, false, ((mkRat (2287410931) 2500000000))⟩,
    ⟨48, false, ((mkRat (17174313311) 25000000000))⟩,
    ⟨49, false, ((mkRat (40016581031) 50000000000))⟩,
    ⟨78, false, ((mkRat (4717043597) 10000000000))⟩,
    ⟨137, false, ((mkRat (757213) 1000000))⟩,
    ⟨138, false, ((mkRat (19220279027) 25000000000))⟩,
    ⟨178, false, ((mkRat (2358519297) 10000000000))⟩,
    ⟨345, false, ((mkRat (476754601887) 1000000000000))⟩,
    ⟨348, false, ((mkRat (15219990017) 25000000000))⟩,
    ⟨357, false, ((mkRat (526786269183) 1000000000000))⟩,
    ⟨378, false, ((mkRat (51467010397) 200000000000))⟩,
    ⟨458, false, ((mkRat (231570886219) 500000000000))⟩,
    ⟨459, false, ((mkRat (86033489031) 200000000000))⟩,
    ⟨478, false, ((mkRat (3401482317) 25000000000))⟩,
    ⟨39, false, ((mkRat (139463) 250000))⟩,
    ⟨578, false, ((mkRat (57141) 200000))⟩,
    ⟨356, false, ((mkRat (58151) 200000))⟩,
    ⟨15, true, ((mkRat (113577) 500000))⟩,
    ⟨25, true, ((mkRat (20137) 100000))⟩,
    ⟨35, true, ((mkRat (70887) 250000))⟩,
    ⟨78, true, ((mkRat (301889) 1000000))⟩,
    ⟨45, true, ((mkRat (203529) 1000000))⟩,
    ⟨39, true, ((mkRat (53607) 200000))⟩,
    ⟨139, true, ((mkRat (29727) 200000))⟩,
    ⟨379, true, ((mkRat (10193) 100000))⟩,
    ⟨46, true, ((mkRat (223967) 1000000))⟩,
    ⟨468, true, ((mkRat (59493) 500000))⟩,
    ⟨348, true, ((mkRat (155163) 500000))⟩,
    ⟨489, true, ((mkRat (162209) 1000000))⟩,
    ⟨258, true, ((mkRat (12519) 40000))⟩,
    ⟨135, true, ((mkRat (38653) 250000))⟩,
    ⟨356, true, ((mkRat (32003) 200000))⟩,
    ⟨567, true, ((mkRat (133407) 1000000))⟩,
    ⟨578, true, ((mkRat (40313) 200000))⟩,
    ⟨589, true, ((mkRat (143791) 1000000))⟩,
    ⟨135, true, ((mkRat (79623) 500000))⟩,
    ⟨159, true, ((mkRat (158357) 1000000))⟩,
    ⟨479, true, ((mkRat (169859) 1000000))⟩,
    ⟨689, true, ((mkRat (108391) 1000000))⟩,
    ⟨18, true, ((mkRat (114537) 250000))⟩,
    ⟨28, true, ((mkRat (121469) 200000))⟩,
    ⟨36, false, ((mkRat (335871) 500000))⟩,
    ⟨36, true, ((mkRat (536563) 1000000))⟩,
    ⟨358, false, ((mkRat (69163) 125000))⟩,
    ⟨48, true, ((mkRat (435953) 1000000))⟩,
    ⟨78, true, ((mkRat (77513) 200000))⟩,
    ⟨89, true, ((mkRat (329791) 1000000))⟩,
    ⟨158, true, ((mkRat (149971) 500000))⟩,
    ⟨345, true, ((mkRat (69203) 200000))⟩,
    ⟨347, true, ((mkRat (364789) 1000000))⟩,
    ⟨348, true, ((mkRat (348209) 1000000))⟩,
    ⟨368, true, ((mkRat (294391) 1000000))⟩,
    ⟨458, true, ((mkRat (152493) 500000))⟩,
    ⟨378, true, ((mkRat (49589) 500000))⟩,
    ⟨589, true, ((mkRat (9543) 62500))⟩,
    ⟨489, true, ((mkRat (8837) 50000))⟩,
    ⟨359, true, ((mkRat (129143) 1000000))⟩,
    ⟨235, true, ((mkRat (104253) 1000000))⟩,
    ⟨45, false, ((mkRat (179573) 500000))⟩,
    ⟨358, true, ((mkRat (76667) 200000))⟩,
    ⟨145, true, ((mkRat (19) 160))⟩,
    ⟨45, true, ((mkRat (45483) 200000))⟩,
    ⟨39, false, ((mkRat (507061) 1000000))⟩,
    ⟨189, true, ((mkRat (291963) 1000000))⟩,
    ⟨678, true, ((mkRat (31807) 250000))⟩,
    ⟨25, true, ((mkRat (212051) 1000000))⟩,
    ⟨135, false, ((mkRat (31811) 125000))⟩,
    ⟨345, false, ((mkRat (229137) 500000))⟩,
    ⟨357, false, ((mkRat (103207) 200000))⟩,
    ⟨358, false, ((mkRat (135911) 250000))⟩,
    ⟨457, false, ((mkRat (107169) 200000))⟩,
    ⟨458, false, ((mkRat (88583) 200000))⟩,
    ⟨379, true, ((mkRat (25781) 250000))⟩,
    ⟨46, true, ((mkRat (118923) 500000))⟩,
    ⟨356, false, ((mkRat (136137) 500000))⟩,
    ⟨468, true, ((mkRat (33139) 250000))⟩,
    ⟨49, false, ((mkRat (791581) 1000000))⟩,
    ⟨489, true, ((mkRat (45339) 250000))⟩,
    ⟨689, true, ((mkRat (6893) 50000))⟩,
    ⟨459, false, ((mkRat (37623) 100000))⟩,
    ⟨368, false, ((mkRat (461469) 1000000))⟩,
    ⟨28, true, ((mkRat (309013) 500000))⟩,
    ⟨36, false, ((mkRat (657863) 1000000))⟩,
    ⟨48, true, ((mkRat (231701) 500000))⟩,
    ⟨348, true, ((mkRat (91839) 250000))⟩,
    ⟨368, true, ((mkRat (16193) 50000))⟩,
    ⟨458, true, ((mkRat (79639) 250000))⟩,
    ⟨25, true, ((mkRat (53539) 250000))⟩,
    ⟨45, true, ((mkRat (59013) 250000))⟩,
    ⟨59, true, ((mkRat (94533) 1000000))⟩,
    ⟨89, true, ((mkRat (341069) 1000000))⟩,
    ⟨234, true, ((mkRat (190309) 1000000))⟩,
    ⟨39, true, ((mkRat (271373) 1000000))⟩,
    ⟨139, true, ((mkRat (39651) 250000))⟩,
    ⟨379, true, ((mkRat (10441) 100000))⟩,
    ⟨46, true, ((mkRat (239599) 1000000))⟩,
    ⟨569, true, ((mkRat (3869) 40000))⟩,
    ⟨468, true, ((mkRat (28477) 200000))⟩,
    ⟨378, true, ((mkRat (100673) 1000000))⟩,
    ⟨489, true, ((mkRat (189841) 1000000))⟩,
    ⟨258, true, ((mkRat (315209) 1000000))⟩,
    ⟨135, true, ((mkRat (80501) 500000))⟩,
    ⟨358, true, ((mkRat (201307) 500000))⟩,
    ⟨356, true, ((mkRat (169087) 1000000))⟩,
    ⟨578, true, ((mkRat (54899) 250000))⟩,
    ⟨135, true, ((mkRat (162989) 1000000))⟩,
    ⟨245, true, ((mkRat (180389) 1000000))⟩,
    ⟨589, true, ((mkRat (17489) 100000))⟩,
    ⟨479, true, ((mkRat (45813) 250000))⟩,
    ⟨28, true, ((mkRat (124473) 200000))⟩,
    ⟨36, false, ((mkRat (65611) 100000))⟩,
    ⟨36, true, ((mkRat (109127) 200000))⟩,
    ⟨48, true, ((mkRat (59373) 125000))⟩,
    ⟨48, false, ((mkRat (663459) 1000000))⟩,
    ⟨69, true, ((mkRat (142129) 500000))⟩,
    ⟨78, true, ((mkRat (101399) 250000))⟩,
    ⟨89, true, ((mkRat (362423) 1000000))⟩,
    ⟨158, true, ((mkRat (62669) 200000))⟩,
    ⟨345, true, ((mkRat (355087) 1000000))⟩,
    ⟨347, true, ((mkRat (190331) 500000))⟩,
    ⟨348, true, ((mkRat (375841) 1000000))⟩,
    ⟨458, true, ((mkRat (65677) 200000))⟩,
    ⟨459, true, ((mkRat (11309) 40000))⟩,
    ⟨457, true, ((mkRat (411921) 1000000))⟩,
    ⟨489, true, ((mkRat (103807) 500000))⟩,
    ⟨359, true, ((mkRat (26659) 200000))⟩,
    ⟨145, true, ((mkRat (29841) 250000))⟩,
    ⟨45, true, ((mkRat (239317) 1000000))⟩,
    ⟨39, false, ((mkRat (474429) 1000000))⟩,
    ⟨189, true, ((mkRat (158159) 500000))⟩,
    ⟨59, true, ((mkRat (18973) 200000))⟩,
    ⟨235, true, ((mkRat (104661) 1000000))⟩,
    ⟨678, true, ((mkRat (5189) 40000))⟩,
    ⟨25, true, ((mkRat (53753) 250000))⟩,
    ⟨345, false, ((mkRat (449697) 1000000))⟩,
    ⟨358, false, ((mkRat (10867) 20000))⟩,
    ⟨458, false, ((mkRat (428673) 1000000))⟩,
    ⟨379, true, ((mkRat (104719) 1000000))⟩,
    ⟨46, true, ((mkRat (61211) 250000))⟩,
    ⟨468, true, ((mkRat (72819) 500000))⟩,
    ⟨689, true, ((mkRat (144091) 1000000))⟩,
    ⟨459, false, ((mkRat (36757) 100000))⟩,
    ⟨368, false, ((mkRat (227243) 500000))⟩,
    ⟨468, false, ((mkRat (242673) 1000000))⟩,
    ⟨569, true, ((mkRat (49639) 500000))⟩,
    ⟨24, true, ((mkRat (317359) 500000))⟩,
    ⟨28, true, ((mkRat (623221) 1000000))⟩,
    ⟨47, true, ((mkRat (372119) 500000))⟩,
    ⟨48, true, ((mkRat (241741) 500000))⟩,
    ⟨89, true, ((mkRat (72551) 200000))⟩,
    ⟨348, true, ((mkRat (196807) 500000))⟩,
    ⟨368, true, ((mkRat (330091) 1000000))⟩,
    ⟨458, true, ((mkRat (165819) 500000))⟩,
    ⟨459, true, ((mkRat (142639) 500000))⟩,
    ⟨27, true, ((mkRat (236637) 500000))⟩,
    ⟨25, true, ((mkRat (108091) 500000))⟩,
    ⟨45, true, ((mkRat (121027) 500000))⟩,
    ⟨59, true, ((mkRat (95143) 1000000))⟩,
    ⟨234, true, ((mkRat (203399) 1000000))⟩,
    ⟨39, true, ((mkRat (277399) 1000000))⟩,
    ⟨139, true, ((mkRat (161041) 1000000))⟩,
    ⟨379, true, ((mkRat (52519) 500000))⟩,
    ⟨46, true, ((mkRat (24541) 100000))⟩,
    ⟨468, true, ((mkRat (74993) 500000))⟩,
    ⟨378, true, ((mkRat (115023) 1000000))⟩,
    ⟨258, true, ((mkRat (158319) 500000))⟩,
    ⟨358, true, ((mkRat (85021) 200000))⟩,
    ⟨356, true, ((mkRat (176351) 1000000))⟩,
    ⟨569, true, ((mkRat (103873) 1000000))⟩,
    ⟨578, true, ((mkRat (4477) 20000))⟩,
    ⟨135, true, ((mkRat (33293) 200000))⟩,
    ⟨245, true, ((mkRat (4527) 25000))⟩,
    ⟨479, true, ((mkRat (199651) 1000000))⟩,
    ⟨589, true, ((mkRat (92637) 500000))⟩,
    ⟨28, true, ((mkRat (31291) 50000))⟩,
    ⟨36, false, ((mkRat (650299) 1000000))⟩,
    ⟨36, true, ((mkRat (552899) 1000000))⟩,
    ⟨48, true, ((mkRat (122099) 250000))⟩,
    ⟨47, true, ((mkRat (189483) 250000))⟩,
    ⟨48, false, ((mkRat (161357) 250000))⟩,
    ⟨69, true, ((mkRat (18251) 62500))⟩,
    ⟨78, true, ((mkRat (8197) 20000))⟩,
    ⟨89, true, ((mkRat (373417) 1000000))⟩,
    ⟨158, true, ((mkRat (63423) 200000))⟩,
    ⟨345, true, ((mkRat (362351) 1000000))⟩,
    ⟨348, false, ((mkRat (604159) 1000000))⟩,
    ⟨347, true, ((mkRat (397689) 1000000))⟩,
    ⟨458, true, ((mkRat (167993) 500000))⟩,
    ⟨459, true, ((mkRat (289873) 1000000))⟩,
    ⟨457, true, ((mkRat (13243) 31250))⟩,
    ⟨489, true, ((mkRat (6727) 31250))⟩,
    ⟨359, true, ((mkRat (1349) 10000))⟩,
    ⟨145, true, ((mkRat (299) 2500))⟩,
    ⟨45, true, ((mkRat (243407) 1000000))⟩,
    ⟨39, false, ((mkRat (92687) 200000))⟩,
    ⟨49, false, ((mkRat (787413) 1000000))⟩,
    ⟨189, true, ((mkRat (324523) 1000000))⟩,
    ⟨59, true, ((mkRat (95281) 1000000))⟩,
    ⟨235, true, ((mkRat (53179) 500000))⟩,
    ⟨678, true, ((mkRat (65211) 500000))⟩,
    ⟨25, true, ((mkRat (108347) 500000))⟩,
    ⟨45, true, ((mkRat (122861) 500000))⟩,
    ⟨345, false, ((mkRat (110709) 250000))⟩,
    ⟨358, false, ((mkRat (13513) 25000))⟩,
    ⟨458, false, ((mkRat (52219) 125000))⟩,
    ⟨379, true, ((mkRat (108043) 1000000))⟩,
    ⟨16, true, ((mkRat (247389) 1000000))⟩,
    ⟨46, true, ((mkRat (249983) 1000000))⟩,
    ⟨468, true, ((mkRat (153223) 1000000))⟩,
    ⟨49, false, ((mkRat (97959) 125000))⟩,
    ⟨689, true, ((mkRat (145511) 1000000))⟩,
    ⟨459, false, ((mkRat (360383) 1000000))⟩,
    ⟨368, false, ((mkRat (5579) 12500))⟩,
    ⟨468, false, ((mkRat (28969) 125000))⟩,
    ⟨569, true, ((mkRat (105777) 1000000))⟩,
    ⟨24, true, ((mkRat (80437) 125000))⟩,
    ⟨28, true, ((mkRat (156583) 250000))⟩,
    ⟨47, true, ((mkRat (381249) 500000))⟩,
    ⟨48, true, ((mkRat (248103) 500000))⟩,
    ⟨89, true, ((mkRat (74711) 200000))⟩,
    ⟨348, true, ((mkRat (25079) 62500))⟩,
    ⟨368, true, ((mkRat (331511) 1000000))⟩,
    ⟨458, true, ((mkRat (339223) 1000000))⟩,
    ⟨459, true, ((mkRat (291777) 1000000))⟩,
    ⟨27, true, ((mkRat (480569) 1000000))⟩,
    ⟨25, true, ((mkRat (218233) 1000000))⟩,
    ⟨45, true, ((mkRat (124081) 500000))⟩,
    ⟨59, true, ((mkRat (23941) 250000))⟩,
    ⟨234, true, ((mkRat (6507) 31250))⟩,
    ⟨39, true, ((mkRat (70997) 250000))⟩,
    ⟨139, true, ((mkRat (163987) 1000000))⟩,
    ⟨379, true, ((mkRat (27121) 250000))⟩,
    ⟨46, true, ((mkRat (50099) 200000))⟩,
    ⟨468, true, ((mkRat (155509) 1000000))⟩,
    ⟨45, true, ((mkRat (62091) 250000))⟩,
    ⟨245, true, ((mkRat (182401) 1000000))⟩,
    ⟨378, true, ((mkRat (118409) 1000000))⟩,
    ⟨258, true, ((mkRat (3963) 12500))⟩,
    ⟨358, true, ((mkRat (217997) 500000))⟩,
    ⟨356, true, ((mkRat (7293) 40000))⟩,
    ⟨569, true, ((mkRat (27317) 250000))⟩,
    ⟨578, true, ((mkRat (226279) 1000000))⟩,
    ⟨135, true, ((mkRat (167747) 1000000))⟩,
    ⟨168, true, ((mkRat (117239) 1000000))⟩,
    ⟨479, true, ((mkRat (205871) 1000000))⟩,
    ⟨589, true, ((mkRat (47717) 250000))⟩,
    ⟨28, true, ((mkRat (628273) 1000000))⟩,
    ⟨36, false, ((mkRat (322607) 500000))⟩,
    ⟨38, true, ((mkRat (406271) 500000))⟩,
    ⟨48, true, ((mkRat (124751) 250000))⟩,
    ⟨47, true, ((mkRat (386397) 500000))⟩,
    ⟨48, false, ((mkRat (320587) 500000))⟩,
    ⟨69, true, ((mkRat (18627) 62500))⟩,
    ⟨78, true, ((mkRat (412279) 1000000))⟩,
    ⟨89, true, ((mkRat (23727) 62500))⟩,
    ⟨158, true, ((mkRat (321227) 1000000))⟩,
    ⟨345, true, ((mkRat (14733) 40000))⟩,
    ⟨348, false, ((mkRat (36567) 62500))⟩,
    ⟨347, true, ((mkRat (81471) 200000))⟩,
    ⟨458, true, ((mkRat (341509) 1000000))⟩,
    ⟨459, true, ((mkRat (73817) 250000))⟩,
    ⟨457, true, ((mkRat (26983) 62500))⟩,
    ⟨489, true, ((mkRat (110601) 500000))⟩,
    ⟨359, true, ((mkRat (27347) 200000))⟩,
    ⟨145, true, ((mkRat (119809) 1000000))⟩,
    ⟨39, false, ((mkRat (22861) 50000))⟩,
    ⟨189, true, ((mkRat (164581) 500000))⟩,
    ⟨59, true, ((mkRat (11973) 125000))⟩,
    ⟨235, true, ((mkRat (107083) 1000000))⟩,
    ⟨678, true, ((mkRat (130889) 1000000))⟩,
    ⟨25, true, ((mkRat (27327) 125000))⟩,
    ⟨35, true, ((mkRat (17753) 62500))⟩,
    ⟨45, true, ((mkRat (31343) 125000))⟩,
    ⟨345, false, ((mkRat (219711) 500000))⟩,
    ⟨358, false, ((mkRat (539853) 1000000))⟩,
    ⟨458, false, ((mkRat (16607) 40000))⟩,
    ⟨379, true, ((mkRat (54603) 500000))⟩,
    ⟨16, true, ((mkRat (248589) 1000000))⟩,
    ⟨46, true, ((mkRat (63247) 250000))⟩,
    ⟨468, true, ((mkRat (157201) 1000000))⟩,
    ⟨49, false, ((mkRat (776307) 1000000))⟩,
    ⟨689, true, ((mkRat (18253) 125000))⟩,
    ⟨459, false, ((mkRat (178791) 500000))⟩,
    ⟨368, false, ((mkRat (218447) 500000))⟩,
    ⟨468, false, ((mkRat (9167) 40000))⟩,
    ⟨18, true, ((mkRat (114707) 250000))⟩,
    ⟨24, true, ((mkRat (651761) 1000000))⟩,
    ⟨28, true, ((mkRat (39291) 62500))⟩,
    ⟨36, true, ((mkRat (559373) 1000000))⟩,
    ⟨38, true, ((mkRat (406521) 500000))⟩,
    ⟨47, true, ((mkRat (48467) 62500))⟩,
    ⟨48, true, ((mkRat (503189) 1000000))⟩,
    ⟨89, true, ((mkRat (94913) 250000))⟩,
    ⟨348, true, ((mkRat (203601) 500000))⟩,
    ⟨368, true, ((mkRat (41503) 125000))⟩,
    ⟨458, true, ((mkRat (343201) 1000000))⟩,
    ⟨15, true, ((mkRat (28411) 125000))⟩,
    ⟨27, true, ((mkRat (1522) 3125))⟩,
    ⟨25, true, ((mkRat (219967) 1000000))⟩,
    ⟨35, true, ((mkRat (284147) 1000000))⟩,
    ⟨45, true, ((mkRat (252097) 1000000))⟩,
    ⟨59, true, ((mkRat (24041) 250000))⟩,
    ⟨234, true, ((mkRat (105527) 500000))⟩,
    ⟨39, true, ((mkRat (14607) 50000))⟩,
    ⟨347, true, ((mkRat (102637) 250000))⟩,
    ⟨139, true, ((mkRat (6701) 40000))⟩,
    ⟨46, true, ((mkRat (126637) 500000))⟩,
    ⟨468, true, ((mkRat (4963) 31250))⟩,
    ⟨45, true, ((mkRat (252247) 1000000))⟩,
    ⟨245, true, ((mkRat (185013) 1000000))⟩,
    ⟨378, true, ((mkRat (60171) 500000))⟩,
    ⟨258, true, ((mkRat (318219) 1000000))⟩,
    ⟨358, true, ((mkRat (442983) 1000000))⟩,
    ⟨356, true, ((mkRat (92421) 500000))⟩,
    ⟨569, true, ((mkRat (13923) 125000))⟩,
    ⟨135, true, ((mkRat (168539) 1000000))⟩,
    ⟨168, true, ((mkRat (59159) 500000))⟩,
    ⟨578, true, ((mkRat (115253) 500000))⟩,
    ⟨589, true, ((mkRat (96983) 500000))⟩,
    ⟨18, true, ((mkRat (459907) 1000000))⟩,
    ⟨28, true, ((mkRat (315593) 500000))⟩,
    ⟨36, false, ((mkRat (128487) 200000))⟩,
    ⟨347, true, ((mkRat (207471) 500000))⟩,
    ⟨38, true, ((mkRat (82013) 100000))⟩,
    ⟨48, true, ((mkRat (50509) 100000))⟩,
    ⟨47, true, ((mkRat (781309) 1000000))⟩,
    ⟨48, false, ((mkRat (127749) 200000))⟩,
    ⟨69, true, ((mkRat (75137) 250000))⟩,
    ⟨78, true, ((mkRat (208253) 500000))⟩,
    ⟨89, true, ((mkRat (38313) 100000))⟩,
    ⟨345, true, ((mkRat (185421) 500000))⟩,
    ⟨348, false, ((mkRat (573069) 1000000))⟩,
    ⟨458, true, ((mkRat (21551) 62500))⟩,
    ⟨459, true, ((mkRat (37173) 125000))⟩,
    ⟨457, true, ((mkRat (219631) 500000))⟩,
    ⟨489, true, ((mkRat (7009) 31250))⟩,
    ⟨359, true, ((mkRat (138917) 1000000))⟩,
    ⟨145, true, ((mkRat (4797) 40000))⟩,
    ⟨39, false, ((mkRat (226861) 500000))⟩,
    ⟨189, true, ((mkRat (331949) 1000000))⟩,
    ⟨59, true, ((mkRat (96179) 1000000))⟩,
    ⟨235, true, ((mkRat (53813) 500000))⟩,
    ⟨678, true, ((mkRat (26351) 200000))⟩,
    ⟨15, true, ((mkRat (227501) 1000000))⟩,
    ⟨25, true, ((mkRat (110233) 500000))⟩,
    ⟨35, true, ((mkRat (35693) 125000))⟩,
    ⟨45, true, ((mkRat (253623) 1000000))⟩,
    ⟨345, false, ((mkRat (87351) 200000))⟩,
    ⟨358, false, ((mkRat (33717) 62500))⟩,
    ⟨458, false, ((mkRat (51713) 125000))⟩,
    ⟨379, true, ((mkRat (110173) 1000000))⟩,
    ⟨16, true, ((mkRat (249613) 1000000))⟩,
    ⟨46, true, ((mkRat (127573) 500000))⟩,
    ⟨468, true, ((mkRat (16013) 100000))⟩,
    ⟨49, false, ((mkRat (96433) 125000))⟩,
    ⟨689, true, ((mkRat (146509) 1000000))⟩,
    ⟨459, false, ((mkRat (355527) 1000000))⟩,
    ⟨368, false, ((mkRat (10781) 25000))⟩,
    ⟨468, false, ((mkRat (28463) 125000))⟩,
    ⟨18, true, ((mkRat (460931) 1000000))⟩,
    ⟨24, true, ((mkRat (329551) 500000))⟩,
    ⟨28, true, ((mkRat (126337) 200000))⟩,
    ⟨36, true, ((mkRat (281693) 500000))⟩,
    ⟨38, true, ((mkRat (821527) 1000000))⟩,
    ⟨47, true, ((mkRat (157177) 200000))⟩,
    ⟨48, true, ((mkRat (127069) 250000))⟩,
    ⟨89, true, ((mkRat (76629) 200000))⟩,
    ⟨348, true, ((mkRat (25643) 62500))⟩,
    ⟨368, true, ((mkRat (332509) 1000000))⟩,
    ⟨458, true, ((mkRat (34613) 100000))⟩,
    ⟨15, true, ((mkRat (227703) 1000000))⟩,
    ⟨27, true, ((mkRat (123171) 250000))⟩,
    ⟨25, true, ((mkRat (221677) 1000000))⟩,
    ⟨35, true, ((mkRat (14291) 50000))⟩,
    ⟨45, true, ((mkRat (255153) 1000000))⟩,
    ⟨59, true, ((mkRat (3859) 40000))⟩,
    ⟨234, true, ((mkRat (212681) 1000000))⟩,
    ⟨39, true, ((mkRat (149333) 500000))⟩,
    ⟨139, true, ((mkRat (84861) 500000))⟩,
    ⟨46, true, ((mkRat (15967) 62500))⟩,
    ⟨468, true, ((mkRat (161067) 1000000))⟩,
    ⟨45, true, ((mkRat (255653) 1000000))⟩,
    ⟨245, true, ((mkRat (93119) 500000))⟩,
    ⟨378, true, ((mkRat (123707) 1000000))⟩,
    ⟨358, true, ((mkRat (89631) 200000))⟩,
    ⟨356, true, ((mkRat (187147) 1000000))⟩,
    ⟨569, true, ((mkRat (7039) 62500))⟩,
    ⟨13, true, ((mkRat (697507) 1000000))⟩,
    ⟨135, true, ((mkRat (42269) 250000))⟩,
    ⟨168, true, ((mkRat (119369) 1000000))⟩,
    ⟨258, true, ((mkRat (320943) 1000000))⟩,
    ⟨578, true, ((mkRat (58461) 250000))⟩,
    ⟨589, true, ((mkRat (98421) 500000))⟩,
    ⟨18, true, ((mkRat (230991) 500000))⟩,
    ⟨28, true, ((mkRat (31781) 50000))⟩,
    ⟨36, false, ((mkRat (640237) 1000000))⟩,
    ⟨347, true, ((mkRat (85071) 200000))⟩,
    ⟨38, true, ((mkRat (33079) 40000))⟩,
    ⟨48, true, ((mkRat (509539) 1000000))⟩,
    ⟨47, true, ((mkRat (157997) 200000))⟩,
    ⟨48, false, ((mkRat (317259) 500000))⟩,
    ⟨78, true, ((mkRat (104961) 250000))⟩,
    ⟨89, true, ((mkRat (386317) 1000000))⟩,
    ⟨345, true, ((mkRat (373147) 1000000))⟩,
    ⟨348, false, ((mkRat (70743) 125000))⟩,
    ⟨458, true, ((mkRat (347067) 1000000))⟩,
    ⟨459, true, ((mkRat (4666) 15625))⟩,
    ⟨457, true, ((mkRat (444851) 1000000))⟩,
    ⟨489, true, ((mkRat (226449) 1000000))⟩,
    ⟨359, true, ((mkRat (35131) 250000))⟩,
    ⟨145, true, ((mkRat (60009) 500000))⟩,
    ⟨39, false, ((mkRat (90107) 200000))⟩,
    ⟨689, true, ((mkRat (29489) 200000))⟩,
    ⟨59, true, ((mkRat (3861) 40000))⟩,
    ⟨235, true, ((mkRat (53987) 500000))⟩,
    ⟨15, true, ((mkRat (22791) 100000))⟩,
    ⟨25, true, ((mkRat (222453) 1000000))⟩,
    ⟨35, true, ((mkRat (143447) 500000))⟩,
    ⟨45, true, ((mkRat (25621) 100000))⟩,
    ⟨345, false, ((mkRat (217047) 500000))⟩,
    ⟨358, false, ((mkRat (67351) 125000))⟩,
    ⟨458, false, ((mkRat (51393) 125000))⟩,
    ⟨16, true, ((mkRat (62853) 250000))⟩,
    ⟨46, true, ((mkRat (16079) 62500))⟩,
    ⟨468, true, ((mkRat (32451) 200000))⟩,
    ⟨49, false, ((mkRat (384017) 500000))⟩,
    ⟨459, false, ((mkRat (353183) 1000000))⟩,
    ⟨368, false, ((mkRat (21361) 50000))⟩,
    ⟨468, false, ((mkRat (28143) 125000))⟩,
    ⟨18, true, ((mkRat (463781) 1000000))⟩,
    ⟨24, true, ((mkRat (664901) 1000000))⟩,
    ⟨28, true, ((mkRat (159099) 250000))⟩,
    ⟨36, true, ((mkRat (567041) 1000000))⟩,
    ⟨38, true, ((mkRat (828049) 1000000))⟩,
    ⟨47, true, ((mkRat (794061) 1000000))⟩,
    ⟨48, true, ((mkRat (512519) 1000000))⟩,
    ⟨89, true, ((mkRat (386367) 1000000))⟩,
    ⟨348, true, ((mkRat (412449) 1000000))⟩,
    ⟨368, true, ((mkRat (66689) 200000))⟩,
    ⟨458, true, ((mkRat (69651) 200000))⟩,
    ⟨15, true, ((mkRat (45653) 200000))⟩,
    ⟨27, true, ((mkRat (497137) 1000000))⟩,
    ⟨25, true, ((mkRat (55871) 250000))⟩,
    ⟨35, true, ((mkRat (143553) 500000))⟩,
    ⟨45, true, ((mkRat (257601) 1000000))⟩,
    ⟨59, true, ((mkRat (96723) 1000000))⟩,
    ⟨234, true, ((mkRat (107093) 500000))⟩,
    ⟨39, true, ((mkRat (75923) 250000))⟩,
    ⟨46, true, ((mkRat (128781) 500000))⟩,
    ⟨468, true, ((mkRat (40743) 250000))⟩,
    ⟨45, true, ((mkRat (64541) 250000))⟩,
    ⟨245, true, ((mkRat (187283) 1000000))⟩,
    ⟨378, true, ((mkRat (126363) 1000000))⟩,
    ⟨689, true, ((mkRat (36963) 250000))⟩,
    ⟨358, true, ((mkRat (113061) 250000))⟩,
    ⟨356, true, ((mkRat (189687) 1000000))⟩,
    ⟨569, true, ((mkRat (28507) 250000))⟩,
    ⟨13, true, ((mkRat (350133) 500000))⟩,
    ⟨135, true, ((mkRat (169617) 1000000))⟩,
    ⟨168, true, ((mkRat (60161) 500000))⟩,
    ⟨258, true, ((mkRat (323613) 1000000))⟩,
    ⟨578, true, ((mkRat (118629) 500000))⟩,
    ⟨589, true, ((mkRat (198953) 1000000))⟩,
    ⟨18, true, ((mkRat (232367) 500000))⟩,
    ⟨28, true, ((mkRat (640097) 1000000))⟩,
    ⟨36, false, ((mkRat (638147) 1000000))⟩,
    ⟨347, true, ((mkRat (433531) 1000000))⟩,
    ⟨38, true, ((mkRat (16647) 20000))⟩,
    ⟨37, false, ((mkRat (767343) 1000000))⟩,
    ⟨48, true, ((mkRat (256767) 500000))⟩,
    ⟨47, true, ((mkRat (398659) 500000))⟩,
    ⟨48, false, ((mkRat (31559) 50000))⟩,
    ⟨78, true, ((mkRat (211629) 500000))⟩,
    ⟨89, true, ((mkRat (97169) 250000))⟩,
    ⟨345, true, ((mkRat (375687) 1000000))⟩,
    ⟨348, false, ((mkRat (139841) 250000))⟩,
    ⟨368, true, ((mkRat (83463) 250000))⟩,
    ⟨458, true, ((mkRat (87243) 250000))⟩,
    ⟨459, true, ((mkRat (75007) 250000))⟩,
    ⟨457, true, ((mkRat (45017) 100000))⟩,
    ⟨489, true, ((mkRat (57123) 250000))⟩,
    ⟨359, true, ((mkRat (142401) 1000000))⟩,
    ⟨145, true, ((mkRat (60053) 500000))⟩,
    ⟨39, false, ((mkRat (28011) 62500))⟩,
    ⟨689, true, ((mkRat (2977) 20000))⟩,
    ⟨59, true, ((mkRat (96781) 1000000))⟩,
    ⟨235, true, ((mkRat (10827) 100000))⟩,
    ⟨15, true, ((mkRat (57113) 250000))⟩,
    ⟨25, true, ((mkRat (112107) 500000))⟩,
    ⟨35, true, ((mkRat (143977) 500000))⟩,
    ⟨45, true, ((mkRat (64611) 250000))⟩,
    ⟨345, false, ((mkRat (54007) 125000))⟩,
    ⟨358, false, ((mkRat (107657) 200000))⟩,
    ⟨458, false, ((mkRat (204561) 500000))⟩,
    ⟨16, true, ((mkRat (252869) 1000000))⟩,
    ⟨46, true, ((mkRat (129479) 500000))⟩,
    ⟨468, true, ((mkRat (32779) 200000))⟩,
    ⟨49, false, ((mkRat (191221) 250000))⟩,
    ⟨459, false, ((mkRat (351343) 1000000))⟩,
    ⟨368, false, ((mkRat (52971) 125000))⟩,
    ⟨468, false, ((mkRat (111561) 500000))⟩,
    ⟨18, true, ((mkRat (466191) 1000000))⟩,
    ⟨24, true, ((mkRat (669941) 1000000))⟩,
    ⟨28, true, ((mkRat (640827) 1000000))⟩,
    ⟨36, true, ((mkRat (570641) 1000000))⟩,
    ⟨38, true, ((mkRat (416599) 500000))⟩,
    ⟨47, true, ((mkRat (400807) 500000))⟩,
    ⟨48, true, ((mkRat (515853) 1000000))⟩,
    ⟨89, true, ((mkRat (194367) 500000))⟩,
    ⟨348, true, ((mkRat (103623) 250000))⟩,
    ⟨368, true, ((mkRat (6697) 20000))⟩,
    ⟨458, true, ((mkRat (69979) 200000))⟩,
    ⟨15, true, ((mkRat (11437) 50000))⟩,
    ⟨27, true, ((mkRat (10021) 20000))⟩,
    ⟨25, true, ((mkRat (225129) 1000000))⟩,
    ⟨35, true, ((mkRat (288121) 1000000))⟩,
    ⟨45, true, ((mkRat (64937) 250000))⟩,
    ⟨234, true, ((mkRat (215313) 1000000))⟩,
    ⟨39, true, ((mkRat (154043) 500000))⟩,
    ⟨46, true, ((mkRat (259239) 1000000))⟩,
    ⟨468, true, ((mkRat (82267) 500000))⟩,
    ⟨45, true, ((mkRat (260429) 1000000))⟩,
    ⟨59, true, ((mkRat (97271) 1000000))⟩,
    ⟨245, true, ((mkRat (188389) 1000000))⟩,
    ⟨378, true, ((mkRat (129317) 1000000))⟩,
    ⟨689, true, ((mkRat (18661) 125000))⟩,
    ⟨358, true, ((mkRat (91229) 200000))⟩,
    ⟨356, true, ((mkRat (191823) 1000000))⟩,
    ⟨569, true, ((mkRat (115187) 1000000))⟩,
    ⟨13, true, ((mkRat (703087) 1000000))⟩,
    ⟨135, true, ((mkRat (170039) 1000000))⟩,
    ⟨168, true, ((mkRat (30289) 250000))⟩,
    ⟨258, true, ((mkRat (40741) 125000))⟩,
    ⟨578, true, ((mkRat (48119) 200000))⟩,
    ⟨567, true, ((mkRat (163077) 1000000))⟩,
    ⟨589, true, ((mkRat (201111) 1000000))⟩,
    ⟨18, true, ((mkRat (93447) 200000))⟩,
    ⟨28, true, ((mkRat (644057) 1000000))⟩,
    ⟨36, false, ((mkRat (63647) 100000))⟩,
    ⟨347, true, ((mkRat (110271) 250000))⟩,
    ⟨38, true, ((mkRat (418633) 500000))⟩,
    ⟨37, false, ((mkRat (763929) 1000000))⟩,
    ⟨48, false, ((mkRat (313883) 500000))⟩,
    ⟨67, true, ((mkRat (349077) 1000000))⟩,
    ⟨78, true, ((mkRat (85319) 200000))⟩,
    ⟨89, true, ((mkRat (195691) 500000))⟩,
    ⟨345, true, ((mkRat (377823) 1000000))⟩,
    ⟨348, false, ((mkRat (55389) 100000))⟩,
    ⟨368, true, ((mkRat (41911) 125000))⟩,
    ⟨458, true, ((mkRat (175267) 500000))⟩,
    ⟨459, true, ((mkRat (301187) 1000000))⟩,
    ⟨457, true, ((mkRat (455069) 1000000))⟩,
    ⟨489, true, ((mkRat (46029) 200000))⟩,
    ⟨359, true, ((mkRat (2263) 15625))⟩,
    ⟨145, true, ((mkRat (60089) 500000))⟩,
    ⟨39, false, ((mkRat (44547) 100000))⟩,
    ⟨689, true, ((mkRat (75213) 500000))⟩,
    ⟨235, true, ((mkRat (54277) 500000))⟩,
    ⟨15, true, ((mkRat (114473) 500000))⟩,
    ⟨25, true, ((mkRat (112883) 500000))⟩,
    ⟨35, true, ((mkRat (288923) 1000000))⟩,
    ⟨345, false, ((mkRat (107541) 250000))⟩,
    ⟨358, false, ((mkRat (268851) 500000))⟩,
    ⟨458, false, ((mkRat (203527) 500000))⟩,
    ⟨16, true, ((mkRat (254289) 1000000))⟩,
    ⟨46, true, ((mkRat (260527) 1000000))⟩,
    ⟨468, true, ((mkRat (41349) 250000))⟩,
    ⟨49, false, ((mkRat (381049) 500000))⟩,
    ⟨459, false, ((mkRat (349539) 1000000))⟩,
    ⟨368, false, ((mkRat (84153) 200000))⟩,
    ⟨468, false, ((mkRat (110527) 500000))⟩,
    ⟨17, true, ((mkRat (348183) 500000))⟩,
    ⟨18, true, ((mkRat (93689) 200000))⟩,
    ⟨24, true, ((mkRat (84323) 125000))⟩,
    ⟨28, true, ((mkRat (322347) 500000))⟩,
    ⟨36, true, ((mkRat (286873) 500000))⟩,
    ⟨38, true, ((mkRat (209517) 250000))⟩,
    ⟨47, true, ((mkRat (404249) 500000))⟩,
    ⟨48, true, ((mkRat (518923) 1000000))⟩,
    ⟨348, true, ((mkRat (83229) 200000))⟩,
    ⟨368, true, ((mkRat (168213) 500000))⟩,
    ⟨458, true, ((mkRat (87849) 250000))⟩,
    ⟨15, true, ((mkRat (229651) 1000000))⟩,
    ⟨27, true, ((mkRat (504647) 1000000))⟩,
    ⟨25, true, ((mkRat (226601) 1000000))⟩,
    ⟨35, true, ((mkRat (289081) 1000000))⟩,
    ⟨45, true, ((mkRat (26171) 100000))⟩,
    ⟨234, true, ((mkRat (216621) 1000000))⟩,
    ⟨39, true, ((mkRat (312047) 1000000))⟩,
    ⟨46, true, ((mkRat (65201) 250000))⟩,
    ⟨468, true, ((mkRat (165939) 1000000))⟩,
    ⟨45, true, ((mkRat (16407) 62500))⟩,
    ⟨59, true, ((mkRat (48917) 500000))⟩,
    ⟨245, true, ((mkRat (94667) 500000))⟩,
    ⟨378, true, ((mkRat (132897) 1000000))⟩,
    ⟨689, true, ((mkRat (30181) 200000))⟩,
    ⟨358, true, ((mkRat (45971) 100000))⟩,
    ⟨356, true, ((mkRat (12119) 62500))⟩,
    ⟨569, true, ((mkRat (116377) 1000000))⟩,
    ⟨13, true, ((mkRat (705699) 1000000))⟩,
    ⟨135, true, ((mkRat (21327) 125000))⟩,
    ⟨168, true, ((mkRat (3811) 31250))⟩,
    ⟨258, true, ((mkRat (82013) 250000))⟩,
    ⟨578, true, ((mkRat (4873) 20000))⟩,
    ⟨567, true, ((mkRat (82539) 500000))⟩,
    ⟨589, true, ((mkRat (40623) 200000))⟩,
    ⟨18, true, ((mkRat (469847) 1000000))⟩,
    ⟨28, true, ((mkRat (647653) 1000000))⟩,
    ⟨36, false, ((mkRat (126981) 200000))⟩,
    ⟨347, true, ((mkRat (13999) 31250))⟩,
    ⟨38, true, ((mkRat (841791) 1000000))⟩,
    ⟨37, false, ((mkRat (47537) 62500))⟩,
    ⟨48, false, ((mkRat (624429) 1000000))⟩,
    ⟨67, true, ((mkRat (175539) 500000))⟩,
    ⟨78, true, ((mkRat (8593) 20000))⟩,
    ⟨89, true, ((mkRat (393949) 1000000))⟩,
    ⟨345, true, ((mkRat (5936) 15625))⟩,
    ⟨348, false, ((mkRat (548819) 1000000))⟩,
    ⟨368, true, ((mkRat (67381) 200000))⟩,
    ⟨458, true, ((mkRat (351939) 1000000))⟩,
    ⟨459, true, ((mkRat (302377) 1000000))⟩,
    ⟨457, true, ((mkRat (459529) 1000000))⟩,
    ⟨489, true, ((mkRat (28961) 125000))⟩,
    ⟨359, true, ((mkRat (147093) 1000000))⟩,
    ⟨145, true, ((mkRat (24049) 200000))⟩,
    ⟨689, true, ((mkRat (152037) 1000000))⟩,
    ⟨235, true, ((mkRat (108869) 1000000))⟩,
    ⟨15, true, ((mkRat (229927) 1000000))⟩,
    ⟨25, true, ((mkRat (14199) 62500))⟩,
    ⟨35, true, ((mkRat (57963) 200000))⟩,
    ⟨345, false, ((mkRat (428481) 1000000))⟩,
    ⟨358, false, ((mkRat (134249) 250000))⟩,
    ⟨458, false, ((mkRat (405033) 1000000))⟩,
    ⟨16, true, ((mkRat (255703) 1000000))⟩,
    ⟨46, true, ((mkRat (131001) 500000))⟩,
    ⟨468, true, ((mkRat (166709) 1000000))⟩,
    ⟨459, false, ((mkRat (86963) 250000))⟩,
    ⟨368, false, ((mkRat (208969) 500000))⟩,
    ⟨17, true, ((mkRat (699781) 1000000))⟩,
    ⟨18, true, ((mkRat (94131) 200000))⟩,
    ⟨24, true, ((mkRat (67903) 100000))⟩,
    ⟨28, true, ((mkRat (162059) 250000))⟩,
    ⟨36, true, ((mkRat (576719) 1000000))⟩,
    ⟨38, true, ((mkRat (33701) 40000))⟩,
    ⟨47, true, ((mkRat (815041) 1000000))⟩,
    ⟨48, true, ((mkRat (521711) 1000000))⟩,
    ⟨348, true, ((mkRat (52211) 125000))⟩,
    ⟨368, true, ((mkRat (338037) 1000000))⟩,
    ⟨458, true, ((mkRat (352709) 1000000))⟩,
    ⟨27, true, ((mkRat (63511) 125000))⟩,
    ⟨25, true, ((mkRat (227977) 1000000))⟩,
    ⟨35, true, ((mkRat (7249) 25000))⟩,
    ⟨45, true, ((mkRat (5271) 20000))⟩,
    ⟨39, true, ((mkRat (315811) 1000000))⟩,
    ⟨46, true, ((mkRat (262227) 1000000))⟩,
    ⟨468, true, ((mkRat (167211) 1000000))⟩,
    ⟨45, true, ((mkRat (33049) 125000))⟩,
    ⟨59, true, ((mkRat (98367) 1000000))⟩,
    ⟨245, true, ((mkRat (2973) 15625))⟩,
    ⟨378, true, ((mkRat (136231) 1000000))⟩,
    ⟨689, true, ((mkRat (152517) 1000000))⟩,
    ⟨358, true, ((mkRat (463007) 1000000))⟩,
    ⟨356, true, ((mkRat (97957) 500000))⟩,
    ⟨569, true, ((mkRat (117559) 1000000))⟩,
    ⟨13, true, ((mkRat (141677) 200000))⟩,
    ⟨258, true, ((mkRat (330067) 1000000))⟩,
    ⟨578, true, ((mkRat (49303) 200000))⟩,
    ⟨567, true, ((mkRat (166977) 1000000))⟩,
    ⟨589, true, ((mkRat (205017) 1000000))⟩,
    ⟨18, true, ((mkRat (472533) 1000000))⟩,
    ⟨24, true, ((mkRat (682641) 1000000))⟩,
    ⟨28, true, ((mkRat (162761) 250000))⟩,
    ⟨347, true, ((mkRat (454511) 1000000))⟩,
    ⟨36, true, ((mkRat (289437) 500000))⟩,
    ⟨38, true, ((mkRat (845967) 1000000))⟩,
    ⟨47, true, ((mkRat (816921) 1000000))⟩,
    ⟨48, true, ((mkRat (261219) 500000))⟩,
    ⟨48, false, ((mkRat (310687) 500000))⟩,
    ⟨67, true, ((mkRat (352977) 1000000))⟩,
    ⟨78, true, ((mkRat (86503) 200000))⟩,
    ⟨89, true, ((mkRat (12387) 31250))⟩,
    ⟨345, true, ((mkRat (190957) 500000))⟩,
    ⟨368, true, ((mkRat (338517) 1000000))⟩,
    ⟨458, true, ((mkRat (353211) 1000000))⟩,
    ⟨489, true, ((mkRat (58277) 250000))⟩,
    ⟨35, false, ((mkRat (342403) 1000000))⟩,
    ⟨39, false, ((mkRat (110117) 250000))⟩,
    ⟨689, true, ((mkRat (76803) 500000))⟩,
    ⟨15, true, ((mkRat (23113) 100000))⟩,
    ⟨35, true, ((mkRat (145319) 500000))⟩,
    ⟨345, false, ((mkRat (213443) 500000))⟩,
    ⟨458, false, ((mkRat (403183) 1000000))⟩,
    ⟨16, true, ((mkRat (128579) 500000))⟩,
    ⟨36, false, ((mkRat (63251) 100000))⟩,
    ⟨46, true, ((mkRat (26339) 100000))⟩,
    ⟨356, false, ((mkRat (120443) 500000))⟩,
    ⟨468, true, ((mkRat (33589) 200000))⟩,
    ⟨39, true, ((mkRat (317057) 1000000))⟩,
    ⟨468, false, ((mkRat (217183) 1000000))⟩]
theorem bittt_node_rpmpmmpmpmmmppStage1Records_eq : bittt_node_rpmpmmpmpmmmppStage1Records = bittt_node_rpmpmmpmpmmmppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmmppStage1Area0_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area1_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area2_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area3_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area4_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area5_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area6_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area7_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area8_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area9_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area10_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area11_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area12_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area13_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area14_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area15_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area16_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area17_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area18_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area19_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area20_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area21_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area22_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area23_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area24_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area25_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area26_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area27_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area28_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area29_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area30_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area31_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area32_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area33_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area34_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area35_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area36_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area37_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area38_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area39_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area40_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area41_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area42_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area43_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area44_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area45_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area46_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area47_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area48_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area49_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (588,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area50_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (600,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area51_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (612,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area52_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (624,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area53_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (636,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area54_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (648,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area55_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (660,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area56_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (672,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area57_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records (684,1) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Area_checked :
    bittt_node_rpmpmmpmpmmmppStage1.area.check .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmmppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 12), (672, 12), (684, 1)] bittt_node_rpmpmmpmpmmmppStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmmmppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmppStage1Area0_checked, bittt_node_rpmpmmpmpmmmppStage1Area1_checked, bittt_node_rpmpmmpmpmmmppStage1Area2_checked, bittt_node_rpmpmmpmpmmmppStage1Area3_checked, bittt_node_rpmpmmpmpmmmppStage1Area4_checked, bittt_node_rpmpmmpmpmmmppStage1Area5_checked, bittt_node_rpmpmmpmpmmmppStage1Area6_checked, bittt_node_rpmpmmpmpmmmppStage1Area7_checked, bittt_node_rpmpmmpmpmmmppStage1Area8_checked, bittt_node_rpmpmmpmpmmmppStage1Area9_checked, bittt_node_rpmpmmpmpmmmppStage1Area10_checked, bittt_node_rpmpmmpmpmmmppStage1Area11_checked, bittt_node_rpmpmmpmpmmmppStage1Area12_checked, bittt_node_rpmpmmpmpmmmppStage1Area13_checked, bittt_node_rpmpmmpmpmmmppStage1Area14_checked, bittt_node_rpmpmmpmpmmmppStage1Area15_checked, bittt_node_rpmpmmpmpmmmppStage1Area16_checked, bittt_node_rpmpmmpmpmmmppStage1Area17_checked, bittt_node_rpmpmmpmpmmmppStage1Area18_checked, bittt_node_rpmpmmpmpmmmppStage1Area19_checked, bittt_node_rpmpmmpmpmmmppStage1Area20_checked, bittt_node_rpmpmmpmpmmmppStage1Area21_checked, bittt_node_rpmpmmpmpmmmppStage1Area22_checked, bittt_node_rpmpmmpmpmmmppStage1Area23_checked, bittt_node_rpmpmmpmpmmmppStage1Area24_checked, bittt_node_rpmpmmpmpmmmppStage1Area25_checked, bittt_node_rpmpmmpmpmmmppStage1Area26_checked, bittt_node_rpmpmmpmpmmmppStage1Area27_checked, bittt_node_rpmpmmpmpmmmppStage1Area28_checked, bittt_node_rpmpmmpmpmmmppStage1Area29_checked, bittt_node_rpmpmmpmpmmmppStage1Area30_checked, bittt_node_rpmpmmpmpmmmppStage1Area31_checked, bittt_node_rpmpmmpmpmmmppStage1Area32_checked, bittt_node_rpmpmmpmpmmmppStage1Area33_checked, bittt_node_rpmpmmpmpmmmppStage1Area34_checked, bittt_node_rpmpmmpmpmmmppStage1Area35_checked, bittt_node_rpmpmmpmpmmmppStage1Area36_checked, bittt_node_rpmpmmpmpmmmppStage1Area37_checked, bittt_node_rpmpmmpmpmmmppStage1Area38_checked, bittt_node_rpmpmmpmpmmmppStage1Area39_checked, bittt_node_rpmpmmpmpmmmppStage1Area40_checked, bittt_node_rpmpmmpmpmmmppStage1Area41_checked, bittt_node_rpmpmmpmpmmmppStage1Area42_checked, bittt_node_rpmpmmpmpmmmppStage1Area43_checked, bittt_node_rpmpmmpmpmmmppStage1Area44_checked, bittt_node_rpmpmmpmpmmmppStage1Area45_checked, bittt_node_rpmpmmpmpmmmppStage1Area46_checked, bittt_node_rpmpmmpmpmmmppStage1Area47_checked, bittt_node_rpmpmmpmpmmmppStage1Area48_checked, bittt_node_rpmpmmpmpmmmppStage1Area49_checked, bittt_node_rpmpmmpmpmmmppStage1Area50_checked, bittt_node_rpmpmmpmpmmmppStage1Area51_checked, bittt_node_rpmpmmpmpmmmppStage1Area52_checked, bittt_node_rpmpmmpmpmmmppStage1Area53_checked, bittt_node_rpmpmmpmpmmmppStage1Area54_checked, bittt_node_rpmpmmpmpmmmppStage1Area55_checked, bittt_node_rpmpmmpmpmmmppStage1Area56_checked, bittt_node_rpmpmmpmpmmmppStage1Area57_checked]

theorem bittt_node_rpmpmmpmpmmmppStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Factors3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Factors4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Factors5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors (40,1)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Factors_checked : bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmppStage1Factors0_checked, bittt_node_rpmpmmpmpmmmppStage1Factors1_checked, bittt_node_rpmpmmpmpmmmppStage1Factors2_checked, bittt_node_rpmpmmpmpmmmppStage1Factors3_checked, bittt_node_rpmpmmpmpmmmppStage1Factors4_checked, bittt_node_rpmpmmpmpmmmppStage1Factors5_checked]

def bittt_node_rpmpmmpmpmmmppStage1CutData1 : List Cut := (bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmmmppStage1CutBox1 : Box := [((mkRat (141677) 200000), (mkRat (435987) 500000)), ((mkRat (682641) 1000000), (mkRat (435987) 500000)), ((mkRat (53327) 500000), (mkRat (172081) 1000000)), ((mkRat (5313) 50000), (mkRat (321837) 1000000)), ((mkRat (304309) 1000000), (mkRat (2387) 5000)), ((mkRat (320091) 1000000), (mkRat (237691) 500000)), ((mkRat (1827) 6250), (mkRat (133827) 250000)), ((mkRat (132333) 250000), (mkRat (776489) 1000000)), ((mkRat (896429) 1000000), 1), ((mkRat (40013) 50000), (mkRat (863473) 1000000)), ((mkRat (132031) 200000), (mkRat (393721) 500000)), ((mkRat (472753) 500000), 1), ((mkRat (732499) 1000000), (mkRat (838831) 1000000)), ((mkRat (362313) 1000000), (mkRat (164271) 250000))]
theorem bittt_node_rpmpmmpmpmmmppStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1CutData1 = some bittt_node_rpmpmmpmpmmmppStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1CutData2 : List Cut := (bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmmmppStage1CutBox2 : Box := [((mkRat (141677) 200000), (mkRat (435987) 500000)), ((mkRat (682641) 1000000), (mkRat (435987) 500000)), ((mkRat (53327) 500000), (mkRat (172081) 1000000)), ((mkRat (5313) 50000), (mkRat (9151) 40000)), ((mkRat (304309) 1000000), (mkRat (2387) 5000)), ((mkRat (320091) 1000000), (mkRat (237691) 500000)), ((mkRat (1827) 6250), (mkRat (133827) 250000)), ((mkRat (132333) 250000), (mkRat (776489) 1000000)), ((mkRat (96081) 100000), 1), ((mkRat (40013) 50000), (mkRat (107453) 125000)), ((mkRat (132031) 200000), (mkRat (354563) 500000)), ((mkRat (96081) 100000), 1), ((mkRat (732499) 1000000), (mkRat (838831) 1000000)), ((mkRat (362313) 1000000), (mkRat (164271) 250000))]
theorem bittt_node_rpmpmmpmpmmmppStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1CutBox1 bittt_node_rpmpmmpmpmmmppStage1CutData2 = some bittt_node_rpmpmmpmpmmmppStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1CutData3 : List Cut := (bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpmmmppStage1CutBox3 : Box := [((mkRat (141677) 200000), (mkRat (791989) 1000000)), ((mkRat (682641) 1000000), (mkRat (435987) 500000)), ((mkRat (53327) 500000), (mkRat (20703) 125000)), ((mkRat (53327) 500000), (mkRat (194303) 1000000)), ((mkRat (304309) 1000000), (mkRat (2387) 5000)), ((mkRat (320091) 1000000), (mkRat (237691) 500000)), ((mkRat (1827) 6250), (mkRat (133827) 250000)), ((mkRat (132333) 250000), (mkRat (776489) 1000000)), ((mkRat (96081) 100000), 1), ((mkRat (400327) 500000), (mkRat (107453) 125000)), ((mkRat (132031) 200000), (mkRat (354563) 500000)), ((mkRat (96081) 100000), 1), ((mkRat (732499) 1000000), (mkRat (838831) 1000000)), ((mkRat (362313) 1000000), (mkRat (164271) 250000))]
theorem bittt_node_rpmpmmpmpmmmppStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1CutBox2 bittt_node_rpmpmmpmpmmmppStage1CutData3 = some bittt_node_rpmpmmpmpmmmppStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1CutData4 : List Cut := (bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpmmmppStage1CutBox4 : Box := [((mkRat (141677) 200000), (mkRat (791989) 1000000)), ((mkRat (707799) 1000000), (mkRat (435987) 500000)), ((mkRat (53327) 500000), (mkRat (35237) 250000)), ((mkRat (53327) 500000), (mkRat (194303) 1000000)), ((mkRat (304309) 1000000), (mkRat (2387) 5000)), ((mkRat (320091) 1000000), (mkRat (237691) 500000)), ((mkRat (1827) 6250), (mkRat (133827) 250000)), ((mkRat (132333) 250000), (mkRat (776489) 1000000)), ((mkRat (96081) 100000), 1), ((mkRat (400327) 500000), (mkRat (211409) 250000)), ((mkRat (83589) 125000), (mkRat (354563) 500000)), ((mkRat (975681) 1000000), 1), ((mkRat (732499) 1000000), (mkRat (838831) 1000000)), ((mkRat (362313) 1000000), (mkRat (164271) 250000))]
theorem bittt_node_rpmpmmpmpmmmppStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1CutBox3 bittt_node_rpmpmmpmpmmmppStage1CutData4 = some bittt_node_rpmpmmpmpmmmppStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1CutData5 : List Cut := (bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmpmmmppStage1CutBox5 : Box := [((mkRat (141677) 200000), (mkRat (791989) 1000000)), ((mkRat (707799) 1000000), (mkRat (435987) 500000)), ((mkRat (53327) 500000), (mkRat (35237) 250000)), ((mkRat (53327) 500000), (mkRat (189629) 1000000)), ((mkRat (304309) 1000000), (mkRat (402131) 1000000)), ((mkRat (320091) 1000000), (mkRat (20447) 50000)), ((mkRat (1827) 6250), (mkRat (525367) 1000000)), ((mkRat (132333) 250000), (mkRat (388189) 500000)), ((mkRat (96081) 100000), 1), ((mkRat (400327) 500000), (mkRat (211409) 250000)), ((mkRat (83589) 125000), (mkRat (354563) 500000)), ((mkRat (975681) 1000000), 1), ((mkRat (732499) 1000000), (mkRat (838831) 1000000)), ((mkRat (362313) 1000000), (mkRat (164271) 250000))]
theorem bittt_node_rpmpmmpmpmmmppStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1CutBox4 bittt_node_rpmpmmpmpmmmppStage1CutData5 = some bittt_node_rpmpmmpmpmmmppStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1CutData6 : List Cut := (bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmpmmmppStage1CutBox6 : Box := [((mkRat (141677) 200000), (mkRat (791989) 1000000)), ((mkRat (707799) 1000000), (mkRat (435987) 500000)), ((mkRat (53327) 500000), (mkRat (35237) 250000)), ((mkRat (53327) 500000), (mkRat (189629) 1000000)), ((mkRat (304309) 1000000), (mkRat (402131) 1000000)), ((mkRat (320091) 1000000), (mkRat (20447) 50000)), ((mkRat (162349) 500000), (mkRat (525367) 1000000)), ((mkRat (264813) 500000), (mkRat (721241) 1000000)), ((mkRat (96081) 100000), 1), ((mkRat (400327) 500000), (mkRat (211409) 250000)), ((mkRat (83589) 125000), (mkRat (354563) 500000)), ((mkRat (975681) 1000000), 1), ((mkRat (732499) 1000000), (mkRat (838831) 1000000)), ((mkRat (185963) 500000), (mkRat (613081) 1000000))]
theorem bittt_node_rpmpmmpmpmmmppStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1CutBox5 bittt_node_rpmpmmpmpmmmppStage1CutData6 = some bittt_node_rpmpmmpmpmmmppStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1CutData7 : List Cut := (bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmpmmmppStage1CutBox7 : Box := [((mkRat (141677) 200000), (mkRat (791989) 1000000)), ((mkRat (707799) 1000000), (mkRat (435987) 500000)), ((mkRat (53327) 500000), (mkRat (35237) 250000)), ((mkRat (53327) 500000), (mkRat (189629) 1000000)), ((mkRat (304309) 1000000), (mkRat (402131) 1000000)), ((mkRat (320091) 1000000), (mkRat (20447) 50000)), ((mkRat (162349) 500000), (mkRat (224061) 500000)), ((mkRat (275521) 500000), (mkRat (721241) 1000000)), ((mkRat (96081) 100000), 1), ((mkRat (400327) 500000), (mkRat (211409) 250000)), ((mkRat (83589) 125000), (mkRat (354563) 500000)), ((mkRat (975681) 1000000), 1), ((mkRat (732499) 1000000), (mkRat (813533) 1000000)), ((mkRat (185963) 500000), (mkRat (305623) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1CutBox6 bittt_node_rpmpmmpmpmmmppStage1CutData7 = some bittt_node_rpmpmmpmpmmmppStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1CutData8 : List Cut := (bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpmpmmmppStage1CutBox8 : Box := [((mkRat (141677) 200000), (mkRat (791989) 1000000)), ((mkRat (707799) 1000000), (mkRat (435987) 500000)), ((mkRat (53327) 500000), (mkRat (35237) 250000)), ((mkRat (53327) 500000), (mkRat (189629) 1000000)), ((mkRat (318119) 1000000), (mkRat (95573) 250000)), ((mkRat (168323) 500000), (mkRat (399083) 1000000)), ((mkRat (162349) 500000), (mkRat (224061) 500000)), ((mkRat (275521) 500000), (mkRat (721241) 1000000)), ((mkRat (96081) 100000), 1), ((mkRat (400327) 500000), (mkRat (211409) 250000)), ((mkRat (83589) 125000), (mkRat (354563) 500000)), ((mkRat (975681) 1000000), 1), ((mkRat (732499) 1000000), (mkRat (813533) 1000000)), ((mkRat (185963) 500000), (mkRat (305623) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1CutBox7 bittt_node_rpmpmmpmpmmmppStage1CutData8 = some bittt_node_rpmpmmpmpmmmppStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1CutData9 : List Cut := (bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpmpmmmppStage1CutBox9 : Box := [((mkRat (141677) 200000), (mkRat (791989) 1000000)), ((mkRat (707799) 1000000), (mkRat (435987) 500000)), ((mkRat (53327) 500000), (mkRat (35237) 250000)), ((mkRat (53327) 500000), (mkRat (189629) 1000000)), ((mkRat (318119) 1000000), (mkRat (95573) 250000)), ((mkRat (168323) 500000), (mkRat (399083) 1000000)), ((mkRat (162349) 500000), (mkRat (428881) 1000000)), ((mkRat (9586) 15625), (mkRat (4331) 6250)), ((mkRat (96081) 100000), 1), ((mkRat (400327) 500000), (mkRat (211409) 250000)), ((mkRat (83589) 125000), (mkRat (354563) 500000)), ((mkRat (975681) 1000000), 1), ((mkRat (732499) 1000000), (mkRat (813533) 1000000)), ((mkRat (19759) 50000), (mkRat (305623) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1CutBox8 bittt_node_rpmpmmpmpmmmppStage1CutData9 = some bittt_node_rpmpmmpmpmmmppStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1CutData10 : List Cut := (bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpmpmmmppStage1CutBox10 : Box := [((mkRat (141677) 200000), (mkRat (791989) 1000000)), ((mkRat (707799) 1000000), (mkRat (435987) 500000)), ((mkRat (53327) 500000), (mkRat (35237) 250000)), ((mkRat (53327) 500000), (mkRat (189629) 1000000)), ((mkRat (318119) 1000000), (mkRat (95573) 250000)), ((mkRat (168323) 500000), (mkRat (399083) 1000000)), ((mkRat (164411) 500000), (mkRat (53079) 125000)), ((mkRat (616249) 1000000), (mkRat (4331) 6250)), ((mkRat (96081) 100000), 1), ((mkRat (400327) 500000), (mkRat (211409) 250000)), ((mkRat (83589) 125000), (mkRat (354563) 500000)), ((mkRat (975681) 1000000), 1), ((mkRat (736147) 1000000), (mkRat (813533) 1000000)), ((mkRat (19759) 50000), (mkRat (277567) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1CutBox9 bittt_node_rpmpmmpmpmmmppStage1CutData10 = some bittt_node_rpmpmmpmpmmmppStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1CutData11 : List Cut := (bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpmpmmmppStage1CutBox11 : Box := [((mkRat (141677) 200000), (mkRat (791989) 1000000)), ((mkRat (707799) 1000000), (mkRat (791989) 1000000)), ((mkRat (4697) 40000), (mkRat (35237) 250000)), ((mkRat (53327) 500000), (mkRat (189629) 1000000)), ((mkRat (318119) 1000000), (mkRat (5794) 15625)), ((mkRat (168323) 500000), (mkRat (392509) 1000000)), ((mkRat (164411) 500000), (mkRat (53079) 125000)), ((mkRat (616249) 1000000), (mkRat (4331) 6250)), ((mkRat (967921) 1000000), 1), ((mkRat (400327) 500000), (mkRat (211409) 250000)), ((mkRat (83589) 125000), (mkRat (354563) 500000)), ((mkRat (975681) 1000000), 1), ((mkRat (736147) 1000000), (mkRat (813533) 1000000)), ((mkRat (19759) 50000), (mkRat (277567) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1CutBox10 bittt_node_rpmpmmpmpmmmppStage1CutData11 = some bittt_node_rpmpmmpmpmmmppStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1CutData12 : List Cut := (bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpmpmmmppStage1CutBox12 : Box := [((mkRat (141677) 200000), (mkRat (764953) 1000000)), ((mkRat (707799) 1000000), (mkRat (791989) 1000000)), ((mkRat (4697) 40000), (mkRat (35167) 250000)), ((mkRat (4697) 40000), (mkRat (189629) 1000000)), ((mkRat (318119) 1000000), (mkRat (5794) 15625)), ((mkRat (168323) 500000), (mkRat (392509) 1000000)), ((mkRat (164411) 500000), (mkRat (53079) 125000)), ((mkRat (616249) 1000000), (mkRat (4331) 6250)), ((mkRat (967921) 1000000), 1), ((mkRat (32457) 40000), (mkRat (211409) 250000)), ((mkRat (83589) 125000), (mkRat (708777) 1000000)), ((mkRat (975681) 1000000), 1), ((mkRat (736147) 1000000), (mkRat (813533) 1000000)), ((mkRat (19759) 50000), (mkRat (277567) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1CutBox11 bittt_node_rpmpmmpmpmmmppStage1CutData12 = some bittt_node_rpmpmmpmpmmmppStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1CutData13 : List Cut := (bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpmpmmmppStage1CutBox13 : Box := [((mkRat (758899) 1000000), (mkRat (764953) 1000000)), ((mkRat (196323) 250000), (mkRat (791989) 1000000)), ((mkRat (4697) 40000), (mkRat (35167) 250000)), ((mkRat (4697) 40000), (mkRat (189629) 1000000)), ((mkRat (318119) 1000000), (mkRat (5794) 15625)), ((mkRat (168323) 500000), (mkRat (392509) 1000000)), ((mkRat (164411) 500000), (mkRat (53079) 125000)), ((mkRat (616249) 1000000), (mkRat (4331) 6250)), ((mkRat (967921) 1000000), 1), ((mkRat (32457) 40000), (mkRat (421367) 500000)), ((mkRat (6809) 10000), (mkRat (708777) 1000000)), ((mkRat (491763) 500000), 1), ((mkRat (736147) 1000000), (mkRat (813533) 1000000)), ((mkRat (19759) 50000), (mkRat (277567) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage1Cut13_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1CutBox12 bittt_node_rpmpmmpmpmmmppStage1CutData13 = some bittt_node_rpmpmmpmpmmmppStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1CutData14 : List Cut := (bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpmpmmmppStage1CutBox14 : Box := [((mkRat (758899) 1000000), (mkRat (764953) 1000000)), ((mkRat (196323) 250000), (mkRat (791989) 1000000)), ((mkRat (4697) 40000), (mkRat (35167) 250000)), ((mkRat (4697) 40000), (mkRat (35263) 200000)), ((mkRat (318119) 1000000), (mkRat (321869) 1000000)), ((mkRat (168323) 500000), (mkRat (85067) 250000)), ((mkRat (168087) 500000), (mkRat (53079) 125000)), ((mkRat (616249) 1000000), (mkRat (4331) 6250)), ((mkRat (967921) 1000000), 1), ((mkRat (32457) 40000), (mkRat (421367) 500000)), ((mkRat (6809) 10000), (mkRat (708777) 1000000)), ((mkRat (491763) 500000), 1), ((mkRat (736147) 1000000), (mkRat (813533) 1000000)), ((mkRat (81853) 200000), (mkRat (277567) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage1Cut14_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1CutBox13 bittt_node_rpmpmmpmpmmmppStage1CutData14 = some bittt_node_rpmpmmpmpmmmppStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmppStage1CutData15 : List Cut := (bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpmpmmmppStage1CutBox15 : Box := [((mkRat (758899) 1000000), (mkRat (764953) 1000000)), ((mkRat (196323) 250000), (mkRat (791989) 1000000)), ((mkRat (4697) 40000), (mkRat (35167) 250000)), ((mkRat (4697) 40000), (mkRat (35263) 200000)), ((mkRat (318119) 1000000), (mkRat (321869) 1000000)), ((mkRat (168323) 500000), (mkRat (85067) 250000)), ((mkRat (351023) 1000000), (mkRat (386289) 1000000)), ((mkRat (128109) 200000), (mkRat (345639) 500000)), ((mkRat (967921) 1000000), 1), ((mkRat (32457) 40000), (mkRat (421367) 500000)), ((mkRat (6809) 10000), (mkRat (708777) 1000000)), ((mkRat (491763) 500000), 1), ((mkRat (736147) 1000000), (mkRat (800751) 1000000)), ((mkRat (81853) 200000), (mkRat (277567) 500000))]
theorem bittt_node_rpmpmmpmpmmmppStage1Cut15_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1CutBox14 bittt_node_rpmpmmpmpmmmppStage1CutData15 = some bittt_node_rpmpmmpmpmmmppStage1CutBox15 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmppStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates = some bittt_node_rpmpmmpmpmmmppStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmmmppStage1CutData1 ++ (bittt_node_rpmpmmpmpmmmppStage1CutData2 ++ (bittt_node_rpmpmmpmpmmmppStage1CutData3 ++ (bittt_node_rpmpmmpmpmmmppStage1CutData4 ++ (bittt_node_rpmpmmpmpmmmppStage1CutData5 ++ (bittt_node_rpmpmmpmpmmmppStage1CutData6 ++ (bittt_node_rpmpmmpmpmmmppStage1CutData7 ++ (bittt_node_rpmpmmpmpmmmppStage1CutData8 ++ (bittt_node_rpmpmmpmpmmmppStage1CutData9 ++ (bittt_node_rpmpmmpmpmmmppStage1CutData10 ++ (bittt_node_rpmpmmpmpmmmppStage1CutData11 ++ (bittt_node_rpmpmmpmpmmmppStage1CutData12 ++ (bittt_node_rpmpmmpmpmmmppStage1CutData13 ++ (bittt_node_rpmpmmpmpmmmppStage1CutData14 ++ (bittt_node_rpmpmmpmpmmmppStage1CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpmmmppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmmmppStage1CutBox15 = bittt_node_rpmpmmpmpmmmppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1Input updates = some bittt_node_rpmpmmpmpmmmppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmppStage1Cut14_checked (bittt_node_rpmpmmpmpmmmppStage1Cut15_checked))))))))))))))))

theorem bittt_node_rpmpmmpmpmmmppStage1Coordinate_checked :
    bittt_node_rpmpmmpmpmmmppStage1.coordinate.check .bittt bittt_node_rpmpmmpmpmmmppStage1Input bittt_node_rpmpmmpmpmmmppStage1Facts6 bittt_node_rpmpmmpmpmmmppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmmmppStage1Factors_checked bittt_node_rpmpmmpmpmmmppStage1Cuts_checked

theorem bittt_node_rpmpmmpmpmmmppStage1_checked : bittt_node_rpmpmmpmpmmmppStage1.check .bittt bittt_node_rpmpmmpmpmmmppStage1Input (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmmmppStage1Signs_checked bittt_node_rpmpmmpmpmmmppStage1Area_checked (bittt_node_rpmpmmpmpmmmppStage1Records_eq ▸ bittt_node_rpmpmmpmpmmmppStage1Coordinate_checked)

theorem bittt_node_rpmpmmpmpmmmppEnd_checked : bittt_node_rpmpmmpmpmmmppEnd.check .bittt [((mkRat (347) 500), (mkRat (435987) 500000)), ((mkRat (18283) 31250), (mkRat (435987) 500000)), ((mkRat (5313) 50000), (mkRat (172081) 1000000)), ((mkRat (5313) 50000), (mkRat (321837) 1000000)), ((mkRat (304309) 1000000), (mkRat (2387) 5000)), ((mkRat (320091) 1000000), (mkRat (237691) 500000)), ((mkRat (1827) 6250), (mkRat (133827) 250000)), ((mkRat (132333) 250000), (mkRat (776489) 1000000)), ((mkRat (896429) 1000000), 1), ((mkRat (40013) 50000), (mkRat (863473) 1000000)), ((mkRat (132031) 200000), (mkRat (393721) 500000)), ((mkRat (472753) 500000), 1), ((mkRat (732499) 1000000), (mkRat (838831) 1000000)), ((mkRat (362313) 1000000), (mkRat (164271) 250000))] (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rpmpmmpmpmmmppStage1_checked
  decide +kernel

def bittt_node_rpmpmmpmpmmmpp : Branch :=
  .refine bittt_node_rpmpmmpmpmmmppStage0 (.coordinateEnd bittt_node_rpmpmmpmpmmmppEnd)

theorem bittt_node_rpmpmmpmpmmmpp_checked : bittt_node_rpmpmmpmpmmmpp.check .bittt [((mkRat (353477) 1000000), 1), ((mkRat (353477) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (599747) 1000000)), ((mkRat (11441) 62500), (mkRat (644351) 1000000)), ((mkRat (217793) 1000000), (mkRat (611611) 1000000)), ((mkRat (198921) 500000), (mkRat (225621) 250000)), ((mkRat (739311) 1000000), 1), ((mkRat (243617) 500000), (mkRat (11027) 12500)), ((mkRat (501789) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (728967) 1000000))] (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rpmpmmpmpmmmppStage0.check .bittt bittt_node_rpmpmmpmpmmmppStage0Input (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) && (bittt_node_rpmpmmpmpmmmppEnd.check .bittt [((mkRat (347) 500), (mkRat (435987) 500000)), ((mkRat (18283) 31250), (mkRat (435987) 500000)), ((mkRat (5313) 50000), (mkRat (172081) 1000000)), ((mkRat (5313) 50000), (mkRat (321837) 1000000)), ((mkRat (304309) 1000000), (mkRat (2387) 5000)), ((mkRat (320091) 1000000), (mkRat (237691) 500000)), ((mkRat (1827) 6250), (mkRat (133827) 250000)), ((mkRat (132333) 250000), (mkRat (776489) 1000000)), ((mkRat (896429) 1000000), 1), ((mkRat (40013) 50000), (mkRat (863473) 1000000)), ((mkRat (132031) 200000), (mkRat (393721) 500000)), ((mkRat (472753) 500000), 1), ((mkRat (732499) 1000000), (mkRat (838831) 1000000)), ((mkRat (362313) 1000000), (mkRat (164271) 250000))] (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true
  rw [bittt_node_rpmpmmpmpmmmppStage0_checked, bittt_node_rpmpmmpmpmmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
