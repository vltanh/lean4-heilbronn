module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmpppmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-181069656133) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-2112759517) 40000000000)),
    .box (0, 3, 9) true ((mkRat (-288084542533) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-96066460817) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-11671140693) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (7299080679) 125000000000)),
    .box (1, 6, 8) true ((mkRat (133830817) 6250000000)),
    .box (2, 4, 5) true ((mkRat (-313395799) 15625000000)),
    .box (2, 5, 7) false ((mkRat (-170743379747) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-41892457351) 200000000000)),
    .box (2, 5, 9) false ((mkRat (13054780069) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-24250344981) 100000000000)),
    .box (3, 5, 8) false ((mkRat (-64430156251) 200000000000)),
    .box (3, 5, 9) false ((mkRat (12334367001) 200000000000)),
    .box (4, 5, 7) true ((mkRat (-38034717603) 250000000000)),
    .box (4, 5, 9) true ((mkRat (1362405483) 250000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (342811126581) 500000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (915956337801) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (181069656133) 1000000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (718829648139) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (35610534183) 200000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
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
    (.cap (0, 1, 3) false .box, ((mkRat (223193) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (39566069439) 40000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (80301276657) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (157156643421) 200000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (588015175311) 1000000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (26719688487) 31250000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (388477214037) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (346152804189) 500000000000)))], #[⟨.relation (.fan (0, 1, 3) 5), [41, 18, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (130193) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [42, 5, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (715083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [7, 1, 10, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (513149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 12, 8, 9, 44], ⟨areaIndex (0, 3, 5), true, ((mkRat (96741) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 12, 8, 9, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (291941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [10, 12, 9, 15, 44], ⟨areaIndex (0, 5, 7), true, ((mkRat (115157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [17, 52, 18, 4, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (10151) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [17, 6, 19, 4, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (56981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [23, 0, 17, 8, 42], ⟨areaIndex (1, 3, 8), true, ((mkRat (162571) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [56, 52, 25, 4, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (149959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [55, 12, 26, 9, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (22743) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [18, 53, 26, 1, 57, 9, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (44541) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [18, 14, 25, 51, 19, 54, 43], ⟨areaIndex (1, 5, 6), true, ((mkRat (52539) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [55, 14, 25, 10, 56, 54, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (134337) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [18, 35, 26, 22, 60, 24, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (125209) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [52, 40, 12, 31, 8, 37, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (120333) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [61, 2, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (145539) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [42, 52, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (70267) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [59, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (45993) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [63, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (311209) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [64, 16, 40], ⟨areaIndex (0, 7, 8), true, ((mkRat (306333) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [25, 19, 61], ⟨areaIndex (1, 3, 5), true, ((mkRat (145539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 70, 52, 2, 67, 21, 23], ⟨areaIndex (4, 5, 8), true, ((mkRat (202017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 70, 52, 2, 68, 22, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (10259) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [41, 19, 58, 65, 4, 17], ⟨areaIndex (3, 4, 6), true, ((mkRat (62661) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 19, 58, 65, 68, 22, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (11573) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [43, 28, 14, 58, 13, 27, 37], ⟨areaIndex (5, 6, 9), true, ((mkRat (114541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [44, 71, 12, 9, 10, 69], ⟨areaIndex (0, 5, 7), true, ((mkRat (14799) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 5, true⟩, [45, 25, 61, 19, 20, 66], ⟨areaIndex (4, 5, 6), false, ((mkRat (232847) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [66, 62, 25, 73, 4, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (19467) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [66, 62, 25, 73, 30, 33, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (126173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [47, 38, 32, 27, 17, 20, 21], ⟨areaIndex (1, 4, 9), true, ((mkRat (5159) 50000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (26719688487) 31250000000))⟩, ⟨.seed (.cost (1, 3, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (152418661747) 250000000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [26, 45], ⟨areaIndex (1, 3, 8), true, ((mkRat (188889) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [28, 78, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (42717) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [71, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (388017) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [72, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (5471) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [73, 25, 62], ⟨areaIndex (3, 4, 5), true, ((mkRat (352659) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [25, 29, 75], ⟨areaIndex (3, 5, 9), true, ((mkRat (300541) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [34, 74, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (30173) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [82, 1, 10, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (64881) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [17, 78, 19, 4, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (63237) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [89, 52, 25, 4, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (156053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [26, 19, 25, 81, 45], ⟨areaIndex (3, 6, 8), true, ((mkRat (169511) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [70, 14, 25, 88, 19, 76, 43], ⟨areaIndex (1, 5, 6), true, ((mkRat (21507) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [85, 14, 25, 10, 89, 76, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (17483) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [92, 2, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (58707) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [25, 19, 92], ⟨areaIndex (1, 3, 5), true, ((mkRat (58707) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 95, 52, 2, 83, 21, 23], ⟨areaIndex (4, 5, 8), true, ((mkRat (104687) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 95, 52, 2, 84, 80, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (22469) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [41, 19, 90, 94, 4, 17], ⟨areaIndex (3, 4, 6), true, ((mkRat (63269) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 19, 90, 94, 84, 80, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (60783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [43, 28, 14, 90, 13, 86, 37], ⟨areaIndex (5, 6, 9), true, ((mkRat (29259) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [44, 96, 12, 9, 14, 87, 79], ⟨areaIndex (5, 6, 7), true, ((mkRat (12163) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [66, 93, 25, 98, 4, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (156071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [66, 93, 25, 98, 30, 33, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (25299) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [28, 102, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (342071) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [96, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (197687) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [97, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (45719) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [25, 29, 100], ⟨areaIndex (3, 5, 9), true, ((mkRat (75759) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [34, 99, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (153783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [104, 1, 10, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (519079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [17, 102, 19, 4, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (126541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [110, 52, 25, 4, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (19509) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [110, 101, 25, 108, 77], ⟨areaIndex (3, 6, 7), true, ((mkRat (94471) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [95, 14, 25, 109, 19, 76, 43], ⟨areaIndex (1, 5, 6), true, ((mkRat (107823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [113, 2, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (293823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [112, 111, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (343543) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [25, 19, 113], ⟨areaIndex (1, 3, 5), true, ((mkRat (293823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 116, 52, 2, 105, 21, 23], ⟨areaIndex (4, 5, 8), true, ((mkRat (21189) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 116, 52, 2, 106, 80, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (46243) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 19, 111, 114, 106, 80, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (15399) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [43, 112, 14, 111, 12, 26, 36], ⟨areaIndex (5, 6, 8), true, ((mkRat (99377) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [43, 112, 14, 111, 13, 107, 37], ⟨areaIndex (5, 6, 9), true, ((mkRat (4693) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [44, 117, 12, 9, 14, 108, 103], ⟨areaIndex (5, 6, 7), true, ((mkRat (61179) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [117, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (39789) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [118, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (92743) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [25, 29, 121], ⟨areaIndex (3, 5, 9), true, ((mkRat (12133) 40000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [34, 119, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (38649) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [115, 1, 10, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (259609) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [110, 122, 25, 126, 77], ⟨areaIndex (3, 6, 7), true, ((mkRat (47497) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [116, 14, 25, 127, 19, 76, 43], ⟨areaIndex (1, 5, 6), true, ((mkRat (3371) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [129, 2, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (18367) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [128, 111, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (172033) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [25, 19, 129], ⟨areaIndex (1, 3, 5), true, ((mkRat (18367) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 132, 52, 2, 123, 21, 23], ⟨areaIndex (4, 5, 8), true, ((mkRat (42547) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 132, 52, 2, 124, 80, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (37341) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 19, 111, 130, 124, 80, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (24747) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [43, 128, 14, 111, 13, 125, 37], ⟨areaIndex (5, 6, 9), true, ((mkRat (58679) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [44, 133, 12, 9, 14, 126, 103], ⟨areaIndex (5, 6, 7), true, ((mkRat (122551) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [133, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (79747) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [134, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (74541) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [25, 29, 136], ⟨areaIndex (3, 5, 9), true, ((mkRat (151679) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [34, 135, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (61947) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [131, 1, 10, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (519267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [110, 137, 25, 141, 77], ⟨areaIndex (3, 6, 7), true, ((mkRat (47577) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [132, 14, 25, 142, 19, 76, 43], ⟨areaIndex (1, 5, 6), true, ((mkRat (26971) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [144, 2, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (73471) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [143, 111, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (172113) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [25, 19, 144], ⟨areaIndex (1, 3, 5), true, ((mkRat (73471) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 147, 52, 2, 138, 21, 23], ⟨areaIndex (4, 5, 8), true, ((mkRat (213017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 147, 52, 2, 139, 80, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (187279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 19, 111, 145, 139, 80, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (30979) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [43, 143, 14, 111, 13, 140, 37], ⟨areaIndex (5, 6, 9), true, ((mkRat (58681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [44, 148, 12, 9, 14, 141, 103], ⟨areaIndex (5, 6, 7), true, ((mkRat (24523) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [148, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (399017) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [149, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (373279) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [25, 29, 151], ⟨areaIndex (3, 5, 9), true, ((mkRat (151681) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [34, 150, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (77479) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [146, 1, 10, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (259641) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [110, 152, 25, 156, 77], ⟨areaIndex (3, 6, 7), true, ((mkRat (11901) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [147, 14, 25, 157, 19, 76, 43], ⟨areaIndex (1, 5, 6), true, ((mkRat (107887) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [158, 111, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (8607) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [25, 19, 159], ⟨areaIndex (1, 3, 5), true, ((mkRat (293887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 161, 52, 2, 153, 21, 23], ⟨areaIndex (4, 5, 8), true, ((mkRat (213111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 161, 52, 2, 154, 80, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (187469) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [162, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (399111) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [163, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (373469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [160, 1, 10, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (519287) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [161, 14, 25, 166, 19, 76, 43], ⟨areaIndex (1, 5, 6), true, ((mkRat (6743) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [167, 2, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (4592) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [25, 19, 167], ⟨areaIndex (1, 3, 5), true, ((mkRat (4592) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 3, true⟩, [41, 169, 52, 2, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (126471) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 169, 52, 2, 164, 21, 23], ⟨areaIndex (4, 5, 8), true, ((mkRat (213143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 169, 52, 2, 165, 80, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (46883) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 19, 111, 168, 165, 80, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (30999) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [47, 120, 91, 25, 4, 9, 164], ⟨areaIndex (0, 4, 6), true, ((mkRat (170081) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [48, 37, 34, 172, 174, 11, 14], ⟨areaIndex (0, 6, 9), true, ((mkRat (63101) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [29, 111, 175], ⟨areaIndex (0, 3, 9), true, ((mkRat (187637) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [171, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (399143) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [172, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (93383) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [34, 173, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (77499) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 169, 52, 2, 177, 21, 23], ⟨areaIndex (4, 5, 8), true, ((mkRat (213153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 169, 52, 2, 178, 80, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (187553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 19, 111, 168, 178, 80, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (62001) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [44, 180, 12, 9, 14, 179, 103], ⟨areaIndex (5, 6, 7), true, ((mkRat (61323) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [180, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (399153) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [181, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (373553) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [34, 182, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (155001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [110, 183, 25, 186, 77], ⟨areaIndex (3, 6, 7), true, ((mkRat (47617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 169, 52, 2, 184, 21, 23], ⟨areaIndex (4, 5, 8), true, ((mkRat (53289) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 169, 52, 2, 185, 80, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (4689) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [44, 188, 12, 9, 14, 186, 103], ⟨areaIndex (5, 6, 7), true, ((mkRat (122647) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [188, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (99789) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [189, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (9339) 25000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [25, 187, 190], ⟨areaIndex (3, 5, 7), true, ((mkRat (310881) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [24, 2, 192, 169, 176, 20, 42], ⟨areaIndex (1, 5, 9), true, ((mkRat (31003) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [194, 2, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (68203) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [47, 120, 91, 25, 4, 9, 191], ⟨areaIndex (0, 4, 6), true, ((mkRat (42521) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 3) false, [((mkRat (-347) 500), []), (1, [0])]⟩,
    ⟨.endpoint 10 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 191 (0, 4, 8) false, [((mkRat (-99789) 250000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 21 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 193 (3, 5, 7) false, [((mkRat (-310881) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 110 (3, 4, 6) true, [((mkRat (873459) 1000000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 195 (0, 1, 9) false, [((mkRat (-68203) 200000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 34 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 32 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 25 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 9 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 12 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 19 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 170 (0, 3, 5) true, [((mkRat (126471) 250000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 196 (0, 4, 6) false, [((mkRat (-42521) 125000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 192 (0, 4, 9) false, [((mkRat (-9339) 25000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 26 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 155 (3, 5, 9) false, [((mkRat (-151681) 500000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 91 (3, 6, 8) false, [((mkRat (-169511) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 169 (1, 3, 5) false, [((mkRat (-4592) 15625), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (437073) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (104169) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (347) 500))⟩,
    ⟨2, 8, true, ((mkRat (740733) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (493531) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (104169) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (446379) 500000))⟩,
    ⟨6, 9, true, ((mkRat (14251) 31250))⟩,
    ⟨7, 6, false, ((mkRat (412461) 500000))⟩,
    ⟨8, 12, true, ((mkRat (381979) 1000000))⟩,
    ⟨9, 13, false, ((mkRat (429511) 500000))⟩,
    ⟨10, 12, false, ((mkRat (42373) 50000))⟩,
    ⟨11, 7, true, ((mkRat (116741) 500000))⟩,
    ⟨12, 4, true, ((mkRat (23299) 200000))⟩,
    ⟨13, 5, true, ((mkRat (28199) 125000))⟩,
    ⟨14, 7, false, ((mkRat (111701) 200000))⟩,
    ⟨15, 5, false, ((mkRat (550371) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (364489) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (422353) 1000000))⟩,
    ⟨18, 2, false, ((mkRat (212751) 1000000))⟩,
    ⟨18, 4, false, ((mkRat (209057) 1000000))⟩,
    ⟨18, 11, true, ((mkRat (453073) 500000))⟩,
    ⟨19, 13, true, ((mkRat (93699) 200000))⟩,
    ⟨20, 6, false, ((mkRat (793479) 1000000))⟩,
    ⟨21, 5, false, ((mkRat (519653) 1000000))⟩,
    ⟨22, 1, false, ((mkRat (446379) 500000))⟩,
    ⟨23, 3, false, ((mkRat (394971) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (43713) 100000))⟩,
    ⟨2, 8, true, ((mkRat (11586) 15625))⟩,
    ⟨3, 10, true, ((mkRat (123387) 250000))⟩,
    ⟨9, 13, false, ((mkRat (853621) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (105931) 125000))⟩,
    ⟨11, 7, true, ((mkRat (118907) 500000))⟩,
    ⟨14, 7, false, ((mkRat (551903) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (18247) 50000))⟩,
    ⟨20, 6, false, ((mkRat (7929) 10000))⟩,
    ⟨11, 7, true, ((mkRat (237893) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (551597) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (792889) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (519653) 1000000)), ((mkRat (18247) 50000), (mkRat (792889) 1000000)), ((mkRat (237893) 1000000), (mkRat (551597) 1000000)), ((mkRat (11586) 15625), 1), ((mkRat (14251) 31250), (mkRat (880161) 1000000)), ((mkRat (123387) 250000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (422353) 1000000), (mkRat (105931) 125000)), ((mkRat (93699) 200000), (mkRat (853621) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-181114914193) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-69205072361) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-36024948819) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-147075181313) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-85197460009) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (85258389) 50000000000)),
    .box (1, 3, 5) false ((mkRat (-51038700633) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (31726166919) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-4970632607) 62500000000)),
    .box (1, 5, 8) true ((mkRat (-55381280713) 500000000000)),
    .box (1, 5, 9) true ((mkRat (-13246289853) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-36925819271) 250000000000)),
    .box (1, 8, 9) false ((mkRat (50891360201) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-55048817467) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-10792057859) 62500000000)),
    .box (2, 5, 8) false ((mkRat (-109697443057) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-7586313053) 100000000000)),
    .box (3, 4, 5) true ((mkRat (-336347811429) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-393004789781) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (-12498953499) 500000000000)),
    .box (3, 6, 8) false ((mkRat (60502547009) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-188735834797) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-504584587) 12500000000)),
    .box (4, 6, 7) true ((mkRat (17771742991) 200000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (17139820299) 25000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (2010171) 3906250))),
    (.floor (0, 3, 4) true, ((mkRat (915969524779) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (181114914193) 1000000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (718891292591) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (178077649183) 1000000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (87251023709) 250000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (336347811429) 1000000000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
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
    (.cap (0, 1, 3) false .box, ((mkRat (446379) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989148819439) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (101503566469) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (12545613591) 15625000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (392883338663) 500000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (117589716907) 200000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (825145063129) 1000000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (97114964239) 125000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [42, 5, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (357517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 7, 8, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (38699) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 7, 8, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (299579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [9, 11, 8, 14, 45], ⟨areaIndex (0, 5, 7), true, ((mkRat (2879) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [16, 6, 18, 4, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (7123) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [53, 50, 26, 4, 49], ⟨areaIndex (0, 3, 6), true, ((mkRat (5999) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [23, 11, 27, 8, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (37761) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [17, 51, 27, 1, 19, 8, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (91281) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [17, 13, 26, 3, 18, 52, 44], ⟨areaIndex (1, 5, 6), true, ((mkRat (105259) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [23, 13, 26, 9, 53, 52, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (16961) 125000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [17, 35, 27, 22, 56, 25, 47], ⟨areaIndex (4, 5, 9), true, ((mkRat (407) 3125))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [50, 40, 11, 31, 7, 37, 48], ⟨areaIndex (0, 7, 9), true, ((mkRat (30087) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [57, 2, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (291259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [42, 50, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (351327) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [55, 8, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (74961) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [59, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (3953) 12500))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [60, 15, 40], ⟨areaIndex (0, 7, 8), true, ((mkRat (76587) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [26, 18, 57], ⟨areaIndex (1, 3, 5), true, ((mkRat (291259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 66, 50, 2, 63, 21, 24], ⟨areaIndex (4, 5, 8), true, ((mkRat (204313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 66, 50, 2, 64, 22, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (165831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [41, 18, 54, 61, 4, 16], ⟨areaIndex (3, 4, 6), true, ((mkRat (125333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 18, 54, 61, 64, 22, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (23251) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [45, 67, 11, 8, 9, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (29599) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 5, true⟩, [46, 26, 57, 18, 20, 62], ⟨areaIndex (4, 5, 6), false, ((mkRat (58207) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [62, 58, 26, 69, 4, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (155747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [62, 58, 26, 69, 30, 33, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (3943) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [48, 38, 32, 28, 16, 20, 21], ⟨areaIndex (1, 4, 9), true, ((mkRat (6449) 62500))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (825145063129) 1000000000000))⟩, ⟨.seed (.cost (1, 3, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (152407962547) 250000000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [27, 46], ⟨areaIndex (1, 3, 8), true, ((mkRat (188907) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [29, 73, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (341747) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [67, 8, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (390313) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [68, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (351831) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [69, 26, 58], ⟨areaIndex (3, 4, 5), true, ((mkRat (354021) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [34, 70, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (60451) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [77, 1, 9, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (10381) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [16, 73, 18, 4, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (31621) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [83, 50, 26, 4, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (4877) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [27, 18, 26, 76, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (2649) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [66, 13, 26, 82, 18, 71, 44], ⟨areaIndex (1, 5, 6), true, ((mkRat (107569) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [80, 13, 26, 9, 83, 71, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (3501) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [86, 2, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (293569) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [26, 18, 86], ⟨areaIndex (1, 3, 5), true, ((mkRat (293569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 89, 50, 2, 78, 21, 24], ⟨areaIndex (4, 5, 8), true, ((mkRat (105071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 89, 50, 2, 79, 75, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (180319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [41, 18, 84, 88, 4, 16], ⟨areaIndex (3, 4, 6), true, ((mkRat (126547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 18, 84, 88, 79, 75, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (121743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [45, 90, 11, 8, 13, 81, 74], ⟨areaIndex (5, 6, 7), true, ((mkRat (121693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [62, 87, 26, 92, 4, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (156081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [62, 87, 26, 92, 30, 33, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (63249) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [29, 95, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (342081) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [90, 8, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (198071) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [91, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (366319) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [92, 26, 87], ⟨areaIndex (3, 4, 5), true, ((mkRat (359587) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [34, 93, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (307743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [97, 1, 9, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (259541) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [16, 95, 18, 4, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (126551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [103, 50, 26, 4, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (78041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [103, 94, 26, 101, 72], ⟨areaIndex (3, 6, 7), true, ((mkRat (47267) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [89, 13, 26, 102, 18, 71, 44], ⟨areaIndex (1, 5, 6), true, ((mkRat (337) 3125))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [100, 13, 26, 9, 103, 71, 44], ⟨areaIndex (4, 5, 6), true, ((mkRat (70347) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [106, 2, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (3673) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [105, 104, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (5369) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [26, 18, 106], ⟨areaIndex (1, 3, 5), true, ((mkRat (3673) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 110, 50, 2, 98, 21, 24], ⟨areaIndex (4, 5, 8), true, ((mkRat (212151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 110, 50, 2, 99, 75, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (92583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 18, 104, 108, 99, 75, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (30813) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [44, 105, 13, 104, 11, 27, 36], ⟨areaIndex (5, 6, 8), true, ((mkRat (198769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [45, 111, 11, 8, 13, 101, 96], ⟨areaIndex (5, 6, 7), true, ((mkRat (6119) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [62, 107, 26, 103, 30, 33, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (126499) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [111, 8, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (398151) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [112, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (185583) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [34, 113, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (77313) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [109, 1, 9, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (259613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [103, 115, 26, 119, 72], ⟨areaIndex (3, 6, 7), true, ((mkRat (47511) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [110, 13, 26, 120, 18, 71, 44], ⟨areaIndex (1, 5, 6), true, ((mkRat (6743) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [122, 2, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (4592) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [121, 104, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (43013) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [26, 18, 122], ⟨areaIndex (1, 3, 5), true, ((mkRat (4592) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 125, 50, 2, 117, 21, 24], ⟨areaIndex (4, 5, 8), true, ((mkRat (53207) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 125, 50, 2, 118, 75, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (186777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 18, 104, 123, 118, 75, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (123757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [45, 126, 11, 8, 13, 119, 116], ⟨areaIndex (5, 6, 7), true, ((mkRat (122559) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [126, 8, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (99707) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [127, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (372777) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [34, 128, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (309757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [124, 1, 9, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (64909) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [103, 129, 26, 132, 72], ⟨areaIndex (3, 6, 7), true, ((mkRat (95171) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [125, 13, 26, 133, 18, 71, 44], ⟨areaIndex (1, 5, 6), true, ((mkRat (107899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [135, 2, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (293899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [134, 104, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (344253) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [26, 18, 135], ⟨areaIndex (1, 3, 5), true, ((mkRat (293899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 138, 50, 2, 130, 21, 24], ⟨areaIndex (4, 5, 8), true, ((mkRat (42611) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 138, 50, 2, 131, 75, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (18731) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 18, 104, 136, 131, 75, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (4957) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [45, 139, 11, 8, 13, 132, 116], ⟨areaIndex (5, 6, 7), true, ((mkRat (122619) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [139, 8, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (79811) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [140, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (37331) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [34, 141, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (12397) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [137, 1, 9, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (259643) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [103, 142, 26, 145, 72], ⟨areaIndex (3, 6, 7), true, ((mkRat (95221) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [138, 13, 26, 146, 18, 71, 44], ⟨areaIndex (1, 5, 6), true, ((mkRat (53951) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [147, 104, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (344303) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [26, 18, 148], ⟨areaIndex (1, 3, 5), true, ((mkRat (146951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 150, 50, 2, 143, 21, 24], ⟨areaIndex (4, 5, 8), true, ((mkRat (213131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 150, 50, 2, 144, 75, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (187487) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [151, 8, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (399131) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [152, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (373487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [149, 1, 9, 0, 42], ⟨areaIndex (0, 1, 7), true, ((mkRat (519291) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [150, 13, 26, 155, 18, 71, 44], ⟨areaIndex (1, 5, 6), true, ((mkRat (107903) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [156, 2, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (293903) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [26, 18, 156], ⟨areaIndex (1, 3, 5), true, ((mkRat (293903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 158, 50, 2, 153, 21, 24], ⟨areaIndex (4, 5, 8), true, ((mkRat (53289) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 158, 50, 2, 154, 75, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (37509) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [159, 8, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (99789) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [160, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (74709) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 158, 50, 2, 161, 21, 24], ⟨areaIndex (4, 5, 8), true, ((mkRat (53291) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 158, 50, 2, 162, 75, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (46891) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 18, 104, 157, 162, 75, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (24801) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [163, 8, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (99791) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [164, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (93391) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [34, 165, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (62001) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [41, 158, 50, 2, 166, 21, 24], ⟨areaIndex (4, 5, 8), true, ((mkRat (213167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [41, 158, 50, 2, 167, 75, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (187571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 18, 104, 157, 167, 75, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (124007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [45, 169, 11, 8, 13, 168, 116], ⟨areaIndex (5, 6, 7), true, ((mkRat (15331) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [48, 114, 85, 26, 4, 8, 166], ⟨areaIndex (0, 4, 6), true, ((mkRat (340199) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [169, 8, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (399167) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [170, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (373571) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [34, 171, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (310007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [103, 172, 26, 176, 72], ⟨areaIndex (3, 6, 7), true, ((mkRat (47623) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [26, 177, 172], ⟨areaIndex (3, 5, 7), true, ((mkRat (155447) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 174 (0, 4, 8) false, [((mkRat (-399167) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 178 (3, 5, 7) false, [((mkRat (-155447) 500000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 173 (0, 4, 6) false, [((mkRat (-340199) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 175 (0, 4, 9) false, [((mkRat (-373571) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 158 (1, 3, 5) false, [((mkRat (-293903) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 85 (3, 6, 8) false, [((mkRat (-2649) 15625), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 18 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩],
    [⟨0, 10, true, ((mkRat (493559) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (57007) 125000))⟩,
    ⟨2, 6, true, ((mkRat (18249) 50000))⟩,
    ⟨3, 12, true, ((mkRat (422373) 1000000))⟩,
    ⟨4, 5, false, ((mkRat (259819) 500000))⟩,
    ⟨5, 6, false, ((mkRat (792861) 1000000))⟩,
    ⟨6, 7, false, ((mkRat (55157) 100000))⟩],
    [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (259819) 500000)), ((mkRat (18249) 50000), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (55157) 100000)), ((mkRat (11586) 15625), 1), ((mkRat (57007) 125000), (mkRat (880161) 1000000)), ((mkRat (493559) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (422373) 1000000), (mkRat (105931) 125000)), ((mkRat (93699) 200000), (mkRat (853621) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmStage0Input : Box := [((mkRat (444731) 1000000), (mkRat (223193) 250000)), ((mkRat (109219) 250000), (mkRat (223193) 250000)), ((mkRat (20831) 200000), (mkRat (212779) 1000000)), ((mkRat (20831) 200000), (mkRat (394981) 1000000)), ((mkRat (116473) 1000000), (mkRat (209073) 1000000)), ((mkRat (56389) 250000), (mkRat (9756) 15625)), ((mkRat (88699) 250000), (mkRat (33577) 40000)), ((mkRat (231431) 1000000), (mkRat (655043) 1000000)), ((mkRat (370353) 500000), 1), ((mkRat (448689) 1000000), (mkRat (880161) 1000000)), ((mkRat (450389) 1000000), (mkRat (880159) 1000000)), ((mkRat (906109) 1000000), 1), ((mkRat (358957) 1000000), (mkRat (847473) 1000000)), ((mkRat (468409) 1000000), (mkRat (879247) 1000000))]

def bittt_node_rmmppppmmmmpppmmStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))

def bittt_node_rmmppppmmmmpppmmStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmStage0Facts0
theorem bittt_node_rmmppppmmmmpppmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts0 bittt_node_rmmppppmmmmpppmmStage0SignData1 = some bittt_node_rmmppppmmmmpppmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmStage0Facts1
theorem bittt_node_rmmppppmmmmpppmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts1 bittt_node_rmmppppmmmmpppmmStage0SignData2 = some bittt_node_rmmppppmmmmpppmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmStage0Facts2
theorem bittt_node_rmmppppmmmmpppmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts2 bittt_node_rmmppppmmmmpppmmStage0SignData3 = some bittt_node_rmmppppmmmmpppmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmStage0Facts3
theorem bittt_node_rmmppppmmmmpppmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts3 bittt_node_rmmppppmmmmpppmmStage0SignData4 = some bittt_node_rmmppppmmmmpppmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmStage0Facts4
theorem bittt_node_rmmppppmmmmpppmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts4 bittt_node_rmmppppmmmmpppmmStage0SignData5 = some bittt_node_rmmppppmmmmpppmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts0 bittt_node_rmmppppmmmmpppmmStage0.signs = some bittt_node_rmmppppmmmmpppmmStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmmStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmmStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmmStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmStage0Signs4_checked (bittt_node_rmmppppmmmmpppmmStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage0.area.seeds (48,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Seeds_checked : bittt_node_rmmppppmmmmpppmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmStage0Seeds0_checked, bittt_node_rmmppppmmmmpppmmStage0Seeds1_checked, bittt_node_rmmppppmmmmpppmmStage0Seeds2_checked, bittt_node_rmmppppmmmmpppmmStage0Seeds3_checked, bittt_node_rmmppppmmmmpppmmStage0Seeds4_checked, bittt_node_rmmppppmmmmpppmmStage0Seeds5_checked, bittt_node_rmmppppmmmmpppmmStage0Seeds6_checked]

def bittt_node_rmmppppmmmmpppmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (915956337801) 1000000000000))⟩,
    ⟨35, true, ((mkRat (181069656133) 1000000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (718829648139) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (35610534183) 200000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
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
    ⟨13, false, ((mkRat (223193) 250000))⟩,
    ⟨34, false, ((mkRat (39566069439) 40000000000))⟩,
    ⟨37, false, ((mkRat (80301276657) 100000000000))⟩,
    ⟨48, false, ((mkRat (157156643421) 200000000000))⟩,
    ⟨135, false, ((mkRat (588015175311) 1000000000000))⟩,
    ⟨138, false, ((mkRat (26719688487) 31250000000))⟩,
    ⟨358, false, ((mkRat (388477214037) 500000000000))⟩,
    ⟨457, false, ((mkRat (346152804189) 500000000000))⟩,
    ⟨35, false, ((mkRat (130193) 250000))⟩,
    ⟨345, false, ((mkRat (715083) 1000000))⟩,
    ⟨17, true, ((mkRat (513149) 1000000))⟩,
    ⟨35, true, ((mkRat (96741) 500000))⟩,
    ⟨48, true, ((mkRat (291941) 1000000))⟩,
    ⟨57, true, ((mkRat (115157) 1000000))⟩,
    ⟨345, true, ((mkRat (10151) 31250))⟩,
    ⟨346, true, ((mkRat (56981) 500000))⟩,
    ⟨138, true, ((mkRat (162571) 500000))⟩,
    ⟨36, true, ((mkRat (149959) 1000000))⟩,
    ⟨458, true, ((mkRat (22743) 125000))⟩,
    ⟨158, true, ((mkRat (44541) 250000))⟩,
    ⟨156, true, ((mkRat (52539) 500000))⟩,
    ⟨456, true, ((mkRat (134337) 1000000))⟩,
    ⟨459, true, ((mkRat (125209) 1000000))⟩,
    ⟨79, true, ((mkRat (120333) 1000000))⟩,
    ⟨16, true, ((mkRat (145539) 500000))⟩,
    ⟨345, false, ((mkRat (70267) 100000))⟩,
    ⟨48, true, ((mkRat (45993) 125000))⟩,
    ⟨49, true, ((mkRat (311209) 1000000))⟩,
    ⟨78, true, ((mkRat (306333) 1000000))⟩,
    ⟨135, true, ((mkRat (145539) 500000))⟩,
    ⟨458, true, ((mkRat (202017) 1000000))⟩,
    ⟨459, true, ((mkRat (10259) 62500))⟩,
    ⟨346, true, ((mkRat (62661) 500000))⟩,
    ⟨469, true, ((mkRat (11573) 100000))⟩,
    ⟨569, true, ((mkRat (114541) 1000000))⟩,
    ⟨57, true, ((mkRat (14799) 125000))⟩,
    ⟨456, false, ((mkRat (232847) 500000))⟩,
    ⟨36, true, ((mkRat (19467) 125000))⟩,
    ⟨678, true, ((mkRat (126173) 1000000))⟩,
    ⟨149, true, ((mkRat (5159) 50000))⟩,
    ⟨138, true, ((mkRat (188889) 500000))⟩,
    ⟨37, true, ((mkRat (42717) 125000))⟩,
    ⟨48, true, ((mkRat (388017) 1000000))⟩,
    ⟨49, true, ((mkRat (5471) 15625))⟩,
    ⟨345, true, ((mkRat (352659) 1000000))⟩,
    ⟨359, true, ((mkRat (300541) 1000000))⟩,
    ⟨467, true, ((mkRat (30173) 100000))⟩,
    ⟨17, true, ((mkRat (64881) 125000))⟩,
    ⟨346, true, ((mkRat (63237) 500000))⟩,
    ⟨36, true, ((mkRat (156053) 1000000))⟩,
    ⟨368, true, ((mkRat (169511) 1000000))⟩,
    ⟨156, true, ((mkRat (21507) 200000))⟩,
    ⟨456, true, ((mkRat (17483) 125000))⟩,
    ⟨16, true, ((mkRat (58707) 200000))⟩,
    ⟨135, true, ((mkRat (58707) 200000))⟩,
    ⟨458, true, ((mkRat (104687) 500000))⟩,
    ⟨459, true, ((mkRat (22469) 125000))⟩,
    ⟨346, true, ((mkRat (63269) 500000))⟩,
    ⟨469, true, ((mkRat (60783) 500000))⟩,
    ⟨569, true, ((mkRat (29259) 250000))⟩,
    ⟨567, true, ((mkRat (12163) 100000))⟩,
    ⟨36, true, ((mkRat (156071) 1000000))⟩,
    ⟨678, true, ((mkRat (25299) 200000))⟩,
    ⟨37, true, ((mkRat (342071) 1000000))⟩,
    ⟨48, true, ((mkRat (197687) 500000))⟩,
    ⟨49, true, ((mkRat (45719) 125000))⟩,
    ⟨359, true, ((mkRat (75759) 250000))⟩,
    ⟨467, true, ((mkRat (153783) 500000))⟩,
    ⟨17, true, ((mkRat (519079) 1000000))⟩,
    ⟨346, true, ((mkRat (126541) 1000000))⟩,
    ⟨36, true, ((mkRat (19509) 125000))⟩,
    ⟨367, true, ((mkRat (94471) 1000000))⟩,
    ⟨156, true, ((mkRat (107823) 1000000))⟩,
    ⟨16, true, ((mkRat (293823) 1000000))⟩,
    ⟨37, true, ((mkRat (343543) 1000000))⟩,
    ⟨135, true, ((mkRat (293823) 1000000))⟩,
    ⟨458, true, ((mkRat (21189) 100000))⟩,
    ⟨459, true, ((mkRat (46243) 250000))⟩,
    ⟨469, true, ((mkRat (15399) 125000))⟩,
    ⟨568, true, ((mkRat (99377) 500000))⟩,
    ⟨569, true, ((mkRat (4693) 40000))⟩,
    ⟨567, true, ((mkRat (61179) 500000))⟩,
    ⟨48, true, ((mkRat (39789) 100000))⟩,
    ⟨49, true, ((mkRat (92743) 250000))⟩,
    ⟨359, true, ((mkRat (12133) 40000))⟩,
    ⟨467, true, ((mkRat (38649) 125000))⟩,
    ⟨17, true, ((mkRat (259609) 500000))⟩,
    ⟨367, true, ((mkRat (47497) 500000))⟩,
    ⟨156, true, ((mkRat (3371) 31250))⟩,
    ⟨16, true, ((mkRat (18367) 62500))⟩,
    ⟨37, true, ((mkRat (172033) 500000))⟩,
    ⟨135, true, ((mkRat (18367) 62500))⟩,
    ⟨458, true, ((mkRat (42547) 200000))⟩,
    ⟨459, true, ((mkRat (37341) 200000))⟩,
    ⟨469, true, ((mkRat (24747) 200000))⟩,
    ⟨569, true, ((mkRat (58679) 500000))⟩,
    ⟨567, true, ((mkRat (122551) 1000000))⟩,
    ⟨48, true, ((mkRat (79747) 200000))⟩,
    ⟨49, true, ((mkRat (74541) 200000))⟩,
    ⟨359, true, ((mkRat (151679) 500000))⟩,
    ⟨467, true, ((mkRat (61947) 200000))⟩,
    ⟨17, true, ((mkRat (519267) 1000000))⟩,
    ⟨367, true, ((mkRat (47577) 500000))⟩,
    ⟨156, true, ((mkRat (26971) 250000))⟩,
    ⟨16, true, ((mkRat (73471) 250000))⟩,
    ⟨37, true, ((mkRat (172113) 500000))⟩,
    ⟨135, true, ((mkRat (73471) 250000))⟩,
    ⟨458, true, ((mkRat (213017) 1000000))⟩,
    ⟨459, true, ((mkRat (187279) 1000000))⟩,
    ⟨469, true, ((mkRat (30979) 250000))⟩,
    ⟨569, true, ((mkRat (58681) 500000))⟩,
    ⟨567, true, ((mkRat (24523) 200000))⟩,
    ⟨48, true, ((mkRat (399017) 1000000))⟩,
    ⟨49, true, ((mkRat (373279) 1000000))⟩,
    ⟨359, true, ((mkRat (151681) 500000))⟩,
    ⟨467, true, ((mkRat (77479) 250000))⟩,
    ⟨17, true, ((mkRat (259641) 500000))⟩,
    ⟨367, true, ((mkRat (11901) 125000))⟩,
    ⟨156, true, ((mkRat (107887) 1000000))⟩,
    ⟨37, true, ((mkRat (8607) 25000))⟩,
    ⟨135, true, ((mkRat (293887) 1000000))⟩,
    ⟨458, true, ((mkRat (213111) 1000000))⟩,
    ⟨459, true, ((mkRat (187469) 1000000))⟩,
    ⟨48, true, ((mkRat (399111) 1000000))⟩,
    ⟨49, true, ((mkRat (373469) 1000000))⟩,
    ⟨17, true, ((mkRat (519287) 1000000))⟩,
    ⟨156, true, ((mkRat (6743) 62500))⟩,
    ⟨16, true, ((mkRat (4592) 15625))⟩,
    ⟨135, true, ((mkRat (4592) 15625))⟩,
    ⟨35, false, ((mkRat (126471) 250000))⟩,
    ⟨458, true, ((mkRat (213143) 1000000))⟩,
    ⟨459, true, ((mkRat (46883) 250000))⟩,
    ⟨469, true, ((mkRat (30999) 250000))⟩,
    ⟨46, true, ((mkRat (170081) 500000))⟩,
    ⟨69, true, ((mkRat (63101) 500000))⟩,
    ⟨39, true, ((mkRat (187637) 500000))⟩,
    ⟨48, true, ((mkRat (399143) 1000000))⟩,
    ⟨49, true, ((mkRat (93383) 250000))⟩,
    ⟨467, true, ((mkRat (77499) 250000))⟩,
    ⟨458, true, ((mkRat (213153) 1000000))⟩,
    ⟨459, true, ((mkRat (187553) 1000000))⟩,
    ⟨469, true, ((mkRat (62001) 500000))⟩,
    ⟨567, true, ((mkRat (61323) 500000))⟩,
    ⟨48, true, ((mkRat (399153) 1000000))⟩,
    ⟨49, true, ((mkRat (373553) 1000000))⟩,
    ⟨467, true, ((mkRat (155001) 500000))⟩,
    ⟨367, true, ((mkRat (47617) 500000))⟩,
    ⟨458, true, ((mkRat (53289) 250000))⟩,
    ⟨459, true, ((mkRat (4689) 25000))⟩,
    ⟨567, true, ((mkRat (122647) 1000000))⟩,
    ⟨48, true, ((mkRat (99789) 250000))⟩,
    ⟨49, true, ((mkRat (9339) 25000))⟩,
    ⟨357, true, ((mkRat (310881) 1000000))⟩,
    ⟨159, true, ((mkRat (31003) 200000))⟩,
    ⟨19, true, ((mkRat (68203) 200000))⟩,
    ⟨46, true, ((mkRat (42521) 125000))⟩]
theorem bittt_node_rmmppppmmmmpppmmStage0Records_eq : bittt_node_rmmppppmmmmpppmmStage0Records = bittt_node_rmmppppmmmmpppmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmStage0Area0_checked :
    bittt_node_rmmppppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Area1_checked :
    bittt_node_rmmppppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Area2_checked :
    bittt_node_rmmppppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Area3_checked :
    bittt_node_rmmppppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Area4_checked :
    bittt_node_rmmppppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Area5_checked :
    bittt_node_rmmppppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Area6_checked :
    bittt_node_rmmppppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Area7_checked :
    bittt_node_rmmppppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Area8_checked :
    bittt_node_rmmppppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Area9_checked :
    bittt_node_rmmppppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Area10_checked :
    bittt_node_rmmppppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Area11_checked :
    bittt_node_rmmppppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Area12_checked :
    bittt_node_rmmppppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records (144,4) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Area_checked :
    bittt_node_rmmppppmmmmpppmmStage0.area.check .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 4)] bittt_node_rmmppppmmmmpppmmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmStage0Area0_checked, bittt_node_rmmppppmmmmpppmmStage0Area1_checked, bittt_node_rmmppppmmmmpppmmStage0Area2_checked, bittt_node_rmmppppmmmmpppmmStage0Area3_checked, bittt_node_rmmppppmmmmpppmmStage0Area4_checked, bittt_node_rmmppppmmmmpppmmStage0Area5_checked, bittt_node_rmmppppmmmmpppmmStage0Area6_checked, bittt_node_rmmppppmmmmpppmmStage0Area7_checked, bittt_node_rmmppppmmmmpppmmStage0Area8_checked, bittt_node_rmmppppmmmmpppmmStage0Area9_checked, bittt_node_rmmppppmmmmpppmmStage0Area10_checked, bittt_node_rmmppppmmmmpppmmStage0Area11_checked, bittt_node_rmmppppmmmmpppmmStage0Area12_checked]

theorem bittt_node_rmmppppmmmmpppmmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Factors_checked : bittt_node_rmmppppmmmmpppmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmStage0Factors0_checked, bittt_node_rmmppppmmmmpppmmStage0Factors1_checked, bittt_node_rmmppppmmmmpppmmStage0Factors2_checked]

def bittt_node_rmmppppmmmmpppmmStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (223193) 250000)), ((mkRat (437073) 1000000), (mkRat (223193) 250000)), ((mkRat (104169) 1000000), (mkRat (212779) 1000000)), ((mkRat (20831) 200000), (mkRat (394981) 1000000)), ((mkRat (116473) 1000000), (mkRat (209073) 1000000)), ((mkRat (56389) 250000), (mkRat (9756) 15625)), ((mkRat (88699) 250000), (mkRat (33577) 40000)), ((mkRat (231431) 1000000), (mkRat (655043) 1000000)), ((mkRat (740733) 1000000), 1), ((mkRat (448689) 1000000), (mkRat (880161) 1000000)), ((mkRat (493531) 1000000), (mkRat (880159) 1000000)), ((mkRat (906109) 1000000), 1), ((mkRat (358957) 1000000), (mkRat (847473) 1000000)), ((mkRat (468409) 1000000), (mkRat (879247) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0CutData1 = some bittt_node_rmmppppmmmmpppmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (437073) 1000000), (mkRat (223193) 250000)), ((mkRat (104169) 1000000), (mkRat (212779) 1000000)), ((mkRat (104169) 1000000), (mkRat (394981) 1000000)), ((mkRat (116473) 1000000), (mkRat (209073) 1000000)), ((mkRat (56389) 250000), (mkRat (9756) 15625)), ((mkRat (88699) 250000), (mkRat (412461) 500000)), ((mkRat (231431) 1000000), (mkRat (655043) 1000000)), ((mkRat (740733) 1000000), 1), ((mkRat (14251) 31250), (mkRat (880161) 1000000)), ((mkRat (493531) 1000000), (mkRat (880159) 1000000)), ((mkRat (906109) 1000000), 1), ((mkRat (381979) 1000000), (mkRat (847473) 1000000)), ((mkRat (468409) 1000000), (mkRat (879247) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage0CutBox1 bittt_node_rmmppppmmmmpppmmStage0CutData2 = some bittt_node_rmmppppmmmmpppmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (437073) 1000000), (mkRat (223193) 250000)), ((mkRat (104169) 1000000), (mkRat (212779) 1000000)), ((mkRat (104169) 1000000), (mkRat (394981) 1000000)), ((mkRat (23299) 200000), (mkRat (209073) 1000000)), ((mkRat (28199) 125000), (mkRat (9756) 15625)), ((mkRat (88699) 250000), (mkRat (412461) 500000)), ((mkRat (116741) 500000), (mkRat (655043) 1000000)), ((mkRat (740733) 1000000), 1), ((mkRat (14251) 31250), (mkRat (880161) 1000000)), ((mkRat (493531) 1000000), (mkRat (880159) 1000000)), ((mkRat (906109) 1000000), 1), ((mkRat (381979) 1000000), (mkRat (42373) 50000)), ((mkRat (468409) 1000000), (mkRat (429511) 500000))]
theorem bittt_node_rmmppppmmmmpppmmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage0CutBox2 bittt_node_rmmppppmmmmpppmmStage0CutData3 = some bittt_node_rmmppppmmmmpppmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (437073) 1000000), (mkRat (223193) 250000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394981) 1000000)), ((mkRat (23299) 200000), (mkRat (209073) 1000000)), ((mkRat (28199) 125000), (mkRat (550371) 1000000)), ((mkRat (364489) 1000000), (mkRat (412461) 500000)), ((mkRat (116741) 500000), (mkRat (111701) 200000)), ((mkRat (740733) 1000000), 1), ((mkRat (14251) 31250), (mkRat (880161) 1000000)), ((mkRat (493531) 1000000), (mkRat (880159) 1000000)), ((mkRat (906109) 1000000), 1), ((mkRat (422353) 1000000), (mkRat (42373) 50000)), ((mkRat (468409) 1000000), (mkRat (429511) 500000))]
theorem bittt_node_rmmppppmmmmpppmmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage0CutBox3 bittt_node_rmmppppmmmmpppmmStage0CutData4 = some bittt_node_rmmppppmmmmpppmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (437073) 1000000), (mkRat (223193) 250000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394981) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (519653) 1000000)), ((mkRat (364489) 1000000), (mkRat (793479) 1000000)), ((mkRat (116741) 500000), (mkRat (111701) 200000)), ((mkRat (740733) 1000000), 1), ((mkRat (14251) 31250), (mkRat (880161) 1000000)), ((mkRat (493531) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (422353) 1000000), (mkRat (42373) 50000)), ((mkRat (93699) 200000), (mkRat (429511) 500000))]
theorem bittt_node_rmmppppmmmmpppmmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage0CutBox4 bittt_node_rmmppppmmmmpppmmStage0CutData5 = some bittt_node_rmmppppmmmmpppmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (519653) 1000000)), ((mkRat (364489) 1000000), (mkRat (793479) 1000000)), ((mkRat (116741) 500000), (mkRat (111701) 200000)), ((mkRat (11586) 15625), 1), ((mkRat (14251) 31250), (mkRat (880161) 1000000)), ((mkRat (123387) 250000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (422353) 1000000), (mkRat (42373) 50000)), ((mkRat (93699) 200000), (mkRat (429511) 500000))]
theorem bittt_node_rmmppppmmmmpppmmStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage0CutBox5 bittt_node_rmmppppmmmmpppmmStage0CutData6 = some bittt_node_rmmppppmmmmpppmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppmmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (519653) 1000000)), ((mkRat (18247) 50000), (mkRat (793479) 1000000)), ((mkRat (118907) 500000), (mkRat (551903) 1000000)), ((mkRat (11586) 15625), 1), ((mkRat (14251) 31250), (mkRat (880161) 1000000)), ((mkRat (123387) 250000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (422353) 1000000), (mkRat (105931) 125000)), ((mkRat (93699) 200000), (mkRat (853621) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage0CutBox6 bittt_node_rmmppppmmmmpppmmStage0CutData7 = some bittt_node_rmmppppmmmmpppmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmpppmmStage0.coordinate.updates.drop 35).take 4
def bittt_node_rmmppppmmmmpppmmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (519653) 1000000)), ((mkRat (18247) 50000), (mkRat (792889) 1000000)), ((mkRat (237893) 1000000), (mkRat (551597) 1000000)), ((mkRat (11586) 15625), 1), ((mkRat (14251) 31250), (mkRat (880161) 1000000)), ((mkRat (123387) 250000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (422353) 1000000), (mkRat (105931) 125000)), ((mkRat (93699) 200000), (mkRat (853621) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage0CutBox7 bittt_node_rmmppppmmmmpppmmStage0CutData8 = some bittt_node_rmmppppmmmmpppmmStage0CutBox8 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmStage0CutData1 ++ (bittt_node_rmmppppmmmmpppmmStage0CutData2 ++ (bittt_node_rmmppppmmmmpppmmStage0CutData3 ++ (bittt_node_rmmppppmmmmpppmmStage0CutData4 ++ (bittt_node_rmmppppmmmmpppmmStage0CutData5 ++ (bittt_node_rmmppppmmmmpppmmStage0CutData6 ++ (bittt_node_rmmppppmmmmpppmmStage0CutData7 ++ (bittt_node_rmmppppmmmmpppmmStage0CutData8)))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmStage0CutBox8 = bittt_node_rmmppppmmmmpppmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage0Input updates = some bittt_node_rmmppppmmmmpppmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmStage0Cut7_checked (bittt_node_rmmppppmmmmpppmmStage0Cut8_checked)))))))))

theorem bittt_node_rmmppppmmmmpppmmStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmStage0Input bittt_node_rmmppppmmmmpppmmStage0Facts5 bittt_node_rmmppppmmmmpppmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmStage0Factors_checked bittt_node_rmmppppmmmmpppmmStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmStage0_checked : bittt_node_rmmppppmmmmpppmmStage0.check .bittt bittt_node_rmmppppmmmmpppmmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmStage0Signs_checked bittt_node_rmmppppmmmmpppmmStage0Area_checked (bittt_node_rmmppppmmmmpppmmStage0Records_eq ▸ bittt_node_rmmppppmmmmpppmmStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmmStage1Input : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (519653) 1000000)), ((mkRat (18247) 50000), (mkRat (792889) 1000000)), ((mkRat (237893) 1000000), (mkRat (551597) 1000000)), ((mkRat (11586) 15625), 1), ((mkRat (14251) 31250), (mkRat (880161) 1000000)), ((mkRat (123387) 250000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (422353) 1000000), (mkRat (105931) 125000)), ((mkRat (93699) 200000), (mkRat (853621) 1000000))]

def bittt_node_rmmppppmmmmpppmmStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))

def bittt_node_rmmppppmmmmpppmmStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmStage1Facts0
theorem bittt_node_rmmppppmmmmpppmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts0 bittt_node_rmmppppmmmmpppmmStage1SignData1 = some bittt_node_rmmppppmmmmpppmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmStage1Facts1
theorem bittt_node_rmmppppmmmmpppmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts1 bittt_node_rmmppppmmmmpppmmStage1SignData2 = some bittt_node_rmmppppmmmmpppmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmStage1Facts2
theorem bittt_node_rmmppppmmmmpppmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts2 bittt_node_rmmppppmmmmpppmmStage1SignData3 = some bittt_node_rmmppppmmmmpppmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmStage1Facts3
theorem bittt_node_rmmppppmmmmpppmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts3 bittt_node_rmmppppmmmmpppmmStage1SignData4 = some bittt_node_rmmppppmmmmpppmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmStage1Facts4
theorem bittt_node_rmmppppmmmmpppmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts4 bittt_node_rmmppppmmmmpppmmStage1SignData5 = some bittt_node_rmmppppmmmmpppmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts0 bittt_node_rmmppppmmmmpppmmStage1.signs = some bittt_node_rmmppppmmmmpppmmStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmStage1SignData1 ++ (bittt_node_rmmppppmmmmpppmmStage1SignData2 ++ (bittt_node_rmmppppmmmmpppmmStage1SignData3 ++ (bittt_node_rmmppppmmmmpppmmStage1SignData4 ++ (bittt_node_rmmppppmmmmpppmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts0 steps = some bittt_node_rmmppppmmmmpppmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmStage1Signs4_checked (bittt_node_rmmppppmmmmpppmmStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage1.area.seeds (48,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Seeds_checked : bittt_node_rmmppppmmmmpppmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmStage1Seeds0_checked, bittt_node_rmmppppmmmmpppmmStage1Seeds1_checked, bittt_node_rmmppppmmmmpppmmStage1Seeds2_checked, bittt_node_rmmppppmmmmpppmmStage1Seeds3_checked, bittt_node_rmmppppmmmmpppmmStage1Seeds4_checked, bittt_node_rmmppppmmmmpppmmStage1Seeds5_checked, bittt_node_rmmppppmmmmpppmmStage1Seeds6_checked]

def bittt_node_rmmppppmmmmpppmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (2010171) 3906250))⟩,
    ⟨34, true, ((mkRat (915969524779) 1000000000000))⟩,
    ⟨35, true, ((mkRat (181114914193) 1000000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (718891292591) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (178077649183) 1000000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (87251023709) 250000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (336347811429) 1000000000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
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
    ⟨13, false, ((mkRat (446379) 500000))⟩,
    ⟨34, false, ((mkRat (989148819439) 1000000000000))⟩,
    ⟨35, false, ((mkRat (101503566469) 200000000000))⟩,
    ⟨37, false, ((mkRat (12545613591) 15625000000))⟩,
    ⟨48, false, ((mkRat (392883338663) 500000000000))⟩,
    ⟨135, false, ((mkRat (117589716907) 200000000000))⟩,
    ⟨138, false, ((mkRat (825145063129) 1000000000000))⟩,
    ⟨358, false, ((mkRat (97114964239) 125000000000))⟩,
    ⟨345, false, ((mkRat (357517) 500000))⟩,
    ⟨35, true, ((mkRat (38699) 200000))⟩,
    ⟨48, true, ((mkRat (299579) 1000000))⟩,
    ⟨57, true, ((mkRat (2879) 25000))⟩,
    ⟨346, true, ((mkRat (7123) 62500))⟩,
    ⟨36, true, ((mkRat (5999) 40000))⟩,
    ⟨458, true, ((mkRat (37761) 200000))⟩,
    ⟨158, true, ((mkRat (91281) 500000))⟩,
    ⟨156, true, ((mkRat (105259) 1000000))⟩,
    ⟨456, true, ((mkRat (16961) 125000))⟩,
    ⟨459, true, ((mkRat (407) 3125))⟩,
    ⟨79, true, ((mkRat (30087) 250000))⟩,
    ⟨16, true, ((mkRat (291259) 1000000))⟩,
    ⟨345, false, ((mkRat (351327) 500000))⟩,
    ⟨48, true, ((mkRat (74961) 200000))⟩,
    ⟨49, true, ((mkRat (3953) 12500))⟩,
    ⟨78, true, ((mkRat (76587) 250000))⟩,
    ⟨135, true, ((mkRat (291259) 1000000))⟩,
    ⟨458, true, ((mkRat (204313) 1000000))⟩,
    ⟨459, true, ((mkRat (165831) 1000000))⟩,
    ⟨346, true, ((mkRat (125333) 1000000))⟩,
    ⟨469, true, ((mkRat (23251) 200000))⟩,
    ⟨57, true, ((mkRat (29599) 250000))⟩,
    ⟨456, false, ((mkRat (58207) 125000))⟩,
    ⟨36, true, ((mkRat (155747) 1000000))⟩,
    ⟨678, true, ((mkRat (3943) 31250))⟩,
    ⟨149, true, ((mkRat (6449) 62500))⟩,
    ⟨138, true, ((mkRat (188907) 500000))⟩,
    ⟨37, true, ((mkRat (341747) 1000000))⟩,
    ⟨48, true, ((mkRat (390313) 1000000))⟩,
    ⟨49, true, ((mkRat (351831) 1000000))⟩,
    ⟨345, true, ((mkRat (354021) 1000000))⟩,
    ⟨467, true, ((mkRat (60451) 200000))⟩,
    ⟨17, true, ((mkRat (10381) 20000))⟩,
    ⟨346, true, ((mkRat (31621) 250000))⟩,
    ⟨36, true, ((mkRat (4877) 31250))⟩,
    ⟨368, true, ((mkRat (2649) 15625))⟩,
    ⟨156, true, ((mkRat (107569) 1000000))⟩,
    ⟨456, true, ((mkRat (3501) 25000))⟩,
    ⟨16, true, ((mkRat (293569) 1000000))⟩,
    ⟨135, true, ((mkRat (293569) 1000000))⟩,
    ⟨458, true, ((mkRat (105071) 500000))⟩,
    ⟨459, true, ((mkRat (180319) 1000000))⟩,
    ⟨346, true, ((mkRat (126547) 1000000))⟩,
    ⟨469, true, ((mkRat (121743) 1000000))⟩,
    ⟨567, true, ((mkRat (121693) 1000000))⟩,
    ⟨36, true, ((mkRat (156081) 1000000))⟩,
    ⟨678, true, ((mkRat (63249) 500000))⟩,
    ⟨37, true, ((mkRat (342081) 1000000))⟩,
    ⟨48, true, ((mkRat (198071) 500000))⟩,
    ⟨49, true, ((mkRat (366319) 1000000))⟩,
    ⟨345, true, ((mkRat (359587) 1000000))⟩,
    ⟨467, true, ((mkRat (307743) 1000000))⟩,
    ⟨17, true, ((mkRat (259541) 500000))⟩,
    ⟨346, true, ((mkRat (126551) 1000000))⟩,
    ⟨36, true, ((mkRat (78041) 500000))⟩,
    ⟨367, true, ((mkRat (47267) 500000))⟩,
    ⟨156, true, ((mkRat (337) 3125))⟩,
    ⟨456, true, ((mkRat (70347) 500000))⟩,
    ⟨16, true, ((mkRat (3673) 12500))⟩,
    ⟨37, true, ((mkRat (5369) 15625))⟩,
    ⟨135, true, ((mkRat (3673) 12500))⟩,
    ⟨458, true, ((mkRat (212151) 1000000))⟩,
    ⟨459, true, ((mkRat (92583) 500000))⟩,
    ⟨469, true, ((mkRat (30813) 250000))⟩,
    ⟨568, true, ((mkRat (198769) 1000000))⟩,
    ⟨567, true, ((mkRat (6119) 50000))⟩,
    ⟨678, true, ((mkRat (126499) 1000000))⟩,
    ⟨48, true, ((mkRat (398151) 1000000))⟩,
    ⟨49, true, ((mkRat (185583) 500000))⟩,
    ⟨467, true, ((mkRat (77313) 250000))⟩,
    ⟨17, true, ((mkRat (259613) 500000))⟩,
    ⟨367, true, ((mkRat (47511) 500000))⟩,
    ⟨156, true, ((mkRat (6743) 62500))⟩,
    ⟨16, true, ((mkRat (4592) 15625))⟩,
    ⟨37, true, ((mkRat (43013) 125000))⟩,
    ⟨135, true, ((mkRat (4592) 15625))⟩,
    ⟨458, true, ((mkRat (53207) 250000))⟩,
    ⟨459, true, ((mkRat (186777) 1000000))⟩,
    ⟨469, true, ((mkRat (123757) 1000000))⟩,
    ⟨567, true, ((mkRat (122559) 1000000))⟩,
    ⟨48, true, ((mkRat (99707) 250000))⟩,
    ⟨49, true, ((mkRat (372777) 1000000))⟩,
    ⟨467, true, ((mkRat (309757) 1000000))⟩,
    ⟨17, true, ((mkRat (64909) 125000))⟩,
    ⟨367, true, ((mkRat (95171) 1000000))⟩,
    ⟨156, true, ((mkRat (107899) 1000000))⟩,
    ⟨16, true, ((mkRat (293899) 1000000))⟩,
    ⟨37, true, ((mkRat (344253) 1000000))⟩,
    ⟨135, true, ((mkRat (293899) 1000000))⟩,
    ⟨458, true, ((mkRat (42611) 200000))⟩,
    ⟨459, true, ((mkRat (18731) 100000))⟩,
    ⟨469, true, ((mkRat (4957) 40000))⟩,
    ⟨567, true, ((mkRat (122619) 1000000))⟩,
    ⟨48, true, ((mkRat (79811) 200000))⟩,
    ⟨49, true, ((mkRat (37331) 100000))⟩,
    ⟨467, true, ((mkRat (12397) 40000))⟩,
    ⟨17, true, ((mkRat (259643) 500000))⟩,
    ⟨367, true, ((mkRat (95221) 1000000))⟩,
    ⟨156, true, ((mkRat (53951) 500000))⟩,
    ⟨37, true, ((mkRat (344303) 1000000))⟩,
    ⟨135, true, ((mkRat (146951) 500000))⟩,
    ⟨458, true, ((mkRat (213131) 1000000))⟩,
    ⟨459, true, ((mkRat (187487) 1000000))⟩,
    ⟨48, true, ((mkRat (399131) 1000000))⟩,
    ⟨49, true, ((mkRat (373487) 1000000))⟩,
    ⟨17, true, ((mkRat (519291) 1000000))⟩,
    ⟨156, true, ((mkRat (107903) 1000000))⟩,
    ⟨16, true, ((mkRat (293903) 1000000))⟩,
    ⟨135, true, ((mkRat (293903) 1000000))⟩,
    ⟨458, true, ((mkRat (53289) 250000))⟩,
    ⟨459, true, ((mkRat (37509) 200000))⟩,
    ⟨48, true, ((mkRat (99789) 250000))⟩,
    ⟨49, true, ((mkRat (74709) 200000))⟩,
    ⟨458, true, ((mkRat (53291) 250000))⟩,
    ⟨459, true, ((mkRat (46891) 250000))⟩,
    ⟨469, true, ((mkRat (24801) 200000))⟩,
    ⟨48, true, ((mkRat (99791) 250000))⟩,
    ⟨49, true, ((mkRat (93391) 250000))⟩,
    ⟨467, true, ((mkRat (62001) 200000))⟩,
    ⟨458, true, ((mkRat (213167) 1000000))⟩,
    ⟨459, true, ((mkRat (187571) 1000000))⟩,
    ⟨469, true, ((mkRat (124007) 1000000))⟩,
    ⟨567, true, ((mkRat (15331) 125000))⟩,
    ⟨46, true, ((mkRat (340199) 1000000))⟩,
    ⟨48, true, ((mkRat (399167) 1000000))⟩,
    ⟨49, true, ((mkRat (373571) 1000000))⟩,
    ⟨467, true, ((mkRat (310007) 1000000))⟩,
    ⟨367, true, ((mkRat (47623) 500000))⟩,
    ⟨357, true, ((mkRat (155447) 500000))⟩]
theorem bittt_node_rmmppppmmmmpppmmStage1Records_eq : bittt_node_rmmppppmmmmpppmmStage1Records = bittt_node_rmmppppmmmmpppmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmStage1Area0_checked :
    bittt_node_rmmppppmmmmpppmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 bittt_node_rmmppppmmmmpppmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Area1_checked :
    bittt_node_rmmppppmmmmpppmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 bittt_node_rmmppppmmmmpppmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Area2_checked :
    bittt_node_rmmppppmmmmpppmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 bittt_node_rmmppppmmmmpppmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Area3_checked :
    bittt_node_rmmppppmmmmpppmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 bittt_node_rmmppppmmmmpppmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Area4_checked :
    bittt_node_rmmppppmmmmpppmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 bittt_node_rmmppppmmmmpppmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Area5_checked :
    bittt_node_rmmppppmmmmpppmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 bittt_node_rmmppppmmmmpppmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Area6_checked :
    bittt_node_rmmppppmmmmpppmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 bittt_node_rmmppppmmmmpppmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Area7_checked :
    bittt_node_rmmppppmmmmpppmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 bittt_node_rmmppppmmmmpppmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Area8_checked :
    bittt_node_rmmppppmmmmpppmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 bittt_node_rmmppppmmmmpppmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Area9_checked :
    bittt_node_rmmppppmmmmpppmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 bittt_node_rmmppppmmmmpppmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Area10_checked :
    bittt_node_rmmppppmmmmpppmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 bittt_node_rmmppppmmmmpppmmStage1Records (120,10) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Area_checked :
    bittt_node_rmmppppmmmmpppmmStage1.area.check .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 10)] bittt_node_rmmppppmmmmpppmmStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmStage1Area0_checked, bittt_node_rmmppppmmmmpppmmStage1Area1_checked, bittt_node_rmmppppmmmmpppmmStage1Area2_checked, bittt_node_rmmppppmmmmpppmmStage1Area3_checked, bittt_node_rmmppppmmmmpppmmStage1Area4_checked, bittt_node_rmmppppmmmmpppmmStage1Area5_checked, bittt_node_rmmppppmmmmpppmmStage1Area6_checked, bittt_node_rmmppppmmmmpppmmStage1Area7_checked, bittt_node_rmmppppmmmmpppmmStage1Area8_checked, bittt_node_rmmppppmmmmpppmmStage1Area9_checked, bittt_node_rmmppppmmmmpppmmStage1Area10_checked]

theorem bittt_node_rmmppppmmmmpppmmStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmStage1.coordinate.factors (0,7)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 bittt_node_rmmppppmmmmpppmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Factors_checked : bittt_node_rmmppppmmmmpppmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 bittt_node_rmmppppmmmmpppmmStage1Records) = true := by
  apply list_all_of_slices [(0, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmStage1Factors0_checked]

def bittt_node_rmmppppmmmmpppmmStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (259819) 500000)), ((mkRat (18249) 50000), (mkRat (792889) 1000000)), ((mkRat (237893) 1000000), (mkRat (551597) 1000000)), ((mkRat (11586) 15625), 1), ((mkRat (57007) 125000), (mkRat (880161) 1000000)), ((mkRat (493559) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (422373) 1000000), (mkRat (105931) 125000)), ((mkRat (93699) 200000), (mkRat (853621) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1CutData1 = some bittt_node_rmmppppmmmmpppmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmStage1.coordinate.updates.drop 5).take 2
def bittt_node_rmmppppmmmmpppmmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (259819) 500000)), ((mkRat (18249) 50000), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (55157) 100000)), ((mkRat (11586) 15625), 1), ((mkRat (57007) 125000), (mkRat (880161) 1000000)), ((mkRat (493559) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (422373) 1000000), (mkRat (105931) 125000)), ((mkRat (93699) 200000), (mkRat (853621) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage1CutBox1 bittt_node_rmmppppmmmmpppmmStage1CutData2 = some bittt_node_rmmppppmmmmpppmmStage1CutBox2 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppmmStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmStage1CutData1 ++ (bittt_node_rmmppppmmmmpppmmStage1CutData2)
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmStage1CutBox2 = bittt_node_rmmppppmmmmpppmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage1Input updates = some bittt_node_rmmppppmmmmpppmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmStage1Cut1_checked (bittt_node_rmmppppmmmmpppmmStage1Cut2_checked)))

theorem bittt_node_rmmppppmmmmpppmmStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmStage1Input bittt_node_rmmppppmmmmpppmmStage1Facts5 bittt_node_rmmppppmmmmpppmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmStage1Factors_checked bittt_node_rmmppppmmmmpppmmStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmStage1_checked : bittt_node_rmmppppmmmmpppmmStage1.check .bittt bittt_node_rmmppppmmmmpppmmStage1Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmStage1Signs_checked bittt_node_rmmppppmmmmpppmmStage1Area_checked (bittt_node_rmmppppmmmmpppmmStage1Records_eq ▸ bittt_node_rmmppppmmmmpppmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
