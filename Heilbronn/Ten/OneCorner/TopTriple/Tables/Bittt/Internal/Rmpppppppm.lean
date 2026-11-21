module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppppppm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppppppmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-102312427451) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-80764983189) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-207648957701) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (-100444388731) 500000000000)),
    .box (0, 5, 8) false ((mkRat (-68620085119) 1000000000000)),
    .box (0, 5, 9) false ((mkRat (-39388450953) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-7445488919) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (23446459659) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-1246901187) 40000000000)),
    .box (2, 4, 5) true ((mkRat (-18457934599) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-265186571703) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-14137497471) 62500000000)),
    .box (2, 5, 9) false ((mkRat (-1588330051) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-27766295911) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-9410330227) 50000000000)),
    .box (4, 5, 6) true ((mkRat (-32963998389) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-15595403609) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-32961906363) 500000000000)),
    .box (4, 6, 7) true ((mkRat (8790062747) 100000000000)),
    .box (5, 6, 8) true ((mkRat (43190772639) 1000000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (705959) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (35260744519) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (901885514973) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (52337601589) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (895777) 1000000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (395207) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (37751287) 50000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (46935643689) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (431535911) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (166002479) 250000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (143678962381) 200000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (532010547773) 1000000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [12, 3, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (362303) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [26, 14, 8], ⟨areaIndex (0, 1, 5), false, ((mkRat (209207) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [28, 21, 10], ⟨areaIndex (0, 3, 9), false, ((mkRat (752713) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [29, 22, 9], ⟨areaIndex (0, 4, 9), false, ((mkRat (42317) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [11, 2, 12, 0, 24], ⟨areaIndex (1, 3, 5), true, ((mkRat (51129) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [20, 0, 37, 6, 27], ⟨areaIndex (1, 3, 6), true, ((mkRat (99551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [18, 1, 15, 4, 30], ⟨areaIndex (1, 3, 4), true, ((mkRat (48709) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [5, 13, 20, 33, 6, 12, 31], ⟨areaIndex (0, 5, 6), true, ((mkRat (14143) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [38, 6, 25], ⟨areaIndex (0, 1, 6), false, ((mkRat (807449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [17, 2, 40], ⟨areaIndex (0, 1, 6), true, ((mkRat (37393) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [19, 4, 35], ⟨areaIndex (0, 4, 9), true, ((mkRat (60543) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [19, 4, 36], ⟨areaIndex (0, 3, 9), true, ((mkRat (317813) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [42, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (91789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [25, 38, 6, 42, 43, 16, 19], ⟨areaIndex (4, 6, 9), true, ((mkRat (2157) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [26, 14, 8, 2, 42, 45], ⟨areaIndex (0, 5, 6), true, ((mkRat (56797) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [41, 17, 47, 2, 43, 16, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (111891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [27, 20, 47, 6, 25, 34], ⟨areaIndex (0, 1, 6), false, ((mkRat (38971) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [27, 20, 47, 6, 43, 19, 48], ⟨areaIndex (4, 6, 9), true, ((mkRat (113701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [28, 21, 10, 44, 1, 39, 15], ⟨areaIndex (1, 4, 9), true, ((mkRat (63171) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (849893147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244861832541) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [42, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (51883) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [17, 2, 47], ⟨areaIndex (0, 1, 6), true, ((mkRat (149797) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 53, 52, 2, 26], ⟨areaIndex (0, 5, 6), true, ((mkRat (14917) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [19, 1, 51, 4, 32], ⟨areaIndex (0, 4, 9), true, ((mkRat (262951) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [17, 2, 54], ⟨areaIndex (0, 1, 6), true, ((mkRat (38167) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [26, 14, 8, 2, 56, 52], ⟨areaIndex (0, 5, 6), true, ((mkRat (120687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [49, 17, 57, 2, 55, 51, 50], ⟨areaIndex (4, 5, 9), true, ((mkRat (66733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [27, 20, 57, 6, 55, 19, 58], ⟨areaIndex (4, 6, 9), true, ((mkRat (59459) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (849893147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244861832541) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [56, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (52957) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [17, 2, 57], ⟨areaIndex (0, 1, 6), true, ((mkRat (306687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 61, 60, 2, 26], ⟨areaIndex (0, 5, 6), true, ((mkRat (3813) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [17, 2, 62], ⟨areaIndex (0, 1, 6), true, ((mkRat (19251) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [26, 14, 8, 2, 63, 60], ⟨areaIndex (0, 5, 6), true, ((mkRat (122329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [49, 17, 64, 2, 55, 51, 59], ⟨areaIndex (4, 5, 9), true, ((mkRat (137269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [27, 20, 64, 6, 55, 19, 65], ⟨areaIndex (4, 6, 9), true, ((mkRat (59693) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (849893147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244861832541) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [63, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (213687) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [17, 2, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (308329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 68, 67, 2, 26], ⟨areaIndex (0, 5, 6), true, ((mkRat (3071) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [17, 2, 69], ⟨areaIndex (0, 1, 6), true, ((mkRat (7721) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [26, 14, 8, 2, 70, 67], ⟨areaIndex (0, 5, 6), true, ((mkRat (1537) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [49, 17, 71, 2, 55, 51, 66], ⟨areaIndex (4, 5, 9), true, ((mkRat (137613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [27, 20, 71, 6, 55, 19, 72], ⟨areaIndex (4, 6, 9), true, ((mkRat (29857) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (849893147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244861832541) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [70, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (214259) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [17, 2, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (1931) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 75, 74, 2, 26], ⟨areaIndex (0, 5, 6), true, ((mkRat (123123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [17, 2, 76], ⟨areaIndex (0, 1, 6), true, ((mkRat (309123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [26, 14, 8, 2, 77, 74], ⟨areaIndex (0, 5, 6), true, ((mkRat (61581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [49, 17, 78, 2, 55, 51, 73], ⟨areaIndex (4, 5, 9), true, ((mkRat (27529) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [27, 20, 78, 6, 55, 19, 79], ⟨areaIndex (4, 6, 9), true, ((mkRat (14929) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (849893147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244861832541) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [77, 26], ⟨areaIndex (0, 4, 6), true, ((mkRat (42891) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [17, 2, 78], ⟨areaIndex (0, 1, 6), true, ((mkRat (154581) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [8, 82, 81, 2, 26], ⟨areaIndex (0, 5, 6), true, ((mkRat (123217) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [17, 2, 83], ⟨areaIndex (0, 1, 6), true, ((mkRat (309217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [26, 14, 8, 2, 84, 81], ⟨areaIndex (0, 5, 6), true, ((mkRat (12323) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [49, 17, 85, 2, 55, 51, 80], ⟨areaIndex (4, 5, 9), true, ((mkRat (137649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [27, 20, 85, 6, 55, 19, 86], ⟨areaIndex (4, 6, 9), true, ((mkRat (119433) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [22, 87, 23], ⟨areaIndex (4, 6, 7), true, ((mkRat (305433) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 7 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 88 (4, 6, 7) true, [((mkRat (-305433) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩],
    [⟨0, 11, true, ((mkRat (755287) 1000000))⟩,
    ⟨1, 7, false, ((mkRat (28491) 50000))⟩],
    [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (28491) 50000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (755287) 1000000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))]⟩⟩

def bittt_node_rmpppppppmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-102312427451) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-4203307363) 50000000000)),
    .box (0, 4, 9) false ((mkRat (-207648957701) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (-100444388731) 500000000000)),
    .box (0, 5, 8) false ((mkRat (-68620085119) 1000000000000)),
    .box (0, 5, 9) false ((mkRat (-39388450953) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-7445488919) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (23377128159) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-18711357403) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-18457934599) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-265186571703) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-226446566463) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-1588330051) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-27766295911) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-47346418853) 250000000000)),
    .box (4, 5, 6) true ((mkRat (-8629412009) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-15595403609) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-32961906363) 500000000000)),
    .box (4, 6, 7) true ((mkRat (20883165001) 250000000000)),
    .box (5, 6, 7) true ((mkRat (85600981391) 1000000000000)),
    .box (5, 6, 8) true ((mkRat (37485918451) 1000000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true)],
   ⟨[], #[]⟩,
   ⟨[],
    [],
    [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (28491) 50000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (755287) 1000000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))]⟩⟩

def bittt_node_rmpppppppmStage0Input : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (578173) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))]

def bittt_node_rmpppppppmStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmpppppppmStage0SignData1 : List SignStep := (bittt_node_rmpppppppmStage0.signs.drop 0).take 8
def bittt_node_rmpppppppmStage0Facts1 : List SFact := bittt_node_rmpppppppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmStage0Facts0
theorem bittt_node_rmpppppppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts0 bittt_node_rmpppppppmStage0SignData1 = some bittt_node_rmpppppppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppppppmStage0SignData2 : List SignStep := (bittt_node_rmpppppppmStage0.signs.drop 8).take 8
def bittt_node_rmpppppppmStage0Facts2 : List SFact := bittt_node_rmpppppppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmStage0Facts1
theorem bittt_node_rmpppppppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts1 bittt_node_rmpppppppmStage0SignData2 = some bittt_node_rmpppppppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppppppmStage0SignData3 : List SignStep := (bittt_node_rmpppppppmStage0.signs.drop 16).take 8
def bittt_node_rmpppppppmStage0Facts3 : List SFact := bittt_node_rmpppppppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmStage0Facts2
theorem bittt_node_rmpppppppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts2 bittt_node_rmpppppppmStage0SignData3 = some bittt_node_rmpppppppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppppppmStage0SignData4 : List SignStep := (bittt_node_rmpppppppmStage0.signs.drop 24).take 8
def bittt_node_rmpppppppmStage0Facts4 : List SFact := bittt_node_rmpppppppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmStage0Facts3
theorem bittt_node_rmpppppppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts3 bittt_node_rmpppppppmStage0SignData4 = some bittt_node_rmpppppppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppppppmStage0SignData5 : List SignStep := (bittt_node_rmpppppppmStage0.signs.drop 32).take 8
def bittt_node_rmpppppppmStage0Facts5 : List SFact := bittt_node_rmpppppppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmStage0Facts4
theorem bittt_node_rmpppppppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts4 bittt_node_rmpppppppmStage0SignData5 = some bittt_node_rmpppppppmStage0Facts5 := by
  decide +kernel

def bittt_node_rmpppppppmStage0SignData6 : List SignStep := (bittt_node_rmpppppppmStage0.signs.drop 40).take 1
def bittt_node_rmpppppppmStage0Facts6 : List SFact := bittt_node_rmpppppppmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmStage0Facts5
theorem bittt_node_rmpppppppmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts5 bittt_node_rmpppppppmStage0SignData6 = some bittt_node_rmpppppppmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmpppppppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts0 bittt_node_rmpppppppmStage0.signs = some bittt_node_rmpppppppmStage0Facts6 := by
  let chunks := bittt_node_rmpppppppmStage0SignData1 ++ (bittt_node_rmpppppppmStage0SignData2 ++ (bittt_node_rmpppppppmStage0SignData3 ++ (bittt_node_rmpppppppmStage0SignData4 ++ (bittt_node_rmpppppppmStage0SignData5 ++ (bittt_node_rmpppppppmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmpppppppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts0 steps = some bittt_node_rmpppppppmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppppppmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppppppmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppppppmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppppppmStage0Signs4_checked (replaySigns_compose bittt_node_rmpppppppmStage0Signs5_checked (bittt_node_rmpppppppmStage0Signs6_checked))))))

theorem bittt_node_rmpppppppmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppppppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppppppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppppppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppppppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppppppmStage0.area.seeds (32,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmStage0Seeds_checked : bittt_node_rmpppppppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmStage0Seeds0_checked, bittt_node_rmpppppppmStage0Seeds1_checked, bittt_node_rmpppppppmStage0Seeds2_checked, bittt_node_rmpppppppmStage0Seeds3_checked, bittt_node_rmpppppppmStage0Seeds4_checked]

def bittt_node_rmpppppppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (705959) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (35260744519) 200000000000))⟩,
    ⟨34, true, ((mkRat (901885514973) 1000000000000))⟩,
    ⟨35, true, ((mkRat (52337601589) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (895777) 1000000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (395207) 1000000))⟩,
    ⟨35, false, ((mkRat (37751287) 50000000))⟩,
    ⟨38, false, ((mkRat (46935643689) 50000000000))⟩,
    ⟨47, false, ((mkRat (431535911) 500000000))⟩,
    ⟨48, false, ((mkRat (166002479) 250000000))⟩,
    ⟨123, false, ((mkRat (143678962381) 200000000000))⟩,
    ⟨134, false, ((mkRat (532010547773) 1000000000000))⟩,
    ⟨12, true, ((mkRat (362303) 1000000))⟩,
    ⟨15, false, ((mkRat (209207) 1000000))⟩,
    ⟨39, false, ((mkRat (752713) 1000000))⟩,
    ⟨49, false, ((mkRat (42317) 62500))⟩,
    ⟨135, true, ((mkRat (51129) 500000))⟩,
    ⟨136, true, ((mkRat (99551) 1000000))⟩,
    ⟨134, true, ((mkRat (48709) 200000))⟩,
    ⟨56, true, ((mkRat (14143) 125000))⟩,
    ⟨16, false, ((mkRat (807449) 1000000))⟩,
    ⟨16, true, ((mkRat (37393) 125000))⟩,
    ⟨49, true, ((mkRat (60543) 250000))⟩,
    ⟨39, true, ((mkRat (317813) 1000000))⟩,
    ⟨46, true, ((mkRat (91789) 500000))⟩,
    ⟨469, true, ((mkRat (2157) 20000))⟩,
    ⟨56, true, ((mkRat (56797) 500000))⟩,
    ⟨459, true, ((mkRat (111891) 1000000))⟩,
    ⟨16, false, ((mkRat (38971) 50000))⟩,
    ⟨469, true, ((mkRat (113701) 1000000))⟩,
    ⟨149, true, ((mkRat (63171) 500000))⟩,
    ⟨46, true, ((mkRat (51883) 250000))⟩,
    ⟨16, true, ((mkRat (149797) 500000))⟩,
    ⟨56, true, ((mkRat (14917) 125000))⟩,
    ⟨49, true, ((mkRat (262951) 1000000))⟩,
    ⟨16, true, ((mkRat (38167) 125000))⟩,
    ⟨56, true, ((mkRat (120687) 1000000))⟩,
    ⟨459, true, ((mkRat (66733) 500000))⟩,
    ⟨469, true, ((mkRat (59459) 500000))⟩,
    ⟨46, true, ((mkRat (52957) 250000))⟩,
    ⟨16, true, ((mkRat (306687) 1000000))⟩,
    ⟨56, true, ((mkRat (3813) 31250))⟩,
    ⟨16, true, ((mkRat (19251) 62500))⟩,
    ⟨56, true, ((mkRat (122329) 1000000))⟩,
    ⟨459, true, ((mkRat (137269) 1000000))⟩,
    ⟨469, true, ((mkRat (59693) 500000))⟩,
    ⟨46, true, ((mkRat (213687) 1000000))⟩,
    ⟨16, true, ((mkRat (308329) 1000000))⟩,
    ⟨56, true, ((mkRat (3071) 25000))⟩,
    ⟨16, true, ((mkRat (7721) 25000))⟩,
    ⟨56, true, ((mkRat (1537) 12500))⟩,
    ⟨459, true, ((mkRat (137613) 1000000))⟩,
    ⟨469, true, ((mkRat (29857) 250000))⟩,
    ⟨46, true, ((mkRat (214259) 1000000))⟩,
    ⟨16, true, ((mkRat (1931) 6250))⟩,
    ⟨56, true, ((mkRat (123123) 1000000))⟩,
    ⟨16, true, ((mkRat (309123) 1000000))⟩,
    ⟨56, true, ((mkRat (61581) 500000))⟩,
    ⟨459, true, ((mkRat (27529) 200000))⟩,
    ⟨469, true, ((mkRat (14929) 125000))⟩,
    ⟨46, true, ((mkRat (42891) 200000))⟩,
    ⟨16, true, ((mkRat (154581) 500000))⟩,
    ⟨56, true, ((mkRat (123217) 1000000))⟩,
    ⟨16, true, ((mkRat (309217) 1000000))⟩,
    ⟨56, true, ((mkRat (12323) 100000))⟩,
    ⟨459, true, ((mkRat (137649) 1000000))⟩,
    ⟨469, true, ((mkRat (119433) 1000000))⟩,
    ⟨467, true, ((mkRat (305433) 1000000))⟩]
theorem bittt_node_rmpppppppmStage0Records_eq : bittt_node_rmpppppppmStage0Records = bittt_node_rmpppppppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppppppmStage0Area0_checked :
    bittt_node_rmpppppppmStage0.area.checkSlice .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts6 bittt_node_rmpppppppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmStage0Area1_checked :
    bittt_node_rmpppppppmStage0.area.checkSlice .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts6 bittt_node_rmpppppppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmStage0Area2_checked :
    bittt_node_rmpppppppmStage0.area.checkSlice .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts6 bittt_node_rmpppppppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmStage0Area3_checked :
    bittt_node_rmpppppppmStage0.area.checkSlice .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts6 bittt_node_rmpppppppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmStage0Area4_checked :
    bittt_node_rmpppppppmStage0.area.checkSlice .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts6 bittt_node_rmpppppppmStage0Records (48,8) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmStage0Area_checked :
    bittt_node_rmpppppppmStage0.area.check .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppppppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 8)] bittt_node_rmpppppppmStage0Records_eq (by decide +kernel) bittt_node_rmpppppppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmStage0Area0_checked, bittt_node_rmpppppppmStage0Area1_checked, bittt_node_rmpppppppmStage0Area2_checked, bittt_node_rmpppppppmStage0Area3_checked, bittt_node_rmpppppppmStage0Area4_checked]

theorem bittt_node_rmpppppppmStage0Factors0_checked :
    (listSlice bittt_node_rmpppppppmStage0.coordinate.factors (0,2)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts6 bittt_node_rmpppppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmStage0Factors_checked : bittt_node_rmpppppppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts6 bittt_node_rmpppppppmStage0Records) = true := by
  apply list_all_of_slices [(0, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmStage0Factors0_checked]

def bittt_node_rmpppppppmStage0CutData1 : List Cut := (bittt_node_rmpppppppmStage0.coordinate.updates.drop 0).take 2
def bittt_node_rmpppppppmStage0CutBox1 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (28491) 50000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (755287) 1000000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))]
theorem bittt_node_rmpppppppmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0CutData1 = some bittt_node_rmpppppppmStage0CutBox1 := by
  decide +kernel

theorem bittt_node_rmpppppppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0.coordinate.updates = some bittt_node_rmpppppppmStage0.coordinate.final := by
  exact bittt_node_rmpppppppmStage0Cut1_checked

theorem bittt_node_rmpppppppmStage0Coordinate_checked :
    bittt_node_rmpppppppmStage0.coordinate.check .bittt bittt_node_rmpppppppmStage0Input bittt_node_rmpppppppmStage0Facts6 bittt_node_rmpppppppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppppppmStage0Factors_checked bittt_node_rmpppppppmStage0Cuts_checked

theorem bittt_node_rmpppppppmStage0_checked : bittt_node_rmpppppppmStage0.check .bittt bittt_node_rmpppppppmStage0Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppppppmStage0Signs_checked bittt_node_rmpppppppmStage0Area_checked (bittt_node_rmpppppppmStage0Records_eq ▸ bittt_node_rmpppppppmStage0Coordinate_checked)

def bittt_node_rmpppppppmStage1Input : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (28491) 50000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (755287) 1000000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))]

def bittt_node_rmpppppppmStage1Facts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmpppppppmStage1SignData1 : List SignStep := (bittt_node_rmpppppppmStage1.signs.drop 0).take 8
def bittt_node_rmpppppppmStage1Facts1 : List SFact := bittt_node_rmpppppppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmStage1Facts0
theorem bittt_node_rmpppppppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppppppmStage1Input bittt_node_rmpppppppmStage1Facts0 bittt_node_rmpppppppmStage1SignData1 = some bittt_node_rmpppppppmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppppppmStage1SignData2 : List SignStep := (bittt_node_rmpppppppmStage1.signs.drop 8).take 8
def bittt_node_rmpppppppmStage1Facts2 : List SFact := bittt_node_rmpppppppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmStage1Facts1
theorem bittt_node_rmpppppppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppppppmStage1Input bittt_node_rmpppppppmStage1Facts1 bittt_node_rmpppppppmStage1SignData2 = some bittt_node_rmpppppppmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppppppmStage1SignData3 : List SignStep := (bittt_node_rmpppppppmStage1.signs.drop 16).take 8
def bittt_node_rmpppppppmStage1Facts3 : List SFact := bittt_node_rmpppppppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmStage1Facts2
theorem bittt_node_rmpppppppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppppppmStage1Input bittt_node_rmpppppppmStage1Facts2 bittt_node_rmpppppppmStage1SignData3 = some bittt_node_rmpppppppmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppppppmStage1SignData4 : List SignStep := (bittt_node_rmpppppppmStage1.signs.drop 24).take 8
def bittt_node_rmpppppppmStage1Facts4 : List SFact := bittt_node_rmpppppppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmStage1Facts3
theorem bittt_node_rmpppppppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppppppmStage1Input bittt_node_rmpppppppmStage1Facts3 bittt_node_rmpppppppmStage1SignData4 = some bittt_node_rmpppppppmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppppppmStage1SignData5 : List SignStep := (bittt_node_rmpppppppmStage1.signs.drop 32).take 8
def bittt_node_rmpppppppmStage1Facts5 : List SFact := bittt_node_rmpppppppmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmStage1Facts4
theorem bittt_node_rmpppppppmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppppppmStage1Input bittt_node_rmpppppppmStage1Facts4 bittt_node_rmpppppppmStage1SignData5 = some bittt_node_rmpppppppmStage1Facts5 := by
  decide +kernel

def bittt_node_rmpppppppmStage1SignData6 : List SignStep := (bittt_node_rmpppppppmStage1.signs.drop 40).take 1
def bittt_node_rmpppppppmStage1Facts6 : List SFact := bittt_node_rmpppppppmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmStage1Facts5
theorem bittt_node_rmpppppppmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmpppppppmStage1Input bittt_node_rmpppppppmStage1Facts5 bittt_node_rmpppppppmStage1SignData6 = some bittt_node_rmpppppppmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmpppppppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppppppmStage1Input bittt_node_rmpppppppmStage1Facts0 bittt_node_rmpppppppmStage1.signs = some bittt_node_rmpppppppmStage1Facts6 := by
  let chunks := bittt_node_rmpppppppmStage1SignData1 ++ (bittt_node_rmpppppppmStage1SignData2 ++ (bittt_node_rmpppppppmStage1SignData3 ++ (bittt_node_rmpppppppmStage1SignData4 ++ (bittt_node_rmpppppppmStage1SignData5 ++ (bittt_node_rmpppppppmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmpppppppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppppppmStage1Input bittt_node_rmpppppppmStage1Facts0 steps = some bittt_node_rmpppppppmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppppppmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppppppmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppppppmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppppppmStage1Signs4_checked (replaySigns_compose bittt_node_rmpppppppmStage1Signs5_checked (bittt_node_rmpppppppmStage1Signs6_checked))))))

theorem bittt_node_rmpppppppmStage1Area_checked : bittt_node_rmpppppppmStage1.area.check .bittt bittt_node_rmpppppppmStage1Input bittt_node_rmpppppppmStage1Facts6 = true := by
  decide +kernel

theorem bittt_node_rmpppppppmStage1Factors_checked : bittt_node_rmpppppppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppppppmStage1Input bittt_node_rmpppppppmStage1Facts6 bittt_node_rmpppppppmStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmStage1Input bittt_node_rmpppppppmStage1.coordinate.updates = some bittt_node_rmpppppppmStage1.coordinate.final := by
  rfl

theorem bittt_node_rmpppppppmStage1Coordinate_checked :
    bittt_node_rmpppppppmStage1.coordinate.check .bittt bittt_node_rmpppppppmStage1Input bittt_node_rmpppppppmStage1Facts6 bittt_node_rmpppppppmStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppppppmStage1Factors_checked bittt_node_rmpppppppmStage1Cuts_checked

theorem bittt_node_rmpppppppmStage1_checked : bittt_node_rmpppppppmStage1.check .bittt bittt_node_rmpppppppmStage1Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppppppmStage1Signs_checked bittt_node_rmpppppppmStage1Area_checked (bittt_node_rmpppppppmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
