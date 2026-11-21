module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppppppmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppppppmmStage0 : Stage :=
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
   ⟨[(.floor (0, 1, 3) false, ((mkRat (705959) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (187205501661) 500000000000))),
    (.floor (0, 2, 5) true, ((mkRat (35260744519) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (901885514973) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (52337601589) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (468451471091) 1000000000000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (895777) 1000000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (395207) 1000000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (48551711) 50000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (37751287) 50000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (46935643689) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (431535911) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (663593927) 1000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (143678962381) 200000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (532010547773) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (739967) 1000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [16, 5, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (362303) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [34, 18, 11], ⟨areaIndex (0, 1, 5), false, ((mkRat (209207) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [38, 28, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (752713) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [39, 30, 13], ⟨areaIndex (0, 4, 9), false, ((mkRat (42317) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [15, 2, 16, 0, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (51129) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [26, 0, 48, 8, 37], ⟨areaIndex (1, 3, 6), true, ((mkRat (99551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 1, 19, 6, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (243697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [29, 1, 19, 12, 40], ⟨areaIndex (1, 4, 7), true, ((mkRat (6547) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [7, 17, 26, 44, 8, 16, 41], ⟨areaIndex (0, 5, 6), true, ((mkRat (14143) 125000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 27, 51, 10, 3, 25, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (138707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [49, 8, 33], ⟨areaIndex (0, 1, 6), false, ((mkRat (807449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 52], ⟨areaIndex (0, 1, 6), true, ((mkRat (37393) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [23, 6, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (317813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (60543) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 6, 47], ⟨areaIndex (0, 3, 9), true, ((mkRat (317813) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [55, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (91789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [33, 49, 8, 55, 57, 20, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (2157) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 18, 11, 2, 55, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (56797) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [54, 21, 61, 2, 57, 20, 60], ⟨areaIndex (4, 5, 9), true, ((mkRat (111891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [35, 22, 13, 4, 1, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (338297) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [37, 26, 61, 8, 33, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (38971) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [37, 26, 61, 8, 57, 25, 62], ⟨areaIndex (4, 6, 9), true, ((mkRat (113701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 28, 14, 58, 1, 50, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (126357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [43, 27, 22, 53, 19, 24, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (14547) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (849893147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244861832541) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [55, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (51883) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [21, 2, 61], ⟨areaIndex (0, 1, 6), true, ((mkRat (149797) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 28, 67], ⟨areaIndex (3, 4, 8), true, ((mkRat (37797) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [11, 69, 68, 2, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (14917) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [70, 1, 19, 6, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (10141) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 66, 6, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (262977) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [72, 13, 25, 3, 66, 56, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (148629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (38167) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 6, 63], ⟨areaIndex (0, 3, 9), true, ((mkRat (318291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 18, 11, 2, 75, 68], ⟨areaIndex (0, 5, 6), true, ((mkRat (120687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 21, 77, 2, 73, 66, 65], ⟨areaIndex (4, 5, 9), true, ((mkRat (4171) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [37, 26, 77, 8, 73, 25, 78], ⟨areaIndex (4, 6, 9), true, ((mkRat (118921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 28, 14, 76, 1, 72, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (12733) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [43, 27, 22, 74, 19, 70, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (59657) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (849893147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244861832541) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [75, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (52957) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [21, 2, 77], ⟨areaIndex (0, 1, 6), true, ((mkRat (306687) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 28, 81], ⟨areaIndex (3, 4, 8), true, ((mkRat (152657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [11, 83, 82, 2, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (3813) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [25, 0, 72, 76, 36], ⟨areaIndex (1, 3, 9), true, ((mkRat (75357) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [84, 1, 19, 6, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (254761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 80, 6, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (132313) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 85], ⟨areaIndex (0, 1, 6), true, ((mkRat (19251) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 18, 11, 2, 89, 82], ⟨areaIndex (0, 5, 6), true, ((mkRat (122329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 21, 90, 2, 88, 80, 79], ⟨areaIndex (4, 5, 9), true, ((mkRat (68813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [37, 26, 90, 8, 88, 25, 91], ⟨areaIndex (4, 6, 9), true, ((mkRat (29909) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 28, 14, 76, 1, 87, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (127453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [43, 27, 22, 86, 19, 84, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (119683) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (849893147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244861832541) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [89, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (213687) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [21, 2, 90], ⟨areaIndex (0, 1, 6), true, ((mkRat (308329) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 28, 94], ⟨areaIndex (3, 4, 8), true, ((mkRat (305683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [11, 96, 95, 2, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (3071) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [25, 0, 87, 76, 36], ⟨areaIndex (1, 3, 9), true, ((mkRat (151119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [97, 1, 19, 6, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (63729) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 93, 6, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (52967) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 98], ⟨areaIndex (0, 1, 6), true, ((mkRat (7721) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 18, 11, 2, 102, 95], ⟨areaIndex (0, 5, 6), true, ((mkRat (1537) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 21, 103, 2, 101, 93, 92], ⟨areaIndex (4, 5, 9), true, ((mkRat (69097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [37, 26, 103, 8, 101, 25, 104], ⟨areaIndex (4, 6, 9), true, ((mkRat (29933) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 28, 14, 76, 1, 100, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (31867) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [43, 27, 22, 99, 19, 97, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (11973) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (849893147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244861832541) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [102, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (214259) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [21, 2, 103], ⟨areaIndex (0, 1, 6), true, ((mkRat (1931) 6250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 28, 107], ⟨areaIndex (3, 4, 8), true, ((mkRat (30573) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [11, 109, 108, 2, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (123123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [25, 0, 100, 76, 36], ⟨areaIndex (1, 3, 9), true, ((mkRat (15117) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [110, 1, 19, 6, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (31867) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 106, 6, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (13243) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 111], ⟨areaIndex (0, 1, 6), true, ((mkRat (309123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 18, 11, 2, 115, 108], ⟨areaIndex (0, 5, 6), true, ((mkRat (61581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 21, 116, 2, 114, 106, 105], ⟨areaIndex (4, 5, 9), true, ((mkRat (138271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [37, 26, 116, 8, 114, 25, 117], ⟨areaIndex (4, 6, 9), true, ((mkRat (23949) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 28, 14, 76, 1, 113, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (12747) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [43, 27, 22, 112, 19, 110, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (14967) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (849893147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244861832541) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [115, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (42891) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [21, 2, 116], ⟨areaIndex (0, 1, 6), true, ((mkRat (154581) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 28, 120], ⟨areaIndex (3, 4, 8), true, ((mkRat (38217) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [11, 122, 121, 2, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (123217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [123, 0, 113, 9, 36], ⟨areaIndex (1, 3, 8), true, ((mkRat (202239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 119, 6, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (264863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 124], ⟨areaIndex (0, 1, 6), true, ((mkRat (309217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 18, 11, 2, 127, 121], ⟨areaIndex (0, 5, 6), true, ((mkRat (12323) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [34, 18, 11, 2, 9, 125, 123], ⟨areaIndex (3, 5, 8), true, ((mkRat (210169) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 21, 128, 2, 126, 119, 118], ⟨areaIndex (4, 5, 9), true, ((mkRat (138281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [37, 26, 128, 8, 9, 129], ⟨areaIndex (3, 6, 8), true, ((mkRat (68629) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [37, 26, 128, 8, 126, 25, 130], ⟨areaIndex (4, 6, 9), true, ((mkRat (59873) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [30, 132, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (152873) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 123 (3, 4, 8) false, [((mkRat (-163217) 125000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 120 (4, 8, 9) false, [((mkRat (-14967) 125000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 25 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 133 (4, 6, 7) true, [((mkRat (-152873) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 131 (3, 6, 8) false, [((mkRat (-68629) 500000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 9 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩],
    [⟨0, 10, true, ((mkRat (310077) 500000))⟩,
    ⟨1, 13, false, ((mkRat (798871) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (544587) 1000000))⟩,
    ⟨3, 7, false, ((mkRat (113877) 200000))⟩,
    ⟨4, 6, false, ((mkRat (439821) 500000))⟩,
    ⟨5, 11, true, ((mkRat (47399) 62500))⟩],
    [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (439821) 500000)), ((mkRat (125107) 1000000), (mkRat (113877) 200000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798871) 1000000))]⟩⟩

def bittt_node_rmpppppppmmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-102312427451) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-16847612461) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-228867588703) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (-100444388731) 500000000000)),
    .box (0, 5, 8) false ((mkRat (-41330329203) 500000000000)),
    .box (0, 5, 9) false ((mkRat (-3566947077) 40000000000)),
    .box (1, 2, 9) true ((mkRat (-21674488919) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (23233117659) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-27256016619) 500000000000)),
    .box (1, 8, 9) false ((mkRat (40613436811) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-18457934599) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-265186571703) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-240999374259) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-17233966153) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-27766295911) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-3238142439) 15625000000)),
    .box (4, 5, 6) true ((mkRat (-34598557601) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-15595403609) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-72561745091) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (40339830463) 500000000000)),
    .box (5, 6, 7) true ((mkRat (85206436391) 1000000000000)),
    .box (5, 6, 8) true ((mkRat (36886724831) 1000000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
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
   ⟨[(.floor (0, 1, 3) false, ((mkRat (705959) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (218901648843) 500000000000))),
    (.floor (0, 1, 9) false, ((mkRat (384456093933) 1000000000000))),
    (.floor (0, 2, 5) true, ((mkRat (35260744519) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (901885514973) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (52337601589) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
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
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (895777) 1000000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (395207) 1000000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (48551711) 50000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (37751287) 50000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (23390390293) 25000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (37116598883) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (431535911) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (82841233) 125000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (143678962381) 200000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (532010547773) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (739967) 1000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [16, 6, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (362303) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [34, 18, 12], ⟨areaIndex (0, 1, 5), false, ((mkRat (209207) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [40, 30, 13], ⟨areaIndex (0, 4, 9), false, ((mkRat (42317) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [15, 2, 16, 0, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (51129) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [26, 0, 48, 9, 37], ⟨areaIndex (1, 3, 6), true, ((mkRat (99551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 1, 19, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (48803) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 17, 26, 45, 9, 16, 42], ⟨areaIndex (0, 5, 6), true, ((mkRat (14143) 125000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 28, 19, 11, 4, 25, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (139739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [49, 9, 33], ⟨areaIndex (0, 1, 6), false, ((mkRat (807449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 51], ⟨areaIndex (0, 1, 6), true, ((mkRat (37393) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [23, 7, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (317813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 7, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (252553) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 7, 47], ⟨areaIndex (0, 3, 9), true, ((mkRat (317813) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [54, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (91789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [33, 49, 9, 54, 56, 20, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (108883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 18, 12, 2, 54, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (56797) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [53, 21, 60, 2, 56, 20, 59], ⟨areaIndex (4, 5, 9), true, ((mkRat (56603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [35, 22, 13, 5, 1, 40], ⟨areaIndex (0, 4, 9), false, ((mkRat (338297) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [37, 26, 60, 9, 33, 46], ⟨areaIndex (0, 1, 6), false, ((mkRat (38971) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [37, 26, 60, 9, 56, 25, 61], ⟨areaIndex (4, 6, 9), true, ((mkRat (115141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 28, 14, 57, 1, 50, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (126499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [44, 27, 22, 52, 19, 24, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (14547) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (844737147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244103794843) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [54, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (51883) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [21, 2, 60], ⟨areaIndex (0, 1, 6), true, ((mkRat (149797) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 28, 66], ⟨areaIndex (3, 4, 8), true, ((mkRat (37797) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 68, 67, 2, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (14917) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [69, 1, 19, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (7933) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 65, 7, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (263217) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [71, 13, 25, 3, 65, 55, 40], ⟨areaIndex (1, 3, 9), true, ((mkRat (148717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 70], ⟨areaIndex (0, 1, 6), true, ((mkRat (38167) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 7, 62], ⟨areaIndex (0, 3, 9), true, ((mkRat (318291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 18, 12, 2, 74, 67], ⟨areaIndex (0, 5, 6), true, ((mkRat (120687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [63, 21, 76, 2, 72, 65, 64], ⟨areaIndex (4, 5, 9), true, ((mkRat (16821) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [37, 26, 76, 9, 72, 25, 77], ⟨areaIndex (4, 6, 9), true, ((mkRat (59543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 28, 14, 75, 1, 71, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (127477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [44, 27, 22, 73, 19, 69, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (59657) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (844737147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244103794843) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [74, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (52957) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [21, 2, 76], ⟨areaIndex (0, 1, 6), true, ((mkRat (306687) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 28, 80], ⟨areaIndex (3, 4, 8), true, ((mkRat (152657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 82, 81, 2, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (3813) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [25, 0, 71, 75, 36], ⟨areaIndex (1, 3, 9), true, ((mkRat (75411) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [83, 1, 19, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (255093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 79, 7, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (2119) 8000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 84], ⟨areaIndex (0, 1, 6), true, ((mkRat (19251) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 18, 12, 2, 88, 81], ⟨areaIndex (0, 5, 6), true, ((mkRat (122329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [63, 21, 89, 2, 87, 79, 78], ⟨areaIndex (4, 5, 9), true, ((mkRat (68899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [37, 26, 89, 9, 87, 25, 90], ⟨areaIndex (4, 6, 9), true, ((mkRat (14961) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 28, 14, 75, 1, 86, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (319) 2500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [44, 27, 22, 85, 19, 83, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (119683) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (844737147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244103794843) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [88, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (213687) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [21, 2, 89], ⟨areaIndex (0, 1, 6), true, ((mkRat (308329) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 28, 93], ⟨areaIndex (3, 4, 8), true, ((mkRat (305683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 95, 94, 2, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (3071) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [25, 0, 86, 75, 36], ⟨areaIndex (1, 3, 9), true, ((mkRat (37807) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [96, 1, 19, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (15953) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 92, 7, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (66271) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 97], ⟨areaIndex (0, 1, 6), true, ((mkRat (7721) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 18, 12, 2, 101, 94], ⟨areaIndex (0, 5, 6), true, ((mkRat (1537) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [63, 21, 102, 2, 100, 92, 91], ⟨areaIndex (4, 5, 9), true, ((mkRat (34571) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [37, 26, 102, 9, 100, 25, 103], ⟨areaIndex (4, 6, 9), true, ((mkRat (59887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 28, 14, 75, 1, 99, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (25523) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [44, 27, 22, 98, 19, 96, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (11973) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (844737147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244103794843) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [101, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (214259) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [21, 2, 102], ⟨areaIndex (0, 1, 6), true, ((mkRat (1931) 6250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 28, 106], ⟨areaIndex (3, 4, 8), true, ((mkRat (30573) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 108, 107, 2, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (123123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [25, 0, 99, 75, 36], ⟨areaIndex (1, 3, 9), true, ((mkRat (151279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [109, 1, 19, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (63817) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 105, 7, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (265109) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 110], ⟨areaIndex (0, 1, 6), true, ((mkRat (309123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 18, 12, 2, 114, 107], ⟨areaIndex (0, 5, 6), true, ((mkRat (61581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [63, 21, 115, 2, 113, 105, 104], ⟨areaIndex (4, 5, 9), true, ((mkRat (69177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [37, 26, 115, 9, 113, 25, 116], ⟨areaIndex (4, 6, 9), true, ((mkRat (23957) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 28, 14, 75, 1, 112, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (127617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [44, 27, 22, 111, 19, 109, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (14967) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (844737147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244103794843) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [114, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (42891) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [21, 2, 115], ⟨areaIndex (0, 1, 6), true, ((mkRat (154581) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 28, 119], ⟨areaIndex (3, 4, 8), true, ((mkRat (38217) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 121, 120, 2, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (123217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [122, 1, 19, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (25527) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 1, 118, 7, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (265113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 123], ⟨areaIndex (0, 1, 6), true, ((mkRat (309217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 18, 12, 2, 126, 120], ⟨areaIndex (0, 5, 6), true, ((mkRat (12323) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [63, 21, 127, 2, 125, 118, 117], ⟨areaIndex (4, 5, 9), true, ((mkRat (138363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [37, 26, 127, 9, 125, 25, 128], ⟨areaIndex (4, 6, 9), true, ((mkRat (119787) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (844737147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244103794843) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [126, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (214521) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [21, 2, 127], ⟨areaIndex (0, 1, 6), true, ((mkRat (30923) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [30, 129, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (305787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 131, 130, 2, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (7703) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [122, 0, 124, 10, 36], ⟨areaIndex (1, 3, 8), true, ((mkRat (404717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 133], ⟨areaIndex (0, 1, 6), true, ((mkRat (4832) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [34, 18, 12, 2, 135, 130], ⟨areaIndex (0, 5, 6), true, ((mkRat (123253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [34, 18, 12, 2, 10, 134, 122], ⟨areaIndex (3, 5, 8), true, ((mkRat (210197) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [37, 26, 136, 9, 10, 137], ⟨areaIndex (3, 6, 8), true, ((mkRat (27453) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 132 (4, 6, 7) true, [((mkRat (-305787) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 138 (3, 6, 8) false, [((mkRat (-27453) 200000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩],
    [⟨0, 7, false, ((mkRat (569329) 1000000))⟩,
    ⟨1, 6, false, ((mkRat (54977) 62500))⟩],
    [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (54977) 62500)), ((mkRat (125107) 1000000), (mkRat (569329) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798871) 1000000))]⟩⟩

def bittt_node_rmpppppppmmStage0Input : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (28491) 50000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (755287) 1000000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))]

def bittt_node_rmpppppppmmStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmpppppppmmStage0SignData1 : List SignStep := (bittt_node_rmpppppppmmStage0.signs.drop 0).take 8
def bittt_node_rmpppppppmmStage0Facts1 : List SFact := bittt_node_rmpppppppmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmStage0Facts0
theorem bittt_node_rmpppppppmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts0 bittt_node_rmpppppppmmStage0SignData1 = some bittt_node_rmpppppppmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppppppmmStage0SignData2 : List SignStep := (bittt_node_rmpppppppmmStage0.signs.drop 8).take 8
def bittt_node_rmpppppppmmStage0Facts2 : List SFact := bittt_node_rmpppppppmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmStage0Facts1
theorem bittt_node_rmpppppppmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts1 bittt_node_rmpppppppmmStage0SignData2 = some bittt_node_rmpppppppmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppppppmmStage0SignData3 : List SignStep := (bittt_node_rmpppppppmmStage0.signs.drop 16).take 8
def bittt_node_rmpppppppmmStage0Facts3 : List SFact := bittt_node_rmpppppppmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmStage0Facts2
theorem bittt_node_rmpppppppmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts2 bittt_node_rmpppppppmmStage0SignData3 = some bittt_node_rmpppppppmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppppppmmStage0SignData4 : List SignStep := (bittt_node_rmpppppppmmStage0.signs.drop 24).take 8
def bittt_node_rmpppppppmmStage0Facts4 : List SFact := bittt_node_rmpppppppmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmStage0Facts3
theorem bittt_node_rmpppppppmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts3 bittt_node_rmpppppppmmStage0SignData4 = some bittt_node_rmpppppppmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppppppmmStage0SignData5 : List SignStep := (bittt_node_rmpppppppmmStage0.signs.drop 32).take 8
def bittt_node_rmpppppppmmStage0Facts5 : List SFact := bittt_node_rmpppppppmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmStage0Facts4
theorem bittt_node_rmpppppppmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts4 bittt_node_rmpppppppmmStage0SignData5 = some bittt_node_rmpppppppmmStage0Facts5 := by
  decide +kernel

def bittt_node_rmpppppppmmStage0SignData6 : List SignStep := (bittt_node_rmpppppppmmStage0.signs.drop 40).take 1
def bittt_node_rmpppppppmmStage0Facts6 : List SFact := bittt_node_rmpppppppmmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmStage0Facts5
theorem bittt_node_rmpppppppmmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts5 bittt_node_rmpppppppmmStage0SignData6 = some bittt_node_rmpppppppmmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts0 bittt_node_rmpppppppmmStage0.signs = some bittt_node_rmpppppppmmStage0Facts6 := by
  let chunks := bittt_node_rmpppppppmmStage0SignData1 ++ (bittt_node_rmpppppppmmStage0SignData2 ++ (bittt_node_rmpppppppmmStage0SignData3 ++ (bittt_node_rmpppppppmmStage0SignData4 ++ (bittt_node_rmpppppppmmStage0SignData5 ++ (bittt_node_rmpppppppmmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmpppppppmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts0 steps = some bittt_node_rmpppppppmmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppppppmmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppppppmmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppppppmmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppppppmmStage0Signs4_checked (replaySigns_compose bittt_node_rmpppppppmmStage0Signs5_checked (bittt_node_rmpppppppmmStage0Signs6_checked))))))

theorem bittt_node_rmpppppppmmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppppppmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppppppmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppppppmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppppppmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppppppmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppppppmmStage0.area.seeds (40,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Seeds_checked : bittt_node_rmpppppppmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmStage0Seeds0_checked, bittt_node_rmpppppppmmStage0Seeds1_checked, bittt_node_rmpppppppmmStage0Seeds2_checked, bittt_node_rmpppppppmmStage0Seeds3_checked, bittt_node_rmpppppppmmStage0Seeds4_checked, bittt_node_rmpppppppmmStage0Seeds5_checked]

def bittt_node_rmpppppppmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (705959) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (187205501661) 500000000000))⟩,
    ⟨25, true, ((mkRat (35260744519) 200000000000))⟩,
    ⟨34, true, ((mkRat (901885514973) 1000000000000))⟩,
    ⟨35, true, ((mkRat (52337601589) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (468451471091) 1000000000000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (895777) 1000000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (395207) 1000000))⟩,
    ⟨17, false, (1)⟩,
    ⟨34, false, ((mkRat (48551711) 50000000))⟩,
    ⟨35, false, ((mkRat (37751287) 50000000))⟩,
    ⟨38, false, ((mkRat (46935643689) 50000000000))⟩,
    ⟨47, false, ((mkRat (431535911) 500000000))⟩,
    ⟨48, false, ((mkRat (663593927) 1000000000))⟩,
    ⟨123, false, ((mkRat (143678962381) 200000000000))⟩,
    ⟨134, false, ((mkRat (532010547773) 1000000000000))⟩,
    ⟨137, false, ((mkRat (739967) 1000000))⟩,
    ⟨12, true, ((mkRat (362303) 1000000))⟩,
    ⟨15, false, ((mkRat (209207) 1000000))⟩,
    ⟨39, false, ((mkRat (752713) 1000000))⟩,
    ⟨49, false, ((mkRat (42317) 62500))⟩,
    ⟨135, true, ((mkRat (51129) 500000))⟩,
    ⟨136, true, ((mkRat (99551) 1000000))⟩,
    ⟨134, true, ((mkRat (243697) 1000000))⟩,
    ⟨147, true, ((mkRat (6547) 62500))⟩,
    ⟨56, true, ((mkRat (14143) 125000))⟩,
    ⟨139, true, ((mkRat (138707) 1000000))⟩,
    ⟨16, false, ((mkRat (807449) 1000000))⟩,
    ⟨16, true, ((mkRat (37393) 125000))⟩,
    ⟨37, true, ((mkRat (317813) 1000000))⟩,
    ⟨49, true, ((mkRat (60543) 250000))⟩,
    ⟨39, true, ((mkRat (317813) 1000000))⟩,
    ⟨46, true, ((mkRat (91789) 500000))⟩,
    ⟨469, true, ((mkRat (2157) 20000))⟩,
    ⟨56, true, ((mkRat (56797) 500000))⟩,
    ⟨459, true, ((mkRat (111891) 1000000))⟩,
    ⟨49, false, ((mkRat (338297) 500000))⟩,
    ⟨16, false, ((mkRat (38971) 50000))⟩,
    ⟨469, true, ((mkRat (113701) 1000000))⟩,
    ⟨149, true, ((mkRat (126357) 1000000))⟩,
    ⟨489, true, ((mkRat (14547) 125000))⟩,
    ⟨46, true, ((mkRat (51883) 250000))⟩,
    ⟨16, true, ((mkRat (149797) 500000))⟩,
    ⟨348, true, ((mkRat (37797) 125000))⟩,
    ⟨56, true, ((mkRat (14917) 125000))⟩,
    ⟨134, true, ((mkRat (10141) 40000))⟩,
    ⟨49, true, ((mkRat (262977) 1000000))⟩,
    ⟨139, true, ((mkRat (148629) 1000000))⟩,
    ⟨16, true, ((mkRat (38167) 125000))⟩,
    ⟨39, true, ((mkRat (318291) 1000000))⟩,
    ⟨56, true, ((mkRat (120687) 1000000))⟩,
    ⟨459, true, ((mkRat (4171) 31250))⟩,
    ⟨469, true, ((mkRat (118921) 1000000))⟩,
    ⟨149, true, ((mkRat (12733) 100000))⟩,
    ⟨489, true, ((mkRat (59657) 500000))⟩,
    ⟨46, true, ((mkRat (52957) 250000))⟩,
    ⟨16, true, ((mkRat (306687) 1000000))⟩,
    ⟨348, true, ((mkRat (152657) 500000))⟩,
    ⟨56, true, ((mkRat (3813) 31250))⟩,
    ⟨139, true, ((mkRat (75357) 500000))⟩,
    ⟨134, true, ((mkRat (254761) 1000000))⟩,
    ⟨49, true, ((mkRat (132313) 500000))⟩,
    ⟨16, true, ((mkRat (19251) 62500))⟩,
    ⟨56, true, ((mkRat (122329) 1000000))⟩,
    ⟨459, true, ((mkRat (68813) 500000))⟩,
    ⟨469, true, ((mkRat (29909) 250000))⟩,
    ⟨149, true, ((mkRat (127453) 1000000))⟩,
    ⟨489, true, ((mkRat (119683) 1000000))⟩,
    ⟨46, true, ((mkRat (213687) 1000000))⟩,
    ⟨16, true, ((mkRat (308329) 1000000))⟩,
    ⟨348, true, ((mkRat (305683) 1000000))⟩,
    ⟨56, true, ((mkRat (3071) 25000))⟩,
    ⟨139, true, ((mkRat (151119) 1000000))⟩,
    ⟨134, true, ((mkRat (63729) 250000))⟩,
    ⟨49, true, ((mkRat (52967) 200000))⟩,
    ⟨16, true, ((mkRat (7721) 25000))⟩,
    ⟨56, true, ((mkRat (1537) 12500))⟩,
    ⟨459, true, ((mkRat (69097) 500000))⟩,
    ⟨469, true, ((mkRat (29933) 250000))⟩,
    ⟨149, true, ((mkRat (31867) 250000))⟩,
    ⟨489, true, ((mkRat (11973) 100000))⟩,
    ⟨46, true, ((mkRat (214259) 1000000))⟩,
    ⟨16, true, ((mkRat (1931) 6250))⟩,
    ⟨348, true, ((mkRat (30573) 100000))⟩,
    ⟨56, true, ((mkRat (123123) 1000000))⟩,
    ⟨139, true, ((mkRat (15117) 100000))⟩,
    ⟨134, true, ((mkRat (31867) 125000))⟩,
    ⟨49, true, ((mkRat (13243) 50000))⟩,
    ⟨16, true, ((mkRat (309123) 1000000))⟩,
    ⟨56, true, ((mkRat (61581) 500000))⟩,
    ⟨459, true, ((mkRat (138271) 1000000))⟩,
    ⟨469, true, ((mkRat (23949) 200000))⟩,
    ⟨149, true, ((mkRat (12747) 100000))⟩,
    ⟨489, true, ((mkRat (14967) 125000))⟩,
    ⟨46, true, ((mkRat (42891) 200000))⟩,
    ⟨16, true, ((mkRat (154581) 500000))⟩,
    ⟨348, true, ((mkRat (38217) 125000))⟩,
    ⟨56, true, ((mkRat (123217) 1000000))⟩,
    ⟨138, true, ((mkRat (202239) 500000))⟩,
    ⟨49, true, ((mkRat (264863) 1000000))⟩,
    ⟨16, true, ((mkRat (309217) 1000000))⟩,
    ⟨56, true, ((mkRat (12323) 100000))⟩,
    ⟨358, true, ((mkRat (210169) 500000))⟩,
    ⟨459, true, ((mkRat (138281) 1000000))⟩,
    ⟨368, true, ((mkRat (68629) 500000))⟩,
    ⟨469, true, ((mkRat (59873) 500000))⟩,
    ⟨467, true, ((mkRat (152873) 500000))⟩]
theorem bittt_node_rmpppppppmmStage0Records_eq : bittt_node_rmpppppppmmStage0Records = bittt_node_rmpppppppmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppppppmmStage0Area0_checked :
    bittt_node_rmpppppppmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 bittt_node_rmpppppppmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Area1_checked :
    bittt_node_rmpppppppmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 bittt_node_rmpppppppmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Area2_checked :
    bittt_node_rmpppppppmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 bittt_node_rmpppppppmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Area3_checked :
    bittt_node_rmpppppppmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 bittt_node_rmpppppppmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Area4_checked :
    bittt_node_rmpppppppmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 bittt_node_rmpppppppmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Area5_checked :
    bittt_node_rmpppppppmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 bittt_node_rmpppppppmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Area6_checked :
    bittt_node_rmpppppppmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 bittt_node_rmpppppppmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Area7_checked :
    bittt_node_rmpppppppmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 bittt_node_rmpppppppmmStage0Records (84,6) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Area_checked :
    bittt_node_rmpppppppmmStage0.area.check .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppppppmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 6)] bittt_node_rmpppppppmmStage0Records_eq (by decide +kernel) bittt_node_rmpppppppmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmStage0Area0_checked, bittt_node_rmpppppppmmStage0Area1_checked, bittt_node_rmpppppppmmStage0Area2_checked, bittt_node_rmpppppppmmStage0Area3_checked, bittt_node_rmpppppppmmStage0Area4_checked, bittt_node_rmpppppppmmStage0Area5_checked, bittt_node_rmpppppppmmStage0Area6_checked, bittt_node_rmpppppppmmStage0Area7_checked]

theorem bittt_node_rmpppppppmmStage0Factors0_checked :
    (listSlice bittt_node_rmpppppppmmStage0.coordinate.factors (0,6)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 bittt_node_rmpppppppmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Factors_checked : bittt_node_rmpppppppmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 bittt_node_rmpppppppmmStage0Records) = true := by
  apply list_all_of_slices [(0, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmStage0Factors0_checked]

def bittt_node_rmpppppppmmStage0CutData1 : List Cut := (bittt_node_rmpppppppmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppppppmmStage0CutBox1 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (439821) 500000)), ((mkRat (125107) 1000000), (mkRat (113877) 200000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (755287) 1000000), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798871) 1000000))]
theorem bittt_node_rmpppppppmmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0CutData1 = some bittt_node_rmpppppppmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppppppmmStage0CutData2 : List Cut := (bittt_node_rmpppppppmmStage0.coordinate.updates.drop 5).take 1
def bittt_node_rmpppppppmmStage0CutBox2 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (439821) 500000)), ((mkRat (125107) 1000000), (mkRat (113877) 200000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798871) 1000000))]
theorem bittt_node_rmpppppppmmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmStage0CutBox1 bittt_node_rmpppppppmmStage0CutData2 = some bittt_node_rmpppppppmmStage0CutBox2 := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0.coordinate.updates = some bittt_node_rmpppppppmmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppppppmmStage0CutData1 ++ (bittt_node_rmpppppppmmStage0CutData2)
  have hUpdates : chunks = bittt_node_rmpppppppmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppppppmmStage0CutBox2 = bittt_node_rmpppppppmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmStage0Input updates = some bittt_node_rmpppppppmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppppppmmStage0Cut1_checked (bittt_node_rmpppppppmmStage0Cut2_checked)))

theorem bittt_node_rmpppppppmmStage0Coordinate_checked :
    bittt_node_rmpppppppmmStage0.coordinate.check .bittt bittt_node_rmpppppppmmStage0Input bittt_node_rmpppppppmmStage0Facts6 bittt_node_rmpppppppmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppppppmmStage0Factors_checked bittt_node_rmpppppppmmStage0Cuts_checked

theorem bittt_node_rmpppppppmmStage0_checked : bittt_node_rmpppppppmmStage0.check .bittt bittt_node_rmpppppppmmStage0Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppppppmmStage0Signs_checked bittt_node_rmpppppppmmStage0Area_checked (bittt_node_rmpppppppmmStage0Records_eq ▸ bittt_node_rmpppppppmmStage0Coordinate_checked)

def bittt_node_rmpppppppmmStage1Input : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (439821) 500000)), ((mkRat (125107) 1000000), (mkRat (113877) 200000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798871) 1000000))]

def bittt_node_rmpppppppmmStage1Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmpppppppmmStage1SignData1 : List SignStep := (bittt_node_rmpppppppmmStage1.signs.drop 0).take 8
def bittt_node_rmpppppppmmStage1Facts1 : List SFact := bittt_node_rmpppppppmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmStage1Facts0
theorem bittt_node_rmpppppppmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts0 bittt_node_rmpppppppmmStage1SignData1 = some bittt_node_rmpppppppmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppppppmmStage1SignData2 : List SignStep := (bittt_node_rmpppppppmmStage1.signs.drop 8).take 8
def bittt_node_rmpppppppmmStage1Facts2 : List SFact := bittt_node_rmpppppppmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmStage1Facts1
theorem bittt_node_rmpppppppmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts1 bittt_node_rmpppppppmmStage1SignData2 = some bittt_node_rmpppppppmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppppppmmStage1SignData3 : List SignStep := (bittt_node_rmpppppppmmStage1.signs.drop 16).take 8
def bittt_node_rmpppppppmmStage1Facts3 : List SFact := bittt_node_rmpppppppmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmStage1Facts2
theorem bittt_node_rmpppppppmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts2 bittt_node_rmpppppppmmStage1SignData3 = some bittt_node_rmpppppppmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppppppmmStage1SignData4 : List SignStep := (bittt_node_rmpppppppmmStage1.signs.drop 24).take 8
def bittt_node_rmpppppppmmStage1Facts4 : List SFact := bittt_node_rmpppppppmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmStage1Facts3
theorem bittt_node_rmpppppppmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts3 bittt_node_rmpppppppmmStage1SignData4 = some bittt_node_rmpppppppmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppppppmmStage1SignData5 : List SignStep := (bittt_node_rmpppppppmmStage1.signs.drop 32).take 8
def bittt_node_rmpppppppmmStage1Facts5 : List SFact := bittt_node_rmpppppppmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmStage1Facts4
theorem bittt_node_rmpppppppmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts4 bittt_node_rmpppppppmmStage1SignData5 = some bittt_node_rmpppppppmmStage1Facts5 := by
  decide +kernel

def bittt_node_rmpppppppmmStage1SignData6 : List SignStep := (bittt_node_rmpppppppmmStage1.signs.drop 40).take 1
def bittt_node_rmpppppppmmStage1Facts6 : List SFact := bittt_node_rmpppppppmmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmStage1Facts5
theorem bittt_node_rmpppppppmmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts5 bittt_node_rmpppppppmmStage1SignData6 = some bittt_node_rmpppppppmmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts0 bittt_node_rmpppppppmmStage1.signs = some bittt_node_rmpppppppmmStage1Facts6 := by
  let chunks := bittt_node_rmpppppppmmStage1SignData1 ++ (bittt_node_rmpppppppmmStage1SignData2 ++ (bittt_node_rmpppppppmmStage1SignData3 ++ (bittt_node_rmpppppppmmStage1SignData4 ++ (bittt_node_rmpppppppmmStage1SignData5 ++ (bittt_node_rmpppppppmmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmpppppppmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts0 steps = some bittt_node_rmpppppppmmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppppppmmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppppppmmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppppppmmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppppppmmStage1Signs4_checked (replaySigns_compose bittt_node_rmpppppppmmStage1Signs5_checked (bittt_node_rmpppppppmmStage1Signs6_checked))))))

theorem bittt_node_rmpppppppmmStage1Seeds0_checked :
    (listSlice bittt_node_rmpppppppmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Seeds1_checked :
    (listSlice bittt_node_rmpppppppmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Seeds2_checked :
    (listSlice bittt_node_rmpppppppmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Seeds3_checked :
    (listSlice bittt_node_rmpppppppmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Seeds4_checked :
    (listSlice bittt_node_rmpppppppmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Seeds5_checked :
    (listSlice bittt_node_rmpppppppmmStage1.area.seeds (40,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Seeds_checked : bittt_node_rmpppppppmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmStage1Seeds0_checked, bittt_node_rmpppppppmmStage1Seeds1_checked, bittt_node_rmpppppppmmStage1Seeds2_checked, bittt_node_rmpppppppmmStage1Seeds3_checked, bittt_node_rmpppppppmmStage1Seeds4_checked, bittt_node_rmpppppppmmStage1Seeds5_checked]

def bittt_node_rmpppppppmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (705959) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (218901648843) 500000000000))⟩,
    ⟨19, true, ((mkRat (384456093933) 1000000000000))⟩,
    ⟨25, true, ((mkRat (35260744519) 200000000000))⟩,
    ⟨34, true, ((mkRat (901885514973) 1000000000000))⟩,
    ⟨35, true, ((mkRat (52337601589) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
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
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (895777) 1000000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (395207) 1000000))⟩,
    ⟨17, false, (1)⟩,
    ⟨34, false, ((mkRat (48551711) 50000000))⟩,
    ⟨35, false, ((mkRat (37751287) 50000000))⟩,
    ⟨38, false, ((mkRat (23390390293) 25000000000))⟩,
    ⟨39, false, ((mkRat (37116598883) 50000000000))⟩,
    ⟨47, false, ((mkRat (431535911) 500000000))⟩,
    ⟨48, false, ((mkRat (82841233) 125000000))⟩,
    ⟨123, false, ((mkRat (143678962381) 200000000000))⟩,
    ⟨134, false, ((mkRat (532010547773) 1000000000000))⟩,
    ⟨137, false, ((mkRat (739967) 1000000))⟩,
    ⟨12, true, ((mkRat (362303) 1000000))⟩,
    ⟨15, false, ((mkRat (209207) 1000000))⟩,
    ⟨49, false, ((mkRat (42317) 62500))⟩,
    ⟨135, true, ((mkRat (51129) 500000))⟩,
    ⟨136, true, ((mkRat (99551) 1000000))⟩,
    ⟨134, true, ((mkRat (48803) 200000))⟩,
    ⟨56, true, ((mkRat (14143) 125000))⟩,
    ⟨139, true, ((mkRat (139739) 1000000))⟩,
    ⟨16, false, ((mkRat (807449) 1000000))⟩,
    ⟨16, true, ((mkRat (37393) 125000))⟩,
    ⟨37, true, ((mkRat (317813) 1000000))⟩,
    ⟨49, true, ((mkRat (252553) 1000000))⟩,
    ⟨39, true, ((mkRat (317813) 1000000))⟩,
    ⟨46, true, ((mkRat (91789) 500000))⟩,
    ⟨469, true, ((mkRat (108883) 1000000))⟩,
    ⟨56, true, ((mkRat (56797) 500000))⟩,
    ⟨459, true, ((mkRat (56603) 500000))⟩,
    ⟨49, false, ((mkRat (338297) 500000))⟩,
    ⟨16, false, ((mkRat (38971) 50000))⟩,
    ⟨469, true, ((mkRat (115141) 1000000))⟩,
    ⟨149, true, ((mkRat (126499) 1000000))⟩,
    ⟨489, true, ((mkRat (14547) 125000))⟩,
    ⟨46, true, ((mkRat (51883) 250000))⟩,
    ⟨16, true, ((mkRat (149797) 500000))⟩,
    ⟨348, true, ((mkRat (37797) 125000))⟩,
    ⟨56, true, ((mkRat (14917) 125000))⟩,
    ⟨134, true, ((mkRat (7933) 31250))⟩,
    ⟨49, true, ((mkRat (263217) 1000000))⟩,
    ⟨139, true, ((mkRat (148717) 1000000))⟩,
    ⟨16, true, ((mkRat (38167) 125000))⟩,
    ⟨39, true, ((mkRat (318291) 1000000))⟩,
    ⟨56, true, ((mkRat (120687) 1000000))⟩,
    ⟨459, true, ((mkRat (16821) 125000))⟩,
    ⟨469, true, ((mkRat (59543) 500000))⟩,
    ⟨149, true, ((mkRat (127477) 1000000))⟩,
    ⟨489, true, ((mkRat (59657) 500000))⟩,
    ⟨46, true, ((mkRat (52957) 250000))⟩,
    ⟨16, true, ((mkRat (306687) 1000000))⟩,
    ⟨348, true, ((mkRat (152657) 500000))⟩,
    ⟨56, true, ((mkRat (3813) 31250))⟩,
    ⟨139, true, ((mkRat (75411) 500000))⟩,
    ⟨134, true, ((mkRat (255093) 1000000))⟩,
    ⟨49, true, ((mkRat (2119) 8000))⟩,
    ⟨16, true, ((mkRat (19251) 62500))⟩,
    ⟨56, true, ((mkRat (122329) 1000000))⟩,
    ⟨459, true, ((mkRat (68899) 500000))⟩,
    ⟨469, true, ((mkRat (14961) 125000))⟩,
    ⟨149, true, ((mkRat (319) 2500))⟩,
    ⟨489, true, ((mkRat (119683) 1000000))⟩,
    ⟨46, true, ((mkRat (213687) 1000000))⟩,
    ⟨16, true, ((mkRat (308329) 1000000))⟩,
    ⟨348, true, ((mkRat (305683) 1000000))⟩,
    ⟨56, true, ((mkRat (3071) 25000))⟩,
    ⟨139, true, ((mkRat (37807) 250000))⟩,
    ⟨134, true, ((mkRat (15953) 62500))⟩,
    ⟨49, true, ((mkRat (66271) 250000))⟩,
    ⟨16, true, ((mkRat (7721) 25000))⟩,
    ⟨56, true, ((mkRat (1537) 12500))⟩,
    ⟨459, true, ((mkRat (34571) 250000))⟩,
    ⟨469, true, ((mkRat (59887) 500000))⟩,
    ⟨149, true, ((mkRat (25523) 200000))⟩,
    ⟨489, true, ((mkRat (11973) 100000))⟩,
    ⟨46, true, ((mkRat (214259) 1000000))⟩,
    ⟨16, true, ((mkRat (1931) 6250))⟩,
    ⟨348, true, ((mkRat (30573) 100000))⟩,
    ⟨56, true, ((mkRat (123123) 1000000))⟩,
    ⟨139, true, ((mkRat (151279) 1000000))⟩,
    ⟨134, true, ((mkRat (63817) 250000))⟩,
    ⟨49, true, ((mkRat (265109) 1000000))⟩,
    ⟨16, true, ((mkRat (309123) 1000000))⟩,
    ⟨56, true, ((mkRat (61581) 500000))⟩,
    ⟨459, true, ((mkRat (69177) 500000))⟩,
    ⟨469, true, ((mkRat (23957) 200000))⟩,
    ⟨149, true, ((mkRat (127617) 1000000))⟩,
    ⟨489, true, ((mkRat (14967) 125000))⟩,
    ⟨46, true, ((mkRat (42891) 200000))⟩,
    ⟨16, true, ((mkRat (154581) 500000))⟩,
    ⟨348, true, ((mkRat (38217) 125000))⟩,
    ⟨56, true, ((mkRat (123217) 1000000))⟩,
    ⟨134, true, ((mkRat (25527) 100000))⟩,
    ⟨49, true, ((mkRat (265113) 1000000))⟩,
    ⟨16, true, ((mkRat (309217) 1000000))⟩,
    ⟨56, true, ((mkRat (12323) 100000))⟩,
    ⟨459, true, ((mkRat (138363) 1000000))⟩,
    ⟨469, true, ((mkRat (119787) 1000000))⟩,
    ⟨46, true, ((mkRat (214521) 1000000))⟩,
    ⟨16, true, ((mkRat (30923) 100000))⟩,
    ⟨467, true, ((mkRat (305787) 1000000))⟩,
    ⟨56, true, ((mkRat (7703) 62500))⟩,
    ⟨138, true, ((mkRat (404717) 1000000))⟩,
    ⟨16, true, ((mkRat (4832) 15625))⟩,
    ⟨56, true, ((mkRat (123253) 1000000))⟩,
    ⟨358, true, ((mkRat (210197) 500000))⟩,
    ⟨368, true, ((mkRat (27453) 200000))⟩]
theorem bittt_node_rmpppppppmmStage1Records_eq : bittt_node_rmpppppppmmStage1Records = bittt_node_rmpppppppmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppppppmmStage1Area0_checked :
    bittt_node_rmpppppppmmStage1.area.checkSlice .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 bittt_node_rmpppppppmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Area1_checked :
    bittt_node_rmpppppppmmStage1.area.checkSlice .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 bittt_node_rmpppppppmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Area2_checked :
    bittt_node_rmpppppppmmStage1.area.checkSlice .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 bittt_node_rmpppppppmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Area3_checked :
    bittt_node_rmpppppppmmStage1.area.checkSlice .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 bittt_node_rmpppppppmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Area4_checked :
    bittt_node_rmpppppppmmStage1.area.checkSlice .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 bittt_node_rmpppppppmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Area5_checked :
    bittt_node_rmpppppppmmStage1.area.checkSlice .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 bittt_node_rmpppppppmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Area6_checked :
    bittt_node_rmpppppppmmStage1.area.checkSlice .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 bittt_node_rmpppppppmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Area7_checked :
    bittt_node_rmpppppppmmStage1.area.checkSlice .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 bittt_node_rmpppppppmmStage1Records (84,10) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Area_checked :
    bittt_node_rmpppppppmmStage1.area.check .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppppppmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 10)] bittt_node_rmpppppppmmStage1Records_eq (by decide +kernel) bittt_node_rmpppppppmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmStage1Area0_checked, bittt_node_rmpppppppmmStage1Area1_checked, bittt_node_rmpppppppmmStage1Area2_checked, bittt_node_rmpppppppmmStage1Area3_checked, bittt_node_rmpppppppmmStage1Area4_checked, bittt_node_rmpppppppmmStage1Area5_checked, bittt_node_rmpppppppmmStage1Area6_checked, bittt_node_rmpppppppmmStage1Area7_checked]

theorem bittt_node_rmpppppppmmStage1Factors0_checked :
    (listSlice bittt_node_rmpppppppmmStage1.coordinate.factors (0,2)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 bittt_node_rmpppppppmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Factors_checked : bittt_node_rmpppppppmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 bittt_node_rmpppppppmmStage1Records) = true := by
  apply list_all_of_slices [(0, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmStage1Factors0_checked]

def bittt_node_rmpppppppmmStage1CutData1 : List Cut := (bittt_node_rmpppppppmmStage1.coordinate.updates.drop 0).take 2
def bittt_node_rmpppppppmmStage1CutBox1 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (54977) 62500)), ((mkRat (125107) 1000000), (mkRat (569329) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798871) 1000000))]
theorem bittt_node_rmpppppppmmStage1Cut1_checked : fastRefineBox (bittt_node_rmpppppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1CutData1 = some bittt_node_rmpppppppmmStage1CutBox1 := by
  decide +kernel

theorem bittt_node_rmpppppppmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1.coordinate.updates = some bittt_node_rmpppppppmmStage1.coordinate.final := by
  exact bittt_node_rmpppppppmmStage1Cut1_checked

theorem bittt_node_rmpppppppmmStage1Coordinate_checked :
    bittt_node_rmpppppppmmStage1.coordinate.check .bittt bittt_node_rmpppppppmmStage1Input bittt_node_rmpppppppmmStage1Facts6 bittt_node_rmpppppppmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppppppmmStage1Factors_checked bittt_node_rmpppppppmmStage1Cuts_checked

theorem bittt_node_rmpppppppmmStage1_checked : bittt_node_rmpppppppmmStage1.check .bittt bittt_node_rmpppppppmmStage1Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppppppmmStage1Signs_checked bittt_node_rmpppppppmmStage1Area_checked (bittt_node_rmpppppppmmStage1Records_eq ▸ bittt_node_rmpppppppmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
