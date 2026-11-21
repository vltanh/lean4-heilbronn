module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmppppppp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppppppStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-102288927451) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-64421060427) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-207632957701) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (-200772183313) 1000000000000)),
    .box (0, 5, 8) false ((mkRat (-34254815201) 500000000000)),
    .box (0, 5, 9) false ((mkRat (-78675459143) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-36936937) 5000000000)),
    .box (1, 5, 8) true ((mkRat (11754194111) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-24356581061) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-18444208001) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-265151104383) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-28266794083) 125000000000)),
    .box (2, 5, 9) false ((mkRat (-1253575407) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-222054106253) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-188158176963) 1000000000000)),
    .box (4, 5, 6) true ((mkRat (-12270868463) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-124737619857) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-65902988697) 1000000000000)),
    .box (5, 6, 8) true ((mkRat (1083229993) 20000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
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
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (243808167083) 1000000000000)),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (705843) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (17627487801) 100000000000))),
    (.floor (0, 3, 4) true, ((mkRat (901885514973) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (418607675747) 1000000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (468451471091) 1000000000000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (895777) 1000000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (395207) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (37753187) 50000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (143678962381) 200000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (533516207) 1000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [10, 3, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (181137) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [22, 12, 7], ⟨areaIndex (0, 1, 5), false, ((mkRat (209207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [9, 2, 10, 0, 20], ⟨areaIndex (1, 3, 5), true, ((mkRat (51123) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [16, 0, 28, 6, 23], ⟨areaIndex (1, 3, 6), true, ((mkRat (99531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [15, 8, 18, 4, 25], ⟨areaIndex (0, 4, 9), true, ((mkRat (23887) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [5, 11, 16, 26, 6, 10, 24], ⟨areaIndex (0, 5, 6), true, ((mkRat (14141) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [29, 6, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (807469) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [14, 2, 31], ⟨areaIndex (0, 1, 6), true, ((mkRat (37391) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [33, 22], ⟨areaIndex (0, 4, 6), true, ((mkRat (11473) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [21, 29, 6, 33, 30, 13, 15], ⟨areaIndex (4, 6, 9), true, ((mkRat (53759) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [22, 12, 7, 2, 33, 34], ⟨areaIndex (0, 5, 6), true, ((mkRat (113587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [32, 14, 36, 2, 30, 13, 35], ⟨areaIndex (4, 5, 9), true, ((mkRat (6967) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [23, 16, 36, 6, 21, 27], ⟨areaIndex (0, 1, 6), false, ((mkRat (779431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [23, 16, 36, 6, 30, 15, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (113241) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (850668317) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (61299204759) 125000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [33, 22], ⟨areaIndex (0, 4, 6), true, ((mkRat (207521) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [14, 2, 36], ⟨areaIndex (0, 1, 6), true, ((mkRat (299587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [7, 41, 40, 2, 22], ⟨areaIndex (0, 5, 6), true, ((mkRat (29833) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [14, 2, 42], ⟨areaIndex (0, 1, 6), true, ((mkRat (76333) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [22, 12, 7, 2, 43, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (30171) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [38, 14, 44, 2, 30, 13, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (5641) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [23, 16, 44, 6, 30, 15, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (113407) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (850668317) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (61299204759) 125000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [43, 22], ⟨areaIndex (0, 4, 6), true, ((mkRat (8473) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [14, 2, 44], ⟨areaIndex (0, 1, 6), true, ((mkRat (76671) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [7, 48, 47, 2, 22], ⟨areaIndex (0, 5, 6), true, ((mkRat (24403) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [14, 2, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (61603) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [22, 12, 7, 2, 50, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (15291) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [38, 14, 51, 2, 30, 13, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (112839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [23, 16, 51, 6, 30, 15, 52], ⟨areaIndex (4, 6, 9), true, ((mkRat (11341) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (850668317) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (61299204759) 125000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [50, 22], ⟨areaIndex (0, 4, 6), true, ((mkRat (213687) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [14, 2, 51], ⟨areaIndex (0, 1, 6), true, ((mkRat (38541) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [18, 53, 19], ⟨areaIndex (4, 6, 7), true, ((mkRat (29941) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [7, 55, 54, 2, 22], ⟨areaIndex (0, 5, 6), true, ((mkRat (3071) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [14, 2, 57], ⟨areaIndex (0, 1, 6), true, ((mkRat (7721) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [22, 12, 7, 2, 58, 54], ⟨areaIndex (0, 5, 6), true, ((mkRat (1537) 12500))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (850668317) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (61299204759) 125000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [58, 22], ⟨areaIndex (0, 4, 6), true, ((mkRat (214259) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [14, 2, 59], ⟨areaIndex (0, 1, 6), true, ((mkRat (1931) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [7, 61, 60, 2, 22], ⟨areaIndex (0, 5, 6), true, ((mkRat (123123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [14, 2, 62], ⟨areaIndex (0, 1, 6), true, ((mkRat (309123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [22, 12, 7, 2, 63, 60], ⟨areaIndex (0, 5, 6), true, ((mkRat (61581) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (850668317) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (61299204759) 125000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [63, 22], ⟨areaIndex (0, 4, 6), true, ((mkRat (42891) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [14, 2, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (154581) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [7, 66, 65, 2, 22], ⟨areaIndex (0, 5, 6), true, ((mkRat (123217) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [14, 2, 67], ⟨areaIndex (0, 1, 6), true, ((mkRat (309217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [22, 12, 7, 2, 68, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (12323) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (850668317) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (61299204759) 125000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [68, 22], ⟨areaIndex (0, 4, 6), true, ((mkRat (214521) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [14, 2, 69], ⟨areaIndex (0, 1, 6), true, ((mkRat (30923) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [7, 71, 70, 2, 22], ⟨areaIndex (0, 5, 6), true, ((mkRat (7703) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [14, 2, 72], ⟨areaIndex (0, 1, 6), true, ((mkRat (4832) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [22, 12, 7, 2, 73, 70], ⟨areaIndex (0, 5, 6), true, ((mkRat (123253) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (850668317) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (61299204759) 125000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [73, 22], ⟨areaIndex (0, 4, 6), true, ((mkRat (107271) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [14, 2, 74], ⟨areaIndex (0, 1, 6), true, ((mkRat (309253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [7, 76, 75, 2, 22], ⟨areaIndex (0, 5, 6), true, ((mkRat (123259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [14, 2, 77], ⟨areaIndex (0, 1, 6), true, ((mkRat (309259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [22, 12, 7, 2, 78, 75], ⟨areaIndex (0, 5, 6), true, ((mkRat (6163) 50000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (850668317) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (61299204759) 125000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [78, 22], ⟨areaIndex (0, 4, 6), true, ((mkRat (4291) 20000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [14, 2, 79], ⟨areaIndex (0, 1, 6), true, ((mkRat (15463) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [7, 81, 80, 2, 22], ⟨areaIndex (0, 5, 6), true, ((mkRat (61631) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [14, 2, 82], ⟨areaIndex (0, 1, 6), true, ((mkRat (154631) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [22, 12, 7, 2, 83, 80], ⟨areaIndex (0, 5, 6), true, ((mkRat (123263) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [14, 2, 84], ⟨areaIndex (0, 1, 6), true, ((mkRat (309263) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 12 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 17 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 85 (0, 1, 6) false, [((mkRat (-309263) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 15 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 16 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 6 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 7 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 56 (4, 6, 7) true, [((mkRat (-29941) 100000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩],
    [⟨0, 0, true, ((mkRat (705959) 1000000))⟩,
    ⟨1, 5, false, ((mkRat (764681) 1000000))⟩,
    ⟨2, 6, false, ((mkRat (885207) 1000000))⟩,
    ⟨3, 6, true, ((mkRat (309263) 1000000))⟩,
    ⟨4, 12, true, ((mkRat (265179) 500000))⟩,
    ⟨4, 13, true, ((mkRat (416247) 1000000))⟩,
    ⟨5, 7, false, ((mkRat (116353) 200000))⟩,
    ⟨6, 7, true, ((mkRat (125107) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (26151) 125000))⟩,
    ⟨7, 5, true, ((mkRat (470639) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (578173) 1000000))⟩,
    ⟨2, 6, false, ((mkRat (442399) 500000))⟩],
    [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (578173) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))]⟩⟩

def bittt_node_rmpppppppStage1 : Stage :=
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
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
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
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (243739110079) 1000000000000)),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true)],
   ⟨[], #[]⟩,
   ⟨[],
    [],
    [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (578173) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))]⟩⟩

def bittt_node_rmpppppppStage0Input : Box := [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]

def bittt_node_rmpppppppStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmpppppppStage0SignData1 : List SignStep := (bittt_node_rmpppppppStage0.signs.drop 0).take 8
def bittt_node_rmpppppppStage0Facts1 : List SFact := bittt_node_rmpppppppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppStage0Facts0
theorem bittt_node_rmpppppppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts0 bittt_node_rmpppppppStage0SignData1 = some bittt_node_rmpppppppStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppppppStage0SignData2 : List SignStep := (bittt_node_rmpppppppStage0.signs.drop 8).take 8
def bittt_node_rmpppppppStage0Facts2 : List SFact := bittt_node_rmpppppppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppStage0Facts1
theorem bittt_node_rmpppppppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts1 bittt_node_rmpppppppStage0SignData2 = some bittt_node_rmpppppppStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppppppStage0SignData3 : List SignStep := (bittt_node_rmpppppppStage0.signs.drop 16).take 8
def bittt_node_rmpppppppStage0Facts3 : List SFact := bittt_node_rmpppppppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppStage0Facts2
theorem bittt_node_rmpppppppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts2 bittt_node_rmpppppppStage0SignData3 = some bittt_node_rmpppppppStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppppppStage0SignData4 : List SignStep := (bittt_node_rmpppppppStage0.signs.drop 24).take 8
def bittt_node_rmpppppppStage0Facts4 : List SFact := bittt_node_rmpppppppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppStage0Facts3
theorem bittt_node_rmpppppppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts3 bittt_node_rmpppppppStage0SignData4 = some bittt_node_rmpppppppStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppppppStage0SignData5 : List SignStep := (bittt_node_rmpppppppStage0.signs.drop 32).take 8
def bittt_node_rmpppppppStage0Facts5 : List SFact := bittt_node_rmpppppppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppStage0Facts4
theorem bittt_node_rmpppppppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts4 bittt_node_rmpppppppStage0SignData5 = some bittt_node_rmpppppppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppppppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts0 bittt_node_rmpppppppStage0.signs = some bittt_node_rmpppppppStage0Facts5 := by
  let chunks := bittt_node_rmpppppppStage0SignData1 ++ (bittt_node_rmpppppppStage0SignData2 ++ (bittt_node_rmpppppppStage0SignData3 ++ (bittt_node_rmpppppppStage0SignData4 ++ (bittt_node_rmpppppppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts0 steps = some bittt_node_rmpppppppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppppppStage0Signs1_checked (replaySigns_compose bittt_node_rmpppppppStage0Signs2_checked (replaySigns_compose bittt_node_rmpppppppStage0Signs3_checked (replaySigns_compose bittt_node_rmpppppppStage0Signs4_checked (bittt_node_rmpppppppStage0Signs5_checked)))))

theorem bittt_node_rmpppppppStage0Seeds0_checked :
    (listSlice bittt_node_rmpppppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppStage0Seeds1_checked :
    (listSlice bittt_node_rmpppppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppStage0Seeds2_checked :
    (listSlice bittt_node_rmpppppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppStage0Seeds3_checked :
    (listSlice bittt_node_rmpppppppStage0.area.seeds (24,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppStage0Seeds_checked : bittt_node_rmpppppppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppStage0Seeds0_checked, bittt_node_rmpppppppStage0Seeds1_checked, bittt_node_rmpppppppStage0Seeds2_checked, bittt_node_rmpppppppStage0Seeds3_checked]

def bittt_node_rmpppppppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (705843) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (17627487801) 100000000000))⟩,
    ⟨34, true, ((mkRat (901885514973) 1000000000000))⟩,
    ⟨35, true, ((mkRat (418607675747) 1000000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (468451471091) 1000000000000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (895777) 1000000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (395207) 1000000))⟩,
    ⟨35, false, ((mkRat (37753187) 50000000))⟩,
    ⟨123, false, ((mkRat (143678962381) 200000000000))⟩,
    ⟨347, false, ((mkRat (533516207) 1000000000))⟩,
    ⟨12, true, ((mkRat (181137) 500000))⟩,
    ⟨15, false, ((mkRat (209207) 1000000))⟩,
    ⟨135, true, ((mkRat (51123) 500000))⟩,
    ⟨136, true, ((mkRat (99531) 1000000))⟩,
    ⟨49, true, ((mkRat (23887) 100000))⟩,
    ⟨56, true, ((mkRat (14141) 125000))⟩,
    ⟨16, false, ((mkRat (807469) 1000000))⟩,
    ⟨16, true, ((mkRat (37391) 125000))⟩,
    ⟨46, true, ((mkRat (11473) 62500))⟩,
    ⟨469, true, ((mkRat (53759) 500000))⟩,
    ⟨56, true, ((mkRat (113587) 1000000))⟩,
    ⟨459, true, ((mkRat (6967) 62500))⟩,
    ⟨16, false, ((mkRat (779431) 1000000))⟩,
    ⟨469, true, ((mkRat (113241) 1000000))⟩,
    ⟨46, true, ((mkRat (207521) 1000000))⟩,
    ⟨16, true, ((mkRat (299587) 1000000))⟩,
    ⟨56, true, ((mkRat (29833) 250000))⟩,
    ⟨16, true, ((mkRat (76333) 250000))⟩,
    ⟨56, true, ((mkRat (30171) 250000))⟩,
    ⟨459, true, ((mkRat (5641) 50000))⟩,
    ⟨469, true, ((mkRat (113407) 1000000))⟩,
    ⟨46, true, ((mkRat (8473) 40000))⟩,
    ⟨16, true, ((mkRat (76671) 250000))⟩,
    ⟨56, true, ((mkRat (24403) 200000))⟩,
    ⟨16, true, ((mkRat (61603) 200000))⟩,
    ⟨56, true, ((mkRat (15291) 125000))⟩,
    ⟨459, true, ((mkRat (112839) 1000000))⟩,
    ⟨469, true, ((mkRat (11341) 100000))⟩,
    ⟨46, true, ((mkRat (213687) 1000000))⟩,
    ⟨16, true, ((mkRat (38541) 125000))⟩,
    ⟨467, true, ((mkRat (29941) 100000))⟩,
    ⟨56, true, ((mkRat (3071) 25000))⟩,
    ⟨16, true, ((mkRat (7721) 25000))⟩,
    ⟨56, true, ((mkRat (1537) 12500))⟩,
    ⟨46, true, ((mkRat (214259) 1000000))⟩,
    ⟨16, true, ((mkRat (1931) 6250))⟩,
    ⟨56, true, ((mkRat (123123) 1000000))⟩,
    ⟨16, true, ((mkRat (309123) 1000000))⟩,
    ⟨56, true, ((mkRat (61581) 500000))⟩,
    ⟨46, true, ((mkRat (42891) 200000))⟩,
    ⟨16, true, ((mkRat (154581) 500000))⟩,
    ⟨56, true, ((mkRat (123217) 1000000))⟩,
    ⟨16, true, ((mkRat (309217) 1000000))⟩,
    ⟨56, true, ((mkRat (12323) 100000))⟩,
    ⟨46, true, ((mkRat (214521) 1000000))⟩,
    ⟨16, true, ((mkRat (30923) 100000))⟩,
    ⟨56, true, ((mkRat (7703) 62500))⟩,
    ⟨16, true, ((mkRat (4832) 15625))⟩,
    ⟨56, true, ((mkRat (123253) 1000000))⟩,
    ⟨46, true, ((mkRat (107271) 500000))⟩,
    ⟨16, true, ((mkRat (309253) 1000000))⟩,
    ⟨56, true, ((mkRat (123259) 1000000))⟩,
    ⟨16, true, ((mkRat (309259) 1000000))⟩,
    ⟨56, true, ((mkRat (6163) 50000))⟩,
    ⟨46, true, ((mkRat (4291) 20000))⟩,
    ⟨16, true, ((mkRat (15463) 50000))⟩,
    ⟨56, true, ((mkRat (61631) 500000))⟩,
    ⟨16, true, ((mkRat (154631) 500000))⟩,
    ⟨56, true, ((mkRat (123263) 1000000))⟩,
    ⟨16, true, ((mkRat (309263) 1000000))⟩]
theorem bittt_node_rmpppppppStage0Records_eq : bittt_node_rmpppppppStage0Records = bittt_node_rmpppppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppppppStage0Area0_checked :
    bittt_node_rmpppppppStage0.area.checkSlice .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts5 bittt_node_rmpppppppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppStage0Area1_checked :
    bittt_node_rmpppppppStage0.area.checkSlice .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts5 bittt_node_rmpppppppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppStage0Area2_checked :
    bittt_node_rmpppppppStage0.area.checkSlice .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts5 bittt_node_rmpppppppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppStage0Area3_checked :
    bittt_node_rmpppppppStage0.area.checkSlice .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts5 bittt_node_rmpppppppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppStage0Area4_checked :
    bittt_node_rmpppppppStage0.area.checkSlice .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts5 bittt_node_rmpppppppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppStage0Area_checked :
    bittt_node_rmpppppppStage0.area.check .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12)] bittt_node_rmpppppppStage0Records_eq (by decide +kernel) bittt_node_rmpppppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppStage0Area0_checked, bittt_node_rmpppppppStage0Area1_checked, bittt_node_rmpppppppStage0Area2_checked, bittt_node_rmpppppppStage0Area3_checked, bittt_node_rmpppppppStage0Area4_checked]

theorem bittt_node_rmpppppppStage0Factors0_checked :
    (listSlice bittt_node_rmpppppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts5 bittt_node_rmpppppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppStage0Factors1_checked :
    (listSlice bittt_node_rmpppppppStage0.coordinate.factors (8,1)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts5 bittt_node_rmpppppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppStage0Factors_checked : bittt_node_rmpppppppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts5 bittt_node_rmpppppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppStage0Factors0_checked, bittt_node_rmpppppppStage0Factors1_checked]

def bittt_node_rmpppppppStage0CutData1 : List Cut := (bittt_node_rmpppppppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppppppStage0CutBox1 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (885207) 1000000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]
theorem bittt_node_rmpppppppStage0Cut1_checked : fastRefineBox (bittt_node_rmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0CutData1 = some bittt_node_rmpppppppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppppppStage0CutData2 : List Cut := (bittt_node_rmpppppppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppppppStage0CutBox2 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (885207) 1000000)), ((mkRat (125107) 1000000), (mkRat (116353) 200000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))]
theorem bittt_node_rmpppppppStage0Cut2_checked : fastRefineBox (bittt_node_rmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppStage0CutBox1 bittt_node_rmpppppppStage0CutData2 = some bittt_node_rmpppppppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppppppStage0CutData3 : List Cut := (bittt_node_rmpppppppStage0.coordinate.updates.drop 10).take 2
def bittt_node_rmpppppppStage0CutBox3 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (578173) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))]
theorem bittt_node_rmpppppppStage0Cut3_checked : fastRefineBox (bittt_node_rmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppStage0CutBox2 bittt_node_rmpppppppStage0CutData3 = some bittt_node_rmpppppppStage0CutBox3 := by
  decide +kernel

theorem bittt_node_rmpppppppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0.coordinate.updates = some bittt_node_rmpppppppStage0.coordinate.final := by
  let chunks := bittt_node_rmpppppppStage0CutData1 ++ (bittt_node_rmpppppppStage0CutData2 ++ (bittt_node_rmpppppppStage0CutData3))
  have hUpdates : chunks = bittt_node_rmpppppppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppppppStage0CutBox3 = bittt_node_rmpppppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppStage0Input updates = some bittt_node_rmpppppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppppppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppppppStage0Cut2_checked (bittt_node_rmpppppppStage0Cut3_checked))))

theorem bittt_node_rmpppppppStage0Coordinate_checked :
    bittt_node_rmpppppppStage0.coordinate.check .bittt bittt_node_rmpppppppStage0Input bittt_node_rmpppppppStage0Facts5 bittt_node_rmpppppppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppppppStage0Factors_checked bittt_node_rmpppppppStage0Cuts_checked

theorem bittt_node_rmpppppppStage0_checked : bittt_node_rmpppppppStage0.check .bittt bittt_node_rmpppppppStage0Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppppppStage0Signs_checked bittt_node_rmpppppppStage0Area_checked (bittt_node_rmpppppppStage0Records_eq ▸ bittt_node_rmpppppppStage0Coordinate_checked)

def bittt_node_rmpppppppStage1Input : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (578173) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))]

def bittt_node_rmpppppppStage1Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmpppppppStage1SignData1 : List SignStep := (bittt_node_rmpppppppStage1.signs.drop 0).take 8
def bittt_node_rmpppppppStage1Facts1 : List SFact := bittt_node_rmpppppppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppStage1Facts0
theorem bittt_node_rmpppppppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppppppStage1Input bittt_node_rmpppppppStage1Facts0 bittt_node_rmpppppppStage1SignData1 = some bittt_node_rmpppppppStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppppppStage1SignData2 : List SignStep := (bittt_node_rmpppppppStage1.signs.drop 8).take 8
def bittt_node_rmpppppppStage1Facts2 : List SFact := bittt_node_rmpppppppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppStage1Facts1
theorem bittt_node_rmpppppppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppppppStage1Input bittt_node_rmpppppppStage1Facts1 bittt_node_rmpppppppStage1SignData2 = some bittt_node_rmpppppppStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppppppStage1SignData3 : List SignStep := (bittt_node_rmpppppppStage1.signs.drop 16).take 8
def bittt_node_rmpppppppStage1Facts3 : List SFact := bittt_node_rmpppppppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppStage1Facts2
theorem bittt_node_rmpppppppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppppppStage1Input bittt_node_rmpppppppStage1Facts2 bittt_node_rmpppppppStage1SignData3 = some bittt_node_rmpppppppStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppppppStage1SignData4 : List SignStep := (bittt_node_rmpppppppStage1.signs.drop 24).take 8
def bittt_node_rmpppppppStage1Facts4 : List SFact := bittt_node_rmpppppppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppStage1Facts3
theorem bittt_node_rmpppppppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppppppStage1Input bittt_node_rmpppppppStage1Facts3 bittt_node_rmpppppppStage1SignData4 = some bittt_node_rmpppppppStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppppppStage1SignData5 : List SignStep := (bittt_node_rmpppppppStage1.signs.drop 32).take 8
def bittt_node_rmpppppppStage1Facts5 : List SFact := bittt_node_rmpppppppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppStage1Facts4
theorem bittt_node_rmpppppppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppppppStage1Input bittt_node_rmpppppppStage1Facts4 bittt_node_rmpppppppStage1SignData5 = some bittt_node_rmpppppppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppppppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppppppStage1Input bittt_node_rmpppppppStage1Facts0 bittt_node_rmpppppppStage1.signs = some bittt_node_rmpppppppStage1Facts5 := by
  let chunks := bittt_node_rmpppppppStage1SignData1 ++ (bittt_node_rmpppppppStage1SignData2 ++ (bittt_node_rmpppppppStage1SignData3 ++ (bittt_node_rmpppppppStage1SignData4 ++ (bittt_node_rmpppppppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppppppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppppppStage1Input bittt_node_rmpppppppStage1Facts0 steps = some bittt_node_rmpppppppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppppppStage1Signs1_checked (replaySigns_compose bittt_node_rmpppppppStage1Signs2_checked (replaySigns_compose bittt_node_rmpppppppStage1Signs3_checked (replaySigns_compose bittt_node_rmpppppppStage1Signs4_checked (bittt_node_rmpppppppStage1Signs5_checked)))))

theorem bittt_node_rmpppppppStage1Area_checked : bittt_node_rmpppppppStage1.area.check .bittt bittt_node_rmpppppppStage1Input bittt_node_rmpppppppStage1Facts5 = true := by
  decide +kernel

theorem bittt_node_rmpppppppStage1Factors_checked : bittt_node_rmpppppppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppppppStage1Input bittt_node_rmpppppppStage1Facts5 bittt_node_rmpppppppStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppStage1Input bittt_node_rmpppppppStage1.coordinate.updates = some bittt_node_rmpppppppStage1.coordinate.final := by
  rfl

theorem bittt_node_rmpppppppStage1Coordinate_checked :
    bittt_node_rmpppppppStage1.coordinate.check .bittt bittt_node_rmpppppppStage1Input bittt_node_rmpppppppStage1Facts5 bittt_node_rmpppppppStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppppppStage1Factors_checked bittt_node_rmpppppppStage1Cuts_checked

theorem bittt_node_rmpppppppStage1_checked : bittt_node_rmpppppppStage1.check .bittt bittt_node_rmpppppppStage1Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppppppStage1Signs_checked bittt_node_rmpppppppStage1Area_checked (bittt_node_rmpppppppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
