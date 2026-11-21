module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppmmmmpm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppmmmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-11319544071) 62500000000)),
    .box (0, 3, 6) true ((mkRat (-16510502291) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-10000400093) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-19366827999) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-114699989747) 250000000000)),
    .box (0, 5, 7) false ((mkRat (14856794031) 1000000000000)),
    .box (0, 5, 9) false ((mkRat (-662205713) 31250000000)),
    .box (0, 8, 9) false ((mkRat (-28690921303) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-161509923449) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (26312825637) 500000000000)),
    .box (1, 5, 6) true ((mkRat (18274846599) 250000000000)),
    .box (1, 5, 7) true ((mkRat (11151399057) 125000000000)),
    .box (1, 5, 8) true ((mkRat (34120518143) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (15275832433) 250000000000)),
    .box (1, 8, 9) false ((mkRat (-118751216793) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-1868662267) 40000000000)),
    .box (2, 4, 9) false ((mkRat (-514024961) 62500000000)),
    .box (2, 5, 6) false ((mkRat (20078557841) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-481909343) 2500000000)),
    .box (2, 5, 8) false ((mkRat (-9082412457) 40000000000)),
    .box (2, 5, 9) false ((mkRat (-282130091) 1953125000)),
    .box (2, 6, 7) false ((mkRat (1625144273) 31250000000)),
    .box (2, 6, 9) false ((mkRat (1325823033) 50000000000)),
    .box (3, 4, 5) true ((mkRat (-313932328147) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-97903084851) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-7006503657) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-8698232053) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (21037951401) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-91919825829) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-210809229067) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (6750998661) 125000000000)),
    .box (5, 8, 9) false ((mkRat (-9061984431) 200000000000)),
    .box (6, 8, 9) false ((mkRat (11447812281) 500000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((0, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .support ⟨(5, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(6, 7, 9), [], 0, ((0, 6, 9), false)⟩ 0 2 true],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (57248070613) 62500000000))),
    (.floor (0, 3, 5) true, ((mkRat (11319544071) 62500000000))),
    (.floor (0, 3, 6) true, ((mkRat (16510502291) 62500000000))),
    (.floor (0, 3, 8) true, ((mkRat (44930614871) 62500000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (313932328147) 1000000000000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989148819439) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (266269968257) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (802048021321) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (189009441317) 200000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (596632837577) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (94417270783) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (157152956299) 200000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (207078070253) 250000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (14345563349) 20000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (173788526507) 250000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (776920606583) 1000000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (138452674087) 200000000000))),
    (.cap (4, 5, 9) true .box, ((mkRat (7308178029) 12500000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (6957917719) 12500000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [40, 5, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (715037) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [43, 27, 15], ⟨areaIndex (0, 3, 6), false, ((mkRat (71631) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [43, 31, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (71631) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [50, 27, 35], ⟨areaIndex (3, 5, 6), false, ((mkRat (404921) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 13, 7, 8, 46], ⟨areaIndex (0, 3, 5), true, ((mkRat (38699) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [10, 12, 8, 14, 44], ⟨areaIndex (0, 5, 7), true, ((mkRat (122673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 7, 31, 4, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (54679) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [23, 25, 19, 31, 49], ⟨areaIndex (3, 5, 9), true, ((mkRat (33711) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [19, 13, 25, 8, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (8801) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [24, 35, 25, 34, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (40641) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [20, 12, 63, 9, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (589) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 35, 27, 34, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (64079) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [25, 15, 27, 13, 43], ⟨areaIndex (5, 6, 8), true, ((mkRat (383) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 17, 31, 11, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (39477) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [34, 7, 26, 13, 24, 15, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (165557) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 21, 34, 4, 59, 20, 54], ⟨areaIndex (0, 6, 7), true, ((mkRat (10711) 62500))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 31, 16, 22, 11, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (32809) 200000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [9, 36, 32, 59, 11, 34, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (73597) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [58, 39, 25, 16, 13, 30, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (12061) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 58, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (351327) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 60, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (101179) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [64, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (3503) 12500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [62, 8, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (18101) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [32, 47, 71], ⟨areaIndex (0, 4, 6), false, ((mkRat (588119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 71, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (166597) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 70], ⟨areaIndex (3, 4, 7), true, ((mkRat (70009) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 67], ⟨areaIndex (3, 4, 8), true, ((mkRat (85977) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [50, 68, 66], ⟨areaIndex (3, 6, 8), false, ((mkRat (257807) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [30, 61, 72], ⟨areaIndex (3, 5, 7), true, ((mkRat (81083) 250000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [34, 66, 65], ⟨areaIndex (5, 7, 8), true, ((mkRat (79227) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [40, 20, 75, 6, 10, 79], ⟨areaIndex (4, 6, 7), true, ((mkRat (82211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 6, true⟩, [42, 30, 16, 60, 12, 68, 34], ⟨areaIndex (5, 6, 9), true, ((mkRat (101413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 78, 60, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (259427) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [77, 64, 12, 8, 11, 71], ⟨areaIndex (0, 5, 9), true, ((mkRat (133019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [77, 64, 12, 8, 55, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (377109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [77, 64, 12, 8, 16, 70, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (52117) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [81, 38, 31, 28, 68, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (38759) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [51, 34, 84, 64, 11, 87, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (45811) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [52, 85, 32, 64, 4, 58, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (322879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [52, 85, 32, 64, 33, 83, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (16077) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [53, 93, 66, 34, 82, 25], ⟨areaIndex (3, 5, 6), true, ((mkRat (171741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 93, 66, 34, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (124369) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 32, 91], ⟨areaIndex (0, 4, 6), false, ((mkRat (552069) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [69, 15, 93], ⟨areaIndex (0, 7, 8), true, ((mkRat (12281) 31250))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 91, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (92311) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 94, 64], ⟨areaIndex (3, 4, 5), true, ((mkRat (358981) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 90, 89], ⟨areaIndex (3, 5, 7), true, ((mkRat (35227) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [64, 84, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (175831) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 92, 8, 96], ⟨areaIndex (0, 3, 5), true, ((mkRat (52173) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [10, 12, 8, 69, 96], ⟨areaIndex (0, 5, 7), true, ((mkRat (72889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 8, 91, 96], ⟨areaIndex (0, 5, 9), true, ((mkRat (73889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [31, 94, 25, 28, 95], ⟨areaIndex (3, 5, 9), true, ((mkRat (40461) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [99, 13, 25, 8, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (183887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [100, 66, 25, 34, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (88273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 66, 27, 34, 88], ⟨areaIndex (6, 7, 8), true, ((mkRat (34911) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 98, 31, 11, 86], ⟨areaIndex (4, 8, 9), true, ((mkRat (190577) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [20, 97, 26, 76, 79, 15, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (179997) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 76, 110, 13, 101, 15, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (115871) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 79, 34, 4, 103, 20, 73], ⟨areaIndex (0, 6, 7), true, ((mkRat (93429) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [15, 23, 98, 20, 91, 80, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (10717) 100000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 31, 16, 80, 11, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (170433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 102, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (687457) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [111, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (301871) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [106, 8, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (369887) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [112, 15, 108], ⟨areaIndex (0, 7, 8), true, ((mkRat (209751) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 91, 113], ⟨areaIndex (0, 8, 9), true, ((mkRat (191707) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 107, 111], ⟨areaIndex (3, 4, 5), true, ((mkRat (385417) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 114], ⟨areaIndex (3, 4, 7), true, ((mkRat (356433) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 109], ⟨areaIndex (3, 4, 8), true, ((mkRat (376577) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [30, 105, 89], ⟨areaIndex (3, 5, 7), true, ((mkRat (179539) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 113], ⟨areaIndex (3, 6, 8), true, ((mkRat (29317) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [111, 110, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (97217) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 120, 8, 102, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (127683) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 20, 116, 92, 11, 23], ⟨areaIndex (4, 6, 9), true, ((mkRat (1463) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 124, 15, 92, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (279439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 124, 15, 92, 13, 25], ⟨areaIndex (5, 6, 8), true, ((mkRat (19429) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 119, 60, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (234317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [96, 111, 12, 8, 128, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (177459) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [96, 111, 12, 8, 16, 114, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (26511) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [95, 113, 31, 28, 107, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (162743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [51, 34, 110, 111, 4, 102, 74], ⟨areaIndex (0, 3, 6), true, ((mkRat (336519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [51, 34, 110, 111, 11, 104, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (93991) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [53, 108, 129, 34, 123, 25], ⟨areaIndex (3, 5, 6), true, ((mkRat (178617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 108, 129, 34, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (7739) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [124, 134, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (722689) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 127, 135], ⟨areaIndex (0, 4, 6), false, ((mkRat (546699) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 135, 113], ⟨areaIndex (0, 8, 9), true, ((mkRat (48519) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 136, 111], ⟨areaIndex (3, 4, 5), true, ((mkRat (12109) 31250))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 133, 132], ⟨areaIndex (3, 5, 7), true, ((mkRat (361787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 134, 8, 139], ⟨areaIndex (0, 3, 5), true, ((mkRat (213063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 8, 135, 139], ⟨areaIndex (0, 5, 9), true, ((mkRat (30007) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 138, 31, 4, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (8769) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [31, 136, 25, 28, 137], ⟨areaIndex (3, 5, 9), true, ((mkRat (20481) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [141, 13, 25, 8, 126], ⟨areaIndex (4, 5, 8), true, ((mkRat (196929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [142, 12, 143, 34, 131], ⟨areaIndex (0, 5, 7), true, ((mkRat (150629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [142, 129, 25, 34, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (17909) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 129, 124, 34, 131], ⟨areaIndex (6, 7, 8), true, ((mkRat (30637) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 140, 31, 11, 130], ⟨areaIndex (4, 8, 9), true, ((mkRat (6711) 31250))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [20, 118, 26, 117, 121, 15, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (185557) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 117, 152, 13, 125, 15, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (30609) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 121, 34, 4, 148, 20, 115], ⟨areaIndex (0, 6, 7), true, ((mkRat (192509) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [15, 23, 140, 20, 135, 122, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (29201) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 31, 16, 122, 11, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (10853) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 143, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (341543) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 145, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (16209) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [153, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (77109) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [147, 8, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (382929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [154, 15, 150], ⟨areaIndex (0, 7, 8), true, ((mkRat (219347) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 135, 155], ⟨areaIndex (0, 8, 9), true, ((mkRat (198893) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 149, 153], ⟨areaIndex (3, 4, 5), true, ((mkRat (197263) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 156], ⟨areaIndex (3, 4, 7), true, ((mkRat (11239) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 151], ⟨areaIndex (3, 4, 8), true, ((mkRat (25047) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [30, 146, 132], ⟨areaIndex (3, 5, 7), true, ((mkRat (90723) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 155], ⟨areaIndex (3, 6, 8), true, ((mkRat (75701) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [153, 152, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (400993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 163, 8, 143, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (501623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 20, 159, 134, 11, 23], ⟨areaIndex (4, 6, 9), true, ((mkRat (94249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 167, 15, 134, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (137311) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 167, 15, 134, 13, 25], ⟨areaIndex (5, 6, 8), true, ((mkRat (98093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 162, 145, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (227131) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [139, 153, 12, 8, 171, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (173279) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [139, 153, 12, 8, 16, 156, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (106719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [137, 155, 31, 28, 149, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (163937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [51, 34, 152, 153, 4, 143, 158], ⟨areaIndex (0, 3, 6), true, ((mkRat (341479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [51, 34, 152, 153, 11, 144, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (189027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [53, 150, 172, 34, 166, 25], ⟨areaIndex (3, 5, 6), true, ((mkRat (179901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 150, 172, 34, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (246907) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [167, 177, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (737283) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 170, 178], ⟨areaIndex (0, 4, 6), false, ((mkRat (545037) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 178, 155], ⟨areaIndex (0, 8, 9), true, ((mkRat (398831) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 179, 153], ⟨areaIndex (3, 4, 5), true, ((mkRat (395337) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 176, 175], ⟨areaIndex (3, 5, 7), true, ((mkRat (45457) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 177, 8, 182], ⟨areaIndex (0, 3, 5), true, ((mkRat (214559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 8, 178, 182], ⟨areaIndex (0, 5, 9), true, ((mkRat (150671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 181, 31, 4, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (221177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [31, 179, 25, 28, 180], ⟨areaIndex (3, 5, 9), true, ((mkRat (164581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [184, 13, 25, 8, 169], ⟨areaIndex (4, 5, 8), true, ((mkRat (201961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [185, 12, 186, 34, 174], ⟨areaIndex (0, 5, 7), true, ((mkRat (31033) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [185, 172, 25, 34, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (45009) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 172, 167, 34, 174], ⟨areaIndex (6, 7, 8), true, ((mkRat (160229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 183, 31, 11, 173], ⟨areaIndex (4, 8, 9), true, ((mkRat (55933) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [20, 161, 26, 160, 164, 15, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (47903) 250000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 160, 195, 13, 168, 15, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (31621) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 164, 34, 4, 191, 20, 157], ⟨areaIndex (0, 6, 7), true, ((mkRat (48699) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [15, 23, 183, 20, 178, 165, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (61413) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 31, 16, 165, 11, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (176027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 186, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (68159) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 188, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (407177) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [196, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (78121) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [190, 8, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (387961) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [195, 202, 197], ⟨areaIndex (0, 4, 7), true, ((mkRat (174723) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [197, 15, 193], ⟨areaIndex (0, 7, 8), true, ((mkRat (17921) 40000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 178, 198], ⟨areaIndex (0, 8, 9), true, ((mkRat (404853) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 192, 196], ⟨areaIndex (3, 4, 5), true, ((mkRat (2497) 6250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 199], ⟨areaIndex (3, 4, 7), true, ((mkRat (362027) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 194], ⟨areaIndex (3, 4, 8), true, ((mkRat (102433) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [30, 189, 175], ⟨areaIndex (3, 5, 7), true, ((mkRat (3643) 10000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 198], ⟨areaIndex (3, 6, 8), true, ((mkRat (154413) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [196, 195, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (51387) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 207, 8, 186, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (496629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 20, 202, 177, 11, 23], ⟨areaIndex (4, 6, 9), true, ((mkRat (94629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 211, 15, 177, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (271611) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 211, 15, 177, 13, 25], ⟨areaIndex (5, 6, 8), true, ((mkRat (19737) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 206, 188, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (89439) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [182, 196, 12, 8, 215, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (341973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [182, 196, 12, 8, 16, 199, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (53583) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [180, 198, 31, 28, 192, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (164607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [51, 34, 195, 196, 4, 186, 201], ⟨areaIndex (0, 3, 6), true, ((mkRat (343981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [51, 34, 195, 196, 11, 187, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (94851) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [53, 193, 216, 34, 210, 25], ⟨areaIndex (3, 5, 6), true, ((mkRat (180537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 193, 216, 34, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (492889) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [211, 221, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (745807) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 214, 222], ⟨areaIndex (0, 4, 6), false, ((mkRat (271991) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 222, 198], ⟨areaIndex (0, 8, 9), true, ((mkRat (50691) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 223, 196], ⟨areaIndex (3, 4, 5), true, ((mkRat (400021) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 220, 219], ⟨areaIndex (3, 5, 7), true, ((mkRat (364773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 221, 8, 226], ⟨areaIndex (0, 3, 5), true, ((mkRat (215403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 8, 222, 226], ⟨areaIndex (0, 5, 9), true, ((mkRat (151079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 225, 31, 4, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (222317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [228, 13, 25, 8, 213], ⟨areaIndex (4, 5, 8), true, ((mkRat (204869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [229, 12, 230, 34, 218], ⟨areaIndex (0, 5, 7), true, ((mkRat (157779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 216, 211, 34, 218], ⟨areaIndex (6, 7, 8), true, ((mkRat (82249) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 227, 31, 11, 217], ⟨areaIndex (4, 8, 9), true, ((mkRat (228661) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [20, 205, 26, 203, 208, 15, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (777) 4000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 203, 237, 13, 212, 15, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (128789) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 208, 34, 4, 234, 20, 200], ⟨areaIndex (0, 6, 7), true, ((mkRat (39181) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [15, 23, 227, 20, 222, 209, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (125451) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [204, 31, 16, 209, 11, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (11087) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [4, 34, 208, 12, 201, 238, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (181421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 230, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (340373) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 232, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (408317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [238, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (314789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [233, 8, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (390869) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [237, 245, 239], ⟨areaIndex (0, 4, 7), true, ((mkRat (44059) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 222, 240], ⟨areaIndex (0, 8, 9), true, ((mkRat (408153) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 242, 238], ⟨areaIndex (3, 4, 5), true, ((mkRat (40321) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 241], ⟨areaIndex (3, 4, 7), true, ((mkRat (5678) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 236], ⟨areaIndex (3, 4, 8), true, ((mkRat (414661) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 240], ⟨areaIndex (3, 6, 8), true, ((mkRat (311451) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [238, 237, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (416039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 249, 8, 230, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (492939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 20, 245, 221, 11, 23], ⟨areaIndex (4, 6, 9), true, ((mkRat (47423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 252, 15, 221, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (540597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 252, 15, 221, 13, 25], ⟨areaIndex (5, 6, 8), true, ((mkRat (1546) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 248, 232, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (88779) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [226, 238, 12, 8, 256, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (67971) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [226, 238, 12, 8, 16, 241, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (107427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [224, 240, 31, 28, 242, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (165177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [51, 34, 237, 238, 4, 230, 244], ⟨areaIndex (0, 3, 6), true, ((mkRat (5397) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [51, 34, 237, 238, 11, 231, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (47509) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 235, 257, 34, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (123121) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [252, 262, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (749859) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 255, 263], ⟨areaIndex (0, 4, 6), false, ((mkRat (543431) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 263, 240], ⟨areaIndex (0, 8, 9), true, ((mkRat (408487) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 261, 260], ⟨areaIndex (3, 5, 7), true, ((mkRat (91401) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 262, 8, 266], ⟨areaIndex (0, 3, 5), true, ((mkRat (43173) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 8, 263, 266], ⟨areaIndex (0, 5, 9), true, ((mkRat (151289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 265, 31, 4, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (222859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [249, 13, 25, 8, 254], ⟨areaIndex (4, 5, 8), true, ((mkRat (51751) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [268, 12, 269, 34, 259], ⟨areaIndex (0, 5, 7), true, ((mkRat (39779) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [20, 239, 26, 245, 256], ⟨areaIndex (4, 6, 7), true, ((mkRat (196163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 257, 252, 34, 259], ⟨areaIndex (6, 7, 8), true, ((mkRat (83227) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 267, 31, 11, 258], ⟨areaIndex (4, 8, 9), true, ((mkRat (11549) 50000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 246, 274, 13, 253, 15, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (65027) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 250, 34, 4, 273, 20, 243], ⟨areaIndex (0, 6, 7), true, ((mkRat (196517) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [15, 23, 267, 20, 263, 251, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (63407) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [247, 31, 16, 251, 11, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (22309) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [4, 34, 250, 12, 244, 277, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (91129) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 269, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (170071) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 271, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (408859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [277, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (158027) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [45, 8, 273], ⟨areaIndex (4, 5, 7), false, ((mkRat (692057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [272, 8, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (98251) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [274, 284, 278], ⟨areaIndex (0, 4, 7), true, ((mkRat (354367) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 263, 279], ⟨areaIndex (0, 8, 9), true, ((mkRat (8197) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 281, 277], ⟨areaIndex (3, 4, 5), true, ((mkRat (6333) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 280], ⟨areaIndex (3, 4, 7), true, ((mkRat (45559) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 276], ⟨areaIndex (3, 4, 8), true, ((mkRat (20849) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 279], ⟨areaIndex (3, 6, 8), true, ((mkRat (156407) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [277, 274, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (419217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 289, 8, 269, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (490837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 20, 284, 262, 11, 23], ⟨areaIndex (4, 6, 9), true, ((mkRat (18993) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 292, 15, 262, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (269617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 292, 15, 262, 13, 25], ⟨areaIndex (5, 6, 8), true, ((mkRat (49539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 288, 271, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (221099) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [266, 277, 12, 8, 296, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (67751) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [266, 277, 12, 8, 16, 280, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (107627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [264, 279, 31, 28, 281, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (165471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [285, 34, 274, 277, 4, 269, 283], ⟨areaIndex (0, 3, 6), true, ((mkRat (173107) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [285, 34, 274, 277, 11, 270, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (38057) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 275, 297, 34, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (19691) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [292, 302, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (188007) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 295, 303], ⟨areaIndex (0, 4, 6), false, ((mkRat (543063) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 303, 279], ⟨areaIndex (0, 8, 9), true, ((mkRat (410099) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 301, 300], ⟨areaIndex (3, 5, 7), true, ((mkRat (183049) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 302, 8, 306], ⟨areaIndex (0, 3, 5), true, ((mkRat (216149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 8, 303, 306], ⟨areaIndex (0, 5, 9), true, ((mkRat (75717) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 305, 31, 4, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (4463) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [289, 13, 25, 8, 294], ⟨areaIndex (4, 5, 8), true, ((mkRat (208289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [308, 12, 309, 34, 299], ⟨areaIndex (0, 5, 7), true, ((mkRat (159847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [20, 278, 26, 284, 296], ⟨areaIndex (4, 6, 7), true, ((mkRat (197419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 297, 292, 34, 299], ⟨areaIndex (6, 7, 8), true, ((mkRat (167479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 307, 31, 11, 298], ⟨areaIndex (4, 8, 9), true, ((mkRat (116103) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 286, 314, 13, 293, 15, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (65453) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 290, 34, 4, 313, 20, 282], ⟨areaIndex (0, 6, 7), true, ((mkRat (98449) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [15, 23, 307, 20, 303, 291, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (31879) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [287, 31, 16, 291, 11, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (89537) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [4, 34, 290, 12, 283, 317, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (22851) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 309, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (17) 25))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 311, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (8183) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [317, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (158453) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [45, 8, 313], ⟨areaIndex (4, 5, 7), false, ((mkRat (345663) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [312, 8, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (394289) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [314, 324, 318], ⟨areaIndex (0, 4, 7), true, ((mkRat (711223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 303, 319], ⟨areaIndex (0, 8, 9), true, ((mkRat (410801) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 321, 317], ⟨areaIndex (3, 4, 5), true, ((mkRat (203357) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 320], ⟨areaIndex (3, 4, 7), true, ((mkRat (182537) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 316], ⟨areaIndex (3, 4, 8), true, ((mkRat (209103) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 319], ⟨areaIndex (3, 6, 8), true, ((mkRat (78379) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [317, 314, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (16853) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 329, 8, 309, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (97887) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 20, 324, 302, 11, 23], ⟨areaIndex (4, 6, 9), true, ((mkRat (19009) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 332, 15, 302, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (134633) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 332, 15, 302, 13, 25], ⟨areaIndex (5, 6, 8), true, ((mkRat (99147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 328, 311, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (441247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [306, 317, 12, 8, 336, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (169079) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [306, 317, 12, 8, 16, 320, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (5387) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [304, 319, 31, 28, 321, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (33129) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [325, 34, 314, 317, 4, 309, 323], ⟨areaIndex (0, 3, 6), true, ((mkRat (346837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [325, 34, 314, 317, 11, 310, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (38107) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 315, 337, 34, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (492167) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [332, 342, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (753353) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 335, 343], ⟨areaIndex (0, 4, 6), false, ((mkRat (542733) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 343, 319], ⟨areaIndex (0, 8, 9), true, ((mkRat (411051) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 341, 340], ⟨areaIndex (3, 5, 7), true, ((mkRat (73277) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 342, 8, 346], ⟨areaIndex (0, 3, 5), true, ((mkRat (54097) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 8, 343, 346], ⟨areaIndex (0, 5, 9), true, ((mkRat (151569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 345, 31, 4, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (223327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [329, 13, 25, 8, 334], ⟨areaIndex (4, 5, 8), true, ((mkRat (3268) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [348, 12, 349, 34, 339], ⟨areaIndex (0, 5, 7), true, ((mkRat (160273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [20, 318, 26, 324, 336], ⟨areaIndex (4, 6, 7), true, ((mkRat (198183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 337, 332, 34, 339], ⟨areaIndex (6, 7, 8), true, ((mkRat (6721) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 347, 31, 11, 338], ⟨areaIndex (4, 8, 9), true, ((mkRat (232907) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 326, 354, 13, 333, 15, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (26289) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 330, 34, 4, 353, 20, 322], ⟨areaIndex (0, 6, 7), true, ((mkRat (197121) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [15, 23, 347, 20, 343, 331, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (31987) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [327, 31, 16, 331, 11, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (179439) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [4, 34, 330, 12, 323, 357, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (91571) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 349, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (679761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 351, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (409327) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [357, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (63489) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [45, 8, 353], ⟨areaIndex (4, 5, 7), false, ((mkRat (6909) 10000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [352, 8, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (24697) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [354, 364, 358], ⟨areaIndex (0, 4, 7), true, ((mkRat (712749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 343, 359], ⟨areaIndex (0, 8, 9), true, ((mkRat (411483) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 361, 357], ⟨areaIndex (3, 4, 5), true, ((mkRat (407587) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 360], ⟨areaIndex (3, 4, 7), true, ((mkRat (365439) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 356], ⟨areaIndex (3, 4, 8), true, ((mkRat (418907) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 359], ⟨areaIndex (3, 6, 8), true, ((mkRat (78487) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [357, 354, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (105657) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 369, 8, 349, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (244281) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 20, 364, 342, 11, 23], ⟨areaIndex (4, 6, 9), true, ((mkRat (11887) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 372, 15, 342, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (5381) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 372, 15, 342, 13, 25], ⟨areaIndex (5, 6, 8), true, ((mkRat (99189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 368, 351, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (88113) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [346, 357, 12, 8, 376, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (42219) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [346, 357, 12, 8, 16, 360, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (107811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [344, 359, 31, 28, 361, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (10359) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [365, 34, 354, 357, 4, 349, 363], ⟨areaIndex (0, 3, 6), true, ((mkRat (347263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [365, 34, 354, 357, 11, 350, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (190699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 355, 377, 34, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (492101) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [372, 382, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (754211) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 375, 383], ⟨areaIndex (0, 4, 6), false, ((mkRat (271259) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 383, 359], ⟨areaIndex (0, 8, 9), true, ((mkRat (411647) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 381, 380], ⟨areaIndex (3, 5, 7), true, ((mkRat (73311) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 382, 8, 386], ⟨areaIndex (0, 3, 5), true, ((mkRat (108273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 8, 383, 386], ⟨areaIndex (0, 5, 9), true, ((mkRat (151657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 385, 31, 4, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (111721) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [369, 13, 25, 8, 374], ⟨areaIndex (4, 5, 8), true, ((mkRat (52423) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [388, 12, 389, 34, 379], ⟨areaIndex (0, 5, 7), true, ((mkRat (40139) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [20, 358, 26, 364, 376], ⟨areaIndex (4, 6, 7), true, ((mkRat (9933) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 387, 31, 11, 378], ⟨areaIndex (4, 8, 9), true, ((mkRat (233393) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 366, 394, 13, 373, 15, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (32947) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 370, 34, 4, 393, 20, 362], ⟨areaIndex (0, 6, 7), true, ((mkRat (197279) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [15, 23, 387, 20, 383, 371, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (8013) 62500))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [367, 31, 16, 371, 11, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (89829) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [4, 34, 370, 12, 363, 396, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (183351) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 389, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (679603) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 391, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (204721) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [396, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (79447) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [45, 8, 393], ⟨areaIndex (4, 5, 7), false, ((mkRat (690617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [392, 8, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (98923) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 383, 398], ⟨areaIndex (0, 8, 9), true, ((mkRat (411907) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 399], ⟨areaIndex (3, 4, 7), true, ((mkRat (182829) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 395], ⟨areaIndex (3, 4, 8), true, ((mkRat (419393) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 398], ⟨areaIndex (3, 6, 8), true, ((mkRat (9819) 31250))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [396, 394, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (52931) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 20, 403, 382, 11, 23], ⟨areaIndex (4, 6, 9), true, ((mkRat (11891) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 409, 15, 382, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (6723) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 406, 391, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (440141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [386, 396, 12, 8, 412, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (168751) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [386, 396, 12, 8, 16, 399, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (21571) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [384, 398, 31, 28, 400, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (82903) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [404, 34, 394, 396, 4, 389, 402], ⟨areaIndex (0, 3, 6), true, ((mkRat (347541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [404, 34, 394, 396, 11, 390, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (38161) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [409, 417, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (754749) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 411, 418], ⟨areaIndex (0, 4, 6), false, ((mkRat (27119) 50000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 418, 398], ⟨areaIndex (0, 8, 9), true, ((mkRat (412013) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 416, 415], ⟨areaIndex (3, 5, 7), true, ((mkRat (366661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 417, 8, 420], ⟨areaIndex (0, 3, 5), true, ((mkRat (216649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 419, 31, 4, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (111757) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [422, 12, 423, 34, 414], ⟨areaIndex (0, 5, 7), true, ((mkRat (160733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [20, 397, 26, 403, 412], ⟨areaIndex (4, 6, 7), true, ((mkRat (99481) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 421, 31, 11, 413], ⟨areaIndex (4, 8, 9), true, ((mkRat (7303) 31250))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [34, 405, 426, 13, 410, 15, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (132003) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 407, 34, 4, 425, 20, 401], ⟨areaIndex (0, 6, 7), true, ((mkRat (197379) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [15, 23, 421, 20, 418, 408, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (128381) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [4, 34, 407, 12, 402, 428, 45], ⟨areaIndex (3, 5, 6), true, ((mkRat (91741) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [428, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (318003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [426, 432, 429], ⟨areaIndex (0, 4, 7), true, ((mkRat (89293) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 418, 430], ⟨areaIndex (0, 8, 9), true, ((mkRat (206093) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 431, 428], ⟨areaIndex (3, 4, 5), true, ((mkRat (81697) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 427], ⟨areaIndex (3, 4, 8), true, ((mkRat (26231) 62500))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 430], ⟨areaIndex (3, 6, 8), true, ((mkRat (314381) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [428, 426, 34], ⟨areaIndex (4, 5, 7), true, ((mkRat (84793) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 435, 8, 423, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (30479) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 6, true⟩, [42, 30, 16, 424, 12, 431, 34], ⟨areaIndex (5, 6, 9), true, ((mkRat (103491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 437, 15, 417, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (537667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 434, 424, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (219931) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 433 (0, 4, 7) false, [((mkRat (-89293) 125000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 436 (3, 4, 8) false, [((mkRat (-88731) 62500), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 26 (3, 6, 7) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 34 (5, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 440 (5, 6, 9) false, [((mkRat (-103491) 1000000), []), (-1, [4, 7]), (1, [4, 13]), (1, [5, 6]), (-1, [5, 12]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 423 (0, 3, 5) true, [((mkRat (-216649) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 439 (0, 3, 5) true, [((mkRat (30479) 62500), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 441 (0, 3, 6) true, [((mkRat (537667) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 442 (0, 3, 9) true, [((mkRat (219931) 500000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.endpoint 432 (0, 4, 6) false, [((mkRat (-318003) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 25 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 437 (3, 6, 8) false, [((mkRat (-314381) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 438 (4, 5, 7) true, [((mkRat (-84793) 200000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 18 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 2 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 12 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 8 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 23 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 31 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩],
    [⟨0, 8, true, ((mkRat (770171) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (143167) 250000))⟩,
    ⟨2, 9, true, ((mkRat (535949) 1000000))⟩,
    ⟨3, 7, true, ((mkRat (399981) 1000000))⟩,
    ⟨4, 7, true, ((mkRat (401557) 1000000))⟩,
    ⟨5, 5, true, ((mkRat (14299) 62500))⟩,
    ⟨6, 5, false, ((mkRat (266071) 500000))⟩,
    ⟨7, 7, false, ((mkRat (336733) 500000))⟩,
    ⟨8, 13, false, ((mkRat (155927) 250000))⟩,
    ⟨9, 6, true, ((mkRat (44979) 125000))⟩,
    ⟨10, 2, false, ((mkRat (212251) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (20863) 100000))⟩,
    ⟨10, 11, true, ((mkRat (906579) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (609279) 1000000))⟩,
    ⟨12, 5, false, ((mkRat (525087) 1000000))⟩,
    ⟨13, 1, true, ((mkRat (5477) 12500))⟩,
    ⟨14, 0, false, ((mkRat (446347) 500000))⟩,
    ⟨15, 0, true, ((mkRat (89153) 200000))⟩,
    ⟨2, 9, true, ((mkRat (67499) 125000))⟩,
    ⟨16, 0, true, ((mkRat (228959) 500000))⟩,
    ⟨17, 5, true, ((mkRat (229417) 1000000))⟩,
    ⟨3, 7, true, ((mkRat (203137) 500000))⟩,
    ⟨18, 4, true, ((mkRat (58449) 500000))⟩,
    ⟨7, 7, false, ((mkRat (166747) 250000))⟩,
    ⟨8, 13, false, ((mkRat (24931) 40000))⟩,
    ⟨9, 6, true, ((mkRat (90081) 250000))⟩,
    ⟨10, 2, false, ((mkRat (42347) 200000))⟩,
    ⟨10, 4, false, ((mkRat (41709) 200000))⟩,
    ⟨10, 11, true, ((mkRat (113379) 125000))⟩,
    ⟨11, 6, false, ((mkRat (608647) 1000000))⟩,
    ⟨12, 5, false, ((mkRat (525033) 1000000))⟩,
    ⟨19, 1, false, ((mkRat (446347) 500000))⟩,
    ⟨13, 1, true, ((mkRat (109807) 250000))⟩,
    ⟨13, 2, true, ((mkRat (104179) 1000000))⟩,
    ⟨0, 8, true, ((mkRat (385297) 500000))⟩,
    ⟨20, 3, true, ((mkRat (104179) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (572683) 1000000))⟩,
    ⟨14, 0, false, ((mkRat (892633) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (540337) 1000000))⟩,
    ⟨16, 0, true, ((mkRat (458393) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (343863) 1000000))⟩,
    ⟨22, 12, false, ((mkRat (21603) 25000))⟩,
    ⟨17, 5, true, ((mkRat (230827) 1000000))⟩,
    ⟨3, 7, true, ((mkRat (407687) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (117047) 1000000))⟩,
    ⟨7, 7, false, ((mkRat (666539) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (622827) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (14419) 40000))⟩,
    ⟨10, 2, false, ((mkRat (211359) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (208349) 1000000))⟩,
    ⟨10, 11, true, ((mkRat (907367) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (121691) 200000))⟩,
    ⟨12, 5, false, ((mkRat (525009) 1000000))⟩,
    ⟨19, 1, false, ((mkRat (892633) 1000000))⟩],
    [((mkRat (458393) 1000000), (mkRat (892633) 1000000)), ((mkRat (109807) 250000), (mkRat (892633) 1000000)), ((mkRat (104179) 1000000), (mkRat (211359) 1000000)), ((mkRat (104179) 1000000), (mkRat (394971) 1000000)), ((mkRat (117047) 1000000), (mkRat (208349) 1000000)), ((mkRat (230827) 1000000), (mkRat (525009) 1000000)), ((mkRat (14419) 40000), (mkRat (121691) 200000)), ((mkRat (407687) 1000000), (mkRat (666539) 1000000)), ((mkRat (385297) 500000), 1), ((mkRat (540337) 1000000), (mkRat (880153) 1000000)), ((mkRat (572683) 1000000), (mkRat (880157) 1000000)), ((mkRat (907367) 1000000), 1), ((mkRat (364909) 500000), (mkRat (21603) 25000)), ((mkRat (343863) 1000000), (mkRat (622827) 1000000))]⟩⟩

def bittt_node_rmmppmmmmpmStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-186790563709) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-55816911931) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-4030586523) 25000000000)),
    .box (0, 4, 6) false ((mkRat (-97211424631) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-483819396983) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (5505096159) 1000000000000)),
    .box (0, 5, 9) false ((mkRat (-38696316863) 1000000000000)),
    .box (0, 6, 9) false ((mkRat (81424891319) 1000000000000)),
    .box (0, 8, 9) false ((mkRat (-114027225367) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-20201177423) 125000000000)),
    .box (1, 3, 9) true ((mkRat (12890992967) 250000000000)),
    .box (1, 5, 6) true ((mkRat (25548691337) 500000000000)),
    .box (1, 5, 7) true ((mkRat (7128087579) 125000000000)),
    .box (1, 5, 8) true ((mkRat (3040739467) 500000000000)),
    .box (1, 5, 9) true ((mkRat (8142642889) 100000000000)),
    .box (1, 6, 8) true ((mkRat (1334828517) 62500000000)),
    .box (1, 8, 9) false ((mkRat (-16526644791) 100000000000)),
    .box (2, 4, 5) true ((mkRat (-54975259559) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-4156274153) 500000000000)),
    .box (2, 5, 6) false ((mkRat (207024157) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-40248137181) 200000000000)),
    .box (2, 5, 8) false ((mkRat (-120148501439) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-146466763507) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (13852041289) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (10804247671) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-332189239041) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-208483726079) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-5038584951) 250000000000)),
    .box (3, 6, 8) false ((mkRat (-3708912867) 50000000000)),
    .box (3, 6, 9) false ((mkRat (888752051) 12500000000)),
    .box (4, 5, 7) true ((mkRat (-200783631227) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-228823102959) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (9573606673) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (-4472295063) 50000000000)),
    .box (6, 7, 9) false ((mkRat (1771881191) 20000000000)),
    .box (6, 8, 9) false ((mkRat (-54717389) 25000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((0, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (916519324411) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (186790563709) 1000000000000))),
    (.floor (0, 3, 6) true, ((mkRat (55816911931) 200000000000))),
    (.floor (0, 3, 8) true, ((mkRat (721337896637) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (332189239041) 1000000000000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989146735959) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (512815160587) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (399936643837) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (940338457743) 1000000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (273397645289) 500000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (565982576027) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (943708231677) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (828296696523) 1000000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (690558185829) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (347568693969) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (775789963149) 1000000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (687499134837) 1000000000000))),
    (.cap (4, 5, 9) true .box, ((mkRat (579672636629) 1000000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (538119709509) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [40, 4, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (709357) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [43, 27, 14], ⟨areaIndex (0, 3, 6), false, ((mkRat (568339) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [50, 27, 36], ⟨areaIndex (3, 5, 6), false, ((mkRat (40379) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 5, 7, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (24557) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 12, 6, 7, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (74257) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [9, 11, 7, 13, 45], ⟨areaIndex (0, 5, 7), true, ((mkRat (32329) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 15, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (32329) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 6, 31, 3, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (219123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [23, 25, 19, 31, 49], ⟨areaIndex (3, 5, 9), true, ((mkRat (13729) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [19, 12, 25, 7, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (186101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [20, 13, 26, 8, 55], ⟨areaIndex (4, 6, 7), true, ((mkRat (7609) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 36, 27, 35, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (128517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [25, 14, 27, 12, 43], ⟨areaIndex (5, 6, 8), true, ((mkRat (9623) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 17, 31, 10, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (165489) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [35, 6, 26, 12, 24, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (172293) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [35, 58, 64, 12, 32, 14, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (9807) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 21, 35, 3, 59, 20, 54], ⟨areaIndex (0, 6, 7), true, ((mkRat (43423) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 31, 16, 22, 10, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (164867) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 5 7 9), [59, 31, 16, 25, 60, 29, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (18843) 200000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [8, 72, 33, 59, 10, 35, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (74803) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [57, 39, 25, 16, 12, 30, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (6079) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 57, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (699691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 61, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (405123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [69, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (28407) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [63, 7, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (372101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 73, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (167803) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 71], ⟨areaIndex (3, 4, 7), true, ((mkRat (350867) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 67], ⟨areaIndex (3, 4, 8), true, ((mkRat (351489) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [50, 68, 66], ⟨areaIndex (3, 6, 8), false, ((mkRat (507267) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [30, 62, 74], ⟨areaIndex (3, 5, 7), true, ((mkRat (163777) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [35, 66, 65], ⟨areaIndex (5, 7, 8), true, ((mkRat (317747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [40, 20, 77, 5, 9, 80], ⟨areaIndex (4, 6, 7), true, ((mkRat (83007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 6, true⟩, [42, 30, 16, 61, 11, 68, 35], ⟨areaIndex (5, 6, 9), true, ((mkRat (102219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 79, 61, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (511733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [45, 69, 11, 7, 10, 73], ⟨areaIndex (0, 5, 9), true, ((mkRat (138617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [45, 69, 11, 7, 55, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (91571) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [45, 69, 11, 7, 16, 71, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (13101) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [82, 38, 31, 28, 68, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (79411) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [51, 35, 85, 69, 10, 88, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (92657) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [52, 86, 33, 69, 3, 57, 61], ⟨areaIndex (0, 3, 6), true, ((mkRat (163633) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [52, 86, 33, 69, 34, 84, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (129057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [53, 94, 66, 35, 83, 25], ⟨areaIndex (3, 5, 6), true, ((mkRat (35703) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 94, 66, 35, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (486353) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 33, 92], ⟨areaIndex (0, 4, 6), false, ((mkRat (549983) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [70, 14, 94], ⟨areaIndex (0, 7, 8), true, ((mkRat (395749) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 92, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (185657) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 95, 69], ⟨areaIndex (3, 4, 5), true, ((mkRat (73917) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 91, 90], ⟨areaIndex (3, 5, 7), true, ((mkRat (35663) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [69, 85, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (89271) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 93, 7, 97], ⟨areaIndex (0, 3, 5), true, ((mkRat (210319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [9, 11, 7, 70, 97], ⟨areaIndex (0, 5, 7), true, ((mkRat (146723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 92, 97], ⟨areaIndex (0, 5, 9), true, ((mkRat (9293) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [31, 95, 25, 28, 96], ⟨areaIndex (3, 5, 9), true, ((mkRat (166841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [100, 12, 25, 7, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (192883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [101, 66, 25, 35, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (91857) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 66, 27, 35, 89], ⟨areaIndex (6, 7, 8), true, ((mkRat (144137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 99, 31, 10, 87], ⟨areaIndex (4, 8, 9), true, ((mkRat (38721) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [20, 98, 26, 78, 80, 14, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (184243) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [35, 78, 111, 12, 102, 14, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (61507) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 80, 35, 3, 104, 20, 75], ⟨areaIndex (0, 6, 7), true, ((mkRat (187957) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [14, 23, 99, 20, 92, 81, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (21901) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 31, 16, 81, 10, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (43009) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 103, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (171457) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [112, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (154507) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [107, 7, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (378883) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [113, 14, 109], ⟨areaIndex (0, 7, 8), true, ((mkRat (212547) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 92, 114], ⟨areaIndex (0, 8, 9), true, ((mkRat (387819) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 108, 112], ⟨areaIndex (3, 4, 5), true, ((mkRat (24983) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 115], ⟨areaIndex (3, 4, 7), true, ((mkRat (89509) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 110], ⟨areaIndex (3, 4, 8), true, ((mkRat (75921) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [30, 106, 90], ⟨areaIndex (3, 5, 7), true, ((mkRat (364649) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 114], ⟨areaIndex (3, 6, 8), true, ((mkRat (59101) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [112, 111, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (400257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 121, 7, 103, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (496419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 20, 117, 93, 10, 23], ⟨areaIndex (4, 6, 9), true, ((mkRat (94303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 125, 14, 93, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (275917) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 125, 14, 93, 12, 25], ⟨areaIndex (5, 6, 8), true, ((mkRat (48931) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 120, 61, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (1436) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [43, 31, 120, 61, 118, 123], ⟨areaIndex (4, 8, 9), true, ((mkRat (19403) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [97, 112, 11, 7, 129, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (349483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [97, 112, 11, 7, 16, 115, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (26591) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [96, 114, 31, 28, 108, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (33567) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [51, 35, 111, 112, 3, 103, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (10647) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [51, 35, 111, 112, 10, 105, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (94611) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [53, 109, 130, 35, 124, 25], ⟨areaIndex (3, 5, 6), true, ((mkRat (93127) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 109, 130, 35, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (241859) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [125, 136, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (729209) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 128, 137], ⟨areaIndex (0, 4, 6), false, ((mkRat (136193) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 137, 114], ⟨areaIndex (0, 8, 9), true, ((mkRat (391727) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 138, 112], ⟨areaIndex (3, 4, 5), true, ((mkRat (100567) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [23, 31, 132], ⟨areaIndex (3, 4, 8), true, ((mkRat (38003) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 135, 134], ⟨areaIndex (3, 5, 7), true, ((mkRat (367199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 136, 7, 141], ⟨areaIndex (0, 3, 5), true, ((mkRat (1717) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 137, 141], ⟨areaIndex (0, 5, 9), true, ((mkRat (75389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 140, 31, 3, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (13761) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [31, 138, 25, 28, 139], ⟨areaIndex (3, 5, 9), true, ((mkRat (84619) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [143, 12, 25, 7, 127], ⟨areaIndex (4, 5, 8), true, ((mkRat (3209) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [145, 11, 146, 35, 133], ⟨areaIndex (0, 5, 7), true, ((mkRat (154827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [145, 130, 25, 35, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (93359) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 130, 125, 35, 133], ⟨areaIndex (6, 7, 8), true, ((mkRat (156761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 142, 31, 10, 131], ⟨areaIndex (4, 8, 9), true, ((mkRat (109867) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [20, 119, 26, 118, 122, 14, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (189867) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [35, 118, 155, 12, 126, 14, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (130499) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 122, 35, 3, 151, 20, 116], ⟨areaIndex (0, 6, 7), true, ((mkRat (193827) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [14, 23, 142, 20, 137, 144, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (118273) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 31, 16, 144, 10, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (174859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 146, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (340761) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 148, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (12693) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [156, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (316499) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [150, 7, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (24461) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [155, 162, 157], ⟨areaIndex (0, 4, 7), true, ((mkRat (700193) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 137, 158], ⟨areaIndex (0, 8, 9), true, ((mkRat (80099) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 152, 156], ⟨areaIndex (3, 4, 5), true, ((mkRat (410217) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 159], ⟨areaIndex (3, 4, 7), true, ((mkRat (360859) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 154], ⟨areaIndex (3, 4, 8), true, ((mkRat (202867) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [30, 149, 134], ⟨areaIndex (3, 5, 7), true, ((mkRat (184301) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 158], ⟨areaIndex (3, 6, 8), true, ((mkRat (304273) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [156, 155, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (206683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 166, 7, 146, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (48593) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 20, 162, 136, 10, 23], ⟨areaIndex (4, 6, 9), true, ((mkRat (95007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 170, 14, 136, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (271533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 170, 14, 136, 12, 25], ⟨areaIndex (5, 6, 8), true, ((mkRat (98729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 165, 148, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (111711) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [141, 156, 11, 7, 174, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (341773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [141, 156, 11, 7, 16, 159, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (53487) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [139, 158, 31, 28, 152, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (169327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [51, 35, 155, 156, 3, 146, 161], ⟨areaIndex (0, 3, 6), true, ((mkRat (345931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [51, 35, 155, 156, 10, 147, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (38051) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [53, 153, 175, 35, 169, 25], ⟨areaIndex (3, 5, 6), true, ((mkRat (187567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 153, 175, 35, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (241159) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [170, 180, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (185801) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 173, 181], ⟨areaIndex (0, 4, 6), false, ((mkRat (108607) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 181, 158], ⟨areaIndex (0, 8, 9), true, ((mkRat (50191) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 182, 156], ⟨areaIndex (3, 4, 5), true, ((mkRat (205533) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 179, 178], ⟨areaIndex (3, 5, 7), true, ((mkRat (369301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 180, 7, 185], ⟨areaIndex (0, 3, 5), true, ((mkRat (108103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 181, 185], ⟨areaIndex (0, 5, 9), true, ((mkRat (151437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 184, 31, 3, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (6939) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [31, 182, 25, 28, 183], ⟨areaIndex (3, 5, 9), true, ((mkRat (84991) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [187, 12, 25, 7, 172], ⟨areaIndex (4, 5, 8), true, ((mkRat (211493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [188, 11, 189, 35, 177], ⟨areaIndex (0, 5, 7), true, ((mkRat (79661) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [188, 175, 25, 35, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (37539) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [20, 157, 26, 162, 174], ⟨areaIndex (4, 6, 7), true, ((mkRat (97897) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 175, 170, 35, 177], ⟨areaIndex (6, 7, 8), true, ((mkRat (163391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 186, 31, 10, 176], ⟨areaIndex (4, 8, 9), true, ((mkRat (28501) 125000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [35, 163, 196, 12, 171, 14, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (26949) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 167, 35, 3, 194, 20, 160], ⟨areaIndex (0, 6, 7), true, ((mkRat (196051) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [14, 23, 186, 20, 181, 168, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (24907) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [164, 31, 16, 168, 10, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (178013) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 189, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (679941) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 191, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (25503) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [199, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (64149) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [193, 7, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (397493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [196, 205, 200], ⟨areaIndex (0, 4, 7), true, ((mkRat (71259) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 181, 201], ⟨areaIndex (0, 8, 9), true, ((mkRat (40779) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 195, 199], ⟨areaIndex (3, 4, 5), true, ((mkRat (5193) 12500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 202], ⟨areaIndex (3, 4, 7), true, ((mkRat (364013) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 198], ⟨areaIndex (3, 4, 8), true, ((mkRat (51751) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [30, 192, 178], ⟨areaIndex (3, 5, 7), true, ((mkRat (92489) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 201], ⟨areaIndex (3, 6, 8), true, ((mkRat (62107) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [199, 196, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (423539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 209, 7, 189, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (480707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 20, 205, 180, 10, 23], ⟨areaIndex (4, 6, 9), true, ((mkRat (47703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 213, 14, 180, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (134201) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 213, 14, 180, 12, 25], ⟨areaIndex (5, 6, 8), true, ((mkRat (99349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 208, 191, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (439549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [185, 199, 11, 7, 217, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (84253) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [185, 199, 11, 7, 16, 202, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (107559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [183, 201, 31, 28, 195, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (170007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [51, 35, 196, 199, 3, 189, 204], ⟨areaIndex (0, 3, 6), true, ((mkRat (348539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [51, 35, 196, 199, 10, 190, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (190941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [53, 197, 218, 35, 212, 25], ⟨areaIndex (3, 5, 6), true, ((mkRat (94121) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 197, 218, 35, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (481317) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [213, 223, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (376037) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 216, 224], ⟨areaIndex (0, 4, 6), false, ((mkRat (10839) 20000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 224, 201], ⟨areaIndex (0, 8, 9), true, ((mkRat (102119) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [20, 225, 199], ⟨areaIndex (3, 4, 5), true, ((mkRat (415987) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 222, 221], ⟨areaIndex (3, 5, 7), true, ((mkRat (185283) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 223, 7, 228], ⟨areaIndex (0, 3, 5), true, ((mkRat (217087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 224, 228], ⟨areaIndex (0, 5, 9), true, ((mkRat (75929) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 227, 31, 3, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (44647) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [230, 12, 25, 7, 215], ⟨areaIndex (4, 5, 8), true, ((mkRat (214743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [231, 11, 232, 35, 220], ⟨areaIndex (0, 5, 7), true, ((mkRat (32433) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [20, 200, 26, 205, 217], ⟨areaIndex (4, 6, 7), true, ((mkRat (20067) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 218, 213, 35, 220], ⟨areaIndex (6, 7, 8), true, ((mkRat (8397) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 229, 31, 10, 219], ⟨areaIndex (4, 8, 9), true, ((mkRat (116631) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [35, 227, 26, 12, 231, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (188763) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [35, 206, 237, 12, 214, 14, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (34399) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 210, 35, 3, 236, 20, 203], ⟨areaIndex (0, 6, 7), true, ((mkRat (197327) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [14, 23, 229, 20, 224, 211, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (127067) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [207, 31, 16, 211, 10, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (90029) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 232, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (33953) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 234, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (81847) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [241, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (80899) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [235, 7, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (400743) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [237, 247, 242], ⟨areaIndex (0, 4, 7), true, ((mkRat (721593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 224, 243], ⟨areaIndex (0, 8, 9), true, ((mkRat (6422) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 244], ⟨areaIndex (3, 4, 7), true, ((mkRat (183029) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 239], ⟨areaIndex (3, 4, 8), true, ((mkRat (209631) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 243], ⟨areaIndex (3, 6, 8), true, ((mkRat (313067) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [241, 237, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (215633) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 20, 247, 223, 10, 23], ⟨areaIndex (4, 6, 9), true, ((mkRat (47837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 253, 14, 223, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (8348) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 253, 14, 223, 12, 25], ⟨areaIndex (5, 6, 8), true, ((mkRat (99599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 250, 234, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (436331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [228, 241, 11, 7, 256, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (334949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [228, 241, 11, 7, 16, 244, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (107939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [226, 243, 31, 28, 240, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (170567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [51, 35, 237, 241, 3, 232, 246], ⟨areaIndex (0, 3, 6), true, ((mkRat (350157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [51, 35, 237, 241, 10, 233, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (95739) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 238, 257, 35, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (240457) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [253, 262, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (11816) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 255, 263], ⟨areaIndex (0, 4, 6), false, ((mkRat (108229) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 263, 243], ⟨areaIndex (0, 8, 9), true, ((mkRat (82309) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 261, 260], ⟨areaIndex (3, 5, 7), true, ((mkRat (185753) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 262, 7, 266], ⟨areaIndex (0, 3, 5), true, ((mkRat (27211) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 263, 266], ⟨areaIndex (0, 5, 9), true, ((mkRat (9511) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 265, 31, 3, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (22379) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [268, 11, 269, 35, 259], ⟨areaIndex (0, 5, 7), true, ((mkRat (20449) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [20, 242, 26, 247, 256], ⟨areaIndex (4, 6, 7), true, ((mkRat (50833) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 257, 253, 35, 259], ⟨areaIndex (6, 7, 8), true, ((mkRat (84943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 267, 31, 10, 258], ⟨areaIndex (4, 8, 9), true, ((mkRat (58909) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [35, 265, 26, 12, 268, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (189449) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [35, 248, 273, 12, 254, 14, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (139433) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 251, 35, 3, 272, 20, 245], ⟨areaIndex (0, 6, 7), true, ((mkRat (99029) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [14, 23, 267, 20, 263, 252, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (128597) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [249, 31, 16, 252, 10, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (45367) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 269, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (678459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 271, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (40979) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [277, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (325433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [46, 7, 272], ⟨areaIndex (4, 5, 7), false, ((mkRat (687117) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [273, 283, 278], ⟨areaIndex (0, 4, 7), true, ((mkRat (726823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 263, 279], ⟨areaIndex (0, 8, 9), true, ((mkRat (16523) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 280], ⟨areaIndex (3, 4, 7), true, ((mkRat (91867) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 275], ⟨areaIndex (3, 4, 8), true, ((mkRat (105409) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 279], ⟨areaIndex (3, 6, 8), true, ((mkRat (314597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 20, 283, 262, 10, 23], ⟨areaIndex (4, 6, 9), true, ((mkRat (95847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 289, 14, 262, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (266371) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [43, 289, 14, 262, 282, 48], ⟨areaIndex (0, 6, 7), false, ((mkRat (175351) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 289, 14, 262, 12, 25], ⟨areaIndex (5, 6, 8), true, ((mkRat (399) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 286, 271, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (54283) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [266, 277, 11, 7, 291, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (20853) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [266, 277, 11, 7, 16, 280, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (108203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [264, 279, 31, 28, 276, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (85421) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [284, 35, 273, 277, 3, 269, 282], ⟨areaIndex (0, 3, 6), true, ((mkRat (70251) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [284, 35, 273, 277, 10, 270, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (38371) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 274, 293, 35, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (48067) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [289, 298, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (189713) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 290, 299], ⟨areaIndex (0, 4, 6), false, ((mkRat (108119) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 299, 279], ⟨areaIndex (0, 8, 9), true, ((mkRat (103363) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 297, 296], ⟨areaIndex (3, 5, 7), true, ((mkRat (74409) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 298, 7, 302], ⟨areaIndex (0, 3, 5), true, ((mkRat (109049) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 301, 31, 3, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (112071) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [304, 11, 305, 35, 295], ⟨areaIndex (0, 5, 7), true, ((mkRat (82247) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [20, 278, 26, 283, 291], ⟨areaIndex (4, 6, 7), true, ((mkRat (41001) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [308, 11, 283, 35, 292], ⟨areaIndex (4, 5, 6), true, ((mkRat (70331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 293, 289, 35, 295], ⟨areaIndex (6, 7, 8), true, ((mkRat (171101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 303, 31, 10, 294], ⟨areaIndex (4, 8, 9), true, ((mkRat (118583) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [31, 299, 28, 303, 294], ⟨areaIndex (6, 8, 9), true, ((mkRat (129629) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [35, 301, 26, 12, 304, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (1519) 8000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 287, 35, 3, 307, 20, 281], ⟨areaIndex (0, 6, 7), true, ((mkRat (198551) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [285, 31, 16, 288, 10, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (9111) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 306, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (205071) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [309, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (163331) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [46, 7, 307], ⟨areaIndex (4, 5, 7), false, ((mkRat (137243) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [308, 46, 314], ⟨areaIndex (0, 4, 6), false, ((mkRat (540153) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [308, 317, 314], ⟨areaIndex (0, 4, 7), true, ((mkRat (365109) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 299, 312], ⟨areaIndex (0, 8, 9), true, ((mkRat (103621) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 315], ⟨areaIndex (3, 4, 7), true, ((mkRat (18411) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 311], ⟨areaIndex (3, 4, 8), true, ((mkRat (211583) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 312], ⟨areaIndex (3, 6, 8), true, ((mkRat (315629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 20, 317, 298, 10, 23], ⟨areaIndex (4, 6, 9), true, ((mkRat (95963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 324, 14, 298, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (53171) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [43, 324, 14, 298, 316, 48], ⟨areaIndex (0, 6, 7), false, ((mkRat (34991) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 324, 14, 298, 12, 25], ⟨areaIndex (5, 6, 8), true, ((mkRat (24963) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 321, 306, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (86571) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [319, 309, 11, 7, 3, 298], ⟨areaIndex (0, 3, 5), true, ((mkRat (218277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [319, 309, 11, 7, 10, 299], ⟨areaIndex (0, 5, 9), true, ((mkRat (3813) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [319, 309, 11, 7, 326, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (166303) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [319, 309, 11, 7, 16, 315, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (108361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [300, 312, 31, 28, 313, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (42753) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [318, 35, 308, 309, 3, 330, 316], ⟨areaIndex (0, 3, 6), true, ((mkRat (70447) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [318, 35, 308, 309, 10, 331, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (24029) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 310, 328, 35, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (96101) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [40, 330, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (67787) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [324, 335, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (23777) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 325, 336], ⟨areaIndex (0, 4, 6), false, ((mkRat (270051) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 336, 312], ⟨areaIndex (0, 8, 9), true, ((mkRat (414861) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 334, 333], ⟨areaIndex (3, 5, 7), true, ((mkRat (372373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 335, 7, 340], ⟨areaIndex (0, 3, 5), true, ((mkRat (109233) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 339, 31, 3, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (224411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [342, 11, 343, 35, 332], ⟨areaIndex (0, 5, 7), true, ((mkRat (41301) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [20, 314, 26, 317, 326], ⟨areaIndex (4, 6, 7), true, ((mkRat (103067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [346, 11, 317, 35, 327], ⟨areaIndex (4, 5, 6), true, ((mkRat (141607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 328, 324, 35, 332], ⟨areaIndex (6, 7, 8), true, ((mkRat (172011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 341, 31, 10, 329], ⟨areaIndex (4, 8, 9), true, ((mkRat (238241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [31, 336, 28, 341, 329], ⟨areaIndex (6, 8, 9), true, ((mkRat (26087) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [35, 339, 26, 12, 342, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (190191) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 322, 35, 3, 345, 20, 338], ⟨areaIndex (0, 6, 7), true, ((mkRat (49731) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [320, 31, 16, 323, 10, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (182707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 344, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (410411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [347, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (327607) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [46, 7, 345], ⟨areaIndex (4, 5, 7), false, ((mkRat (137101) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [346, 46, 352], ⟨areaIndex (0, 4, 6), false, ((mkRat (538651) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [346, 355, 352], ⟨areaIndex (0, 4, 7), true, ((mkRat (146533) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 336, 350], ⟨areaIndex (0, 8, 9), true, ((mkRat (415667) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 353], ⟨areaIndex (3, 4, 7), true, ((mkRat (368707) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 349], ⟨areaIndex (3, 4, 8), true, ((mkRat (424241) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 350], ⟨areaIndex (3, 6, 8), true, ((mkRat (63287) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 362, 14, 335, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (66363) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [43, 362, 14, 335, 354, 48], ⟨areaIndex (0, 6, 7), false, ((mkRat (349291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 362, 14, 335, 12, 25], ⟨areaIndex (5, 6, 8), true, ((mkRat (24983) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 359, 344, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (53959) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [357, 347, 11, 7, 3, 335], ⟨areaIndex (0, 3, 5), true, ((mkRat (109527) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [357, 347, 11, 7, 10, 336], ⟨areaIndex (0, 5, 9), true, ((mkRat (153011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [357, 347, 11, 7, 363, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (331523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [357, 347, 11, 7, 16, 353, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (13561) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [337, 350, 31, 28, 351, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (171131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [356, 35, 346, 347, 3, 367, 354], ⟨areaIndex (0, 3, 6), true, ((mkRat (70641) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [356, 35, 346, 347, 10, 368, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (192581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [53, 348, 365, 35, 50, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (60047) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [40, 367, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (677093) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [362, 372, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (9533) 12500))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 373, 350], ⟨areaIndex (0, 8, 9), true, ((mkRat (26001) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 371, 370], ⟨areaIndex (3, 5, 7), true, ((mkRat (372619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 372, 7, 357], ⟨areaIndex (0, 3, 5), true, ((mkRat (109611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 376, 31, 3, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (28081) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [378, 11, 379, 35, 369], ⟨areaIndex (0, 5, 7), true, ((mkRat (6641) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [20, 352, 26, 355, 363], ⟨areaIndex (4, 6, 7), true, ((mkRat (207009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [382, 11, 355, 35, 364], ⟨areaIndex (4, 5, 6), true, ((mkRat (142343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [31, 373, 28, 377, 366], ⟨areaIndex (6, 8, 9), true, ((mkRat (32779) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [35, 376, 26, 12, 378, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (190463) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 360, 35, 3, 381, 20, 375], ⟨areaIndex (0, 6, 7), true, ((mkRat (49833) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [358, 31, 16, 361, 10, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (36611) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [30, 380, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (51331) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [383, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (328343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [46, 7, 381], ⟨areaIndex (4, 5, 7), false, ((mkRat (171171) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [382, 46, 386], ⟨areaIndex (0, 4, 6), false, ((mkRat (67171) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 373, 384], ⟨areaIndex (0, 8, 9), true, ((mkRat (416697) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 30, 387], ⟨areaIndex (3, 4, 7), true, ((mkRat (73811) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 384], ⟨areaIndex (3, 6, 8), true, ((mkRat (79279) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 394, 14, 372, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (530223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [43, 394, 14, 372, 388, 48], ⟨areaIndex (0, 6, 7), false, ((mkRat (10899) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 394, 14, 372, 12, 25], ⟨areaIndex (5, 6, 8), true, ((mkRat (99999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 392, 380, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (215321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [391, 383, 11, 7, 3, 372], ⟨areaIndex (0, 3, 5), true, ((mkRat (43949) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [391, 383, 11, 7, 10, 373], ⟨areaIndex (0, 5, 9), true, ((mkRat (38359) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [391, 383, 11, 7, 395, 20], ⟨areaIndex (3, 5, 6), false, ((mkRat (330601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [391, 383, 11, 7, 16, 387, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (21717) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [374, 384, 31, 28, 385, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (17123) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [390, 35, 382, 383, 3, 399, 388], ⟨areaIndex (0, 3, 6), true, ((mkRat (14163) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [390, 35, 382, 383, 10, 400, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (38581) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [40, 399, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (338201) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [394, 404, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (764191) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 405, 384], ⟨areaIndex (0, 8, 9), true, ((mkRat (417021) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [30, 403, 402], ⟨areaIndex (3, 5, 7), true, ((mkRat (74563) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 404, 7, 391], ⟨areaIndex (0, 3, 5), true, ((mkRat (27487) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [23, 407, 31, 3, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (28107) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [409, 11, 410, 35, 401], ⟨areaIndex (0, 5, 7), true, ((mkRat (166733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [20, 386, 26, 389, 395], ⟨areaIndex (4, 6, 7), true, ((mkRat (103867) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [413, 11, 389, 35, 396], ⟨areaIndex (4, 5, 6), true, ((mkRat (71473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [26, 397, 394, 35, 401], ⟨areaIndex (6, 7, 8), true, ((mkRat (173597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [23, 408, 31, 10, 398], ⟨areaIndex (4, 8, 9), true, ((mkRat (59983) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [31, 405, 28, 408, 398], ⟨areaIndex (6, 8, 9), true, ((mkRat (131717) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [35, 407, 26, 12, 409, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (95349) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 393, 35, 3, 412, 20, 406], ⟨areaIndex (0, 6, 7), true, ((mkRat (624) 3125))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [414, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (164473) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [413, 46, 419], ⟨areaIndex (0, 4, 6), false, ((mkRat (107259) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [413, 420, 419], ⟨areaIndex (0, 4, 7), true, ((mkRat (18409) 25000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [419, 14, 415], ⟨areaIndex (0, 7, 8), true, ((mkRat (466277) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 405, 417], ⟨areaIndex (0, 8, 9), true, ((mkRat (208811) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [20, 418, 414], ⟨areaIndex (3, 4, 5), true, ((mkRat (106661) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 31, 416], ⟨areaIndex (3, 4, 8), true, ((mkRat (106483) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 28, 417], ⟨areaIndex (3, 6, 8), true, ((mkRat (317717) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [414, 413, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (2773) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 425, 7, 410, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (469503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 427, 14, 404, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (264811) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 31, 424, 411, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (429717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [421, 414, 11, 7, 3, 404], ⟨areaIndex (0, 3, 5), true, ((mkRat (13771) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 423 (0, 7, 8) true, [((mkRat (-466277) 1000000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 422 (0, 4, 7) false, [((mkRat (-18409) 25000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 426 (3, 4, 8) false, [((mkRat (-356483) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 18 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 26 (3, 6, 7) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 23 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 11 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 35 (5, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 7 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 432 (0, 3, 5) true, [((mkRat (-13771) 62500), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 429 (0, 3, 5) true, [((mkRat (469503) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 430 (0, 3, 6) true, [((mkRat (264811) 500000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 431 (0, 3, 9) true, [((mkRat (429717) 1000000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.endpoint 420 (0, 4, 6) false, [((mkRat (-164473) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 25 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 427 (3, 6, 8) false, [((mkRat (-317717) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 428 (4, 5, 7) true, [((mkRat (-2773) 6250), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 10 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (440009) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (387859) 500000))⟩,
    ⟨2, 8, true, ((mkRat (792651) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (144911) 250000))⟩,
    ⟨4, 0, false, ((mkRat (223147) 250000))⟩,
    ⟨5, 9, true, ((mkRat (13511) 25000))⟩,
    ⟨6, 0, true, ((mkRat (229269) 500000))⟩,
    ⟨7, 13, true, ((mkRat (171937) 500000))⟩,
    ⟨8, 5, true, ((mkRat (231271) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (408157) 1000000))⟩,
    ⟨10, 4, true, ((mkRat (117093) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (116267) 500000))⟩,
    ⟨12, 5, false, ((mkRat (25677) 50000))⟩,
    ⟨13, 7, false, ((mkRat (26329) 40000))⟩,
    ⟨14, 13, false, ((mkRat (612357) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (371467) 1000000))⟩,
    ⟨16, 2, false, ((mkRat (52761) 250000))⟩,
    ⟨16, 4, false, ((mkRat (208121) 1000000))⟩,
    ⟨16, 11, true, ((mkRat (907641) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (604669) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (100599) 200000))⟩,
    ⟨19, 1, false, ((mkRat (223147) 250000))⟩,
    ⟨0, 1, true, ((mkRat (220333) 500000))⟩,
    ⟨0, 2, true, ((mkRat (104191) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (396331) 500000))⟩,
    ⟨20, 3, true, ((mkRat (104191) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (289831) 500000))⟩,
    ⟨4, 0, false, ((mkRat (892551) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (548081) 1000000))⟩,
    ⟨6, 0, true, ((mkRat (461409) 1000000))⟩,
    ⟨7, 13, true, ((mkRat (343887) 1000000))⟩,
    ⟨8, 5, true, ((mkRat (232841) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (415309) 1000000))⟩,
    ⟨10, 4, true, ((mkRat (117259) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (328617) 500000))⟩,
    ⟨14, 13, false, ((mkRat (122417) 200000))⟩,
    ⟨15, 6, true, ((mkRat (372217) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (729829) 1000000))⟩,
    ⟨16, 2, false, ((mkRat (26353) 125000))⟩,
    ⟨16, 4, false, ((mkRat (208071) 1000000))⟩,
    ⟨16, 11, true, ((mkRat (226961) 250000))⟩,
    ⟨17, 6, false, ((mkRat (150927) 250000))⟩,
    ⟨18, 5, false, ((mkRat (62871) 125000))⟩,
    ⟨19, 1, false, ((mkRat (892551) 1000000))⟩,
    ⟨22, 3, false, ((mkRat (98739) 250000))⟩,
    ⟨0, 1, true, ((mkRat (220563) 500000))⟩,
    ⟨2, 8, true, ((mkRat (158693) 200000))⟩,
    ⟨4, 0, false, ((mkRat (223131) 250000))⟩,
    ⟨5, 9, true, ((mkRat (137153) 250000))⟩,
    ⟨6, 0, true, ((mkRat (462143) 1000000))⟩,
    ⟨8, 5, true, ((mkRat (234713) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (41721) 100000))⟩,
    ⟨10, 4, true, ((mkRat (58727) 500000))⟩,
    ⟨13, 7, false, ((mkRat (656899) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (122379) 200000))⟩,
    ⟨15, 6, true, ((mkRat (74483) 200000))⟩,
    ⟨16, 2, false, ((mkRat (26291) 125000))⟩,
    ⟨16, 4, false, ((mkRat (10391) 50000))⟩,
    ⟨16, 11, true, ((mkRat (227069) 250000))⟩,
    ⟨17, 6, false, ((mkRat (301727) 500000))⟩,
    ⟨18, 5, false, ((mkRat (251471) 500000))⟩,
    ⟨19, 1, false, ((mkRat (223131) 250000))⟩],
    [((mkRat (462143) 1000000), (mkRat (223131) 250000)), ((mkRat (220563) 500000), (mkRat (223131) 250000)), ((mkRat (104191) 1000000), (mkRat (26291) 125000)), ((mkRat (104191) 1000000), (mkRat (98739) 250000)), ((mkRat (58727) 500000), (mkRat (10391) 50000)), ((mkRat (234713) 1000000), (mkRat (251471) 500000)), ((mkRat (74483) 200000), (mkRat (301727) 500000)), ((mkRat (41721) 100000), (mkRat (656899) 1000000)), ((mkRat (158693) 200000), 1), ((mkRat (137153) 250000), (mkRat (880153) 1000000)), ((mkRat (289831) 500000), (mkRat (880157) 1000000)), ((mkRat (227069) 250000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (122379) 200000))]⟩⟩

def bittt_node_rmmppmmmmpmStage0Input : Box := [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (21787) 40000)), ((mkRat (176919) 500000), (mkRat (638297) 1000000)), ((mkRat (399967) 1000000), (mkRat (174931) 250000)), ((mkRat (749791) 1000000), 1), ((mkRat (53593) 100000), (mkRat (880153) 1000000)), ((mkRat (105507) 200000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (171543) 250000))]

def bittt_node_rmmppmmmmpmStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmmppmmmmpmStage0SignData1 : List SignStep := (bittt_node_rmmppmmmmpmStage0.signs.drop 0).take 8
def bittt_node_rmmppmmmmpmStage0Facts1 : List SFact := bittt_node_rmmppmmmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmStage0Facts0
theorem bittt_node_rmmppmmmmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts0 bittt_node_rmmppmmmmpmStage0SignData1 = some bittt_node_rmmppmmmmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage0SignData2 : List SignStep := (bittt_node_rmmppmmmmpmStage0.signs.drop 8).take 8
def bittt_node_rmmppmmmmpmStage0Facts2 : List SFact := bittt_node_rmmppmmmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmStage0Facts1
theorem bittt_node_rmmppmmmmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts1 bittt_node_rmmppmmmmpmStage0SignData2 = some bittt_node_rmmppmmmmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage0SignData3 : List SignStep := (bittt_node_rmmppmmmmpmStage0.signs.drop 16).take 8
def bittt_node_rmmppmmmmpmStage0Facts3 : List SFact := bittt_node_rmmppmmmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmStage0Facts2
theorem bittt_node_rmmppmmmmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts2 bittt_node_rmmppmmmmpmStage0SignData3 = some bittt_node_rmmppmmmmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage0SignData4 : List SignStep := (bittt_node_rmmppmmmmpmStage0.signs.drop 24).take 8
def bittt_node_rmmppmmmmpmStage0Facts4 : List SFact := bittt_node_rmmppmmmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmStage0Facts3
theorem bittt_node_rmmppmmmmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts3 bittt_node_rmmppmmmmpmStage0SignData4 = some bittt_node_rmmppmmmmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage0SignData5 : List SignStep := (bittt_node_rmmppmmmmpmStage0.signs.drop 32).take 8
def bittt_node_rmmppmmmmpmStage0Facts5 : List SFact := bittt_node_rmmppmmmmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmStage0Facts4
theorem bittt_node_rmmppmmmmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts4 bittt_node_rmmppmmmmpmStage0SignData5 = some bittt_node_rmmppmmmmpmStage0Facts5 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage0SignData6 : List SignStep := (bittt_node_rmmppmmmmpmStage0.signs.drop 40).take 1
def bittt_node_rmmppmmmmpmStage0Facts6 : List SFact := bittt_node_rmmppmmmmpmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmStage0Facts5
theorem bittt_node_rmmppmmmmpmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts5 bittt_node_rmmppmmmmpmStage0SignData6 = some bittt_node_rmmppmmmmpmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts0 bittt_node_rmmppmmmmpmStage0.signs = some bittt_node_rmmppmmmmpmStage0Facts6 := by
  let chunks := bittt_node_rmmppmmmmpmStage0SignData1 ++ (bittt_node_rmmppmmmmpmStage0SignData2 ++ (bittt_node_rmmppmmmmpmStage0SignData3 ++ (bittt_node_rmmppmmmmpmStage0SignData4 ++ (bittt_node_rmmppmmmmpmStage0SignData5 ++ (bittt_node_rmmppmmmmpmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmmppmmmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts0 steps = some bittt_node_rmmppmmmmpmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmmppmmmmpmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppmmmmpmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppmmmmpmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppmmmmpmStage0Signs4_checked (replaySigns_compose bittt_node_rmmppmmmmpmStage0Signs5_checked (bittt_node_rmmppmmmmpmStage0Signs6_checked))))))

theorem bittt_node_rmmppmmmmpmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppmmmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppmmmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppmmmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppmmmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppmmmmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppmmmmpmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Seeds6_checked :
    (listSlice bittt_node_rmmppmmmmpmStage0.area.seeds (48,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Seeds_checked : bittt_node_rmmppmmmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmStage0Seeds0_checked, bittt_node_rmmppmmmmpmStage0Seeds1_checked, bittt_node_rmmppmmmmpmStage0Seeds2_checked, bittt_node_rmmppmmmmpmStage0Seeds3_checked, bittt_node_rmmppmmmmpmStage0Seeds4_checked, bittt_node_rmmppmmmmpmStage0Seeds5_checked, bittt_node_rmmppmmmmpmStage0Seeds6_checked]

def bittt_node_rmmppmmmmpmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (57248070613) 62500000000))⟩,
    ⟨35, true, ((mkRat (11319544071) 62500000000))⟩,
    ⟨36, true, ((mkRat (16510502291) 62500000000))⟩,
    ⟨38, true, ((mkRat (44930614871) 62500000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (313932328147) 1000000000000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (989148819439) 1000000000000))⟩,
    ⟨35, false, ((mkRat (266269968257) 500000000000))⟩,
    ⟨37, false, ((mkRat (802048021321) 1000000000000))⟩,
    ⟨38, false, ((mkRat (189009441317) 200000000000))⟩,
    ⟨46, false, ((mkRat (596632837577) 1000000000000))⟩,
    ⟨47, false, ((mkRat (94417270783) 100000000000))⟩,
    ⟨48, false, ((mkRat (157152956299) 200000000000))⟩,
    ⟨49, false, ((mkRat (207078070253) 250000000000))⟩,
    ⟨78, false, ((mkRat (14345563349) 20000000000))⟩,
    ⟨348, false, ((mkRat (173788526507) 250000000000))⟩,
    ⟨358, false, ((mkRat (776920606583) 1000000000000))⟩,
    ⟨457, false, ((mkRat (138452674087) 200000000000))⟩,
    ⟨459, false, ((mkRat (7308178029) 12500000000))⟩,
    ⟨578, false, ((mkRat (6957917719) 12500000000))⟩,
    ⟨345, false, ((mkRat (715037) 1000000))⟩,
    ⟨36, false, ((mkRat (71631) 125000))⟩,
    ⟨39, false, ((mkRat (71631) 125000))⟩,
    ⟨356, false, ((mkRat (404921) 1000000))⟩,
    ⟨35, true, ((mkRat (38699) 200000))⟩,
    ⟨57, true, ((mkRat (122673) 1000000))⟩,
    ⟨39, true, ((mkRat (54679) 250000))⟩,
    ⟨359, true, ((mkRat (33711) 250000))⟩,
    ⟨458, true, ((mkRat (8801) 50000))⟩,
    ⟨356, true, ((mkRat (40641) 250000))⟩,
    ⟨456, true, ((mkRat (589) 6250))⟩,
    ⟨678, true, ((mkRat (64079) 500000))⟩,
    ⟨568, true, ((mkRat (383) 4000))⟩,
    ⟨489, true, ((mkRat (39477) 250000))⟩,
    ⟨356, true, ((mkRat (165557) 1000000))⟩,
    ⟨67, true, ((mkRat (10711) 62500))⟩,
    ⟨479, true, ((mkRat (32809) 200000))⟩,
    ⟨69, true, ((mkRat (73597) 500000))⟩,
    ⟨579, true, ((mkRat (12061) 125000))⟩,
    ⟨345, false, ((mkRat (351327) 500000))⟩,
    ⟨37, true, ((mkRat (101179) 250000))⟩,
    ⟨46, true, ((mkRat (3503) 12500))⟩,
    ⟨48, true, ((mkRat (18101) 50000))⟩,
    ⟨46, false, ((mkRat (588119) 1000000))⟩,
    ⟨89, true, ((mkRat (166597) 500000))⟩,
    ⟨347, true, ((mkRat (70009) 200000))⟩,
    ⟨348, true, ((mkRat (85977) 250000))⟩,
    ⟨368, false, ((mkRat (257807) 500000))⟩,
    ⟨357, true, ((mkRat (81083) 250000))⟩,
    ⟨578, true, ((mkRat (79227) 250000))⟩,
    ⟨467, true, ((mkRat (82211) 500000))⟩,
    ⟨569, true, ((mkRat (101413) 1000000))⟩,
    ⟨39, false, ((mkRat (259427) 500000))⟩,
    ⟨59, true, ((mkRat (133019) 1000000))⟩,
    ⟨356, false, ((mkRat (377109) 1000000))⟩,
    ⟨579, true, ((mkRat (52117) 500000))⟩,
    ⟨359, true, ((mkRat (38759) 250000))⟩,
    ⟨69, true, ((mkRat (45811) 250000))⟩,
    ⟨36, true, ((mkRat (322879) 1000000))⟩,
    ⟨678, true, ((mkRat (16077) 125000))⟩,
    ⟨356, true, ((mkRat (171741) 1000000))⟩,
    ⟨368, false, ((mkRat (124369) 250000))⟩,
    ⟨46, false, ((mkRat (552069) 1000000))⟩,
    ⟨78, true, ((mkRat (12281) 31250))⟩,
    ⟨89, true, ((mkRat (92311) 250000))⟩,
    ⟨345, true, ((mkRat (358981) 1000000))⟩,
    ⟨357, true, ((mkRat (35227) 100000))⟩,
    ⟨457, true, ((mkRat (175831) 500000))⟩,
    ⟨35, true, ((mkRat (52173) 250000))⟩,
    ⟨57, true, ((mkRat (72889) 500000))⟩,
    ⟨59, true, ((mkRat (73889) 500000))⟩,
    ⟨359, true, ((mkRat (40461) 250000))⟩,
    ⟨458, true, ((mkRat (183887) 1000000))⟩,
    ⟨356, true, ((mkRat (88273) 500000))⟩,
    ⟨678, true, ((mkRat (34911) 250000))⟩,
    ⟨489, true, ((mkRat (190577) 1000000))⟩,
    ⟨467, true, ((mkRat (179997) 1000000))⟩,
    ⟨456, true, ((mkRat (115871) 1000000))⟩,
    ⟨67, true, ((mkRat (93429) 500000))⟩,
    ⟨689, true, ((mkRat (10717) 100000))⟩,
    ⟨479, true, ((mkRat (170433) 1000000))⟩,
    ⟨345, false, ((mkRat (687457) 1000000))⟩,
    ⟨46, true, ((mkRat (301871) 1000000))⟩,
    ⟨48, true, ((mkRat (369887) 1000000))⟩,
    ⟨78, true, ((mkRat (209751) 500000))⟩,
    ⟨89, true, ((mkRat (191707) 500000))⟩,
    ⟨345, true, ((mkRat (385417) 1000000))⟩,
    ⟨347, true, ((mkRat (356433) 1000000))⟩,
    ⟨348, true, ((mkRat (376577) 1000000))⟩,
    ⟨357, true, ((mkRat (179539) 500000))⟩,
    ⟨368, true, ((mkRat (29317) 100000))⟩,
    ⟨457, true, ((mkRat (97217) 250000))⟩,
    ⟨35, false, ((mkRat (127683) 250000))⟩,
    ⟨469, true, ((mkRat (1463) 15625))⟩,
    ⟨36, false, ((mkRat (279439) 500000))⟩,
    ⟨568, true, ((mkRat (19429) 200000))⟩,
    ⟨39, false, ((mkRat (234317) 500000))⟩,
    ⟨356, false, ((mkRat (177459) 500000))⟩,
    ⟨579, true, ((mkRat (26511) 250000))⟩,
    ⟨359, true, ((mkRat (162743) 1000000))⟩,
    ⟨36, true, ((mkRat (336519) 1000000))⟩,
    ⟨69, true, ((mkRat (93991) 500000))⟩,
    ⟨356, true, ((mkRat (178617) 1000000))⟩,
    ⟨368, false, ((mkRat (7739) 15625))⟩,
    ⟨38, true, ((mkRat (722689) 1000000))⟩,
    ⟨46, false, ((mkRat (546699) 1000000))⟩,
    ⟨89, true, ((mkRat (48519) 125000))⟩,
    ⟨345, true, ((mkRat (12109) 31250))⟩,
    ⟨357, true, ((mkRat (361787) 1000000))⟩,
    ⟨35, true, ((mkRat (213063) 1000000))⟩,
    ⟨59, true, ((mkRat (30007) 200000))⟩,
    ⟨39, true, ((mkRat (8769) 40000))⟩,
    ⟨359, true, ((mkRat (20481) 125000))⟩,
    ⟨458, true, ((mkRat (196929) 1000000))⟩,
    ⟨57, true, ((mkRat (150629) 1000000))⟩,
    ⟨356, true, ((mkRat (17909) 100000))⟩,
    ⟨678, true, ((mkRat (30637) 200000))⟩,
    ⟨489, true, ((mkRat (6711) 31250))⟩,
    ⟨467, true, ((mkRat (185557) 1000000))⟩,
    ⟨456, true, ((mkRat (30609) 250000))⟩,
    ⟨67, true, ((mkRat (192509) 1000000))⟩,
    ⟨689, true, ((mkRat (29201) 250000))⟩,
    ⟨479, true, ((mkRat (10853) 62500))⟩,
    ⟨345, false, ((mkRat (341543) 500000))⟩,
    ⟨37, true, ((mkRat (16209) 40000))⟩,
    ⟨46, true, ((mkRat (77109) 250000))⟩,
    ⟨48, true, ((mkRat (382929) 1000000))⟩,
    ⟨78, true, ((mkRat (219347) 500000))⟩,
    ⟨89, true, ((mkRat (198893) 500000))⟩,
    ⟨345, true, ((mkRat (197263) 500000))⟩,
    ⟨347, true, ((mkRat (11239) 31250))⟩,
    ⟨348, true, ((mkRat (25047) 62500))⟩,
    ⟨357, true, ((mkRat (90723) 250000))⟩,
    ⟨368, true, ((mkRat (75701) 250000))⟩,
    ⟨457, true, ((mkRat (400993) 1000000))⟩,
    ⟨35, false, ((mkRat (501623) 1000000))⟩,
    ⟨469, true, ((mkRat (94249) 1000000))⟩,
    ⟨36, false, ((mkRat (137311) 250000))⟩,
    ⟨568, true, ((mkRat (98093) 1000000))⟩,
    ⟨39, false, ((mkRat (227131) 500000))⟩,
    ⟨356, false, ((mkRat (173279) 500000))⟩,
    ⟨579, true, ((mkRat (106719) 1000000))⟩,
    ⟨359, true, ((mkRat (163937) 1000000))⟩,
    ⟨36, true, ((mkRat (341479) 1000000))⟩,
    ⟨69, true, ((mkRat (189027) 1000000))⟩,
    ⟨356, true, ((mkRat (179901) 1000000))⟩,
    ⟨368, false, ((mkRat (246907) 500000))⟩,
    ⟨38, true, ((mkRat (737283) 1000000))⟩,
    ⟨46, false, ((mkRat (545037) 1000000))⟩,
    ⟨89, true, ((mkRat (398831) 1000000))⟩,
    ⟨345, true, ((mkRat (395337) 1000000))⟩,
    ⟨357, true, ((mkRat (45457) 125000))⟩,
    ⟨35, true, ((mkRat (214559) 1000000))⟩,
    ⟨59, true, ((mkRat (150671) 1000000))⟩,
    ⟨39, true, ((mkRat (221177) 1000000))⟩,
    ⟨359, true, ((mkRat (164581) 1000000))⟩,
    ⟨458, true, ((mkRat (201961) 1000000))⟩,
    ⟨57, true, ((mkRat (31033) 200000))⟩,
    ⟨356, true, ((mkRat (45009) 250000))⟩,
    ⟨678, true, ((mkRat (160229) 1000000))⟩,
    ⟨489, true, ((mkRat (55933) 250000))⟩,
    ⟨467, true, ((mkRat (47903) 250000))⟩,
    ⟨456, true, ((mkRat (31621) 250000))⟩,
    ⟨67, true, ((mkRat (48699) 250000))⟩,
    ⟨689, true, ((mkRat (61413) 500000))⟩,
    ⟨479, true, ((mkRat (176027) 1000000))⟩,
    ⟨345, false, ((mkRat (68159) 100000))⟩,
    ⟨37, true, ((mkRat (407177) 1000000))⟩,
    ⟨46, true, ((mkRat (78121) 250000))⟩,
    ⟨48, true, ((mkRat (387961) 1000000))⟩,
    ⟨47, true, ((mkRat (174723) 250000))⟩,
    ⟨78, true, ((mkRat (17921) 40000))⟩,
    ⟨89, true, ((mkRat (404853) 1000000))⟩,
    ⟨345, true, ((mkRat (2497) 6250))⟩,
    ⟨347, true, ((mkRat (362027) 1000000))⟩,
    ⟨348, true, ((mkRat (102433) 250000))⟩,
    ⟨357, true, ((mkRat (3643) 10000))⟩,
    ⟨368, true, ((mkRat (154413) 500000))⟩,
    ⟨457, true, ((mkRat (51387) 125000))⟩,
    ⟨35, false, ((mkRat (496629) 1000000))⟩,
    ⟨469, true, ((mkRat (94629) 1000000))⟩,
    ⟨36, false, ((mkRat (271611) 500000))⟩,
    ⟨568, true, ((mkRat (19737) 200000))⟩,
    ⟨39, false, ((mkRat (89439) 200000))⟩,
    ⟨356, false, ((mkRat (341973) 1000000))⟩,
    ⟨579, true, ((mkRat (53583) 500000))⟩,
    ⟨359, true, ((mkRat (164607) 1000000))⟩,
    ⟨36, true, ((mkRat (343981) 1000000))⟩,
    ⟨69, true, ((mkRat (94851) 500000))⟩,
    ⟨356, true, ((mkRat (180537) 1000000))⟩,
    ⟨368, false, ((mkRat (492889) 1000000))⟩,
    ⟨38, true, ((mkRat (745807) 1000000))⟩,
    ⟨46, false, ((mkRat (271991) 500000))⟩,
    ⟨89, true, ((mkRat (50691) 125000))⟩,
    ⟨345, true, ((mkRat (400021) 1000000))⟩,
    ⟨357, true, ((mkRat (364773) 1000000))⟩,
    ⟨35, true, ((mkRat (215403) 1000000))⟩,
    ⟨59, true, ((mkRat (151079) 1000000))⟩,
    ⟨39, true, ((mkRat (222317) 1000000))⟩,
    ⟨458, true, ((mkRat (204869) 1000000))⟩,
    ⟨57, true, ((mkRat (157779) 1000000))⟩,
    ⟨678, true, ((mkRat (82249) 500000))⟩,
    ⟨489, true, ((mkRat (228661) 1000000))⟩,
    ⟨467, true, ((mkRat (777) 4000))⟩,
    ⟨456, true, ((mkRat (128789) 1000000))⟩,
    ⟨67, true, ((mkRat (39181) 200000))⟩,
    ⟨689, true, ((mkRat (125451) 1000000))⟩,
    ⟨479, true, ((mkRat (11087) 62500))⟩,
    ⟨356, true, ((mkRat (181421) 1000000))⟩,
    ⟨345, false, ((mkRat (340373) 500000))⟩,
    ⟨37, true, ((mkRat (408317) 1000000))⟩,
    ⟨46, true, ((mkRat (314789) 1000000))⟩,
    ⟨48, true, ((mkRat (390869) 1000000))⟩,
    ⟨47, true, ((mkRat (44059) 62500))⟩,
    ⟨89, true, ((mkRat (408153) 1000000))⟩,
    ⟨345, true, ((mkRat (40321) 100000))⟩,
    ⟨347, true, ((mkRat (5678) 15625))⟩,
    ⟨348, true, ((mkRat (414661) 1000000))⟩,
    ⟨368, true, ((mkRat (311451) 1000000))⟩,
    ⟨457, true, ((mkRat (416039) 1000000))⟩,
    ⟨35, false, ((mkRat (492939) 1000000))⟩,
    ⟨469, true, ((mkRat (47423) 500000))⟩,
    ⟨36, false, ((mkRat (540597) 1000000))⟩,
    ⟨568, true, ((mkRat (1546) 15625))⟩,
    ⟨39, false, ((mkRat (88779) 200000))⟩,
    ⟨356, false, ((mkRat (67971) 200000))⟩,
    ⟨579, true, ((mkRat (107427) 1000000))⟩,
    ⟨359, true, ((mkRat (165177) 1000000))⟩,
    ⟨36, true, ((mkRat (5397) 15625))⟩,
    ⟨69, true, ((mkRat (47509) 250000))⟩,
    ⟨368, false, ((mkRat (123121) 250000))⟩,
    ⟨38, true, ((mkRat (749859) 1000000))⟩,
    ⟨46, false, ((mkRat (543431) 1000000))⟩,
    ⟨89, true, ((mkRat (408487) 1000000))⟩,
    ⟨357, true, ((mkRat (91401) 250000))⟩,
    ⟨35, true, ((mkRat (43173) 200000))⟩,
    ⟨59, true, ((mkRat (151289) 1000000))⟩,
    ⟨39, true, ((mkRat (222859) 1000000))⟩,
    ⟨458, true, ((mkRat (51751) 250000))⟩,
    ⟨57, true, ((mkRat (39779) 250000))⟩,
    ⟨467, true, ((mkRat (196163) 1000000))⟩,
    ⟨678, true, ((mkRat (83227) 500000))⟩,
    ⟨489, true, ((mkRat (11549) 50000))⟩,
    ⟨456, true, ((mkRat (65027) 500000))⟩,
    ⟨67, true, ((mkRat (196517) 1000000))⟩,
    ⟨689, true, ((mkRat (63407) 500000))⟩,
    ⟨479, true, ((mkRat (22309) 125000))⟩,
    ⟨356, true, ((mkRat (91129) 500000))⟩,
    ⟨345, false, ((mkRat (170071) 250000))⟩,
    ⟨37, true, ((mkRat (408859) 1000000))⟩,
    ⟨46, true, ((mkRat (158027) 500000))⟩,
    ⟨457, false, ((mkRat (692057) 1000000))⟩,
    ⟨48, true, ((mkRat (98251) 250000))⟩,
    ⟨47, true, ((mkRat (354367) 500000))⟩,
    ⟨89, true, ((mkRat (8197) 20000))⟩,
    ⟨345, true, ((mkRat (6333) 15625))⟩,
    ⟨347, true, ((mkRat (45559) 125000))⟩,
    ⟨348, true, ((mkRat (20849) 50000))⟩,
    ⟨368, true, ((mkRat (156407) 500000))⟩,
    ⟨457, true, ((mkRat (419217) 1000000))⟩,
    ⟨35, false, ((mkRat (490837) 1000000))⟩,
    ⟨469, true, ((mkRat (18993) 200000))⟩,
    ⟨36, false, ((mkRat (269617) 500000))⟩,
    ⟨568, true, ((mkRat (49539) 500000))⟩,
    ⟨39, false, ((mkRat (221099) 500000))⟩,
    ⟨356, false, ((mkRat (67751) 200000))⟩,
    ⟨579, true, ((mkRat (107627) 1000000))⟩,
    ⟨359, true, ((mkRat (165471) 1000000))⟩,
    ⟨36, true, ((mkRat (173107) 500000))⟩,
    ⟨69, true, ((mkRat (38057) 200000))⟩,
    ⟨368, false, ((mkRat (19691) 40000))⟩,
    ⟨38, true, ((mkRat (188007) 250000))⟩,
    ⟨46, false, ((mkRat (543063) 1000000))⟩,
    ⟨89, true, ((mkRat (410099) 1000000))⟩,
    ⟨357, true, ((mkRat (183049) 500000))⟩,
    ⟨35, true, ((mkRat (216149) 1000000))⟩,
    ⟨59, true, ((mkRat (75717) 500000))⟩,
    ⟨39, true, ((mkRat (4463) 20000))⟩,
    ⟨458, true, ((mkRat (208289) 1000000))⟩,
    ⟨57, true, ((mkRat (159847) 1000000))⟩,
    ⟨467, true, ((mkRat (197419) 1000000))⟩,
    ⟨678, true, ((mkRat (167479) 1000000))⟩,
    ⟨489, true, ((mkRat (116103) 500000))⟩,
    ⟨456, true, ((mkRat (65453) 500000))⟩,
    ⟨67, true, ((mkRat (98449) 500000))⟩,
    ⟨689, true, ((mkRat (31879) 250000))⟩,
    ⟨479, true, ((mkRat (89537) 500000))⟩,
    ⟨356, true, ((mkRat (22851) 125000))⟩,
    ⟨345, false, ((mkRat (17) 25))⟩,
    ⟨37, true, ((mkRat (8183) 20000))⟩,
    ⟨46, true, ((mkRat (158453) 500000))⟩,
    ⟨457, false, ((mkRat (345663) 500000))⟩,
    ⟨48, true, ((mkRat (394289) 1000000))⟩,
    ⟨47, true, ((mkRat (711223) 1000000))⟩,
    ⟨89, true, ((mkRat (410801) 1000000))⟩,
    ⟨345, true, ((mkRat (203357) 500000))⟩,
    ⟨347, true, ((mkRat (182537) 500000))⟩,
    ⟨348, true, ((mkRat (209103) 500000))⟩,
    ⟨368, true, ((mkRat (78379) 250000))⟩,
    ⟨457, true, ((mkRat (16853) 40000))⟩,
    ⟨35, false, ((mkRat (97887) 200000))⟩,
    ⟨469, true, ((mkRat (19009) 200000))⟩,
    ⟨36, false, ((mkRat (134633) 250000))⟩,
    ⟨568, true, ((mkRat (99147) 1000000))⟩,
    ⟨39, false, ((mkRat (441247) 1000000))⟩,
    ⟨356, false, ((mkRat (169079) 500000))⟩,
    ⟨579, true, ((mkRat (5387) 50000))⟩,
    ⟨359, true, ((mkRat (33129) 200000))⟩,
    ⟨36, true, ((mkRat (346837) 1000000))⟩,
    ⟨69, true, ((mkRat (38107) 200000))⟩,
    ⟨368, false, ((mkRat (492167) 1000000))⟩,
    ⟨38, true, ((mkRat (753353) 1000000))⟩,
    ⟨46, false, ((mkRat (542733) 1000000))⟩,
    ⟨89, true, ((mkRat (411051) 1000000))⟩,
    ⟨357, true, ((mkRat (73277) 200000))⟩,
    ⟨35, true, ((mkRat (54097) 250000))⟩,
    ⟨59, true, ((mkRat (151569) 1000000))⟩,
    ⟨39, true, ((mkRat (223327) 1000000))⟩,
    ⟨458, true, ((mkRat (3268) 15625))⟩,
    ⟨57, true, ((mkRat (160273) 1000000))⟩,
    ⟨467, true, ((mkRat (198183) 1000000))⟩,
    ⟨678, true, ((mkRat (6721) 40000))⟩,
    ⟨489, true, ((mkRat (232907) 1000000))⟩,
    ⟨456, true, ((mkRat (26289) 200000))⟩,
    ⟨67, true, ((mkRat (197121) 1000000))⟩,
    ⟨689, true, ((mkRat (31987) 250000))⟩,
    ⟨479, true, ((mkRat (179439) 1000000))⟩,
    ⟨356, true, ((mkRat (91571) 500000))⟩,
    ⟨345, false, ((mkRat (679761) 1000000))⟩,
    ⟨37, true, ((mkRat (409327) 1000000))⟩,
    ⟨46, true, ((mkRat (63489) 200000))⟩,
    ⟨457, false, ((mkRat (6909) 10000))⟩,
    ⟨48, true, ((mkRat (24697) 62500))⟩,
    ⟨47, true, ((mkRat (712749) 1000000))⟩,
    ⟨89, true, ((mkRat (411483) 1000000))⟩,
    ⟨345, true, ((mkRat (407587) 1000000))⟩,
    ⟨347, true, ((mkRat (365439) 1000000))⟩,
    ⟨348, true, ((mkRat (418907) 1000000))⟩,
    ⟨368, true, ((mkRat (78487) 250000))⟩,
    ⟨457, true, ((mkRat (105657) 250000))⟩,
    ⟨35, false, ((mkRat (244281) 500000))⟩,
    ⟨469, true, ((mkRat (11887) 125000))⟩,
    ⟨36, false, ((mkRat (5381) 10000))⟩,
    ⟨568, true, ((mkRat (99189) 1000000))⟩,
    ⟨39, false, ((mkRat (88113) 200000))⟩,
    ⟨356, false, ((mkRat (42219) 125000))⟩,
    ⟨579, true, ((mkRat (107811) 1000000))⟩,
    ⟨359, true, ((mkRat (10359) 62500))⟩,
    ⟨36, true, ((mkRat (347263) 1000000))⟩,
    ⟨69, true, ((mkRat (190699) 1000000))⟩,
    ⟨368, false, ((mkRat (492101) 1000000))⟩,
    ⟨38, true, ((mkRat (754211) 1000000))⟩,
    ⟨46, false, ((mkRat (271259) 500000))⟩,
    ⟨89, true, ((mkRat (411647) 1000000))⟩,
    ⟨357, true, ((mkRat (73311) 200000))⟩,
    ⟨35, true, ((mkRat (108273) 500000))⟩,
    ⟨59, true, ((mkRat (151657) 1000000))⟩,
    ⟨39, true, ((mkRat (111721) 500000))⟩,
    ⟨458, true, ((mkRat (52423) 250000))⟩,
    ⟨57, true, ((mkRat (40139) 250000))⟩,
    ⟨467, true, ((mkRat (9933) 50000))⟩,
    ⟨489, true, ((mkRat (233393) 1000000))⟩,
    ⟨456, true, ((mkRat (32947) 250000))⟩,
    ⟨67, true, ((mkRat (197279) 1000000))⟩,
    ⟨689, true, ((mkRat (8013) 62500))⟩,
    ⟨479, true, ((mkRat (89829) 500000))⟩,
    ⟨356, true, ((mkRat (183351) 1000000))⟩,
    ⟨345, false, ((mkRat (679603) 1000000))⟩,
    ⟨37, true, ((mkRat (204721) 500000))⟩,
    ⟨46, true, ((mkRat (79447) 250000))⟩,
    ⟨457, false, ((mkRat (690617) 1000000))⟩,
    ⟨48, true, ((mkRat (98923) 250000))⟩,
    ⟨89, true, ((mkRat (411907) 1000000))⟩,
    ⟨347, true, ((mkRat (182829) 500000))⟩,
    ⟨348, true, ((mkRat (419393) 1000000))⟩,
    ⟨368, true, ((mkRat (9819) 31250))⟩,
    ⟨457, true, ((mkRat (52931) 125000))⟩,
    ⟨469, true, ((mkRat (11891) 125000))⟩,
    ⟨36, false, ((mkRat (6723) 12500))⟩,
    ⟨39, false, ((mkRat (440141) 1000000))⟩,
    ⟨356, false, ((mkRat (168751) 500000))⟩,
    ⟨579, true, ((mkRat (21571) 200000))⟩,
    ⟨359, true, ((mkRat (82903) 500000))⟩,
    ⟨36, true, ((mkRat (347541) 1000000))⟩,
    ⟨69, true, ((mkRat (38161) 200000))⟩,
    ⟨38, true, ((mkRat (754749) 1000000))⟩,
    ⟨46, false, ((mkRat (27119) 50000))⟩,
    ⟨89, true, ((mkRat (412013) 1000000))⟩,
    ⟨357, true, ((mkRat (366661) 1000000))⟩,
    ⟨35, true, ((mkRat (216649) 1000000))⟩,
    ⟨39, true, ((mkRat (111757) 500000))⟩,
    ⟨57, true, ((mkRat (160733) 1000000))⟩,
    ⟨467, true, ((mkRat (99481) 500000))⟩,
    ⟨489, true, ((mkRat (7303) 31250))⟩,
    ⟨456, true, ((mkRat (132003) 1000000))⟩,
    ⟨67, true, ((mkRat (197379) 1000000))⟩,
    ⟨689, true, ((mkRat (128381) 1000000))⟩,
    ⟨356, true, ((mkRat (91741) 500000))⟩,
    ⟨46, true, ((mkRat (318003) 1000000))⟩,
    ⟨47, true, ((mkRat (89293) 125000))⟩,
    ⟨89, true, ((mkRat (206093) 500000))⟩,
    ⟨345, true, ((mkRat (81697) 200000))⟩,
    ⟨348, true, ((mkRat (26231) 62500))⟩,
    ⟨368, true, ((mkRat (314381) 1000000))⟩,
    ⟨457, true, ((mkRat (84793) 200000))⟩,
    ⟨35, false, ((mkRat (30479) 62500))⟩,
    ⟨569, true, ((mkRat (103491) 1000000))⟩,
    ⟨36, false, ((mkRat (537667) 1000000))⟩,
    ⟨39, false, ((mkRat (219931) 500000))⟩]
theorem bittt_node_rmmppmmmmpmStage0Records_eq : bittt_node_rmmppmmmmpmStage0Records = bittt_node_rmmppmmmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmmmmpmStage0Area0_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area1_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area2_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area3_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area4_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area5_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area6_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area7_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area8_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area9_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area10_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area11_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area12_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area13_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area14_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area15_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area16_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area17_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area18_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area19_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area20_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area21_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area22_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area23_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area24_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area25_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area26_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area27_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area28_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area29_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area30_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area31_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area32_checked :
    bittt_node_rmmppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records (384,5) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Area_checked :
    bittt_node_rmmppmmmmpmStage0.area.check .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmmmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 5)] bittt_node_rmmppmmmmpmStage0Records_eq (by decide +kernel) bittt_node_rmmppmmmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmStage0Area0_checked, bittt_node_rmmppmmmmpmStage0Area1_checked, bittt_node_rmmppmmmmpmStage0Area2_checked, bittt_node_rmmppmmmmpmStage0Area3_checked, bittt_node_rmmppmmmmpmStage0Area4_checked, bittt_node_rmmppmmmmpmStage0Area5_checked, bittt_node_rmmppmmmmpmStage0Area6_checked, bittt_node_rmmppmmmmpmStage0Area7_checked, bittt_node_rmmppmmmmpmStage0Area8_checked, bittt_node_rmmppmmmmpmStage0Area9_checked, bittt_node_rmmppmmmmpmStage0Area10_checked, bittt_node_rmmppmmmmpmStage0Area11_checked, bittt_node_rmmppmmmmpmStage0Area12_checked, bittt_node_rmmppmmmmpmStage0Area13_checked, bittt_node_rmmppmmmmpmStage0Area14_checked, bittt_node_rmmppmmmmpmStage0Area15_checked, bittt_node_rmmppmmmmpmStage0Area16_checked, bittt_node_rmmppmmmmpmStage0Area17_checked, bittt_node_rmmppmmmmpmStage0Area18_checked, bittt_node_rmmppmmmmpmStage0Area19_checked, bittt_node_rmmppmmmmpmStage0Area20_checked, bittt_node_rmmppmmmmpmStage0Area21_checked, bittt_node_rmmppmmmmpmStage0Area22_checked, bittt_node_rmmppmmmmpmStage0Area23_checked, bittt_node_rmmppmmmmpmStage0Area24_checked, bittt_node_rmmppmmmmpmStage0Area25_checked, bittt_node_rmmppmmmmpmStage0Area26_checked, bittt_node_rmmppmmmmpmStage0Area27_checked, bittt_node_rmmppmmmmpmStage0Area28_checked, bittt_node_rmmppmmmmpmStage0Area29_checked, bittt_node_rmmppmmmmpmStage0Area30_checked, bittt_node_rmmppmmmmpmStage0Area31_checked, bittt_node_rmmppmmmmpmStage0Area32_checked]

theorem bittt_node_rmmppmmmmpmStage0Factors0_checked :
    (listSlice bittt_node_rmmppmmmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Factors1_checked :
    (listSlice bittt_node_rmmppmmmmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Factors2_checked :
    (listSlice bittt_node_rmmppmmmmpmStage0.coordinate.factors (16,7)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Factors_checked : bittt_node_rmmppmmmmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmStage0Factors0_checked, bittt_node_rmmppmmmmpmStage0Factors1_checked, bittt_node_rmmppmmmmpmStage0Factors2_checked]

def bittt_node_rmmppmmmmpmStage0CutData1 : List Cut := (bittt_node_rmmppmmmmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppmmmmpmStage0CutBox1 : Box := [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (22559) 100000), (mkRat (21787) 40000)), ((mkRat (176919) 500000), (mkRat (638297) 1000000)), ((mkRat (401557) 1000000), (mkRat (174931) 250000)), ((mkRat (770171) 1000000), 1), ((mkRat (535949) 1000000), (mkRat (880153) 1000000)), ((mkRat (143167) 250000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (171543) 250000))]
theorem bittt_node_rmmppmmmmpmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0CutData1 = some bittt_node_rmmppmmmmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage0CutData2 : List Cut := (bittt_node_rmmppmmmmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppmmmmpmStage0CutBox2 : Box := [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (13297) 62500)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (209057) 1000000)), ((mkRat (14299) 62500), (mkRat (266071) 500000)), ((mkRat (44979) 125000), (mkRat (638297) 1000000)), ((mkRat (401557) 1000000), (mkRat (336733) 500000)), ((mkRat (770171) 1000000), 1), ((mkRat (535949) 1000000), (mkRat (880153) 1000000)), ((mkRat (143167) 250000), (mkRat (880157) 1000000)), ((mkRat (181229) 200000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (155927) 250000))]
theorem bittt_node_rmmppmmmmpmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage0CutBox1 bittt_node_rmmppmmmmpmStage0CutData2 = some bittt_node_rmmppmmmmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage0CutData3 : List Cut := (bittt_node_rmmppmmmmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppmmmmpmStage0CutBox3 : Box := [((mkRat (222427) 500000), (mkRat (892759) 1000000)), ((mkRat (54641) 125000), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (212251) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (20863) 100000)), ((mkRat (14299) 62500), (mkRat (525087) 1000000)), ((mkRat (44979) 125000), (mkRat (609279) 1000000)), ((mkRat (401557) 1000000), (mkRat (336733) 500000)), ((mkRat (770171) 1000000), 1), ((mkRat (535949) 1000000), (mkRat (880153) 1000000)), ((mkRat (143167) 250000), (mkRat (880157) 1000000)), ((mkRat (906579) 1000000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (155927) 250000))]
theorem bittt_node_rmmppmmmmpmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage0CutBox2 bittt_node_rmmppmmmmpmStage0CutData3 = some bittt_node_rmmppmmmmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage0CutData4 : List Cut := (bittt_node_rmmppmmmmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppmmmmpmStage0CutBox4 : Box := [((mkRat (228959) 500000), (mkRat (446347) 500000)), ((mkRat (5477) 12500), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (212251) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58247) 500000), (mkRat (20863) 100000)), ((mkRat (14299) 62500), (mkRat (525087) 1000000)), ((mkRat (44979) 125000), (mkRat (609279) 1000000)), ((mkRat (401557) 1000000), (mkRat (336733) 500000)), ((mkRat (770171) 1000000), 1), ((mkRat (67499) 125000), (mkRat (880153) 1000000)), ((mkRat (143167) 250000), (mkRat (880157) 1000000)), ((mkRat (906579) 1000000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (155927) 250000))]
theorem bittt_node_rmmppmmmmpmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage0CutBox3 bittt_node_rmmppmmmmpmStage0CutData4 = some bittt_node_rmmppmmmmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage0CutData5 : List Cut := (bittt_node_rmmppmmmmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppmmmmpmStage0CutBox5 : Box := [((mkRat (228959) 500000), (mkRat (446347) 500000)), ((mkRat (5477) 12500), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (212251) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58449) 500000), (mkRat (20863) 100000)), ((mkRat (229417) 1000000), (mkRat (525087) 1000000)), ((mkRat (44979) 125000), (mkRat (609279) 1000000)), ((mkRat (203137) 500000), (mkRat (166747) 250000)), ((mkRat (770171) 1000000), 1), ((mkRat (67499) 125000), (mkRat (880153) 1000000)), ((mkRat (143167) 250000), (mkRat (880157) 1000000)), ((mkRat (906579) 1000000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (24931) 40000))]
theorem bittt_node_rmmppmmmmpmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage0CutBox4 bittt_node_rmmppmmmmpmStage0CutData5 = some bittt_node_rmmppmmmmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage0CutData6 : List Cut := (bittt_node_rmmppmmmmpmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppmmmmpmStage0CutBox6 : Box := [((mkRat (228959) 500000), (mkRat (446347) 500000)), ((mkRat (5477) 12500), (mkRat (892759) 1000000)), ((mkRat (104169) 1000000), (mkRat (42347) 200000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58449) 500000), (mkRat (41709) 200000)), ((mkRat (229417) 1000000), (mkRat (525087) 1000000)), ((mkRat (90081) 250000), (mkRat (608647) 1000000)), ((mkRat (203137) 500000), (mkRat (166747) 250000)), ((mkRat (770171) 1000000), 1), ((mkRat (67499) 125000), (mkRat (880153) 1000000)), ((mkRat (143167) 250000), (mkRat (880157) 1000000)), ((mkRat (113379) 125000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (24931) 40000))]
theorem bittt_node_rmmppmmmmpmStage0Cut6_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage0CutBox5 bittt_node_rmmppmmmmpmStage0CutData6 = some bittt_node_rmmppmmmmpmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage0CutData7 : List Cut := (bittt_node_rmmppmmmmpmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppmmmmpmStage0CutBox7 : Box := [((mkRat (228959) 500000), (mkRat (446347) 500000)), ((mkRat (109807) 250000), (mkRat (446347) 500000)), ((mkRat (104179) 1000000), (mkRat (42347) 200000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (58449) 500000), (mkRat (41709) 200000)), ((mkRat (229417) 1000000), (mkRat (525033) 1000000)), ((mkRat (90081) 250000), (mkRat (608647) 1000000)), ((mkRat (203137) 500000), (mkRat (166747) 250000)), ((mkRat (385297) 500000), 1), ((mkRat (67499) 125000), (mkRat (880153) 1000000)), ((mkRat (143167) 250000), (mkRat (880157) 1000000)), ((mkRat (113379) 125000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (24931) 40000))]
theorem bittt_node_rmmppmmmmpmStage0Cut7_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage0CutBox6 bittt_node_rmmppmmmmpmStage0CutData7 = some bittt_node_rmmppmmmmpmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage0CutData8 : List Cut := (bittt_node_rmmppmmmmpmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppmmmmpmStage0CutBox8 : Box := [((mkRat (458393) 1000000), (mkRat (892633) 1000000)), ((mkRat (109807) 250000), (mkRat (446347) 500000)), ((mkRat (104179) 1000000), (mkRat (42347) 200000)), ((mkRat (104179) 1000000), (mkRat (394971) 1000000)), ((mkRat (58449) 500000), (mkRat (41709) 200000)), ((mkRat (229417) 1000000), (mkRat (525033) 1000000)), ((mkRat (90081) 250000), (mkRat (608647) 1000000)), ((mkRat (203137) 500000), (mkRat (166747) 250000)), ((mkRat (385297) 500000), 1), ((mkRat (540337) 1000000), (mkRat (880153) 1000000)), ((mkRat (572683) 1000000), (mkRat (880157) 1000000)), ((mkRat (113379) 125000), 1), ((mkRat (364909) 500000), (mkRat (864131) 1000000)), ((mkRat (85963) 250000), (mkRat (24931) 40000))]
theorem bittt_node_rmmppmmmmpmStage0Cut8_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage0CutBox7 bittt_node_rmmppmmmmpmStage0CutData8 = some bittt_node_rmmppmmmmpmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage0CutData9 : List Cut := (bittt_node_rmmppmmmmpmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppmmmmpmStage0CutBox9 : Box := [((mkRat (458393) 1000000), (mkRat (892633) 1000000)), ((mkRat (109807) 250000), (mkRat (446347) 500000)), ((mkRat (104179) 1000000), (mkRat (42347) 200000)), ((mkRat (104179) 1000000), (mkRat (394971) 1000000)), ((mkRat (117047) 1000000), (mkRat (41709) 200000)), ((mkRat (230827) 1000000), (mkRat (525033) 1000000)), ((mkRat (90081) 250000), (mkRat (608647) 1000000)), ((mkRat (407687) 1000000), (mkRat (166747) 250000)), ((mkRat (385297) 500000), 1), ((mkRat (540337) 1000000), (mkRat (880153) 1000000)), ((mkRat (572683) 1000000), (mkRat (880157) 1000000)), ((mkRat (113379) 125000), 1), ((mkRat (364909) 500000), (mkRat (21603) 25000)), ((mkRat (343863) 1000000), (mkRat (24931) 40000))]
theorem bittt_node_rmmppmmmmpmStage0Cut9_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage0CutBox8 bittt_node_rmmppmmmmpmStage0CutData9 = some bittt_node_rmmppmmmmpmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage0CutData10 : List Cut := (bittt_node_rmmppmmmmpmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppmmmmpmStage0CutBox10 : Box := [((mkRat (458393) 1000000), (mkRat (892633) 1000000)), ((mkRat (109807) 250000), (mkRat (446347) 500000)), ((mkRat (104179) 1000000), (mkRat (211359) 1000000)), ((mkRat (104179) 1000000), (mkRat (394971) 1000000)), ((mkRat (117047) 1000000), (mkRat (208349) 1000000)), ((mkRat (230827) 1000000), (mkRat (525033) 1000000)), ((mkRat (14419) 40000), (mkRat (608647) 1000000)), ((mkRat (407687) 1000000), (mkRat (666539) 1000000)), ((mkRat (385297) 500000), 1), ((mkRat (540337) 1000000), (mkRat (880153) 1000000)), ((mkRat (572683) 1000000), (mkRat (880157) 1000000)), ((mkRat (113379) 125000), 1), ((mkRat (364909) 500000), (mkRat (21603) 25000)), ((mkRat (343863) 1000000), (mkRat (622827) 1000000))]
theorem bittt_node_rmmppmmmmpmStage0Cut10_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage0CutBox9 bittt_node_rmmppmmmmpmStage0CutData10 = some bittt_node_rmmppmmmmpmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage0CutData11 : List Cut := (bittt_node_rmmppmmmmpmStage0.coordinate.updates.drop 50).take 4
def bittt_node_rmmppmmmmpmStage0CutBox11 : Box := [((mkRat (458393) 1000000), (mkRat (892633) 1000000)), ((mkRat (109807) 250000), (mkRat (892633) 1000000)), ((mkRat (104179) 1000000), (mkRat (211359) 1000000)), ((mkRat (104179) 1000000), (mkRat (394971) 1000000)), ((mkRat (117047) 1000000), (mkRat (208349) 1000000)), ((mkRat (230827) 1000000), (mkRat (525009) 1000000)), ((mkRat (14419) 40000), (mkRat (121691) 200000)), ((mkRat (407687) 1000000), (mkRat (666539) 1000000)), ((mkRat (385297) 500000), 1), ((mkRat (540337) 1000000), (mkRat (880153) 1000000)), ((mkRat (572683) 1000000), (mkRat (880157) 1000000)), ((mkRat (907367) 1000000), 1), ((mkRat (364909) 500000), (mkRat (21603) 25000)), ((mkRat (343863) 1000000), (mkRat (622827) 1000000))]
theorem bittt_node_rmmppmmmmpmStage0Cut11_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage0CutBox10 bittt_node_rmmppmmmmpmStage0CutData11 = some bittt_node_rmmppmmmmpmStage0CutBox11 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0.coordinate.updates = some bittt_node_rmmppmmmmpmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppmmmmpmStage0CutData1 ++ (bittt_node_rmmppmmmmpmStage0CutData2 ++ (bittt_node_rmmppmmmmpmStage0CutData3 ++ (bittt_node_rmmppmmmmpmStage0CutData4 ++ (bittt_node_rmmppmmmmpmStage0CutData5 ++ (bittt_node_rmmppmmmmpmStage0CutData6 ++ (bittt_node_rmmppmmmmpmStage0CutData7 ++ (bittt_node_rmmppmmmmpmStage0CutData8 ++ (bittt_node_rmmppmmmmpmStage0CutData9 ++ (bittt_node_rmmppmmmmpmStage0CutData10 ++ (bittt_node_rmmppmmmmpmStage0CutData11))))))))))
  have hUpdates : chunks = bittt_node_rmmppmmmmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppmmmmpmStage0CutBox11 = bittt_node_rmmppmmmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage0Input updates = some bittt_node_rmmppmmmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppmmmmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage0Cut10_checked (bittt_node_rmmppmmmmpmStage0Cut11_checked))))))))))))

theorem bittt_node_rmmppmmmmpmStage0Coordinate_checked :
    bittt_node_rmmppmmmmpmStage0.coordinate.check .bittt bittt_node_rmmppmmmmpmStage0Input bittt_node_rmmppmmmmpmStage0Facts6 bittt_node_rmmppmmmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppmmmmpmStage0Factors_checked bittt_node_rmmppmmmmpmStage0Cuts_checked

theorem bittt_node_rmmppmmmmpmStage0_checked : bittt_node_rmmppmmmmpmStage0.check .bittt bittt_node_rmmppmmmmpmStage0Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppmmmmpmStage0Signs_checked bittt_node_rmmppmmmmpmStage0Area_checked (bittt_node_rmmppmmmmpmStage0Records_eq ▸ bittt_node_rmmppmmmmpmStage0Coordinate_checked)

def bittt_node_rmmppmmmmpmStage1Input : Box := [((mkRat (458393) 1000000), (mkRat (892633) 1000000)), ((mkRat (109807) 250000), (mkRat (892633) 1000000)), ((mkRat (104179) 1000000), (mkRat (211359) 1000000)), ((mkRat (104179) 1000000), (mkRat (394971) 1000000)), ((mkRat (117047) 1000000), (mkRat (208349) 1000000)), ((mkRat (230827) 1000000), (mkRat (525009) 1000000)), ((mkRat (14419) 40000), (mkRat (121691) 200000)), ((mkRat (407687) 1000000), (mkRat (666539) 1000000)), ((mkRat (385297) 500000), 1), ((mkRat (540337) 1000000), (mkRat (880153) 1000000)), ((mkRat (572683) 1000000), (mkRat (880157) 1000000)), ((mkRat (907367) 1000000), 1), ((mkRat (364909) 500000), (mkRat (21603) 25000)), ((mkRat (343863) 1000000), (mkRat (622827) 1000000))]

def bittt_node_rmmppmmmmpmStage1Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmmppmmmmpmStage1SignData1 : List SignStep := (bittt_node_rmmppmmmmpmStage1.signs.drop 0).take 8
def bittt_node_rmmppmmmmpmStage1Facts1 : List SFact := bittt_node_rmmppmmmmpmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmStage1Facts0
theorem bittt_node_rmmppmmmmpmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts0 bittt_node_rmmppmmmmpmStage1SignData1 = some bittt_node_rmmppmmmmpmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1SignData2 : List SignStep := (bittt_node_rmmppmmmmpmStage1.signs.drop 8).take 8
def bittt_node_rmmppmmmmpmStage1Facts2 : List SFact := bittt_node_rmmppmmmmpmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmStage1Facts1
theorem bittt_node_rmmppmmmmpmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts1 bittt_node_rmmppmmmmpmStage1SignData2 = some bittt_node_rmmppmmmmpmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1SignData3 : List SignStep := (bittt_node_rmmppmmmmpmStage1.signs.drop 16).take 8
def bittt_node_rmmppmmmmpmStage1Facts3 : List SFact := bittt_node_rmmppmmmmpmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmStage1Facts2
theorem bittt_node_rmmppmmmmpmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts2 bittt_node_rmmppmmmmpmStage1SignData3 = some bittt_node_rmmppmmmmpmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1SignData4 : List SignStep := (bittt_node_rmmppmmmmpmStage1.signs.drop 24).take 8
def bittt_node_rmmppmmmmpmStage1Facts4 : List SFact := bittt_node_rmmppmmmmpmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmStage1Facts3
theorem bittt_node_rmmppmmmmpmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts3 bittt_node_rmmppmmmmpmStage1SignData4 = some bittt_node_rmmppmmmmpmStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1SignData5 : List SignStep := (bittt_node_rmmppmmmmpmStage1.signs.drop 32).take 8
def bittt_node_rmmppmmmmpmStage1Facts5 : List SFact := bittt_node_rmmppmmmmpmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmStage1Facts4
theorem bittt_node_rmmppmmmmpmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts4 bittt_node_rmmppmmmmpmStage1SignData5 = some bittt_node_rmmppmmmmpmStage1Facts5 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1SignData6 : List SignStep := (bittt_node_rmmppmmmmpmStage1.signs.drop 40).take 1
def bittt_node_rmmppmmmmpmStage1Facts6 : List SFact := bittt_node_rmmppmmmmpmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmStage1Facts5
theorem bittt_node_rmmppmmmmpmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts5 bittt_node_rmmppmmmmpmStage1SignData6 = some bittt_node_rmmppmmmmpmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts0 bittt_node_rmmppmmmmpmStage1.signs = some bittt_node_rmmppmmmmpmStage1Facts6 := by
  let chunks := bittt_node_rmmppmmmmpmStage1SignData1 ++ (bittt_node_rmmppmmmmpmStage1SignData2 ++ (bittt_node_rmmppmmmmpmStage1SignData3 ++ (bittt_node_rmmppmmmmpmStage1SignData4 ++ (bittt_node_rmmppmmmmpmStage1SignData5 ++ (bittt_node_rmmppmmmmpmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmmppmmmmpmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts0 steps = some bittt_node_rmmppmmmmpmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmmppmmmmpmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppmmmmpmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppmmmmpmStage1Signs3_checked (replaySigns_compose bittt_node_rmmppmmmmpmStage1Signs4_checked (replaySigns_compose bittt_node_rmmppmmmmpmStage1Signs5_checked (bittt_node_rmmppmmmmpmStage1Signs6_checked))))))

theorem bittt_node_rmmppmmmmpmStage1Seeds0_checked :
    (listSlice bittt_node_rmmppmmmmpmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Seeds1_checked :
    (listSlice bittt_node_rmmppmmmmpmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Seeds2_checked :
    (listSlice bittt_node_rmmppmmmmpmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Seeds3_checked :
    (listSlice bittt_node_rmmppmmmmpmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Seeds4_checked :
    (listSlice bittt_node_rmmppmmmmpmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Seeds5_checked :
    (listSlice bittt_node_rmmppmmmmpmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Seeds6_checked :
    (listSlice bittt_node_rmmppmmmmpmStage1.area.seeds (48,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Seeds_checked : bittt_node_rmmppmmmmpmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmStage1Seeds0_checked, bittt_node_rmmppmmmmpmStage1Seeds1_checked, bittt_node_rmmppmmmmpmStage1Seeds2_checked, bittt_node_rmmppmmmmpmStage1Seeds3_checked, bittt_node_rmmppmmmmpmStage1Seeds4_checked, bittt_node_rmmppmmmmpmStage1Seeds5_checked, bittt_node_rmmppmmmmpmStage1Seeds6_checked]

def bittt_node_rmmppmmmmpmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (916519324411) 1000000000000))⟩,
    ⟨35, true, ((mkRat (186790563709) 1000000000000))⟩,
    ⟨36, true, ((mkRat (55816911931) 200000000000))⟩,
    ⟨38, true, ((mkRat (721337896637) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (332189239041) 1000000000000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (989146735959) 1000000000000))⟩,
    ⟨35, false, ((mkRat (512815160587) 1000000000000))⟩,
    ⟨37, false, ((mkRat (399936643837) 500000000000))⟩,
    ⟨38, false, ((mkRat (940338457743) 1000000000000))⟩,
    ⟨39, false, ((mkRat (273397645289) 500000000000))⟩,
    ⟨46, false, ((mkRat (565982576027) 1000000000000))⟩,
    ⟨47, false, ((mkRat (943708231677) 1000000000000))⟩,
    ⟨49, false, ((mkRat (828296696523) 1000000000000))⟩,
    ⟨78, false, ((mkRat (690558185829) 1000000000000))⟩,
    ⟨348, false, ((mkRat (347568693969) 500000000000))⟩,
    ⟨358, false, ((mkRat (775789963149) 1000000000000))⟩,
    ⟨457, false, ((mkRat (687499134837) 1000000000000))⟩,
    ⟨459, false, ((mkRat (579672636629) 1000000000000))⟩,
    ⟨578, false, ((mkRat (538119709509) 1000000000000))⟩,
    ⟨345, false, ((mkRat (709357) 1000000))⟩,
    ⟨36, false, ((mkRat (568339) 1000000))⟩,
    ⟨356, false, ((mkRat (40379) 100000))⟩,
    ⟨35, true, ((mkRat (24557) 125000))⟩,
    ⟨48, true, ((mkRat (74257) 250000))⟩,
    ⟨57, true, ((mkRat (32329) 250000))⟩,
    ⟨59, true, ((mkRat (32329) 250000))⟩,
    ⟨39, true, ((mkRat (219123) 1000000))⟩,
    ⟨359, true, ((mkRat (13729) 100000))⟩,
    ⟨458, true, ((mkRat (186101) 1000000))⟩,
    ⟨467, true, ((mkRat (7609) 50000))⟩,
    ⟨678, true, ((mkRat (128517) 1000000))⟩,
    ⟨568, true, ((mkRat (9623) 100000))⟩,
    ⟨489, true, ((mkRat (165489) 1000000))⟩,
    ⟨356, true, ((mkRat (172293) 1000000))⟩,
    ⟨456, true, ((mkRat (9807) 100000))⟩,
    ⟨67, true, ((mkRat (43423) 250000))⟩,
    ⟨479, true, ((mkRat (164867) 1000000))⟩,
    ⟨579, true, ((mkRat (18843) 200000))⟩,
    ⟨69, true, ((mkRat (74803) 500000))⟩,
    ⟨579, true, ((mkRat (6079) 62500))⟩,
    ⟨345, false, ((mkRat (699691) 1000000))⟩,
    ⟨37, true, ((mkRat (405123) 1000000))⟩,
    ⟨46, true, ((mkRat (28407) 100000))⟩,
    ⟨48, true, ((mkRat (372101) 1000000))⟩,
    ⟨89, true, ((mkRat (167803) 500000))⟩,
    ⟨347, true, ((mkRat (350867) 1000000))⟩,
    ⟨348, true, ((mkRat (351489) 1000000))⟩,
    ⟨368, false, ((mkRat (507267) 1000000))⟩,
    ⟨357, true, ((mkRat (163777) 500000))⟩,
    ⟨578, true, ((mkRat (317747) 1000000))⟩,
    ⟨467, true, ((mkRat (83007) 500000))⟩,
    ⟨569, true, ((mkRat (102219) 1000000))⟩,
    ⟨39, false, ((mkRat (511733) 1000000))⟩,
    ⟨59, true, ((mkRat (138617) 1000000))⟩,
    ⟨356, false, ((mkRat (91571) 250000))⟩,
    ⟨579, true, ((mkRat (13101) 125000))⟩,
    ⟨359, true, ((mkRat (79411) 500000))⟩,
    ⟨69, true, ((mkRat (92657) 500000))⟩,
    ⟨36, true, ((mkRat (163633) 500000))⟩,
    ⟨678, true, ((mkRat (129057) 1000000))⟩,
    ⟨356, true, ((mkRat (35703) 200000))⟩,
    ⟨368, false, ((mkRat (486353) 1000000))⟩,
    ⟨46, false, ((mkRat (549983) 1000000))⟩,
    ⟨78, true, ((mkRat (395749) 1000000))⟩,
    ⟨89, true, ((mkRat (185657) 500000))⟩,
    ⟨345, true, ((mkRat (73917) 200000))⟩,
    ⟨357, true, ((mkRat (35663) 100000))⟩,
    ⟨457, true, ((mkRat (89271) 250000))⟩,
    ⟨35, true, ((mkRat (210319) 1000000))⟩,
    ⟨57, true, ((mkRat (146723) 1000000))⟩,
    ⟨59, true, ((mkRat (9293) 62500))⟩,
    ⟨359, true, ((mkRat (166841) 1000000))⟩,
    ⟨458, true, ((mkRat (192883) 1000000))⟩,
    ⟨356, true, ((mkRat (91857) 500000))⟩,
    ⟨678, true, ((mkRat (144137) 1000000))⟩,
    ⟨489, true, ((mkRat (38721) 200000))⟩,
    ⟨467, true, ((mkRat (184243) 1000000))⟩,
    ⟨456, true, ((mkRat (61507) 500000))⟩,
    ⟨67, true, ((mkRat (187957) 1000000))⟩,
    ⟨689, true, ((mkRat (21901) 200000))⟩,
    ⟨479, true, ((mkRat (43009) 250000))⟩,
    ⟨345, false, ((mkRat (171457) 250000))⟩,
    ⟨46, true, ((mkRat (154507) 500000))⟩,
    ⟨48, true, ((mkRat (378883) 1000000))⟩,
    ⟨78, true, ((mkRat (212547) 500000))⟩,
    ⟨89, true, ((mkRat (387819) 1000000))⟩,
    ⟨345, true, ((mkRat (24983) 62500))⟩,
    ⟨347, true, ((mkRat (89509) 250000))⟩,
    ⟨348, true, ((mkRat (75921) 200000))⟩,
    ⟨357, true, ((mkRat (364649) 1000000))⟩,
    ⟨368, true, ((mkRat (59101) 200000))⟩,
    ⟨457, true, ((mkRat (400257) 1000000))⟩,
    ⟨35, false, ((mkRat (496419) 1000000))⟩,
    ⟨469, true, ((mkRat (94303) 1000000))⟩,
    ⟨36, false, ((mkRat (275917) 500000))⟩,
    ⟨568, true, ((mkRat (48931) 500000))⟩,
    ⟨39, false, ((mkRat (1436) 3125))⟩,
    ⟨489, true, ((mkRat (19403) 100000))⟩,
    ⟨356, false, ((mkRat (349483) 1000000))⟩,
    ⟨579, true, ((mkRat (26591) 250000))⟩,
    ⟨359, true, ((mkRat (33567) 200000))⟩,
    ⟨36, true, ((mkRat (10647) 31250))⟩,
    ⟨69, true, ((mkRat (94611) 500000))⟩,
    ⟨356, true, ((mkRat (93127) 500000))⟩,
    ⟨368, false, ((mkRat (241859) 500000))⟩,
    ⟨38, true, ((mkRat (729209) 1000000))⟩,
    ⟨46, false, ((mkRat (136193) 250000))⟩,
    ⟨89, true, ((mkRat (391727) 1000000))⟩,
    ⟨345, true, ((mkRat (100567) 250000))⟩,
    ⟨348, true, ((mkRat (38003) 100000))⟩,
    ⟨357, true, ((mkRat (367199) 1000000))⟩,
    ⟨35, true, ((mkRat (1717) 8000))⟩,
    ⟨59, true, ((mkRat (75389) 500000))⟩,
    ⟨39, true, ((mkRat (13761) 62500))⟩,
    ⟨359, true, ((mkRat (84619) 500000))⟩,
    ⟨458, true, ((mkRat (3209) 15625))⟩,
    ⟨57, true, ((mkRat (154827) 1000000))⟩,
    ⟨356, true, ((mkRat (93359) 500000))⟩,
    ⟨678, true, ((mkRat (156761) 1000000))⟩,
    ⟨489, true, ((mkRat (109867) 500000))⟩,
    ⟨467, true, ((mkRat (189867) 1000000))⟩,
    ⟨456, true, ((mkRat (130499) 1000000))⟩,
    ⟨67, true, ((mkRat (193827) 1000000))⟩,
    ⟨689, true, ((mkRat (118273) 1000000))⟩,
    ⟨479, true, ((mkRat (174859) 1000000))⟩,
    ⟨345, false, ((mkRat (340761) 500000))⟩,
    ⟨37, true, ((mkRat (12693) 31250))⟩,
    ⟨46, true, ((mkRat (316499) 1000000))⟩,
    ⟨48, true, ((mkRat (24461) 62500))⟩,
    ⟨47, true, ((mkRat (700193) 1000000))⟩,
    ⟨89, true, ((mkRat (80099) 200000))⟩,
    ⟨345, true, ((mkRat (410217) 1000000))⟩,
    ⟨347, true, ((mkRat (360859) 1000000))⟩,
    ⟨348, true, ((mkRat (202867) 500000))⟩,
    ⟨357, true, ((mkRat (184301) 500000))⟩,
    ⟨368, true, ((mkRat (304273) 1000000))⟩,
    ⟨457, true, ((mkRat (206683) 500000))⟩,
    ⟨35, false, ((mkRat (48593) 100000))⟩,
    ⟨469, true, ((mkRat (95007) 1000000))⟩,
    ⟨36, false, ((mkRat (271533) 500000))⟩,
    ⟨568, true, ((mkRat (98729) 1000000))⟩,
    ⟨39, false, ((mkRat (111711) 250000))⟩,
    ⟨356, false, ((mkRat (341773) 1000000))⟩,
    ⟨579, true, ((mkRat (53487) 500000))⟩,
    ⟨359, true, ((mkRat (169327) 1000000))⟩,
    ⟨36, true, ((mkRat (345931) 1000000))⟩,
    ⟨69, true, ((mkRat (38051) 200000))⟩,
    ⟨356, true, ((mkRat (187567) 1000000))⟩,
    ⟨368, false, ((mkRat (241159) 500000))⟩,
    ⟨38, true, ((mkRat (185801) 250000))⟩,
    ⟨46, false, ((mkRat (108607) 200000))⟩,
    ⟨89, true, ((mkRat (50191) 125000))⟩,
    ⟨345, true, ((mkRat (205533) 500000))⟩,
    ⟨357, true, ((mkRat (369301) 1000000))⟩,
    ⟨35, true, ((mkRat (108103) 500000))⟩,
    ⟨59, true, ((mkRat (151437) 1000000))⟩,
    ⟨39, true, ((mkRat (6939) 31250))⟩,
    ⟨359, true, ((mkRat (84991) 500000))⟩,
    ⟨458, true, ((mkRat (211493) 1000000))⟩,
    ⟨57, true, ((mkRat (79661) 500000))⟩,
    ⟨356, true, ((mkRat (37539) 200000))⟩,
    ⟨467, true, ((mkRat (97897) 500000))⟩,
    ⟨678, true, ((mkRat (163391) 1000000))⟩,
    ⟨489, true, ((mkRat (28501) 125000))⟩,
    ⟨456, true, ((mkRat (26949) 200000))⟩,
    ⟨67, true, ((mkRat (196051) 1000000))⟩,
    ⟨689, true, ((mkRat (24907) 200000))⟩,
    ⟨479, true, ((mkRat (178013) 1000000))⟩,
    ⟨345, false, ((mkRat (679941) 1000000))⟩,
    ⟨37, true, ((mkRat (25503) 62500))⟩,
    ⟨46, true, ((mkRat (64149) 200000))⟩,
    ⟨48, true, ((mkRat (397493) 1000000))⟩,
    ⟨47, true, ((mkRat (71259) 100000))⟩,
    ⟨89, true, ((mkRat (40779) 100000))⟩,
    ⟨345, true, ((mkRat (5193) 12500))⟩,
    ⟨347, true, ((mkRat (364013) 1000000))⟩,
    ⟨348, true, ((mkRat (51751) 125000))⟩,
    ⟨357, true, ((mkRat (92489) 250000))⟩,
    ⟨368, true, ((mkRat (62107) 200000))⟩,
    ⟨457, true, ((mkRat (423539) 1000000))⟩,
    ⟨35, false, ((mkRat (480707) 1000000))⟩,
    ⟨469, true, ((mkRat (47703) 500000))⟩,
    ⟨36, false, ((mkRat (134201) 250000))⟩,
    ⟨568, true, ((mkRat (99349) 1000000))⟩,
    ⟨39, false, ((mkRat (439549) 1000000))⟩,
    ⟨356, false, ((mkRat (84253) 250000))⟩,
    ⟨579, true, ((mkRat (107559) 1000000))⟩,
    ⟨359, true, ((mkRat (170007) 1000000))⟩,
    ⟨36, true, ((mkRat (348539) 1000000))⟩,
    ⟨69, true, ((mkRat (190941) 1000000))⟩,
    ⟨356, true, ((mkRat (94121) 500000))⟩,
    ⟨368, false, ((mkRat (481317) 1000000))⟩,
    ⟨38, true, ((mkRat (376037) 500000))⟩,
    ⟨46, false, ((mkRat (10839) 20000))⟩,
    ⟨89, true, ((mkRat (102119) 250000))⟩,
    ⟨345, true, ((mkRat (415987) 1000000))⟩,
    ⟨357, true, ((mkRat (185283) 500000))⟩,
    ⟨35, true, ((mkRat (217087) 1000000))⟩,
    ⟨59, true, ((mkRat (75929) 500000))⟩,
    ⟨39, true, ((mkRat (44647) 200000))⟩,
    ⟨458, true, ((mkRat (214743) 1000000))⟩,
    ⟨57, true, ((mkRat (32433) 200000))⟩,
    ⟨467, true, ((mkRat (20067) 100000))⟩,
    ⟨678, true, ((mkRat (8397) 50000))⟩,
    ⟨489, true, ((mkRat (116631) 500000))⟩,
    ⟨356, true, ((mkRat (188763) 1000000))⟩,
    ⟨456, true, ((mkRat (34399) 250000))⟩,
    ⟨67, true, ((mkRat (197327) 1000000))⟩,
    ⟨689, true, ((mkRat (127067) 1000000))⟩,
    ⟨479, true, ((mkRat (90029) 500000))⟩,
    ⟨345, false, ((mkRat (33953) 50000))⟩,
    ⟨37, true, ((mkRat (81847) 200000))⟩,
    ⟨46, true, ((mkRat (80899) 250000))⟩,
    ⟨48, true, ((mkRat (400743) 1000000))⟩,
    ⟨47, true, ((mkRat (721593) 1000000))⟩,
    ⟨89, true, ((mkRat (6422) 15625))⟩,
    ⟨347, true, ((mkRat (183029) 500000))⟩,
    ⟨348, true, ((mkRat (209631) 500000))⟩,
    ⟨368, true, ((mkRat (313067) 1000000))⟩,
    ⟨457, true, ((mkRat (215633) 500000))⟩,
    ⟨469, true, ((mkRat (47837) 500000))⟩,
    ⟨36, false, ((mkRat (8348) 15625))⟩,
    ⟨568, true, ((mkRat (99599) 1000000))⟩,
    ⟨39, false, ((mkRat (436331) 1000000))⟩,
    ⟨356, false, ((mkRat (334949) 1000000))⟩,
    ⟨579, true, ((mkRat (107939) 1000000))⟩,
    ⟨359, true, ((mkRat (170567) 1000000))⟩,
    ⟨36, true, ((mkRat (350157) 1000000))⟩,
    ⟨69, true, ((mkRat (95739) 500000))⟩,
    ⟨368, false, ((mkRat (240457) 500000))⟩,
    ⟨38, true, ((mkRat (11816) 15625))⟩,
    ⟨46, false, ((mkRat (108229) 200000))⟩,
    ⟨89, true, ((mkRat (82309) 200000))⟩,
    ⟨357, true, ((mkRat (185753) 500000))⟩,
    ⟨35, true, ((mkRat (27211) 125000))⟩,
    ⟨59, true, ((mkRat (9511) 62500))⟩,
    ⟨39, true, ((mkRat (22379) 100000))⟩,
    ⟨57, true, ((mkRat (20449) 125000))⟩,
    ⟨467, true, ((mkRat (50833) 250000))⟩,
    ⟨678, true, ((mkRat (84943) 500000))⟩,
    ⟨489, true, ((mkRat (58909) 250000))⟩,
    ⟨356, true, ((mkRat (189449) 1000000))⟩,
    ⟨456, true, ((mkRat (139433) 1000000))⟩,
    ⟨67, true, ((mkRat (99029) 500000))⟩,
    ⟨689, true, ((mkRat (128597) 1000000))⟩,
    ⟨479, true, ((mkRat (45367) 250000))⟩,
    ⟨345, false, ((mkRat (678459) 1000000))⟩,
    ⟨37, true, ((mkRat (40979) 100000))⟩,
    ⟨46, true, ((mkRat (325433) 1000000))⟩,
    ⟨457, false, ((mkRat (687117) 1000000))⟩,
    ⟨47, true, ((mkRat (726823) 1000000))⟩,
    ⟨89, true, ((mkRat (16523) 40000))⟩,
    ⟨347, true, ((mkRat (91867) 250000))⟩,
    ⟨348, true, ((mkRat (105409) 250000))⟩,
    ⟨368, true, ((mkRat (314597) 1000000))⟩,
    ⟨469, true, ((mkRat (95847) 1000000))⟩,
    ⟨36, false, ((mkRat (266371) 500000))⟩,
    ⟨67, false, ((mkRat (175351) 500000))⟩,
    ⟨568, true, ((mkRat (399) 4000))⟩,
    ⟨39, false, ((mkRat (54283) 125000))⟩,
    ⟨356, false, ((mkRat (20853) 62500))⟩,
    ⟨579, true, ((mkRat (108203) 1000000))⟩,
    ⟨359, true, ((mkRat (85421) 500000))⟩,
    ⟨36, true, ((mkRat (70251) 200000))⟩,
    ⟨69, true, ((mkRat (38371) 200000))⟩,
    ⟨368, false, ((mkRat (48067) 100000))⟩,
    ⟨38, true, ((mkRat (189713) 250000))⟩,
    ⟨46, false, ((mkRat (108119) 200000))⟩,
    ⟨89, true, ((mkRat (103363) 250000))⟩,
    ⟨357, true, ((mkRat (74409) 200000))⟩,
    ⟨35, true, ((mkRat (109049) 500000))⟩,
    ⟨39, true, ((mkRat (112071) 500000))⟩,
    ⟨57, true, ((mkRat (82247) 500000))⟩,
    ⟨467, true, ((mkRat (41001) 200000))⟩,
    ⟨456, true, ((mkRat (70331) 500000))⟩,
    ⟨678, true, ((mkRat (171101) 1000000))⟩,
    ⟨489, true, ((mkRat (118583) 500000))⟩,
    ⟨689, true, ((mkRat (129629) 1000000))⟩,
    ⟨356, true, ((mkRat (1519) 8000))⟩,
    ⟨67, true, ((mkRat (198551) 1000000))⟩,
    ⟨479, true, ((mkRat (9111) 50000))⟩,
    ⟨37, true, ((mkRat (205071) 500000))⟩,
    ⟨46, true, ((mkRat (163331) 500000))⟩,
    ⟨457, false, ((mkRat (137243) 200000))⟩,
    ⟨46, false, ((mkRat (540153) 1000000))⟩,
    ⟨47, true, ((mkRat (365109) 500000))⟩,
    ⟨89, true, ((mkRat (103621) 250000))⟩,
    ⟨347, true, ((mkRat (18411) 50000))⟩,
    ⟨348, true, ((mkRat (211583) 500000))⟩,
    ⟨368, true, ((mkRat (315629) 1000000))⟩,
    ⟨469, true, ((mkRat (95963) 1000000))⟩,
    ⟨36, false, ((mkRat (53171) 100000))⟩,
    ⟨67, false, ((mkRat (34991) 100000))⟩,
    ⟨568, true, ((mkRat (24963) 250000))⟩,
    ⟨39, false, ((mkRat (86571) 200000))⟩,
    ⟨35, true, ((mkRat (218277) 1000000))⟩,
    ⟨59, true, ((mkRat (3813) 25000))⟩,
    ⟨356, false, ((mkRat (166303) 500000))⟩,
    ⟨579, true, ((mkRat (108361) 1000000))⟩,
    ⟨359, true, ((mkRat (42753) 250000))⟩,
    ⟨36, true, ((mkRat (70447) 200000))⟩,
    ⟨69, true, ((mkRat (24029) 125000))⟩,
    ⟨368, false, ((mkRat (96101) 200000))⟩,
    ⟨345, false, ((mkRat (67787) 100000))⟩,
    ⟨38, true, ((mkRat (23777) 31250))⟩,
    ⟨46, false, ((mkRat (270051) 500000))⟩,
    ⟨89, true, ((mkRat (414861) 1000000))⟩,
    ⟨357, true, ((mkRat (372373) 1000000))⟩,
    ⟨35, true, ((mkRat (109233) 500000))⟩,
    ⟨39, true, ((mkRat (224411) 1000000))⟩,
    ⟨57, true, ((mkRat (41301) 250000))⟩,
    ⟨467, true, ((mkRat (103067) 500000))⟩,
    ⟨456, true, ((mkRat (141607) 1000000))⟩,
    ⟨678, true, ((mkRat (172011) 1000000))⟩,
    ⟨489, true, ((mkRat (238241) 1000000))⟩,
    ⟨689, true, ((mkRat (26087) 200000))⟩,
    ⟨356, true, ((mkRat (190191) 1000000))⟩,
    ⟨67, true, ((mkRat (49731) 250000))⟩,
    ⟨479, true, ((mkRat (182707) 1000000))⟩,
    ⟨37, true, ((mkRat (410411) 1000000))⟩,
    ⟨46, true, ((mkRat (327607) 1000000))⟩,
    ⟨457, false, ((mkRat (137101) 200000))⟩,
    ⟨46, false, ((mkRat (538651) 1000000))⟩,
    ⟨47, true, ((mkRat (146533) 200000))⟩,
    ⟨89, true, ((mkRat (415667) 1000000))⟩,
    ⟨347, true, ((mkRat (368707) 1000000))⟩,
    ⟨348, true, ((mkRat (424241) 1000000))⟩,
    ⟨368, true, ((mkRat (63287) 200000))⟩,
    ⟨36, false, ((mkRat (66363) 125000))⟩,
    ⟨67, false, ((mkRat (349291) 1000000))⟩,
    ⟨568, true, ((mkRat (24983) 250000))⟩,
    ⟨39, false, ((mkRat (53959) 125000))⟩,
    ⟨35, true, ((mkRat (109527) 500000))⟩,
    ⟨59, true, ((mkRat (153011) 1000000))⟩,
    ⟨356, false, ((mkRat (331523) 1000000))⟩,
    ⟨579, true, ((mkRat (13561) 125000))⟩,
    ⟨359, true, ((mkRat (171131) 1000000))⟩,
    ⟨36, true, ((mkRat (70641) 200000))⟩,
    ⟨69, true, ((mkRat (192581) 1000000))⟩,
    ⟨368, false, ((mkRat (60047) 125000))⟩,
    ⟨345, false, ((mkRat (677093) 1000000))⟩,
    ⟨38, true, ((mkRat (9533) 12500))⟩,
    ⟨89, true, ((mkRat (26001) 62500))⟩,
    ⟨357, true, ((mkRat (372619) 1000000))⟩,
    ⟨35, true, ((mkRat (109611) 500000))⟩,
    ⟨39, true, ((mkRat (28081) 125000))⟩,
    ⟨57, true, ((mkRat (6641) 40000))⟩,
    ⟨467, true, ((mkRat (207009) 1000000))⟩,
    ⟨456, true, ((mkRat (142343) 1000000))⟩,
    ⟨689, true, ((mkRat (32779) 250000))⟩,
    ⟨356, true, ((mkRat (190463) 1000000))⟩,
    ⟨67, true, ((mkRat (49833) 250000))⟩,
    ⟨479, true, ((mkRat (36611) 200000))⟩,
    ⟨37, true, ((mkRat (51331) 125000))⟩,
    ⟨46, true, ((mkRat (328343) 1000000))⟩,
    ⟨457, false, ((mkRat (171171) 250000))⟩,
    ⟨46, false, ((mkRat (67171) 125000))⟩,
    ⟨89, true, ((mkRat (416697) 1000000))⟩,
    ⟨347, true, ((mkRat (73811) 200000))⟩,
    ⟨368, true, ((mkRat (79279) 250000))⟩,
    ⟨36, false, ((mkRat (530223) 1000000))⟩,
    ⟨67, false, ((mkRat (10899) 31250))⟩,
    ⟨568, true, ((mkRat (99999) 1000000))⟩,
    ⟨39, false, ((mkRat (215321) 500000))⟩,
    ⟨35, true, ((mkRat (43949) 200000))⟩,
    ⟨59, true, ((mkRat (38359) 250000))⟩,
    ⟨356, false, ((mkRat (330601) 1000000))⟩,
    ⟨579, true, ((mkRat (21717) 200000))⟩,
    ⟨359, true, ((mkRat (17123) 100000))⟩,
    ⟨36, true, ((mkRat (14163) 40000))⟩,
    ⟨69, true, ((mkRat (38581) 200000))⟩,
    ⟨345, false, ((mkRat (338201) 500000))⟩,
    ⟨38, true, ((mkRat (764191) 1000000))⟩,
    ⟨89, true, ((mkRat (417021) 1000000))⟩,
    ⟨357, true, ((mkRat (74563) 200000))⟩,
    ⟨35, true, ((mkRat (27487) 125000))⟩,
    ⟨39, true, ((mkRat (28107) 125000))⟩,
    ⟨57, true, ((mkRat (166733) 1000000))⟩,
    ⟨467, true, ((mkRat (103867) 500000))⟩,
    ⟨456, true, ((mkRat (71473) 500000))⟩,
    ⟨678, true, ((mkRat (173597) 1000000))⟩,
    ⟨489, true, ((mkRat (59983) 250000))⟩,
    ⟨689, true, ((mkRat (131717) 1000000))⟩,
    ⟨356, true, ((mkRat (95349) 500000))⟩,
    ⟨67, true, ((mkRat (624) 3125))⟩,
    ⟨46, true, ((mkRat (164473) 500000))⟩,
    ⟨46, false, ((mkRat (107259) 200000))⟩,
    ⟨47, true, ((mkRat (18409) 25000))⟩,
    ⟨78, true, ((mkRat (466277) 1000000))⟩,
    ⟨89, true, ((mkRat (208811) 500000))⟩,
    ⟨345, true, ((mkRat (106661) 250000))⟩,
    ⟨348, true, ((mkRat (106483) 250000))⟩,
    ⟨368, true, ((mkRat (317717) 1000000))⟩,
    ⟨457, true, ((mkRat (2773) 6250))⟩,
    ⟨35, false, ((mkRat (469503) 1000000))⟩,
    ⟨36, false, ((mkRat (264811) 500000))⟩,
    ⟨39, false, ((mkRat (429717) 1000000))⟩,
    ⟨35, true, ((mkRat (13771) 62500))⟩]
theorem bittt_node_rmmppmmmmpmStage1Records_eq : bittt_node_rmmppmmmmpmStage1Records = bittt_node_rmmppmmmmpmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmmmmpmStage1Area0_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area1_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area2_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area3_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area4_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area5_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area6_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area7_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area8_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area9_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area10_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area11_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area12_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area13_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area14_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area15_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area16_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area17_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area18_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area19_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area20_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area21_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area22_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area23_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area24_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area25_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area26_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area27_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area28_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area29_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area30_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area31_checked :
    bittt_node_rmmppmmmmpmStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records (372,7) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Area_checked :
    bittt_node_rmmppmmmmpmStage1.area.check .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmmmmpmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 7)] bittt_node_rmmppmmmmpmStage1Records_eq (by decide +kernel) bittt_node_rmmppmmmmpmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmStage1Area0_checked, bittt_node_rmmppmmmmpmStage1Area1_checked, bittt_node_rmmppmmmmpmStage1Area2_checked, bittt_node_rmmppmmmmpmStage1Area3_checked, bittt_node_rmmppmmmmpmStage1Area4_checked, bittt_node_rmmppmmmmpmStage1Area5_checked, bittt_node_rmmppmmmmpmStage1Area6_checked, bittt_node_rmmppmmmmpmStage1Area7_checked, bittt_node_rmmppmmmmpmStage1Area8_checked, bittt_node_rmmppmmmmpmStage1Area9_checked, bittt_node_rmmppmmmmpmStage1Area10_checked, bittt_node_rmmppmmmmpmStage1Area11_checked, bittt_node_rmmppmmmmpmStage1Area12_checked, bittt_node_rmmppmmmmpmStage1Area13_checked, bittt_node_rmmppmmmmpmStage1Area14_checked, bittt_node_rmmppmmmmpmStage1Area15_checked, bittt_node_rmmppmmmmpmStage1Area16_checked, bittt_node_rmmppmmmmpmStage1Area17_checked, bittt_node_rmmppmmmmpmStage1Area18_checked, bittt_node_rmmppmmmmpmStage1Area19_checked, bittt_node_rmmppmmmmpmStage1Area20_checked, bittt_node_rmmppmmmmpmStage1Area21_checked, bittt_node_rmmppmmmmpmStage1Area22_checked, bittt_node_rmmppmmmmpmStage1Area23_checked, bittt_node_rmmppmmmmpmStage1Area24_checked, bittt_node_rmmppmmmmpmStage1Area25_checked, bittt_node_rmmppmmmmpmStage1Area26_checked, bittt_node_rmmppmmmmpmStage1Area27_checked, bittt_node_rmmppmmmmpmStage1Area28_checked, bittt_node_rmmppmmmmpmStage1Area29_checked, bittt_node_rmmppmmmmpmStage1Area30_checked, bittt_node_rmmppmmmmpmStage1Area31_checked]

theorem bittt_node_rmmppmmmmpmStage1Factors0_checked :
    (listSlice bittt_node_rmmppmmmmpmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Factors1_checked :
    (listSlice bittt_node_rmmppmmmmpmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Factors2_checked :
    (listSlice bittt_node_rmmppmmmmpmStage1.coordinate.factors (16,7)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Factors_checked : bittt_node_rmmppmmmmpmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmStage1Factors0_checked, bittt_node_rmmppmmmmpmStage1Factors1_checked, bittt_node_rmmppmmmmpmStage1Factors2_checked]

def bittt_node_rmmppmmmmpmStage1CutData1 : List Cut := (bittt_node_rmmppmmmmpmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppmmmmpmStage1CutBox1 : Box := [((mkRat (458393) 1000000), (mkRat (223147) 250000)), ((mkRat (440009) 1000000), (mkRat (892633) 1000000)), ((mkRat (104179) 1000000), (mkRat (211359) 1000000)), ((mkRat (104179) 1000000), (mkRat (394971) 1000000)), ((mkRat (117047) 1000000), (mkRat (208349) 1000000)), ((mkRat (230827) 1000000), (mkRat (525009) 1000000)), ((mkRat (14419) 40000), (mkRat (121691) 200000)), ((mkRat (407687) 1000000), (mkRat (666539) 1000000)), ((mkRat (792651) 1000000), 1), ((mkRat (540337) 1000000), (mkRat (880153) 1000000)), ((mkRat (144911) 250000), (mkRat (880157) 1000000)), ((mkRat (907367) 1000000), 1), ((mkRat (364909) 500000), (mkRat (21603) 25000)), ((mkRat (343863) 1000000), (mkRat (622827) 1000000))]
theorem bittt_node_rmmppmmmmpmStage1Cut1_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1CutData1 = some bittt_node_rmmppmmmmpmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1CutData2 : List Cut := (bittt_node_rmmppmmmmpmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppmmmmpmStage1CutBox2 : Box := [((mkRat (229269) 500000), (mkRat (223147) 250000)), ((mkRat (440009) 1000000), (mkRat (892633) 1000000)), ((mkRat (104179) 1000000), (mkRat (211359) 1000000)), ((mkRat (104179) 1000000), (mkRat (394971) 1000000)), ((mkRat (117047) 1000000), (mkRat (208349) 1000000)), ((mkRat (231271) 1000000), (mkRat (525009) 1000000)), ((mkRat (14419) 40000), (mkRat (121691) 200000)), ((mkRat (408157) 1000000), (mkRat (666539) 1000000)), ((mkRat (792651) 1000000), 1), ((mkRat (13511) 25000), (mkRat (880153) 1000000)), ((mkRat (144911) 250000), (mkRat (880157) 1000000)), ((mkRat (907367) 1000000), 1), ((mkRat (364909) 500000), (mkRat (21603) 25000)), ((mkRat (171937) 500000), (mkRat (622827) 1000000))]
theorem bittt_node_rmmppmmmmpmStage1Cut2_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1CutBox1 bittt_node_rmmppmmmmpmStage1CutData2 = some bittt_node_rmmppmmmmpmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1CutData3 : List Cut := (bittt_node_rmmppmmmmpmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppmmmmpmStage1CutBox3 : Box := [((mkRat (229269) 500000), (mkRat (223147) 250000)), ((mkRat (440009) 1000000), (mkRat (892633) 1000000)), ((mkRat (104179) 1000000), (mkRat (211359) 1000000)), ((mkRat (104179) 1000000), (mkRat (394971) 1000000)), ((mkRat (117093) 1000000), (mkRat (208349) 1000000)), ((mkRat (116267) 500000), (mkRat (25677) 50000)), ((mkRat (14419) 40000), (mkRat (121691) 200000)), ((mkRat (408157) 1000000), (mkRat (26329) 40000)), ((mkRat (792651) 1000000), 1), ((mkRat (13511) 25000), (mkRat (880153) 1000000)), ((mkRat (144911) 250000), (mkRat (880157) 1000000)), ((mkRat (907367) 1000000), 1), ((mkRat (364909) 500000), (mkRat (21603) 25000)), ((mkRat (171937) 500000), (mkRat (612357) 1000000))]
theorem bittt_node_rmmppmmmmpmStage1Cut3_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1CutBox2 bittt_node_rmmppmmmmpmStage1CutData3 = some bittt_node_rmmppmmmmpmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1CutData4 : List Cut := (bittt_node_rmmppmmmmpmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppmmmmpmStage1CutBox4 : Box := [((mkRat (229269) 500000), (mkRat (223147) 250000)), ((mkRat (440009) 1000000), (mkRat (892633) 1000000)), ((mkRat (104179) 1000000), (mkRat (52761) 250000)), ((mkRat (104179) 1000000), (mkRat (394971) 1000000)), ((mkRat (117093) 1000000), (mkRat (208121) 1000000)), ((mkRat (116267) 500000), (mkRat (25677) 50000)), ((mkRat (371467) 1000000), (mkRat (604669) 1000000)), ((mkRat (408157) 1000000), (mkRat (26329) 40000)), ((mkRat (792651) 1000000), 1), ((mkRat (13511) 25000), (mkRat (880153) 1000000)), ((mkRat (144911) 250000), (mkRat (880157) 1000000)), ((mkRat (907641) 1000000), 1), ((mkRat (364909) 500000), (mkRat (21603) 25000)), ((mkRat (171937) 500000), (mkRat (612357) 1000000))]
theorem bittt_node_rmmppmmmmpmStage1Cut4_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1CutBox3 bittt_node_rmmppmmmmpmStage1CutData4 = some bittt_node_rmmppmmmmpmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1CutData5 : List Cut := (bittt_node_rmmppmmmmpmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppmmmmpmStage1CutBox5 : Box := [((mkRat (229269) 500000), (mkRat (223147) 250000)), ((mkRat (220333) 500000), (mkRat (223147) 250000)), ((mkRat (104191) 1000000), (mkRat (52761) 250000)), ((mkRat (104179) 1000000), (mkRat (394971) 1000000)), ((mkRat (117093) 1000000), (mkRat (208121) 1000000)), ((mkRat (116267) 500000), (mkRat (100599) 200000)), ((mkRat (371467) 1000000), (mkRat (604669) 1000000)), ((mkRat (408157) 1000000), (mkRat (26329) 40000)), ((mkRat (396331) 500000), 1), ((mkRat (13511) 25000), (mkRat (880153) 1000000)), ((mkRat (144911) 250000), (mkRat (880157) 1000000)), ((mkRat (907641) 1000000), 1), ((mkRat (364909) 500000), (mkRat (21603) 25000)), ((mkRat (171937) 500000), (mkRat (612357) 1000000))]
theorem bittt_node_rmmppmmmmpmStage1Cut5_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1CutBox4 bittt_node_rmmppmmmmpmStage1CutData5 = some bittt_node_rmmppmmmmpmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1CutData6 : List Cut := (bittt_node_rmmppmmmmpmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppmmmmpmStage1CutBox6 : Box := [((mkRat (461409) 1000000), (mkRat (892551) 1000000)), ((mkRat (220333) 500000), (mkRat (223147) 250000)), ((mkRat (104191) 1000000), (mkRat (52761) 250000)), ((mkRat (104191) 1000000), (mkRat (394971) 1000000)), ((mkRat (117093) 1000000), (mkRat (208121) 1000000)), ((mkRat (116267) 500000), (mkRat (100599) 200000)), ((mkRat (371467) 1000000), (mkRat (604669) 1000000)), ((mkRat (408157) 1000000), (mkRat (26329) 40000)), ((mkRat (396331) 500000), 1), ((mkRat (548081) 1000000), (mkRat (880153) 1000000)), ((mkRat (289831) 500000), (mkRat (880157) 1000000)), ((mkRat (907641) 1000000), 1), ((mkRat (364909) 500000), (mkRat (21603) 25000)), ((mkRat (171937) 500000), (mkRat (612357) 1000000))]
theorem bittt_node_rmmppmmmmpmStage1Cut6_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1CutBox5 bittt_node_rmmppmmmmpmStage1CutData6 = some bittt_node_rmmppmmmmpmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1CutData7 : List Cut := (bittt_node_rmmppmmmmpmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppmmmmpmStage1CutBox7 : Box := [((mkRat (461409) 1000000), (mkRat (892551) 1000000)), ((mkRat (220333) 500000), (mkRat (223147) 250000)), ((mkRat (104191) 1000000), (mkRat (52761) 250000)), ((mkRat (104191) 1000000), (mkRat (394971) 1000000)), ((mkRat (117259) 1000000), (mkRat (208121) 1000000)), ((mkRat (232841) 1000000), (mkRat (100599) 200000)), ((mkRat (371467) 1000000), (mkRat (604669) 1000000)), ((mkRat (415309) 1000000), (mkRat (328617) 500000)), ((mkRat (396331) 500000), 1), ((mkRat (548081) 1000000), (mkRat (880153) 1000000)), ((mkRat (289831) 500000), (mkRat (880157) 1000000)), ((mkRat (907641) 1000000), 1), ((mkRat (364909) 500000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (612357) 1000000))]
theorem bittt_node_rmmppmmmmpmStage1Cut7_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1CutBox6 bittt_node_rmmppmmmmpmStage1CutData7 = some bittt_node_rmmppmmmmpmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1CutData8 : List Cut := (bittt_node_rmmppmmmmpmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppmmmmpmStage1CutBox8 : Box := [((mkRat (461409) 1000000), (mkRat (892551) 1000000)), ((mkRat (220333) 500000), (mkRat (223147) 250000)), ((mkRat (104191) 1000000), (mkRat (26353) 125000)), ((mkRat (104191) 1000000), (mkRat (394971) 1000000)), ((mkRat (117259) 1000000), (mkRat (208071) 1000000)), ((mkRat (232841) 1000000), (mkRat (100599) 200000)), ((mkRat (372217) 1000000), (mkRat (604669) 1000000)), ((mkRat (415309) 1000000), (mkRat (328617) 500000)), ((mkRat (396331) 500000), 1), ((mkRat (548081) 1000000), (mkRat (880153) 1000000)), ((mkRat (289831) 500000), (mkRat (880157) 1000000)), ((mkRat (907641) 1000000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (122417) 200000))]
theorem bittt_node_rmmppmmmmpmStage1Cut8_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1CutBox7 bittt_node_rmmppmmmmpmStage1CutData8 = some bittt_node_rmmppmmmmpmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1CutData9 : List Cut := (bittt_node_rmmppmmmmpmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppmmmmpmStage1CutBox9 : Box := [((mkRat (461409) 1000000), (mkRat (892551) 1000000)), ((mkRat (220333) 500000), (mkRat (892551) 1000000)), ((mkRat (104191) 1000000), (mkRat (26353) 125000)), ((mkRat (104191) 1000000), (mkRat (98739) 250000)), ((mkRat (117259) 1000000), (mkRat (208071) 1000000)), ((mkRat (232841) 1000000), (mkRat (62871) 125000)), ((mkRat (372217) 1000000), (mkRat (150927) 250000)), ((mkRat (415309) 1000000), (mkRat (328617) 500000)), ((mkRat (396331) 500000), 1), ((mkRat (548081) 1000000), (mkRat (880153) 1000000)), ((mkRat (289831) 500000), (mkRat (880157) 1000000)), ((mkRat (226961) 250000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (122417) 200000))]
theorem bittt_node_rmmppmmmmpmStage1Cut9_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1CutBox8 bittt_node_rmmppmmmmpmStage1CutData9 = some bittt_node_rmmppmmmmpmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1CutData10 : List Cut := (bittt_node_rmmppmmmmpmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppmmmmpmStage1CutBox10 : Box := [((mkRat (462143) 1000000), (mkRat (223131) 250000)), ((mkRat (220563) 500000), (mkRat (892551) 1000000)), ((mkRat (104191) 1000000), (mkRat (26353) 125000)), ((mkRat (104191) 1000000), (mkRat (98739) 250000)), ((mkRat (117259) 1000000), (mkRat (208071) 1000000)), ((mkRat (232841) 1000000), (mkRat (62871) 125000)), ((mkRat (372217) 1000000), (mkRat (150927) 250000)), ((mkRat (415309) 1000000), (mkRat (328617) 500000)), ((mkRat (158693) 200000), 1), ((mkRat (137153) 250000), (mkRat (880153) 1000000)), ((mkRat (289831) 500000), (mkRat (880157) 1000000)), ((mkRat (226961) 250000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (122417) 200000))]
theorem bittt_node_rmmppmmmmpmStage1Cut10_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1CutBox9 bittt_node_rmmppmmmmpmStage1CutData10 = some bittt_node_rmmppmmmmpmStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1CutData11 : List Cut := (bittt_node_rmmppmmmmpmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppmmmmpmStage1CutBox11 : Box := [((mkRat (462143) 1000000), (mkRat (223131) 250000)), ((mkRat (220563) 500000), (mkRat (892551) 1000000)), ((mkRat (104191) 1000000), (mkRat (26353) 125000)), ((mkRat (104191) 1000000), (mkRat (98739) 250000)), ((mkRat (58727) 500000), (mkRat (208071) 1000000)), ((mkRat (234713) 1000000), (mkRat (62871) 125000)), ((mkRat (372217) 1000000), (mkRat (150927) 250000)), ((mkRat (41721) 100000), (mkRat (656899) 1000000)), ((mkRat (158693) 200000), 1), ((mkRat (137153) 250000), (mkRat (880153) 1000000)), ((mkRat (289831) 500000), (mkRat (880157) 1000000)), ((mkRat (226961) 250000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (122379) 200000))]
theorem bittt_node_rmmppmmmmpmStage1Cut11_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1CutBox10 bittt_node_rmmppmmmmpmStage1CutData11 = some bittt_node_rmmppmmmmpmStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1CutData12 : List Cut := (bittt_node_rmmppmmmmpmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppmmmmpmStage1CutBox12 : Box := [((mkRat (462143) 1000000), (mkRat (223131) 250000)), ((mkRat (220563) 500000), (mkRat (892551) 1000000)), ((mkRat (104191) 1000000), (mkRat (26291) 125000)), ((mkRat (104191) 1000000), (mkRat (98739) 250000)), ((mkRat (58727) 500000), (mkRat (10391) 50000)), ((mkRat (234713) 1000000), (mkRat (62871) 125000)), ((mkRat (74483) 200000), (mkRat (301727) 500000)), ((mkRat (41721) 100000), (mkRat (656899) 1000000)), ((mkRat (158693) 200000), 1), ((mkRat (137153) 250000), (mkRat (880153) 1000000)), ((mkRat (289831) 500000), (mkRat (880157) 1000000)), ((mkRat (227069) 250000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (122379) 200000))]
theorem bittt_node_rmmppmmmmpmStage1Cut12_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1CutBox11 bittt_node_rmmppmmmmpmStage1CutData12 = some bittt_node_rmmppmmmmpmStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppmmmmpmStage1CutData13 : List Cut := (bittt_node_rmmppmmmmpmStage1.coordinate.updates.drop 60).take 2
def bittt_node_rmmppmmmmpmStage1CutBox13 : Box := [((mkRat (462143) 1000000), (mkRat (223131) 250000)), ((mkRat (220563) 500000), (mkRat (223131) 250000)), ((mkRat (104191) 1000000), (mkRat (26291) 125000)), ((mkRat (104191) 1000000), (mkRat (98739) 250000)), ((mkRat (58727) 500000), (mkRat (10391) 50000)), ((mkRat (234713) 1000000), (mkRat (251471) 500000)), ((mkRat (74483) 200000), (mkRat (301727) 500000)), ((mkRat (41721) 100000), (mkRat (656899) 1000000)), ((mkRat (158693) 200000), 1), ((mkRat (137153) 250000), (mkRat (880153) 1000000)), ((mkRat (289831) 500000), (mkRat (880157) 1000000)), ((mkRat (227069) 250000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (122379) 200000))]
theorem bittt_node_rmmppmmmmpmStage1Cut13_checked : fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1CutBox12 bittt_node_rmmppmmmmpmStage1CutData13 = some bittt_node_rmmppmmmmpmStage1CutBox13 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1.coordinate.updates = some bittt_node_rmmppmmmmpmStage1.coordinate.final := by
  let chunks := bittt_node_rmmppmmmmpmStage1CutData1 ++ (bittt_node_rmmppmmmmpmStage1CutData2 ++ (bittt_node_rmmppmmmmpmStage1CutData3 ++ (bittt_node_rmmppmmmmpmStage1CutData4 ++ (bittt_node_rmmppmmmmpmStage1CutData5 ++ (bittt_node_rmmppmmmmpmStage1CutData6 ++ (bittt_node_rmmppmmmmpmStage1CutData7 ++ (bittt_node_rmmppmmmmpmStage1CutData8 ++ (bittt_node_rmmppmmmmpmStage1CutData9 ++ (bittt_node_rmmppmmmmpmStage1CutData10 ++ (bittt_node_rmmppmmmmpmStage1CutData11 ++ (bittt_node_rmmppmmmmpmStage1CutData12 ++ (bittt_node_rmmppmmmmpmStage1CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rmmppmmmmpmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppmmmmpmStage1CutBox13 = bittt_node_rmmppmmmmpmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1Input updates = some bittt_node_rmmppmmmmpmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppmmmmpmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmStage1Cut12_checked (bittt_node_rmmppmmmmpmStage1Cut13_checked))))))))))))))

theorem bittt_node_rmmppmmmmpmStage1Coordinate_checked :
    bittt_node_rmmppmmmmpmStage1.coordinate.check .bittt bittt_node_rmmppmmmmpmStage1Input bittt_node_rmmppmmmmpmStage1Facts6 bittt_node_rmmppmmmmpmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppmmmmpmStage1Factors_checked bittt_node_rmmppmmmmpmStage1Cuts_checked

theorem bittt_node_rmmppmmmmpmStage1_checked : bittt_node_rmmppmmmmpmStage1.check .bittt bittt_node_rmmppmmmmpmStage1Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppmmmmpmStage1Signs_checked bittt_node_rmmppmmmmpmStage1Area_checked (bittt_node_rmmppmmmmpmStage1Records_eq ▸ bittt_node_rmmppmmmmpmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
