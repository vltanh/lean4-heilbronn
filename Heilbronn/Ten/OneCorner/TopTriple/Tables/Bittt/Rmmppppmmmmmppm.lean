module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmmppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmmppmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-5254011199) 28343750000)),
    .box (0, 3, 6) true ((mkRat (21046067651) 226750000000)),
    .box (0, 3, 9) true ((mkRat (-899426371) 7085937500)),
    .box (0, 4, 6) false ((mkRat (-5962543907) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-967658633) 200000000000)),
    .box (1, 5, 8) true ((mkRat (1188540001) 250000000000)),
    .box (1, 5, 9) true ((mkRat (45729101313) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-141772678497) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (1831945869) 100000000000)),
    .box (3, 4, 5) true ((mkRat (-5439894187) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-3057395939343) 226750000000000)),
    .box (4, 5, 7) true ((mkRat (-19277815921) 250000000000)),
    .box (4, 5, 9) true ((mkRat (34875861813) 500000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 1, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (672507152889) 1000000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .mesh (0, 4, 7, 9, 5, 6) true],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (38132112851) 45350000000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (18808018403) 125000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (89310269437) 250000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (229299) 250000))),
    (.cap (0, 1, 4) false .box, ((mkRat (79101) 200000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 4) true .box, ((mkRat (229299) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (495285179) 500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (11988619361) 12500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (958478941) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (406564627) 500000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (413412706519) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (696384623) 1000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (758866455117) 1000000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (11450037357) 25000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (435009782801) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [51, 27, 6], ⟨areaIndex (0, 3, 5), false, ((mkRat (618571) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [53, 6, 10], ⟨areaIndex (4, 5, 7), false, ((mkRat (586479) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [53, 37, 6], ⟨areaIndex (0, 5, 7), false, ((mkRat (586479) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [53, 38, 13], ⟨areaIndex (0, 4, 6), false, ((mkRat (586479) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [53, 41, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (586479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [6, 2, 1, 10, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (11801) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 5, 7⟩), [19, 65, 18, 2, 47], ⟨areaIndex (1, 5, 7), true, ((mkRat (5357) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 22, 4, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (74041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [40, 1, 21, 7, 54], ⟨areaIndex (1, 4, 7), true, ((mkRat (20953) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 5, 6⟩), [66, 13, 2, 43, 62], ⟨areaIndex (1, 6, 7), true, ((mkRat (127039) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [17, 6, 24, 1, 18, 4, 50], ⟨areaIndex (1, 3, 5), true, ((mkRat (13743) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [23, 7, 43, 1, 69, 6, 63], ⟨areaIndex (1, 5, 7), true, ((mkRat (82699) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 4 7 8), [40, 65, 15, 20, 8, 71, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (124643) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [70, 42, 32, 22, 72, 30, 55], ⟨areaIndex (4, 5, 9), true, ((mkRat (20889) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 7), [1, 43, 68, 9, 7, 23, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (94931) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 5), [0, 43, 70, 13, 65, 34, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (16883) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [23, 65, 9], ⟨areaIndex (0, 1, 6), true, ((mkRat (35051) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [75, 49, 13], ⟨areaIndex (0, 1, 6), false, ((mkRat (24123) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [58, 52, 15], ⟨areaIndex (0, 3, 7), false, ((mkRat (180773) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [74, 6, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (280931) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [73, 6, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (58089) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [59, 53, 15], ⟨areaIndex (0, 4, 8), false, ((mkRat (699489) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [41, 73, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (58089) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [77, 23, 9, 65, 80, 22, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (116787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 7, true⟩, [53, 82, 10, 6, 78, 56], ⟨areaIndex (3, 5, 7), false, ((mkRat (322579) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 9, false⟩, [53, 82, 10, 6, 64, 41], ⟨areaIndex (4, 5, 9), false, ((mkRat (69967) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [53, 38, 13, 79, 48, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (650261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [57, 45, 36, 33, 67, 20, 21], ⟨areaIndex (1, 4, 9), true, ((mkRat (399) 4000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [6], ⟨areaIndex (0, 4, 7), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 3), [], ⟨areaIndex (5, 6, 9), false, ((mkRat (93) 625))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [83, 6, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (302787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 87, 4, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (157759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [40, 1, 21, 88, 81], ⟨areaIndex (1, 4, 7), true, ((mkRat (60921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 9⟩), [31, 46, 35, 43, 89], ⟨areaIndex (3, 6, 7), true, ((mkRat (93) 800))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 7), [6, 93, 10, 28, 88, 31, 61], ⟨areaIndex (0, 3, 6), true, ((mkRat (193249) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 7), [1, 43, 92, 9, 88, 23, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (48279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [35, 94, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (379249) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 31, 95], ⟨areaIndex (3, 4, 5), true, ((mkRat (141279) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 93, 43], ⟨areaIndex (3, 5, 7), true, ((mkRat (1209) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [86, 23, 9, 65, 90, 87, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (123969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [84, 43, 93, 31, 4, 6, 88], ⟨areaIndex (0, 4, 6), true, ((mkRat (76523) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [57, 45, 36, 33, 91, 20, 21], ⟨areaIndex (1, 4, 9), true, ((mkRat (12617) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [99, 6, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (309969) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [41, 99, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (309969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 101, 4, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (7973) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 16, 41, 96, 64], ⟨areaIndex (3, 7, 9), true, ((mkRat (5219) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 105, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (14519) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [86, 23, 9, 65, 102, 101, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (25033) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [53, 103, 10, 6, 51, 106], ⟨areaIndex (3, 4, 5), false, ((mkRat (28897) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [108, 95, 31, 28, 29, 32], ⟨areaIndex (3, 6, 8), true, ((mkRat (156571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [57, 45, 36, 33, 104, 20, 21], ⟨areaIndex (1, 4, 9), true, ((mkRat (12643) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [107, 6, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (62233) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 110, 4, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (79879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [86, 23, 9, 65, 111, 110, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (62683) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [57, 45, 36, 33, 112, 20, 21], ⟨areaIndex (1, 4, 9), true, ((mkRat (101181) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [113, 6, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (155683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 114, 4, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (159811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [86, 23, 9, 65, 115, 114, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (627) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [57, 45, 36, 33, 116, 20, 21], ⟨areaIndex (1, 4, 9), true, ((mkRat (101187) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [117, 6, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (1557) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [86, 23, 9, 65, 119, 118, 39], ⟨areaIndex (4, 5, 9), true, ((mkRat (62703) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [41, 120, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (155703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 8, true⟩, [53, 121, 10, 6, 81, 15], ⟨areaIndex (0, 5, 8), false, ((mkRat (16851) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [32, 52, 122], ⟨areaIndex (0, 3, 5), false, ((mkRat (60211) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [97, 11, 32, 6, 123], ⟨areaIndex (4, 5, 8), true, ((mkRat (37709) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [124, 6, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (84209) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 15 (0, 7, 8) true, [((mkRat (-347) 500), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 125 (0, 4, 8) false, [((mkRat (-84209) 250000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 25 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 29 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 21 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 93 (3, 6, 7) false, [((mkRat (-93) 800), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 76 (0, 1, 6) false, [((mkRat (-35051) 125000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 105 (3, 7, 9) true, [((mkRat (-5219) 50000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 42 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 30 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 36 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 43 (5, 6, 7) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 9]), (-1, [5, 6]), (1, [5, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 100 (0, 4, 6) false, [((mkRat (-76523) 250000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 63 (0, 4, 6) false, [((mkRat (586479) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 32 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 33 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 109 (3, 6, 8) false, [((mkRat (-156571) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 7, 8, 4) [5, 6, 9] false), [((mkRat (-93) 91), []), (-1, [3, 11]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (0, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (-1, [4, 11]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.relation (.quad (0, 7, 9, 5) [6] false), [((mkRat (-449) 1000), []), (-1, [4, 13]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.relation (.quad (1, 6, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 9]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (5, 6, 7, 8) [9] false), [((mkRat (-449) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 9]), (-1, [7, 8]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 106 (3, 4, 7) false, [((mkRat (-64519) 50000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 98 (3, 5, 7) false, [((mkRat (-1209) 4000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 20 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 41 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 6 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 10 (0, 5, 7) false, [((mkRat (-279) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 12 (0, 5, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 13 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 64 (0, 4, 9) false, [((mkRat (586479) 1000000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.endpoint 85 (4, 5, 9) true, [((mkRat (69967) 200000), []), (-1, [3, 5]), (1, [3, 13]), (1, [4]), (-1, [4, 13]), (1, [5, 12]), (-1, [12])]⟩,
    ⟨.endpoint 45 (5, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [4, 13]), (1, [5, 10]), (-1, [5, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 26 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩],
    [⟨0, 11, true, ((mkRat (73491) 100000))⟩,
    ⟨1, 8, true, ((mkRat (437069) 500000))⟩,
    ⟨1, 9, false, ((mkRat (379201) 500000))⟩,
    ⟨1, 10, false, ((mkRat (171347) 250000))⟩,
    ⟨1, 11, true, ((mkRat (437069) 500000))⟩,
    ⟨2, 10, true, ((mkRat (41813) 100000))⟩,
    ⟨3, 1, false, ((mkRat (110129) 125000))⟩,
    ⟨4, 3, false, ((mkRat (93727) 250000))⟩,
    ⟨5, 0, false, ((mkRat (53923) 62500))⟩,
    ⟨6, 1, true, ((mkRat (189327) 500000))⟩,
    ⟨6, 5, false, ((mkRat (158921) 250000))⟩,
    ⟨7, 6, false, ((mkRat (411531) 500000))⟩,
    ⟨8, 6, true, ((mkRat (325009) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (841129) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (843009) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (354951) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (50621) 62500))⟩,
    ⟨13, 7, true, ((mkRat (254639) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (156859) 250000))⟩,
    ⟨15, 6, true, ((mkRat (329773) 1000000))⟩,
    ⟨16, 6, false, ((mkRat (82171) 100000))⟩,
    ⟨17, 2, false, ((mkRat (427) 3125))⟩,
    ⟨17, 4, false, ((mkRat (29223) 200000))⟩,
    ⟨17, 5, false, ((mkRat (198641) 500000))⟩,
    ⟨17, 10, true, ((mkRat (150121) 250000))⟩,
    ⟨17, 11, true, ((mkRat (488707) 500000))⟩,
    ⟨18, 13, true, ((mkRat (470483) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (15513) 20000))⟩,
    ⟨20, 1, false, ((mkRat (53923) 62500))⟩,
    ⟨21, 3, false, ((mkRat (35741) 100000))⟩,
    ⟨22, 8, true, ((mkRat (897631) 1000000))⟩,
    ⟨22, 9, false, ((mkRat (30847) 50000))⟩,
    ⟨23, 13, true, ((mkRat (106509) 200000))⟩,
    ⟨24, 7, false, ((mkRat (281253) 500000))⟩,
    ⟨25, 7, false, ((mkRat (543889) 1000000))⟩,
    ⟨26, 1, true, ((mkRat (34031) 50000))⟩,
    ⟨26, 2, true, ((mkRat (6737) 62500))⟩,
    ⟨1, 8, true, ((mkRat (962093) 1000000))⟩,
    ⟨1, 9, false, ((mkRat (509589) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (356607) 1000000))⟩,
    ⟨27, 3, true, ((mkRat (6737) 62500))⟩,
    ⟨3, 1, false, ((mkRat (77871) 100000))⟩,
    ⟨28, 3, false, ((mkRat (277297) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (843203) 1000000))⟩,
    ⟨29, 9, true, ((mkRat (90573) 200000))⟩,
    ⟨30, 3, true, ((mkRat (26857) 200000))⟩,
    ⟨7, 6, false, ((mkRat (28427) 40000))⟩,
    ⟨8, 6, true, ((mkRat (6651) 20000))⟩,
    ⟨9, 12, false, ((mkRat (370109) 500000))⟩,
    ⟨10, 13, false, ((mkRat (51953) 62500))⟩,
    ⟨11, 12, true, ((mkRat (402261) 1000000))⟩,
    ⟨31, 13, false, ((mkRat (786519) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (288821) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (91579) 250000))⟩,
    ⟨32, 3, false, ((mkRat (158837) 1000000))⟩,
    ⟨32, 4, true, ((mkRat (27581) 200000))⟩,
    ⟨32, 5, false, ((mkRat (19777) 50000))⟩,
    ⟨33, 5, true, ((mkRat (85363) 250000))⟩,
    ⟨34, 12, true, ((mkRat (420793) 1000000))⟩,
    ⟨35, 6, false, ((mkRat (603527) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (86219) 250000))⟩,
    ⟨36, 12, false, ((mkRat (44463) 62500))⟩,
    ⟨17, 2, false, ((mkRat (110817) 1000000))⟩,
    ⟨17, 4, false, ((mkRat (139761) 1000000))⟩,
    ⟨17, 5, false, ((mkRat (86679) 250000))⟩,
    ⟨17, 10, true, ((mkRat (678301) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (998079) 1000000))⟩,
    ⟨37, 12, false, ((mkRat (344053) 500000))⟩,
    ⟨38, 12, true, ((mkRat (21699) 50000))⟩,
    ⟨39, 6, true, ((mkRat (45451) 125000))⟩,
    ⟨23, 13, true, ((mkRat (574259) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (843203) 1000000)), ((mkRat (34031) 50000), (mkRat (77871) 100000)), ((mkRat (6737) 62500), (mkRat (110817) 1000000)), ((mkRat (26857) 200000), (mkRat (158837) 1000000)), ((mkRat (27581) 200000), (mkRat (139761) 1000000)), ((mkRat (85363) 250000), (mkRat (86679) 250000)), ((mkRat (45451) 125000), (mkRat (603527) 1000000)), ((mkRat (288821) 1000000), (mkRat (91579) 250000)), ((mkRat (962093) 1000000), 1), ((mkRat (90573) 200000), (mkRat (509589) 1000000)), ((mkRat (678301) 1000000), (mkRat (171347) 250000)), ((mkRat (998079) 1000000), 1), ((mkRat (21699) 50000), (mkRat (344053) 500000)), ((mkRat (574259) 1000000), (mkRat (786519) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmmppmEnd : CoordinateLeaf := ⟨bittt_node_rmmppppmmmmmppmStage0, 26⟩

def bittt_node_rmmppppmmmmmppmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (32617) 100000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (79101) 200000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (334401) 1000000), (mkRat (350617) 500000)), ((mkRat (64099) 200000), (mkRat (847349) 1000000)), ((mkRat (9927) 40000), (mkRat (329793) 500000)), ((mkRat (864943) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176771) 500000), (mkRat (423561) 500000)), ((mkRat (467831) 1000000), (mkRat (881667) 1000000))]

def bittt_node_rmmppppmmmmmppmStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))

def bittt_node_rmmppppmmmmmppmStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmmppmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmmppmStage0Facts1 : List SFact := bittt_node_rmmppppmmmmmppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmppmStage0Facts0
theorem bittt_node_rmmppppmmmmmppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts0 bittt_node_rmmppppmmmmmppmStage0SignData1 = some bittt_node_rmmppppmmmmmppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmmppmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmmppmStage0Facts2 : List SFact := bittt_node_rmmppppmmmmmppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmppmStage0Facts1
theorem bittt_node_rmmppppmmmmmppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts1 bittt_node_rmmppppmmmmmppmStage0SignData2 = some bittt_node_rmmppppmmmmmppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmmppmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmmppmStage0Facts3 : List SFact := bittt_node_rmmppppmmmmmppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmppmStage0Facts2
theorem bittt_node_rmmppppmmmmmppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts2 bittt_node_rmmppppmmmmmppmStage0SignData3 = some bittt_node_rmmppppmmmmmppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmmppmStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmmppmStage0Facts4 : List SFact := bittt_node_rmmppppmmmmmppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmppmStage0Facts3
theorem bittt_node_rmmppppmmmmmppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts3 bittt_node_rmmppppmmmmmppmStage0SignData4 = some bittt_node_rmmppppmmmmmppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmmppmStage0.signs.drop 32).take 6
def bittt_node_rmmppppmmmmmppmStage0Facts5 : List SFact := bittt_node_rmmppppmmmmmppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmppmStage0Facts4
theorem bittt_node_rmmppppmmmmmppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts4 bittt_node_rmmppppmmmmmppmStage0SignData5 = some bittt_node_rmmppppmmmmmppmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts0 bittt_node_rmmppppmmmmmppmStage0.signs = some bittt_node_rmmppppmmmmmppmStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmmppmStage0SignData1 ++ (bittt_node_rmmppppmmmmmppmStage0SignData2 ++ (bittt_node_rmmppppmmmmmppmStage0SignData3 ++ (bittt_node_rmmppppmmmmmppmStage0SignData4 ++ (bittt_node_rmmppppmmmmmppmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmmppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts0 steps = some bittt_node_rmmppppmmmmmppmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmmppmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmmppmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmmppmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmmppmStage0Signs4_checked (bittt_node_rmmppppmmmmmppmStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmmppmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmmppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmmppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmmppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmmppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmmppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmmppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmmppmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmmppmStage0.area.seeds (56,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Seeds_checked : bittt_node_rmmppppmmmmmppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmppmStage0Seeds0_checked, bittt_node_rmmppppmmmmmppmStage0Seeds1_checked, bittt_node_rmmppppmmmmmppmStage0Seeds2_checked, bittt_node_rmmppppmmmmmppmStage0Seeds3_checked, bittt_node_rmmppppmmmmmppmStage0Seeds4_checked, bittt_node_rmmppppmmmmmppmStage0Seeds5_checked, bittt_node_rmmppppmmmmmppmStage0Seeds6_checked, bittt_node_rmmppppmmmmmppmStage0Seeds7_checked]

def bittt_node_rmmppppmmmmmppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (38132112851) 45350000000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (823) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (18808018403) 125000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (89310269437) 250000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (229299) 250000))⟩,
    ⟨14, false, ((mkRat (79101) 200000))⟩,
    ⟨17, false, (1)⟩,
    ⟨24, false, ((mkRat (229299) 250000))⟩,
    ⟨34, false, ((mkRat (495285179) 500000000))⟩,
    ⟨38, false, ((mkRat (11988619361) 12500000000))⟩,
    ⟨47, false, ((mkRat (958478941) 1000000000))⟩,
    ⟨48, false, ((mkRat (406564627) 500000000))⟩,
    ⟨138, false, ((mkRat (413412706519) 500000000000))⟩,
    ⟨347, false, ((mkRat (696384623) 1000000000))⟩,
    ⟨358, false, ((mkRat (758866455117) 1000000000000))⟩,
    ⟨378, false, ((mkRat (11450037357) 25000000000))⟩,
    ⟨478, false, ((mkRat (435009782801) 1000000000000))⟩,
    ⟨35, false, ((mkRat (618571) 1000000))⟩,
    ⟨457, false, ((mkRat (586479) 1000000))⟩,
    ⟨57, false, ((mkRat (586479) 1000000))⟩,
    ⟨46, false, ((mkRat (586479) 1000000))⟩,
    ⟨49, false, ((mkRat (586479) 1000000))⟩,
    ⟨15, true, ((mkRat (11801) 125000))⟩,
    ⟨157, true, ((mkRat (5357) 50000))⟩,
    ⟨134, true, ((mkRat (74041) 500000))⟩,
    ⟨147, true, ((mkRat (20953) 200000))⟩,
    ⟨167, true, ((mkRat (127039) 1000000))⟩,
    ⟨135, true, ((mkRat (13743) 125000))⟩,
    ⟨157, true, ((mkRat (82699) 500000))⟩,
    ⟨158, true, ((mkRat (124643) 1000000))⟩,
    ⟨459, true, ((mkRat (20889) 200000))⟩,
    ⟨456, true, ((mkRat (94931) 1000000))⟩,
    ⟨167, true, ((mkRat (16883) 125000))⟩,
    ⟨16, true, ((mkRat (35051) 125000))⟩,
    ⟨16, false, ((mkRat (24123) 31250))⟩,
    ⟨37, false, ((mkRat (180773) 250000))⟩,
    ⟨46, true, ((mkRat (280931) 1000000))⟩,
    ⟨49, true, ((mkRat (58089) 200000))⟩,
    ⟨48, false, ((mkRat (699489) 1000000))⟩,
    ⟨457, true, ((mkRat (58089) 200000))⟩,
    ⟨459, true, ((mkRat (116787) 1000000))⟩,
    ⟨357, false, ((mkRat (322579) 500000))⟩,
    ⟨459, false, ((mkRat (69967) 200000))⟩,
    ⟨16, false, ((mkRat (650261) 1000000))⟩,
    ⟨149, true, ((mkRat (399) 4000))⟩,
    ⟨47, true, ((mkRat (411711) 500000))⟩,
    ⟨569, false, ((mkRat (93) 625))⟩,
    ⟨49, true, ((mkRat (302787) 1000000))⟩,
    ⟨134, true, ((mkRat (157759) 1000000))⟩,
    ⟨147, true, ((mkRat (60921) 500000))⟩,
    ⟨367, true, ((mkRat (93) 800))⟩,
    ⟨36, true, ((mkRat (193249) 1000000))⟩,
    ⟨456, true, ((mkRat (48279) 500000))⟩,
    ⟨39, true, ((mkRat (379249) 1000000))⟩,
    ⟨345, true, ((mkRat (141279) 500000))⟩,
    ⟨357, true, ((mkRat (1209) 4000))⟩,
    ⟨459, true, ((mkRat (123969) 1000000))⟩,
    ⟨46, true, ((mkRat (76523) 250000))⟩,
    ⟨149, true, ((mkRat (12617) 125000))⟩,
    ⟨49, true, ((mkRat (309969) 1000000))⟩,
    ⟨457, true, ((mkRat (309969) 1000000))⟩,
    ⟨134, true, ((mkRat (7973) 50000))⟩,
    ⟨379, true, ((mkRat (5219) 50000))⟩,
    ⟨347, true, ((mkRat (14519) 50000))⟩,
    ⟨459, true, ((mkRat (25033) 200000))⟩,
    ⟨345, false, ((mkRat (28897) 50000))⟩,
    ⟨368, true, ((mkRat (156571) 1000000))⟩,
    ⟨149, true, ((mkRat (12643) 125000))⟩,
    ⟨49, true, ((mkRat (62233) 200000))⟩,
    ⟨134, true, ((mkRat (79879) 500000))⟩,
    ⟨459, true, ((mkRat (62683) 500000))⟩,
    ⟨149, true, ((mkRat (101181) 1000000))⟩,
    ⟨49, true, ((mkRat (155683) 500000))⟩,
    ⟨134, true, ((mkRat (159811) 1000000))⟩,
    ⟨459, true, ((mkRat (627) 5000))⟩,
    ⟨149, true, ((mkRat (101187) 1000000))⟩,
    ⟨49, true, ((mkRat (1557) 5000))⟩,
    ⟨459, true, ((mkRat (62703) 500000))⟩,
    ⟨457, true, ((mkRat (155703) 500000))⟩,
    ⟨58, false, ((mkRat (16851) 50000))⟩,
    ⟨35, false, ((mkRat (60211) 100000))⟩,
    ⟨458, true, ((mkRat (37709) 250000))⟩,
    ⟨48, true, ((mkRat (84209) 250000))⟩]
theorem bittt_node_rmmppppmmmmmppmStage0Records_eq : bittt_node_rmmppppmmmmmppmStage0Records = bittt_node_rmmppppmmmmmppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmmppmStage0Area0_checked :
    bittt_node_rmmppppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 bittt_node_rmmppppmmmmmppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Area1_checked :
    bittt_node_rmmppppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 bittt_node_rmmppppmmmmmppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Area2_checked :
    bittt_node_rmmppppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 bittt_node_rmmppppmmmmmppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Area3_checked :
    bittt_node_rmmppppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 bittt_node_rmmppppmmmmmppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Area4_checked :
    bittt_node_rmmppppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 bittt_node_rmmppppmmmmmppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Area5_checked :
    bittt_node_rmmppppmmmmmppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 bittt_node_rmmppppmmmmmppmStage0Records (60,6) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Area_checked :
    bittt_node_rmmppppmmmmmppmStage0.area.check .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmmppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 6)] bittt_node_rmmppppmmmmmppmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmmppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmppmStage0Area0_checked, bittt_node_rmmppppmmmmmppmStage0Area1_checked, bittt_node_rmmppppmmmmmppmStage0Area2_checked, bittt_node_rmmppppmmmmmppmStage0Area3_checked, bittt_node_rmmppppmmmmmppmStage0Area4_checked, bittt_node_rmmppppmmmmmppmStage0Area5_checked]

theorem bittt_node_rmmppppmmmmmppmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmmppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 bittt_node_rmmppppmmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmmppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 bittt_node_rmmppppmmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmmppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 bittt_node_rmmppppmmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmmppmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 bittt_node_rmmppppmmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Factors4_checked :
    (listSlice bittt_node_rmmppppmmmmmppmStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 bittt_node_rmmppppmmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Factors_checked : bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 bittt_node_rmmppppmmmmmppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmppmStage0Factors0_checked, bittt_node_rmmppppmmmmmppmStage0Factors1_checked, bittt_node_rmmppppmmmmmppmStage0Factors2_checked, bittt_node_rmmppppmmmmmppmStage0Factors3_checked, bittt_node_rmmppppmmmmmppmStage0Factors4_checked]

def bittt_node_rmmppppmmmmmppmStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmmppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmmppmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (32617) 100000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (79101) 200000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (334401) 1000000), (mkRat (350617) 500000)), ((mkRat (64099) 200000), (mkRat (847349) 1000000)), ((mkRat (9927) 40000), (mkRat (329793) 500000)), ((mkRat (437069) 500000), 1), ((mkRat (446463) 1000000), (mkRat (379201) 500000)), ((mkRat (10087) 25000), (mkRat (171347) 250000)), ((mkRat (437069) 500000), 1), ((mkRat (176771) 500000), (mkRat (423561) 500000)), ((mkRat (467831) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0CutData1 = some bittt_node_rmmppppmmmmmppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmmppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmmppmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (53923) 62500)), ((mkRat (189327) 500000), (mkRat (110129) 125000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (93727) 250000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (334401) 1000000), (mkRat (350617) 500000)), ((mkRat (64099) 200000), (mkRat (847349) 1000000)), ((mkRat (9927) 40000), (mkRat (329793) 500000)), ((mkRat (437069) 500000), 1), ((mkRat (446463) 1000000), (mkRat (379201) 500000)), ((mkRat (41813) 100000), (mkRat (171347) 250000)), ((mkRat (437069) 500000), 1), ((mkRat (176771) 500000), (mkRat (423561) 500000)), ((mkRat (467831) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmppmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0CutBox1 bittt_node_rmmppppmmmmmppmStage0CutData2 = some bittt_node_rmmppppmmmmmppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmmppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmmppmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (53923) 62500)), ((mkRat (189327) 500000), (mkRat (110129) 125000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (93727) 250000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (334401) 1000000), (mkRat (158921) 250000)), ((mkRat (325009) 1000000), (mkRat (411531) 500000)), ((mkRat (9927) 40000), (mkRat (329793) 500000)), ((mkRat (437069) 500000), 1), ((mkRat (446463) 1000000), (mkRat (379201) 500000)), ((mkRat (41813) 100000), (mkRat (171347) 250000)), ((mkRat (437069) 500000), 1), ((mkRat (176771) 500000), (mkRat (841129) 1000000)), ((mkRat (467831) 1000000), (mkRat (843009) 1000000))]
theorem bittt_node_rmmppppmmmmmppmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0CutBox2 bittt_node_rmmppppmmmmmppmStage0CutData3 = some bittt_node_rmmppppmmmmmppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmmppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmmppmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (53923) 62500)), ((mkRat (189327) 500000), (mkRat (110129) 125000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (93727) 250000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (334401) 1000000), (mkRat (158921) 250000)), ((mkRat (329773) 1000000), (mkRat (411531) 500000)), ((mkRat (254639) 1000000), (mkRat (156859) 250000)), ((mkRat (437069) 500000), 1), ((mkRat (446463) 1000000), (mkRat (379201) 500000)), ((mkRat (41813) 100000), (mkRat (171347) 250000)), ((mkRat (437069) 500000), 1), ((mkRat (354951) 1000000), (mkRat (50621) 62500)), ((mkRat (467831) 1000000), (mkRat (843009) 1000000))]
theorem bittt_node_rmmppppmmmmmppmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0CutBox3 bittt_node_rmmppppmmmmmppmStage0CutData4 = some bittt_node_rmmppppmmmmmppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmmppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmmppmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (53923) 62500)), ((mkRat (189327) 500000), (mkRat (110129) 125000)), ((mkRat (50697) 500000), (mkRat (427) 3125)), ((mkRat (93) 1000), (mkRat (93727) 250000)), ((mkRat (124099) 1000000), (mkRat (29223) 200000)), ((mkRat (334401) 1000000), (mkRat (198641) 500000)), ((mkRat (329773) 1000000), (mkRat (82171) 100000)), ((mkRat (254639) 1000000), (mkRat (156859) 250000)), ((mkRat (437069) 500000), 1), ((mkRat (446463) 1000000), (mkRat (379201) 500000)), ((mkRat (150121) 250000), (mkRat (171347) 250000)), ((mkRat (437069) 500000), 1), ((mkRat (354951) 1000000), (mkRat (50621) 62500)), ((mkRat (467831) 1000000), (mkRat (843009) 1000000))]
theorem bittt_node_rmmppppmmmmmppmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0CutBox4 bittt_node_rmmppppmmmmmppmStage0CutData5 = some bittt_node_rmmppppmmmmmppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmmppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmmppmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (53923) 62500)), ((mkRat (189327) 500000), (mkRat (53923) 62500)), ((mkRat (50697) 500000), (mkRat (427) 3125)), ((mkRat (93) 1000), (mkRat (35741) 100000)), ((mkRat (124099) 1000000), (mkRat (29223) 200000)), ((mkRat (334401) 1000000), (mkRat (198641) 500000)), ((mkRat (329773) 1000000), (mkRat (15513) 20000)), ((mkRat (254639) 1000000), (mkRat (156859) 250000)), ((mkRat (437069) 500000), 1), ((mkRat (446463) 1000000), (mkRat (379201) 500000)), ((mkRat (150121) 250000), (mkRat (171347) 250000)), ((mkRat (488707) 500000), 1), ((mkRat (354951) 1000000), (mkRat (50621) 62500)), ((mkRat (470483) 1000000), (mkRat (843009) 1000000))]
theorem bittt_node_rmmppppmmmmmppmStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0CutBox5 bittt_node_rmmppppmmmmmppmStage0CutData6 = some bittt_node_rmmppppmmmmmppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmmppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmmppmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (53923) 62500)), ((mkRat (189327) 500000), (mkRat (53923) 62500)), ((mkRat (50697) 500000), (mkRat (427) 3125)), ((mkRat (93) 1000), (mkRat (35741) 100000)), ((mkRat (124099) 1000000), (mkRat (29223) 200000)), ((mkRat (334401) 1000000), (mkRat (198641) 500000)), ((mkRat (329773) 1000000), (mkRat (15513) 20000)), ((mkRat (254639) 1000000), (mkRat (543889) 1000000)), ((mkRat (897631) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (30847) 50000)), ((mkRat (150121) 250000), (mkRat (171347) 250000)), ((mkRat (488707) 500000), 1), ((mkRat (354951) 1000000), (mkRat (50621) 62500)), ((mkRat (106509) 200000), (mkRat (843009) 1000000))]
theorem bittt_node_rmmppppmmmmmppmStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0CutBox6 bittt_node_rmmppppmmmmmppmStage0CutData7 = some bittt_node_rmmppppmmmmmppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmmppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmmppmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (53923) 62500)), ((mkRat (34031) 50000), (mkRat (53923) 62500)), ((mkRat (6737) 62500), (mkRat (427) 3125)), ((mkRat (93) 1000), (mkRat (356607) 1000000)), ((mkRat (124099) 1000000), (mkRat (29223) 200000)), ((mkRat (334401) 1000000), (mkRat (198641) 500000)), ((mkRat (329773) 1000000), (mkRat (15513) 20000)), ((mkRat (254639) 1000000), (mkRat (543889) 1000000)), ((mkRat (962093) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (509589) 1000000)), ((mkRat (150121) 250000), (mkRat (171347) 250000)), ((mkRat (488707) 500000), 1), ((mkRat (354951) 1000000), (mkRat (50621) 62500)), ((mkRat (106509) 200000), (mkRat (843009) 1000000))]
theorem bittt_node_rmmppppmmmmmppmStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0CutBox7 bittt_node_rmmppppmmmmmppmStage0CutData8 = some bittt_node_rmmppppmmmmmppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0CutData9 : List Cut := (bittt_node_rmmppppmmmmmppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmmppmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (843203) 1000000)), ((mkRat (34031) 50000), (mkRat (77871) 100000)), ((mkRat (6737) 62500), (mkRat (427) 3125)), ((mkRat (6737) 62500), (mkRat (277297) 1000000)), ((mkRat (124099) 1000000), (mkRat (29223) 200000)), ((mkRat (334401) 1000000), (mkRat (198641) 500000)), ((mkRat (329773) 1000000), (mkRat (15513) 20000)), ((mkRat (254639) 1000000), (mkRat (543889) 1000000)), ((mkRat (962093) 1000000), 1), ((mkRat (90573) 200000), (mkRat (509589) 1000000)), ((mkRat (150121) 250000), (mkRat (171347) 250000)), ((mkRat (488707) 500000), 1), ((mkRat (354951) 1000000), (mkRat (50621) 62500)), ((mkRat (106509) 200000), (mkRat (843009) 1000000))]
theorem bittt_node_rmmppppmmmmmppmStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0CutBox8 bittt_node_rmmppppmmmmmppmStage0CutData9 = some bittt_node_rmmppppmmmmmppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0CutData10 : List Cut := (bittt_node_rmmppppmmmmmppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmmppmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (843203) 1000000)), ((mkRat (34031) 50000), (mkRat (77871) 100000)), ((mkRat (6737) 62500), (mkRat (427) 3125)), ((mkRat (26857) 200000), (mkRat (277297) 1000000)), ((mkRat (124099) 1000000), (mkRat (29223) 200000)), ((mkRat (334401) 1000000), (mkRat (198641) 500000)), ((mkRat (6651) 20000), (mkRat (28427) 40000)), ((mkRat (254639) 1000000), (mkRat (543889) 1000000)), ((mkRat (962093) 1000000), 1), ((mkRat (90573) 200000), (mkRat (509589) 1000000)), ((mkRat (150121) 250000), (mkRat (171347) 250000)), ((mkRat (488707) 500000), 1), ((mkRat (354951) 1000000), (mkRat (370109) 500000)), ((mkRat (106509) 200000), (mkRat (51953) 62500))]
theorem bittt_node_rmmppppmmmmmppmStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0CutBox9 bittt_node_rmmppppmmmmmppmStage0CutData10 = some bittt_node_rmmppppmmmmmppmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0CutData11 : List Cut := (bittt_node_rmmppppmmmmmppmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmmppmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (843203) 1000000)), ((mkRat (34031) 50000), (mkRat (77871) 100000)), ((mkRat (6737) 62500), (mkRat (427) 3125)), ((mkRat (26857) 200000), (mkRat (158837) 1000000)), ((mkRat (124099) 1000000), (mkRat (29223) 200000)), ((mkRat (334401) 1000000), (mkRat (198641) 500000)), ((mkRat (6651) 20000), (mkRat (28427) 40000)), ((mkRat (288821) 1000000), (mkRat (91579) 250000)), ((mkRat (962093) 1000000), 1), ((mkRat (90573) 200000), (mkRat (509589) 1000000)), ((mkRat (150121) 250000), (mkRat (171347) 250000)), ((mkRat (488707) 500000), 1), ((mkRat (402261) 1000000), (mkRat (370109) 500000)), ((mkRat (106509) 200000), (mkRat (786519) 1000000))]
theorem bittt_node_rmmppppmmmmmppmStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0CutBox10 bittt_node_rmmppppmmmmmppmStage0CutData11 = some bittt_node_rmmppppmmmmmppmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0CutData12 : List Cut := (bittt_node_rmmppppmmmmmppmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmmppmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (843203) 1000000)), ((mkRat (34031) 50000), (mkRat (77871) 100000)), ((mkRat (6737) 62500), (mkRat (427) 3125)), ((mkRat (26857) 200000), (mkRat (158837) 1000000)), ((mkRat (27581) 200000), (mkRat (29223) 200000)), ((mkRat (85363) 250000), (mkRat (19777) 50000)), ((mkRat (6651) 20000), (mkRat (603527) 1000000)), ((mkRat (288821) 1000000), (mkRat (91579) 250000)), ((mkRat (962093) 1000000), 1), ((mkRat (90573) 200000), (mkRat (509589) 1000000)), ((mkRat (150121) 250000), (mkRat (171347) 250000)), ((mkRat (488707) 500000), 1), ((mkRat (420793) 1000000), (mkRat (370109) 500000)), ((mkRat (106509) 200000), (mkRat (786519) 1000000))]
theorem bittt_node_rmmppppmmmmmppmStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0CutBox11 bittt_node_rmmppppmmmmmppmStage0CutData12 = some bittt_node_rmmppppmmmmmppmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0CutData13 : List Cut := (bittt_node_rmmppppmmmmmppmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmmmppmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (843203) 1000000)), ((mkRat (34031) 50000), (mkRat (77871) 100000)), ((mkRat (6737) 62500), (mkRat (110817) 1000000)), ((mkRat (26857) 200000), (mkRat (158837) 1000000)), ((mkRat (27581) 200000), (mkRat (139761) 1000000)), ((mkRat (85363) 250000), (mkRat (86679) 250000)), ((mkRat (86219) 250000), (mkRat (603527) 1000000)), ((mkRat (288821) 1000000), (mkRat (91579) 250000)), ((mkRat (962093) 1000000), 1), ((mkRat (90573) 200000), (mkRat (509589) 1000000)), ((mkRat (150121) 250000), (mkRat (171347) 250000)), ((mkRat (488707) 500000), 1), ((mkRat (420793) 1000000), (mkRat (44463) 62500)), ((mkRat (106509) 200000), (mkRat (786519) 1000000))]
theorem bittt_node_rmmppppmmmmmppmStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0CutBox12 bittt_node_rmmppppmmmmmppmStage0CutData13 = some bittt_node_rmmppppmmmmmppmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0CutData14 : List Cut := (bittt_node_rmmppppmmmmmppmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmmmmmppmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (843203) 1000000)), ((mkRat (34031) 50000), (mkRat (77871) 100000)), ((mkRat (6737) 62500), (mkRat (110817) 1000000)), ((mkRat (26857) 200000), (mkRat (158837) 1000000)), ((mkRat (27581) 200000), (mkRat (139761) 1000000)), ((mkRat (85363) 250000), (mkRat (86679) 250000)), ((mkRat (45451) 125000), (mkRat (603527) 1000000)), ((mkRat (288821) 1000000), (mkRat (91579) 250000)), ((mkRat (962093) 1000000), 1), ((mkRat (90573) 200000), (mkRat (509589) 1000000)), ((mkRat (678301) 1000000), (mkRat (171347) 250000)), ((mkRat (998079) 1000000), 1), ((mkRat (21699) 50000), (mkRat (344053) 500000)), ((mkRat (106509) 200000), (mkRat (786519) 1000000))]
theorem bittt_node_rmmppppmmmmmppmStage0Cut14_checked : fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0CutBox13 bittt_node_rmmppppmmmmmppmStage0CutData14 = some bittt_node_rmmppppmmmmmppmStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmmmmmppmStage0CutData15 : List Cut := (bittt_node_rmmppppmmmmmppmStage0.coordinate.updates.drop 70).take 1
def bittt_node_rmmppppmmmmmppmStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (843203) 1000000)), ((mkRat (34031) 50000), (mkRat (77871) 100000)), ((mkRat (6737) 62500), (mkRat (110817) 1000000)), ((mkRat (26857) 200000), (mkRat (158837) 1000000)), ((mkRat (27581) 200000), (mkRat (139761) 1000000)), ((mkRat (85363) 250000), (mkRat (86679) 250000)), ((mkRat (45451) 125000), (mkRat (603527) 1000000)), ((mkRat (288821) 1000000), (mkRat (91579) 250000)), ((mkRat (962093) 1000000), 1), ((mkRat (90573) 200000), (mkRat (509589) 1000000)), ((mkRat (678301) 1000000), (mkRat (171347) 250000)), ((mkRat (998079) 1000000), 1), ((mkRat (21699) 50000), (mkRat (344053) 500000)), ((mkRat (574259) 1000000), (mkRat (786519) 1000000))]
theorem bittt_node_rmmppppmmmmmppmStage0Cut15_checked : fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0CutBox14 bittt_node_rmmppppmmmmmppmStage0CutData15 = some bittt_node_rmmppppmmmmmppmStage0CutBox15 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0.coordinate.updates = some bittt_node_rmmppppmmmmmppmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmmppmStage0CutData1 ++ (bittt_node_rmmppppmmmmmppmStage0CutData2 ++ (bittt_node_rmmppppmmmmmppmStage0CutData3 ++ (bittt_node_rmmppppmmmmmppmStage0CutData4 ++ (bittt_node_rmmppppmmmmmppmStage0CutData5 ++ (bittt_node_rmmppppmmmmmppmStage0CutData6 ++ (bittt_node_rmmppppmmmmmppmStage0CutData7 ++ (bittt_node_rmmppppmmmmmppmStage0CutData8 ++ (bittt_node_rmmppppmmmmmppmStage0CutData9 ++ (bittt_node_rmmppppmmmmmppmStage0CutData10 ++ (bittt_node_rmmppppmmmmmppmStage0CutData11 ++ (bittt_node_rmmppppmmmmmppmStage0CutData12 ++ (bittt_node_rmmppppmmmmmppmStage0CutData13 ++ (bittt_node_rmmppppmmmmmppmStage0CutData14 ++ (bittt_node_rmmppppmmmmmppmStage0CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmmppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmmppmStage0CutBox15 = bittt_node_rmmppppmmmmmppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0Input updates = some bittt_node_rmmppppmmmmmppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmmppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppmStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmppmStage0Cut14_checked (bittt_node_rmmppppmmmmmppmStage0Cut15_checked))))))))))))))))

theorem bittt_node_rmmppppmmmmmppmStage0Coordinate_checked :
    bittt_node_rmmppppmmmmmppmStage0.coordinate.check .bittt bittt_node_rmmppppmmmmmppmStage0Input bittt_node_rmmppppmmmmmppmStage0Facts5 bittt_node_rmmppppmmmmmppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmmppmStage0Factors_checked bittt_node_rmmppppmmmmmppmStage0Cuts_checked

theorem bittt_node_rmmppppmmmmmppmStage0_checked : bittt_node_rmmppppmmmmmppmStage0.check .bittt bittt_node_rmmppppmmmmmppmStage0Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmmppmStage0Signs_checked bittt_node_rmmppppmmmmmppmStage0Area_checked (bittt_node_rmmppppmmmmmppmStage0Records_eq ▸ bittt_node_rmmppppmmmmmppmStage0Coordinate_checked)

theorem bittt_node_rmmppppmmmmmppmEnd_checked : bittt_node_rmmppppmmmmmppmEnd.check .bittt [((mkRat (347) 500), 1), ((mkRat (32617) 100000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (79101) 200000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (334401) 1000000), (mkRat (350617) 500000)), ((mkRat (64099) 200000), (mkRat (847349) 1000000)), ((mkRat (9927) 40000), (mkRat (329793) 500000)), ((mkRat (864943) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176771) 500000), (mkRat (423561) 500000)), ((mkRat (467831) 1000000), (mkRat (881667) 1000000))] (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rmmppppmmmmmppmStage0_checked
  decide +kernel

def bittt_node_rmmppppmmmmmppm : Branch :=
  .coordinateEnd bittt_node_rmmppppmmmmmppmEnd

theorem bittt_node_rmmppppmmmmmppm_checked : bittt_node_rmmppppmmmmmppm.check .bittt [((mkRat (347) 500), 1), ((mkRat (32617) 100000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (79101) 200000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (334401) 1000000), (mkRat (350617) 500000)), ((mkRat (64099) 200000), (mkRat (847349) 1000000)), ((mkRat (9927) 40000), (mkRat (329793) 500000)), ((mkRat (864943) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176771) 500000), (mkRat (423561) 500000)), ((mkRat (467831) 1000000), (mkRat (881667) 1000000))] (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  change bittt_node_rmmppppmmmmmppmEnd.check .bittt [((mkRat (347) 500), 1), ((mkRat (32617) 100000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (79101) 200000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (334401) 1000000), (mkRat (350617) 500000)), ((mkRat (64099) 200000), (mkRat (847349) 1000000)), ((mkRat (9927) 40000), (mkRat (329793) 500000)), ((mkRat (864943) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176771) 500000), (mkRat (423561) 500000)), ((mkRat (467831) 1000000), (mkRat (881667) 1000000))] (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true
  rw [bittt_node_rmmppppmmmmmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
