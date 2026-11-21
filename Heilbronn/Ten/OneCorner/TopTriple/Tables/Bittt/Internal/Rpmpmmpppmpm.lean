module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpppmpm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmpmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-6998850643) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-929224241) 125000000000)),
    .box (0, 4, 5) false ((mkRat (-17951834053) 125000000000)),
    .box (0, 4, 6) false ((mkRat (28683041) 312500000)),
    .box (0, 4, 9) false ((mkRat (-15663711441) 125000000000)),
    .box (1, 2, 9) true ((mkRat (43491363003) 500000000000)),
    .box (1, 5, 7) true ((mkRat (36054735821) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-75237858873) 500000000000)),
    .box (1, 6, 8) true ((mkRat (1848086991) 20000000000)),
    .box (1, 8, 9) false ((mkRat (26009219513) 500000000000)),
    .box (2, 5, 7) false ((mkRat (22295179) 500000000)),
    .box (3, 4, 5) true ((mkRat (5285940213) 100000000000)),
    .box (3, 5, 8) false ((mkRat (-119322849) 4000000000)),
    .box (4, 5, 7) true ((mkRat (2201979663) 31250000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 2, false⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (165155929377) 250000000000)),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), false),
    .mesh (0, 3, 8, 9, 5, 6) false],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (347) 500))),
    (.cost (0, 2, 8) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (13165137591) 15625000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (152757199297) 1000000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (913473) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (45305520381) 125000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (913473) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989699982879) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (814455681693) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (956082563541) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (165155929377) 250000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [38, 19, 5], ⟨areaIndex (0, 4, 5), false, ((mkRat (6177) 10000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [40, 21, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (584083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [1, 9, 3, 5, 40], ⟨areaIndex (0, 2, 5), true, ((mkRat (18929) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [16, 6, 23, 1, 39], ⟨areaIndex (2, 3, 8), true, ((mkRat (20919) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [12, 5, 14, 1, 13, 4, 35], ⟨areaIndex (2, 4, 5), true, ((mkRat (110801) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 8), [1, 32, 45, 8, 6, 18, 37], ⟨areaIndex (3, 5, 6), true, ((mkRat (51953) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 4 5), [2, 32, 46, 11, 44, 28, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (135419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [48, 37, 11], ⟨areaIndex (0, 2, 6), false, ((mkRat (342527) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [47, 5, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (144953) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [49, 18, 8, 44, 7, 17, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (473) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [40, 21, 11, 50, 36, 37], ⟨areaIndex (0, 2, 6), false, ((mkRat (148327) 250000))⟩⟩,
    ⟨.relation (.mesh (0, 3, 8, 9, 5, 6) false 1), [5], ⟨areaIndex (0, 3, 8), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.mesh (0, 3, 8, 9, 5, 6) false 3), [], ⟨areaIndex (5, 6, 9), false, ((mkRat (93) 625))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [51, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (1217) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 8, 9⟩), [26, 34, 29, 32, 54], ⟨areaIndex (4, 6, 8), true, ((mkRat (93) 800))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [26, 56, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (1209) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [52, 18, 8, 44, 55, 17, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (126113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [41, 32, 56, 26, 4, 5, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (301347) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [58, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (312113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [52, 18, 8, 44, 60, 17, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (25469) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [61, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (62669) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [52, 18, 8, 44, 62, 17, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (63769) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [63, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (156769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [52, 18, 8, 44, 64, 17, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (7973) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [65, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (9799) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [52, 18, 8, 44, 66, 17, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (127573) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [67, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (313573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [52, 18, 8, 44, 68, 17, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (63787) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [69, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (156787) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 53 (0, 3, 8) true, [((mkRat (-411711) 500000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 20 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 30 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 15 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 13 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 57 (4, 5, 8) true, [((mkRat (-1209) 4000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 56 (4, 6, 8) true, [((mkRat (-93) 800), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 24 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 26 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 5 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 59 (0, 3, 6) true, [((mkRat (-301347) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 43 (0, 3, 6) true, [((mkRat (584083) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 70 (0, 3, 9) true, [((mkRat (-156787) 500000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 21 (3, 6, 8) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 9 (0, 5, 8) true, [((mkRat (-279) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 27 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [9] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.mesh (0, 3, 8, 9, 5, 6) false 1), [((mkRat (-365211) 500000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [5]), (1, [11])]⟩,
    ⟨.endpoint 25 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 33 (5, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [4, 13]), (1, [5, 10]), (-1, [5, 12]), (-1, [10, 13]), (1, [11, 12])]⟩],
    [⟨0, 2, true, ((mkRat (101809) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (867477) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (101809) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (412433) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (877029) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (14256) 15625))⟩,
    ⟨6, 5, false, ((mkRat (119271) 250000))⟩,
    ⟨7, 10, true, ((mkRat (447967) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (423143) 500000))⟩,
    ⟨9, 12, false, ((mkRat (176007) 200000))⟩,
    ⟨10, 13, false, ((mkRat (847201) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (9967) 40000))⟩,
    ⟨12, 5, true, ((mkRat (7937) 62500))⟩,
    ⟨13, 7, true, ((mkRat (65343) 200000))⟩,
    ⟨14, 7, false, ((mkRat (844401) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (45071) 125000))⟩,
    ⟨16, 6, false, ((mkRat (8173) 12500))⟩,
    ⟨17, 4, true, ((mkRat (20993) 62500))⟩,
    ⟨18, 12, true, ((mkRat (462363) 1000000))⟩,
    ⟨19, 1, false, ((mkRat (14256) 15625))⟩,
    ⟨20, 2, false, ((mkRat (396561) 1000000))⟩,
    ⟨20, 3, false, ((mkRat (396561) 1000000))⟩,
    ⟨21, 10, false, ((mkRat (856963) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (676193) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (124257) 200000))⟩,
    ⟨24, 5, false, ((mkRat (90021) 250000))⟩,
    ⟨0, 2, true, ((mkRat (10193) 100000))⟩,
    ⟨1, 2, false, ((mkRat (394177) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (869083) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (10193) 100000))⟩,
    ⟨3, 9, true, ((mkRat (103149) 250000))⟩,
    ⟨4, 9, false, ((mkRat (876827) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (910767) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (224073) 500000))⟩,
    ⟨9, 12, false, ((mkRat (175997) 200000))⟩,
    ⟨10, 13, false, ((mkRat (847011) 1000000))⟩,
    ⟨25, 12, false, ((mkRat (175421) 200000))⟩,
    ⟨11, 6, true, ((mkRat (250157) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (127237) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (65369) 200000))⟩,
    ⟨14, 7, false, ((mkRat (210453) 250000))⟩,
    ⟨15, 13, true, ((mkRat (180351) 500000))⟩,
    ⟨16, 6, false, ((mkRat (81689) 125000))⟩,
    ⟨17, 4, true, ((mkRat (16801) 50000))⟩,
    ⟨18, 12, true, ((mkRat (231319) 500000))⟩,
    ⟨26, 12, true, ((mkRat (472571) 1000000))⟩,
    ⟨19, 1, false, ((mkRat (910767) 1000000))⟩,
    ⟨20, 3, false, ((mkRat (1239) 3125))⟩,
    ⟨21, 10, false, ((mkRat (855011) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (674493) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (38861) 62500))⟩,
    ⟨24, 5, false, ((mkRat (358799) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (102111) 1000000))⟩,
    ⟨1, 2, false, ((mkRat (394019) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (434591) 500000))⟩,
    ⟨2, 3, true, ((mkRat (102111) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (412839) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (438239) 500000))⟩,
    ⟨5, 0, false, ((mkRat (455147) 500000))⟩,
    ⟨7, 10, true, ((mkRat (56053) 125000))⟩,
    ⟨10, 13, false, ((mkRat (42273) 50000))⟩,
    ⟨25, 12, false, ((mkRat (109607) 125000))⟩,
    ⟨11, 6, true, ((mkRat (50213) 200000))⟩,
    ⟨12, 5, true, ((mkRat (127311) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (326983) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (42079) 50000))⟩,
    ⟨15, 13, true, ((mkRat (90457) 250000))⟩,
    ⟨16, 6, false, ((mkRat (4081) 6250))⟩,
    ⟨17, 4, true, ((mkRat (336089) 1000000))⟩,
    ⟨26, 12, true, ((mkRat (472843) 1000000))⟩,
    ⟨19, 1, false, ((mkRat (455147) 500000))⟩,
    ⟨20, 3, false, ((mkRat (198179) 500000))⟩,
    ⟨21, 10, false, ((mkRat (170903) 200000))⟩,
    ⟨22, 4, false, ((mkRat (134837) 200000))⟩,
    ⟨23, 8, true, ((mkRat (622187) 1000000))⟩,
    ⟨24, 5, false, ((mkRat (358533) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (455147) 500000)), ((mkRat (347) 500), (mkRat (455147) 500000)), ((mkRat (102111) 1000000), (mkRat (394019) 1000000)), ((mkRat (102111) 1000000), (mkRat (198179) 500000)), ((mkRat (336089) 1000000), (mkRat (134837) 200000)), ((mkRat (127311) 1000000), (mkRat (358533) 1000000)), ((mkRat (50213) 200000), (mkRat (4081) 6250)), ((mkRat (326983) 1000000), (mkRat (42079) 50000)), ((mkRat (622187) 1000000), 1), ((mkRat (412839) 1000000), (mkRat (438239) 500000)), ((mkRat (56053) 125000), (mkRat (170903) 200000)), ((mkRat (434591) 500000), 1), ((mkRat (472843) 1000000), (mkRat (109607) 125000)), ((mkRat (90457) 250000), (mkRat (42273) 50000))]⟩⟩

def bittt_node_rpmpmmpppmpmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-435652211) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-2041259467) 125000000000)),
    .box (0, 4, 5) false ((mkRat (-96990788593) 500000000000)),
    .box (0, 4, 6) false ((mkRat (2062549141) 25000000000)),
    .box (0, 4, 9) false ((mkRat (-3443454133) 25000000000)),
    .box (0, 5, 8) true ((mkRat (14249317297) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (34419581581) 500000000000)),
    .box (1, 3, 5) false ((mkRat (12715137093) 200000000000)),
    .box (1, 5, 7) true ((mkRat (-1980455533) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-104654098603) 500000000000)),
    .box (1, 6, 8) true ((mkRat (8212725487) 100000000000)),
    .box (1, 8, 9) false ((mkRat (23295629737) 500000000000)),
    .box (2, 5, 7) false ((mkRat (2195865693) 125000000000)),
    .box (2, 5, 8) false ((mkRat (35412129339) 500000000000)),
    .box (2, 5, 9) false ((mkRat (72122460861) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-62307211377) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-108487016793) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (50554957899) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (4566832001) 250000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 2, false⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (164153673589) 250000000000)),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), false),
    .mesh (0, 3, 8, 9, 5, 6) false],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (347) 500))),
    (.cost (0, 2, 8) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (421913708599) 500000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (77603497317) 500000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (455147) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (179336565793) 500000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (455147) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989573343679) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (812945863243) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (119276372117) 125000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (164153673589) 250000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [36, 19, 5], ⟨areaIndex (0, 4, 5), false, ((mkRat (308787) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [38, 21, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (582211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [1, 9, 3, 5, 38], ⟨areaIndex (0, 2, 5), true, ((mkRat (94831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [16, 6, 23, 1, 37], ⟨areaIndex (2, 3, 8), true, ((mkRat (104789) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [12, 5, 14, 1, 13, 4, 33], ⟨areaIndex (2, 4, 5), true, ((mkRat (111567) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 8), [1, 30, 43, 8, 6, 18, 35], ⟨areaIndex (3, 5, 6), true, ((mkRat (3259) 31250))⟩⟩,
    ⟨.relation (.six 6 8 0 2 4 5), [2, 30, 44, 11, 42, 26, 40], ⟨areaIndex (2, 6, 8), true, ((mkRat (13559) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [46, 35, 11], ⟨areaIndex (0, 2, 6), false, ((mkRat (85213) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [45, 5, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (18143) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [47, 18, 8, 42, 7, 17, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (59187) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [38, 21, 11, 48, 34, 35], ⟨areaIndex (0, 2, 6), false, ((mkRat (590373) 1000000))⟩⟩,
    ⟨.relation (.mesh (0, 3, 8, 9, 5, 6) false 1), [5], ⟨areaIndex (0, 3, 8), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.mesh (0, 3, 8, 9, 5, 6) false 3), [], ⟨areaIndex (5, 6, 9), false, ((mkRat (93) 625))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [49, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (152187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 8, 9⟩), [25, 32, 27, 30, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (93) 800))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [25, 54, 30], ⟨areaIndex (4, 5, 8), true, ((mkRat (1209) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [50, 18, 8, 42, 53, 17, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (126297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [39, 30, 54, 25, 4, 5, 51], ⟨areaIndex (0, 3, 6), true, ((mkRat (302797) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [56, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (312297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [50, 18, 8, 42, 58, 17, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (25509) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [59, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (62709) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [50, 18, 8, 42, 60, 17, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (127741) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [61, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (313741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [50, 18, 8, 42, 62, 17, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (31943) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [63, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (78443) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [50, 18, 8, 42, 64, 17, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (127777) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [65, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (313777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [50, 18, 8, 42, 66, 17, 22], ⟨areaIndex (3, 5, 9), true, ((mkRat (63889) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [67, 5, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (156889) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 51 (0, 3, 8) true, [((mkRat (-411711) 500000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 20 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 28 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 15 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 55 (4, 5, 8) true, [((mkRat (-1209) 4000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 29 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 24 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 25 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 5 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 57 (0, 3, 6) true, [((mkRat (-302797) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 41 (0, 3, 6) true, [((mkRat (582211) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 68 (0, 3, 9) true, [((mkRat (-156889) 500000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 5, 8) true, [((mkRat (-279) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 21 (3, 6, 8) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 31 (5, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [4, 13]), (1, [5, 10]), (-1, [5, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [9] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.mesh (0, 3, 8, 9, 5, 6) false 1), [((mkRat (-365211) 500000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [5]), (1, [11])]⟩],
    [⟨0, 2, true, ((mkRat (25541) 250000))⟩,
    ⟨1, 2, false, ((mkRat (15751) 40000))⟩,
    ⟨1, 11, true, ((mkRat (434617) 500000))⟩,
    ⟨2, 3, true, ((mkRat (25541) 250000))⟩,
    ⟨3, 9, true, ((mkRat (412911) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (219097) 250000))⟩,
    ⟨5, 0, false, ((mkRat (910141) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (448507) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (105673) 125000))⟩,
    ⟨8, 12, false, ((mkRat (175131) 200000))⟩,
    ⟨9, 6, true, ((mkRat (50239) 200000))⟩,
    ⟨10, 5, true, ((mkRat (15917) 125000))⟩,
    ⟨11, 7, true, ((mkRat (16423) 50000))⟩,
    ⟨12, 7, false, ((mkRat (839331) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (72417) 200000))⟩,
    ⟨14, 4, true, ((mkRat (336111) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (81573) 125000))⟩,
    ⟨16, 12, true, ((mkRat (118229) 250000))⟩,
    ⟨17, 1, false, ((mkRat (910141) 1000000))⟩,
    ⟨18, 3, false, ((mkRat (198161) 500000))⟩,
    ⟨19, 10, false, ((mkRat (106791) 125000))⟩,
    ⟨20, 4, false, ((mkRat (336999) 500000))⟩,
    ⟨21, 8, true, ((mkRat (622311) 1000000))⟩,
    ⟨22, 5, false, ((mkRat (358371) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (102181) 1000000))⟩,
    ⟨1, 2, false, ((mkRat (196851) 500000))⟩,
    ⟨1, 11, true, ((mkRat (3477) 4000))⟩,
    ⟨2, 3, true, ((mkRat (102181) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (206467) 500000))⟩,
    ⟨4, 9, false, ((mkRat (438177) 500000))⟩,
    ⟨5, 0, false, ((mkRat (910087) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (224267) 500000))⟩,
    ⟨7, 13, false, ((mkRat (845359) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (109421) 125000))⟩,
    ⟨9, 6, true, ((mkRat (12591) 50000))⟩,
    ⟨11, 7, true, ((mkRat (20533) 62500))⟩,
    ⟨12, 7, false, ((mkRat (167827) 200000))⟩,
    ⟨13, 13, true, ((mkRat (362101) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (326261) 500000))⟩,
    ⟨17, 1, false, ((mkRat (910087) 1000000))⟩,
    ⟨18, 3, false, ((mkRat (396311) 1000000))⟩,
    ⟨19, 10, false, ((mkRat (854263) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (673943) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (38897) 62500))⟩,
    ⟨22, 5, false, ((mkRat (179161) 500000))⟩,
    ⟨1, 2, false, ((mkRat (393679) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (109543) 125000))⟩,
    ⟨5, 0, false, ((mkRat (910073) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (875337) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (251873) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (104887) 125000))⟩,
    ⟨15, 6, false, ((mkRat (326253) 500000))⟩,
    ⟨17, 1, false, ((mkRat (910073) 1000000))⟩,
    ⟨19, 10, false, ((mkRat (427123) 500000))⟩,
    ⟨20, 4, false, ((mkRat (84241) 125000))⟩,
    ⟨22, 5, false, ((mkRat (358311) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (393679) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (84241) 125000)), ((mkRat (15917) 125000), (mkRat (358311) 1000000)), ((mkRat (251873) 1000000), (mkRat (326253) 500000)), ((mkRat (20533) 62500), (mkRat (104887) 125000)), ((mkRat (38897) 62500), 1), ((mkRat (206467) 500000), (mkRat (109543) 125000)), ((mkRat (224267) 500000), (mkRat (427123) 500000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (875337) 1000000)), ((mkRat (362101) 1000000), (mkRat (845359) 1000000))]⟩⟩

def bittt_node_rpmpmmpppmpmStage0Input : Box := [((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (101489) 1000000), (mkRat (49597) 125000)), ((mkRat (101489) 1000000), (mkRat (49597) 125000)), ((mkRat (333889) 1000000), (mkRat (10637) 15625)), ((mkRat (31711) 250000), (mkRat (479551) 1000000)), ((mkRat (4919) 20000), (mkRat (656081) 1000000)), ((mkRat (79077) 250000), (mkRat (532) 625)), ((mkRat (620563) 1000000), 1), ((mkRat (206001) 500000), (mkRat (219359) 250000)), ((mkRat (432731) 1000000), (mkRat (429041) 500000)), ((mkRat (866743) 1000000), 1), ((mkRat (115399) 250000), (mkRat (880147) 1000000)), ((mkRat (71331) 200000), (mkRat (847547) 1000000))]

def bittt_node_rpmpmmpppmpmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmpmmpppmpmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmpmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmpmStage0Facts1 : List SFact := bittt_node_rpmpmmpppmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmStage0Facts0
theorem bittt_node_rpmpmmpppmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts0 bittt_node_rpmpmmpppmpmStage0SignData1 = some bittt_node_rpmpmmpppmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmpmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmpmStage0Facts2 : List SFact := bittt_node_rpmpmmpppmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmStage0Facts1
theorem bittt_node_rpmpmmpppmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts1 bittt_node_rpmpmmpppmpmStage0SignData2 = some bittt_node_rpmpmmpppmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmpmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmpmStage0Facts3 : List SFact := bittt_node_rpmpmmpppmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmStage0Facts2
theorem bittt_node_rpmpmmpppmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts2 bittt_node_rpmpmmpppmpmStage0SignData3 = some bittt_node_rpmpmmpppmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmpmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmpmStage0Facts4 : List SFact := bittt_node_rpmpmmpppmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmStage0Facts3
theorem bittt_node_rpmpmmpppmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts3 bittt_node_rpmpmmpppmpmStage0SignData4 = some bittt_node_rpmpmmpppmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmpmStage0.signs.drop 32).take 6
def bittt_node_rpmpmmpppmpmStage0Facts5 : List SFact := bittt_node_rpmpmmpppmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmStage0Facts4
theorem bittt_node_rpmpmmpppmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts4 bittt_node_rpmpmmpppmpmStage0SignData5 = some bittt_node_rpmpmmpppmpmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts0 bittt_node_rpmpmmpppmpmStage0.signs = some bittt_node_rpmpmmpppmpmStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpppmpmStage0SignData1 ++ (bittt_node_rpmpmmpppmpmStage0SignData2 ++ (bittt_node_rpmpmmpppmpmStage0SignData3 ++ (bittt_node_rpmpmmpppmpmStage0SignData4 ++ (bittt_node_rpmpmmpppmpmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts0 steps = some bittt_node_rpmpmmpppmpmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmpmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmpmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmpmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmpmStage0Signs4_checked (bittt_node_rpmpmmpppmpmStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpppmpmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage0.area.seeds (40,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage0Seeds_checked : bittt_node_rpmpmmpppmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmStage0Seeds0_checked, bittt_node_rpmpmmpppmpmStage0Seeds1_checked, bittt_node_rpmpmmpppmpmStage0Seeds2_checked, bittt_node_rpmpmmpppmpmStage0Seeds3_checked, bittt_node_rpmpmmpppmpmStage0Seeds4_checked, bittt_node_rpmpmmpppmpmStage0Seeds5_checked]

def bittt_node_rpmpmmpppmpmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (13165137591) 15625000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (823) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (152757199297) 1000000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (913473) 1000000))⟩,
    ⟨23, false, ((mkRat (45305520381) 125000000000))⟩,
    ⟨28, false, ((mkRat (913473) 1000000))⟩,
    ⟨34, false, ((mkRat (989699982879) 1000000000000))⟩,
    ⟨37, false, ((mkRat (814455681693) 1000000000000))⟩,
    ⟨38, false, ((mkRat (956082563541) 1000000000000))⟩,
    ⟨458, false, ((mkRat (165155929377) 250000000000))⟩,
    ⟨45, false, ((mkRat (6177) 10000))⟩,
    ⟨36, false, ((mkRat (584083) 1000000))⟩,
    ⟨25, true, ((mkRat (18929) 200000))⟩,
    ⟨238, true, ((mkRat (20919) 200000))⟩,
    ⟨245, true, ((mkRat (110801) 1000000))⟩,
    ⟨356, true, ((mkRat (51953) 500000))⟩,
    ⟨268, true, ((mkRat (135419) 1000000))⟩,
    ⟨26, false, ((mkRat (342527) 500000))⟩,
    ⟨36, true, ((mkRat (144953) 500000))⟩,
    ⟨359, true, ((mkRat (473) 4000))⟩,
    ⟨26, false, ((mkRat (148327) 250000))⟩,
    ⟨38, true, ((mkRat (411711) 500000))⟩,
    ⟨569, false, ((mkRat (93) 625))⟩,
    ⟨39, true, ((mkRat (1217) 4000))⟩,
    ⟨468, true, ((mkRat (93) 800))⟩,
    ⟨458, true, ((mkRat (1209) 4000))⟩,
    ⟨359, true, ((mkRat (126113) 1000000))⟩,
    ⟨36, true, ((mkRat (301347) 1000000))⟩,
    ⟨39, true, ((mkRat (312113) 1000000))⟩,
    ⟨359, true, ((mkRat (25469) 200000))⟩,
    ⟨39, true, ((mkRat (62669) 200000))⟩,
    ⟨359, true, ((mkRat (63769) 500000))⟩,
    ⟨39, true, ((mkRat (156769) 500000))⟩,
    ⟨359, true, ((mkRat (7973) 62500))⟩,
    ⟨39, true, ((mkRat (9799) 31250))⟩,
    ⟨359, true, ((mkRat (127573) 1000000))⟩,
    ⟨39, true, ((mkRat (313573) 1000000))⟩,
    ⟨359, true, ((mkRat (63787) 500000))⟩,
    ⟨39, true, ((mkRat (156787) 500000))⟩]
theorem bittt_node_rpmpmmpppmpmStage0Records_eq : bittt_node_rpmpmmpppmpmStage0Records = bittt_node_rpmpmmpppmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmpmStage0Area0_checked :
    bittt_node_rpmpmmpppmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 bittt_node_rpmpmmpppmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage0Area1_checked :
    bittt_node_rpmpmmpppmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 bittt_node_rpmpmmpppmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage0Area2_checked :
    bittt_node_rpmpmmpppmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 bittt_node_rpmpmmpppmpmStage0Records (24,5) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage0Area_checked :
    bittt_node_rpmpmmpppmpmStage0.area.check .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmpmStage0Records [(0, 12), (12, 12), (24, 5)] bittt_node_rpmpmmpppmpmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmStage0Area0_checked, bittt_node_rpmpmmpppmpmStage0Area1_checked, bittt_node_rpmpmmpppmpmStage0Area2_checked]

theorem bittt_node_rpmpmmpppmpmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 bittt_node_rpmpmmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 bittt_node_rpmpmmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 bittt_node_rpmpmmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage0.coordinate.factors (24,3)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 bittt_node_rpmpmmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage0Factors_checked : bittt_node_rpmpmmpppmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 bittt_node_rpmpmmpppmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmStage0Factors0_checked, bittt_node_rpmpmmpppmpmStage0Factors1_checked, bittt_node_rpmpmmpppmpmStage0Factors2_checked, bittt_node_rpmpmmpppmpmStage0Factors3_checked]

def bittt_node_rpmpmmpppmpmStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmpmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (101809) 1000000), (mkRat (49597) 125000)), ((mkRat (101809) 1000000), (mkRat (49597) 125000)), ((mkRat (333889) 1000000), (mkRat (10637) 15625)), ((mkRat (31711) 250000), (mkRat (479551) 1000000)), ((mkRat (4919) 20000), (mkRat (656081) 1000000)), ((mkRat (79077) 250000), (mkRat (532) 625)), ((mkRat (620563) 1000000), 1), ((mkRat (412433) 1000000), (mkRat (877029) 1000000)), ((mkRat (432731) 1000000), (mkRat (429041) 500000)), ((mkRat (867477) 1000000), 1), ((mkRat (115399) 250000), (mkRat (880147) 1000000)), ((mkRat (71331) 200000), (mkRat (847547) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0CutData1 = some bittt_node_rpmpmmpppmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmpmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (14256) 15625)), ((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (101809) 1000000), (mkRat (49597) 125000)), ((mkRat (101809) 1000000), (mkRat (49597) 125000)), ((mkRat (333889) 1000000), (mkRat (10637) 15625)), ((mkRat (31711) 250000), (mkRat (119271) 250000)), ((mkRat (4919) 20000), (mkRat (656081) 1000000)), ((mkRat (79077) 250000), (mkRat (423143) 500000)), ((mkRat (620563) 1000000), 1), ((mkRat (412433) 1000000), (mkRat (877029) 1000000)), ((mkRat (447967) 1000000), (mkRat (429041) 500000)), ((mkRat (867477) 1000000), 1), ((mkRat (115399) 250000), (mkRat (176007) 200000)), ((mkRat (71331) 200000), (mkRat (847547) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0CutBox1 bittt_node_rpmpmmpppmpmStage0CutData2 = some bittt_node_rpmpmmpppmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmpmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (14256) 15625)), ((mkRat (347) 500), (mkRat (913473) 1000000)), ((mkRat (101809) 1000000), (mkRat (49597) 125000)), ((mkRat (101809) 1000000), (mkRat (49597) 125000)), ((mkRat (333889) 1000000), (mkRat (10637) 15625)), ((mkRat (7937) 62500), (mkRat (119271) 250000)), ((mkRat (9967) 40000), (mkRat (656081) 1000000)), ((mkRat (65343) 200000), (mkRat (844401) 1000000)), ((mkRat (620563) 1000000), 1), ((mkRat (412433) 1000000), (mkRat (877029) 1000000)), ((mkRat (447967) 1000000), (mkRat (429041) 500000)), ((mkRat (867477) 1000000), 1), ((mkRat (115399) 250000), (mkRat (176007) 200000)), ((mkRat (71331) 200000), (mkRat (847201) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0CutBox2 bittt_node_rpmpmmpppmpmStage0CutData3 = some bittt_node_rpmpmmpppmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmpmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (14256) 15625)), ((mkRat (347) 500), (mkRat (14256) 15625)), ((mkRat (101809) 1000000), (mkRat (49597) 125000)), ((mkRat (101809) 1000000), (mkRat (49597) 125000)), ((mkRat (20993) 62500), (mkRat (10637) 15625)), ((mkRat (7937) 62500), (mkRat (119271) 250000)), ((mkRat (9967) 40000), (mkRat (8173) 12500)), ((mkRat (65343) 200000), (mkRat (844401) 1000000)), ((mkRat (620563) 1000000), 1), ((mkRat (412433) 1000000), (mkRat (877029) 1000000)), ((mkRat (447967) 1000000), (mkRat (429041) 500000)), ((mkRat (867477) 1000000), 1), ((mkRat (462363) 1000000), (mkRat (176007) 200000)), ((mkRat (45071) 125000), (mkRat (847201) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0CutBox3 bittt_node_rpmpmmpppmpmStage0CutData4 = some bittt_node_rpmpmmpppmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmpmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (14256) 15625)), ((mkRat (347) 500), (mkRat (14256) 15625)), ((mkRat (101809) 1000000), (mkRat (396561) 1000000)), ((mkRat (101809) 1000000), (mkRat (396561) 1000000)), ((mkRat (20993) 62500), (mkRat (676193) 1000000)), ((mkRat (7937) 62500), (mkRat (119271) 250000)), ((mkRat (9967) 40000), (mkRat (8173) 12500)), ((mkRat (65343) 200000), (mkRat (844401) 1000000)), ((mkRat (124257) 200000), 1), ((mkRat (412433) 1000000), (mkRat (877029) 1000000)), ((mkRat (447967) 1000000), (mkRat (856963) 1000000)), ((mkRat (867477) 1000000), 1), ((mkRat (462363) 1000000), (mkRat (176007) 200000)), ((mkRat (45071) 125000), (mkRat (847201) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0CutBox4 bittt_node_rpmpmmpppmpmStage0CutData5 = some bittt_node_rpmpmmpppmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmpmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (14256) 15625)), ((mkRat (347) 500), (mkRat (14256) 15625)), ((mkRat (10193) 100000), (mkRat (394177) 1000000)), ((mkRat (10193) 100000), (mkRat (396561) 1000000)), ((mkRat (20993) 62500), (mkRat (676193) 1000000)), ((mkRat (7937) 62500), (mkRat (90021) 250000)), ((mkRat (9967) 40000), (mkRat (8173) 12500)), ((mkRat (65343) 200000), (mkRat (844401) 1000000)), ((mkRat (124257) 200000), 1), ((mkRat (412433) 1000000), (mkRat (877029) 1000000)), ((mkRat (447967) 1000000), (mkRat (856963) 1000000)), ((mkRat (869083) 1000000), 1), ((mkRat (462363) 1000000), (mkRat (176007) 200000)), ((mkRat (45071) 125000), (mkRat (847201) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0CutBox5 bittt_node_rpmpmmpppmpmStage0CutData6 = some bittt_node_rpmpmmpppmpmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0CutData7 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmpmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (910767) 1000000)), ((mkRat (347) 500), (mkRat (14256) 15625)), ((mkRat (10193) 100000), (mkRat (394177) 1000000)), ((mkRat (10193) 100000), (mkRat (396561) 1000000)), ((mkRat (20993) 62500), (mkRat (676193) 1000000)), ((mkRat (7937) 62500), (mkRat (90021) 250000)), ((mkRat (9967) 40000), (mkRat (8173) 12500)), ((mkRat (65343) 200000), (mkRat (844401) 1000000)), ((mkRat (124257) 200000), 1), ((mkRat (103149) 250000), (mkRat (876827) 1000000)), ((mkRat (224073) 500000), (mkRat (856963) 1000000)), ((mkRat (869083) 1000000), 1), ((mkRat (462363) 1000000), (mkRat (175997) 200000)), ((mkRat (45071) 125000), (mkRat (847201) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0CutBox6 bittt_node_rpmpmmpppmpmStage0CutData7 = some bittt_node_rpmpmmpppmpmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0CutData8 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmpmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (910767) 1000000)), ((mkRat (347) 500), (mkRat (14256) 15625)), ((mkRat (10193) 100000), (mkRat (394177) 1000000)), ((mkRat (10193) 100000), (mkRat (396561) 1000000)), ((mkRat (20993) 62500), (mkRat (676193) 1000000)), ((mkRat (127237) 1000000), (mkRat (90021) 250000)), ((mkRat (250157) 1000000), (mkRat (8173) 12500)), ((mkRat (65369) 200000), (mkRat (844401) 1000000)), ((mkRat (124257) 200000), 1), ((mkRat (103149) 250000), (mkRat (876827) 1000000)), ((mkRat (224073) 500000), (mkRat (856963) 1000000)), ((mkRat (869083) 1000000), 1), ((mkRat (462363) 1000000), (mkRat (175421) 200000)), ((mkRat (45071) 125000), (mkRat (847011) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0CutBox7 bittt_node_rpmpmmpppmpmStage0CutData8 = some bittt_node_rpmpmmpppmpmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0CutData9 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmpmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (910767) 1000000)), ((mkRat (347) 500), (mkRat (14256) 15625)), ((mkRat (10193) 100000), (mkRat (394177) 1000000)), ((mkRat (10193) 100000), (mkRat (396561) 1000000)), ((mkRat (16801) 50000), (mkRat (676193) 1000000)), ((mkRat (127237) 1000000), (mkRat (90021) 250000)), ((mkRat (250157) 1000000), (mkRat (81689) 125000)), ((mkRat (65369) 200000), (mkRat (210453) 250000)), ((mkRat (124257) 200000), 1), ((mkRat (103149) 250000), (mkRat (876827) 1000000)), ((mkRat (224073) 500000), (mkRat (856963) 1000000)), ((mkRat (869083) 1000000), 1), ((mkRat (231319) 500000), (mkRat (175421) 200000)), ((mkRat (180351) 500000), (mkRat (847011) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0CutBox8 bittt_node_rpmpmmpppmpmStage0CutData9 = some bittt_node_rpmpmmpppmpmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0CutData10 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmpmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (910767) 1000000)), ((mkRat (347) 500), (mkRat (910767) 1000000)), ((mkRat (10193) 100000), (mkRat (394177) 1000000)), ((mkRat (10193) 100000), (mkRat (1239) 3125)), ((mkRat (16801) 50000), (mkRat (674493) 1000000)), ((mkRat (127237) 1000000), (mkRat (90021) 250000)), ((mkRat (250157) 1000000), (mkRat (81689) 125000)), ((mkRat (65369) 200000), (mkRat (210453) 250000)), ((mkRat (124257) 200000), 1), ((mkRat (103149) 250000), (mkRat (876827) 1000000)), ((mkRat (224073) 500000), (mkRat (855011) 1000000)), ((mkRat (869083) 1000000), 1), ((mkRat (472571) 1000000), (mkRat (175421) 200000)), ((mkRat (180351) 500000), (mkRat (847011) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0CutBox9 bittt_node_rpmpmmpppmpmStage0CutData10 = some bittt_node_rpmpmmpppmpmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0CutData11 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmpmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (910767) 1000000)), ((mkRat (347) 500), (mkRat (910767) 1000000)), ((mkRat (102111) 1000000), (mkRat (394019) 1000000)), ((mkRat (10193) 100000), (mkRat (1239) 3125)), ((mkRat (16801) 50000), (mkRat (674493) 1000000)), ((mkRat (127237) 1000000), (mkRat (358799) 1000000)), ((mkRat (250157) 1000000), (mkRat (81689) 125000)), ((mkRat (65369) 200000), (mkRat (210453) 250000)), ((mkRat (38861) 62500), 1), ((mkRat (103149) 250000), (mkRat (876827) 1000000)), ((mkRat (224073) 500000), (mkRat (855011) 1000000)), ((mkRat (434591) 500000), 1), ((mkRat (472571) 1000000), (mkRat (175421) 200000)), ((mkRat (180351) 500000), (mkRat (847011) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0CutBox10 bittt_node_rpmpmmpppmpmStage0CutData11 = some bittt_node_rpmpmmpppmpmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0CutData12 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmpmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (455147) 500000)), ((mkRat (347) 500), (mkRat (910767) 1000000)), ((mkRat (102111) 1000000), (mkRat (394019) 1000000)), ((mkRat (102111) 1000000), (mkRat (1239) 3125)), ((mkRat (16801) 50000), (mkRat (674493) 1000000)), ((mkRat (127237) 1000000), (mkRat (358799) 1000000)), ((mkRat (250157) 1000000), (mkRat (81689) 125000)), ((mkRat (65369) 200000), (mkRat (210453) 250000)), ((mkRat (38861) 62500), 1), ((mkRat (412839) 1000000), (mkRat (438239) 500000)), ((mkRat (56053) 125000), (mkRat (855011) 1000000)), ((mkRat (434591) 500000), 1), ((mkRat (472571) 1000000), (mkRat (175421) 200000)), ((mkRat (180351) 500000), (mkRat (847011) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0CutBox11 bittt_node_rpmpmmpppmpmStage0CutData12 = some bittt_node_rpmpmmpppmpmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0CutData13 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmpmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (455147) 500000)), ((mkRat (347) 500), (mkRat (910767) 1000000)), ((mkRat (102111) 1000000), (mkRat (394019) 1000000)), ((mkRat (102111) 1000000), (mkRat (1239) 3125)), ((mkRat (16801) 50000), (mkRat (674493) 1000000)), ((mkRat (127311) 1000000), (mkRat (358799) 1000000)), ((mkRat (50213) 200000), (mkRat (81689) 125000)), ((mkRat (326983) 1000000), (mkRat (210453) 250000)), ((mkRat (38861) 62500), 1), ((mkRat (412839) 1000000), (mkRat (438239) 500000)), ((mkRat (56053) 125000), (mkRat (855011) 1000000)), ((mkRat (434591) 500000), 1), ((mkRat (472571) 1000000), (mkRat (109607) 125000)), ((mkRat (180351) 500000), (mkRat (42273) 50000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0CutBox12 bittt_node_rpmpmmpppmpmStage0CutData13 = some bittt_node_rpmpmmpppmpmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0CutData14 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmpmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (455147) 500000)), ((mkRat (347) 500), (mkRat (910767) 1000000)), ((mkRat (102111) 1000000), (mkRat (394019) 1000000)), ((mkRat (102111) 1000000), (mkRat (1239) 3125)), ((mkRat (336089) 1000000), (mkRat (674493) 1000000)), ((mkRat (127311) 1000000), (mkRat (358799) 1000000)), ((mkRat (50213) 200000), (mkRat (4081) 6250)), ((mkRat (326983) 1000000), (mkRat (42079) 50000)), ((mkRat (38861) 62500), 1), ((mkRat (412839) 1000000), (mkRat (438239) 500000)), ((mkRat (56053) 125000), (mkRat (855011) 1000000)), ((mkRat (434591) 500000), 1), ((mkRat (472843) 1000000), (mkRat (109607) 125000)), ((mkRat (90457) 250000), (mkRat (42273) 50000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0CutBox13 bittt_node_rpmpmmpppmpmStage0CutData14 = some bittt_node_rpmpmmpppmpmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0CutData15 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpppmpmStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (455147) 500000)), ((mkRat (347) 500), (mkRat (455147) 500000)), ((mkRat (102111) 1000000), (mkRat (394019) 1000000)), ((mkRat (102111) 1000000), (mkRat (198179) 500000)), ((mkRat (336089) 1000000), (mkRat (134837) 200000)), ((mkRat (127311) 1000000), (mkRat (358799) 1000000)), ((mkRat (50213) 200000), (mkRat (4081) 6250)), ((mkRat (326983) 1000000), (mkRat (42079) 50000)), ((mkRat (622187) 1000000), 1), ((mkRat (412839) 1000000), (mkRat (438239) 500000)), ((mkRat (56053) 125000), (mkRat (170903) 200000)), ((mkRat (434591) 500000), 1), ((mkRat (472843) 1000000), (mkRat (109607) 125000)), ((mkRat (90457) 250000), (mkRat (42273) 50000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0CutBox14 bittt_node_rpmpmmpppmpmStage0CutData15 = some bittt_node_rpmpmmpppmpmStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage0CutData16 : List Cut := (bittt_node_rpmpmmpppmpmStage0.coordinate.updates.drop 75).take 1
def bittt_node_rpmpmmpppmpmStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (455147) 500000)), ((mkRat (347) 500), (mkRat (455147) 500000)), ((mkRat (102111) 1000000), (mkRat (394019) 1000000)), ((mkRat (102111) 1000000), (mkRat (198179) 500000)), ((mkRat (336089) 1000000), (mkRat (134837) 200000)), ((mkRat (127311) 1000000), (mkRat (358533) 1000000)), ((mkRat (50213) 200000), (mkRat (4081) 6250)), ((mkRat (326983) 1000000), (mkRat (42079) 50000)), ((mkRat (622187) 1000000), 1), ((mkRat (412839) 1000000), (mkRat (438239) 500000)), ((mkRat (56053) 125000), (mkRat (170903) 200000)), ((mkRat (434591) 500000), 1), ((mkRat (472843) 1000000), (mkRat (109607) 125000)), ((mkRat (90457) 250000), (mkRat (42273) 50000))]
theorem bittt_node_rpmpmmpppmpmStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0CutBox15 bittt_node_rpmpmmpppmpmStage0CutData16 = some bittt_node_rpmpmmpppmpmStage0CutBox16 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0.coordinate.updates = some bittt_node_rpmpmmpppmpmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmpmStage0CutData1 ++ (bittt_node_rpmpmmpppmpmStage0CutData2 ++ (bittt_node_rpmpmmpppmpmStage0CutData3 ++ (bittt_node_rpmpmmpppmpmStage0CutData4 ++ (bittt_node_rpmpmmpppmpmStage0CutData5 ++ (bittt_node_rpmpmmpppmpmStage0CutData6 ++ (bittt_node_rpmpmmpppmpmStage0CutData7 ++ (bittt_node_rpmpmmpppmpmStage0CutData8 ++ (bittt_node_rpmpmmpppmpmStage0CutData9 ++ (bittt_node_rpmpmmpppmpmStage0CutData10 ++ (bittt_node_rpmpmmpppmpmStage0CutData11 ++ (bittt_node_rpmpmmpppmpmStage0CutData12 ++ (bittt_node_rpmpmmpppmpmStage0CutData13 ++ (bittt_node_rpmpmmpppmpmStage0CutData14 ++ (bittt_node_rpmpmmpppmpmStage0CutData15 ++ (bittt_node_rpmpmmpppmpmStage0CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmpmStage0CutBox16 = bittt_node_rpmpmmpppmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0Input updates = some bittt_node_rpmpmmpppmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage0Cut15_checked (bittt_node_rpmpmmpppmpmStage0Cut16_checked)))))))))))))))))

theorem bittt_node_rpmpmmpppmpmStage0Coordinate_checked :
    bittt_node_rpmpmmpppmpmStage0.coordinate.check .bittt bittt_node_rpmpmmpppmpmStage0Input bittt_node_rpmpmmpppmpmStage0Facts5 bittt_node_rpmpmmpppmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmpmStage0Factors_checked bittt_node_rpmpmmpppmpmStage0Cuts_checked

theorem bittt_node_rpmpmmpppmpmStage0_checked : bittt_node_rpmpmmpppmpmStage0.check .bittt bittt_node_rpmpmmpppmpmStage0Input (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmpmStage0Signs_checked bittt_node_rpmpmmpppmpmStage0Area_checked (bittt_node_rpmpmmpppmpmStage0Records_eq ▸ bittt_node_rpmpmmpppmpmStage0Coordinate_checked)

def bittt_node_rpmpmmpppmpmStage1Input : Box := [((mkRat (347) 500), (mkRat (455147) 500000)), ((mkRat (347) 500), (mkRat (455147) 500000)), ((mkRat (102111) 1000000), (mkRat (394019) 1000000)), ((mkRat (102111) 1000000), (mkRat (198179) 500000)), ((mkRat (336089) 1000000), (mkRat (134837) 200000)), ((mkRat (127311) 1000000), (mkRat (358533) 1000000)), ((mkRat (50213) 200000), (mkRat (4081) 6250)), ((mkRat (326983) 1000000), (mkRat (42079) 50000)), ((mkRat (622187) 1000000), 1), ((mkRat (412839) 1000000), (mkRat (438239) 500000)), ((mkRat (56053) 125000), (mkRat (170903) 200000)), ((mkRat (434591) 500000), 1), ((mkRat (472843) 1000000), (mkRat (109607) 125000)), ((mkRat (90457) 250000), (mkRat (42273) 50000))]

def bittt_node_rpmpmmpppmpmStage1Facts0 : List SFact := (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmpmmpppmpmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmpmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmpmStage1Facts1 : List SFact := bittt_node_rpmpmmpppmpmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmStage1Facts0
theorem bittt_node_rpmpmmpppmpmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts0 bittt_node_rpmpmmpppmpmStage1SignData1 = some bittt_node_rpmpmmpppmpmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmpmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmpmStage1Facts2 : List SFact := bittt_node_rpmpmmpppmpmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmStage1Facts1
theorem bittt_node_rpmpmmpppmpmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts1 bittt_node_rpmpmmpppmpmStage1SignData2 = some bittt_node_rpmpmmpppmpmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmpmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmpmStage1Facts3 : List SFact := bittt_node_rpmpmmpppmpmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmStage1Facts2
theorem bittt_node_rpmpmmpppmpmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts2 bittt_node_rpmpmmpppmpmStage1SignData3 = some bittt_node_rpmpmmpppmpmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmpmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmpmStage1Facts4 : List SFact := bittt_node_rpmpmmpppmpmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmStage1Facts3
theorem bittt_node_rpmpmmpppmpmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts3 bittt_node_rpmpmmpppmpmStage1SignData4 = some bittt_node_rpmpmmpppmpmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmpmStage1.signs.drop 32).take 6
def bittt_node_rpmpmmpppmpmStage1Facts5 : List SFact := bittt_node_rpmpmmpppmpmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmStage1Facts4
theorem bittt_node_rpmpmmpppmpmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts4 bittt_node_rpmpmmpppmpmStage1SignData5 = some bittt_node_rpmpmmpppmpmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts0 bittt_node_rpmpmmpppmpmStage1.signs = some bittt_node_rpmpmmpppmpmStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpppmpmStage1SignData1 ++ (bittt_node_rpmpmmpppmpmStage1SignData2 ++ (bittt_node_rpmpmmpppmpmStage1SignData3 ++ (bittt_node_rpmpmmpppmpmStage1SignData4 ++ (bittt_node_rpmpmmpppmpmStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmpmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts0 steps = some bittt_node_rpmpmmpppmpmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmpmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmpmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmpmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmpmStage1Signs4_checked (bittt_node_rpmpmmpppmpmStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpppmpmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage1Seeds_checked : bittt_node_rpmpmmpppmpmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmStage1Seeds0_checked, bittt_node_rpmpmmpppmpmStage1Seeds1_checked, bittt_node_rpmpmmpppmpmStage1Seeds2_checked, bittt_node_rpmpmmpppmpmStage1Seeds3_checked, bittt_node_rpmpmmpppmpmStage1Seeds4_checked]

def bittt_node_rpmpmmpppmpmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (421913708599) 500000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (823) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (77603497317) 500000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (455147) 500000))⟩,
    ⟨23, false, ((mkRat (179336565793) 500000000000))⟩,
    ⟨28, false, ((mkRat (455147) 500000))⟩,
    ⟨34, false, ((mkRat (989573343679) 1000000000000))⟩,
    ⟨37, false, ((mkRat (812945863243) 1000000000000))⟩,
    ⟨38, false, ((mkRat (119276372117) 125000000000))⟩,
    ⟨458, false, ((mkRat (164153673589) 250000000000))⟩,
    ⟨45, false, ((mkRat (308787) 500000))⟩,
    ⟨36, false, ((mkRat (582211) 1000000))⟩,
    ⟨25, true, ((mkRat (94831) 1000000))⟩,
    ⟨238, true, ((mkRat (104789) 1000000))⟩,
    ⟨245, true, ((mkRat (111567) 1000000))⟩,
    ⟨356, true, ((mkRat (3259) 31250))⟩,
    ⟨268, true, ((mkRat (13559) 100000))⟩,
    ⟨26, false, ((mkRat (85213) 125000))⟩,
    ⟨36, true, ((mkRat (18143) 62500))⟩,
    ⟨359, true, ((mkRat (59187) 500000))⟩,
    ⟨26, false, ((mkRat (590373) 1000000))⟩,
    ⟨38, true, ((mkRat (411711) 500000))⟩,
    ⟨569, false, ((mkRat (93) 625))⟩,
    ⟨39, true, ((mkRat (152187) 500000))⟩,
    ⟨468, true, ((mkRat (93) 800))⟩,
    ⟨458, true, ((mkRat (1209) 4000))⟩,
    ⟨359, true, ((mkRat (126297) 1000000))⟩,
    ⟨36, true, ((mkRat (302797) 1000000))⟩,
    ⟨39, true, ((mkRat (312297) 1000000))⟩,
    ⟨359, true, ((mkRat (25509) 200000))⟩,
    ⟨39, true, ((mkRat (62709) 200000))⟩,
    ⟨359, true, ((mkRat (127741) 1000000))⟩,
    ⟨39, true, ((mkRat (313741) 1000000))⟩,
    ⟨359, true, ((mkRat (31943) 250000))⟩,
    ⟨39, true, ((mkRat (78443) 250000))⟩,
    ⟨359, true, ((mkRat (127777) 1000000))⟩,
    ⟨39, true, ((mkRat (313777) 1000000))⟩,
    ⟨359, true, ((mkRat (63889) 500000))⟩,
    ⟨39, true, ((mkRat (156889) 500000))⟩]
theorem bittt_node_rpmpmmpppmpmStage1Records_eq : bittt_node_rpmpmmpppmpmStage1Records = bittt_node_rpmpmmpppmpmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmpmStage1Area0_checked :
    bittt_node_rpmpmmpppmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts5 bittt_node_rpmpmmpppmpmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage1Area1_checked :
    bittt_node_rpmpmmpppmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts5 bittt_node_rpmpmmpppmpmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage1Area2_checked :
    bittt_node_rpmpmmpppmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts5 bittt_node_rpmpmmpppmpmStage1Records (24,5) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage1Area_checked :
    bittt_node_rpmpmmpppmpmStage1.area.check .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmpmStage1Records [(0, 12), (12, 12), (24, 5)] bittt_node_rpmpmmpppmpmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmpmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmStage1Area0_checked, bittt_node_rpmpmmpppmpmStage1Area1_checked, bittt_node_rpmpmmpppmpmStage1Area2_checked]

theorem bittt_node_rpmpmmpppmpmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts5 bittt_node_rpmpmmpppmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts5 bittt_node_rpmpmmpppmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmpmStage1.coordinate.factors (16,7)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts5 bittt_node_rpmpmmpppmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage1Factors_checked : bittt_node_rpmpmmpppmpmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts5 bittt_node_rpmpmmpppmpmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmStage1Factors0_checked, bittt_node_rpmpmmpppmpmStage1Factors1_checked, bittt_node_rpmpmmpppmpmStage1Factors2_checked]

def bittt_node_rpmpmmpppmpmStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmpmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmpmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (455147) 500000)), ((mkRat (347) 500), (mkRat (455147) 500000)), ((mkRat (25541) 250000), (mkRat (15751) 40000)), ((mkRat (25541) 250000), (mkRat (198179) 500000)), ((mkRat (336089) 1000000), (mkRat (134837) 200000)), ((mkRat (127311) 1000000), (mkRat (358533) 1000000)), ((mkRat (50213) 200000), (mkRat (4081) 6250)), ((mkRat (326983) 1000000), (mkRat (42079) 50000)), ((mkRat (622187) 1000000), 1), ((mkRat (412911) 1000000), (mkRat (438239) 500000)), ((mkRat (56053) 125000), (mkRat (170903) 200000)), ((mkRat (434617) 500000), 1), ((mkRat (472843) 1000000), (mkRat (109607) 125000)), ((mkRat (90457) 250000), (mkRat (42273) 50000))]
theorem bittt_node_rpmpmmpppmpmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1CutData1 = some bittt_node_rpmpmmpppmpmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage1CutData2 : List Cut := (bittt_node_rpmpmmpppmpmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmpmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (910141) 1000000)), ((mkRat (347) 500), (mkRat (455147) 500000)), ((mkRat (25541) 250000), (mkRat (15751) 40000)), ((mkRat (25541) 250000), (mkRat (198179) 500000)), ((mkRat (336089) 1000000), (mkRat (134837) 200000)), ((mkRat (127311) 1000000), (mkRat (358533) 1000000)), ((mkRat (50213) 200000), (mkRat (4081) 6250)), ((mkRat (326983) 1000000), (mkRat (42079) 50000)), ((mkRat (622187) 1000000), 1), ((mkRat (412911) 1000000), (mkRat (219097) 250000)), ((mkRat (448507) 1000000), (mkRat (170903) 200000)), ((mkRat (434617) 500000), 1), ((mkRat (472843) 1000000), (mkRat (175131) 200000)), ((mkRat (90457) 250000), (mkRat (105673) 125000))]
theorem bittt_node_rpmpmmpppmpmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage1CutBox1 bittt_node_rpmpmmpppmpmStage1CutData2 = some bittt_node_rpmpmmpppmpmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage1CutData3 : List Cut := (bittt_node_rpmpmmpppmpmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmpmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (910141) 1000000)), ((mkRat (347) 500), (mkRat (455147) 500000)), ((mkRat (25541) 250000), (mkRat (15751) 40000)), ((mkRat (25541) 250000), (mkRat (198179) 500000)), ((mkRat (336089) 1000000), (mkRat (134837) 200000)), ((mkRat (15917) 125000), (mkRat (358533) 1000000)), ((mkRat (50239) 200000), (mkRat (4081) 6250)), ((mkRat (16423) 50000), (mkRat (839331) 1000000)), ((mkRat (622187) 1000000), 1), ((mkRat (412911) 1000000), (mkRat (219097) 250000)), ((mkRat (448507) 1000000), (mkRat (170903) 200000)), ((mkRat (434617) 500000), 1), ((mkRat (472843) 1000000), (mkRat (175131) 200000)), ((mkRat (72417) 200000), (mkRat (105673) 125000))]
theorem bittt_node_rpmpmmpppmpmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage1CutBox2 bittt_node_rpmpmmpppmpmStage1CutData3 = some bittt_node_rpmpmmpppmpmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage1CutData4 : List Cut := (bittt_node_rpmpmmpppmpmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmpmStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (910141) 1000000)), ((mkRat (347) 500), (mkRat (910141) 1000000)), ((mkRat (25541) 250000), (mkRat (15751) 40000)), ((mkRat (25541) 250000), (mkRat (198161) 500000)), ((mkRat (336111) 1000000), (mkRat (134837) 200000)), ((mkRat (15917) 125000), (mkRat (358533) 1000000)), ((mkRat (50239) 200000), (mkRat (81573) 125000)), ((mkRat (16423) 50000), (mkRat (839331) 1000000)), ((mkRat (622187) 1000000), 1), ((mkRat (412911) 1000000), (mkRat (219097) 250000)), ((mkRat (448507) 1000000), (mkRat (170903) 200000)), ((mkRat (434617) 500000), 1), ((mkRat (118229) 250000), (mkRat (175131) 200000)), ((mkRat (72417) 200000), (mkRat (105673) 125000))]
theorem bittt_node_rpmpmmpppmpmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage1CutBox3 bittt_node_rpmpmmpppmpmStage1CutData4 = some bittt_node_rpmpmmpppmpmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage1CutData5 : List Cut := (bittt_node_rpmpmmpppmpmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmpmStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (910141) 1000000)), ((mkRat (347) 500), (mkRat (910141) 1000000)), ((mkRat (102181) 1000000), (mkRat (15751) 40000)), ((mkRat (25541) 250000), (mkRat (198161) 500000)), ((mkRat (336111) 1000000), (mkRat (336999) 500000)), ((mkRat (15917) 125000), (mkRat (358371) 1000000)), ((mkRat (50239) 200000), (mkRat (81573) 125000)), ((mkRat (16423) 50000), (mkRat (839331) 1000000)), ((mkRat (622311) 1000000), 1), ((mkRat (412911) 1000000), (mkRat (219097) 250000)), ((mkRat (448507) 1000000), (mkRat (106791) 125000)), ((mkRat (434617) 500000), 1), ((mkRat (118229) 250000), (mkRat (175131) 200000)), ((mkRat (72417) 200000), (mkRat (105673) 125000))]
theorem bittt_node_rpmpmmpppmpmStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage1CutBox4 bittt_node_rpmpmmpppmpmStage1CutData5 = some bittt_node_rpmpmmpppmpmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage1CutData6 : List Cut := (bittt_node_rpmpmmpppmpmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmpmStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (910141) 1000000)), ((mkRat (347) 500), (mkRat (910141) 1000000)), ((mkRat (102181) 1000000), (mkRat (196851) 500000)), ((mkRat (102181) 1000000), (mkRat (198161) 500000)), ((mkRat (336111) 1000000), (mkRat (336999) 500000)), ((mkRat (15917) 125000), (mkRat (358371) 1000000)), ((mkRat (50239) 200000), (mkRat (81573) 125000)), ((mkRat (16423) 50000), (mkRat (839331) 1000000)), ((mkRat (622311) 1000000), 1), ((mkRat (206467) 500000), (mkRat (438177) 500000)), ((mkRat (448507) 1000000), (mkRat (106791) 125000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (175131) 200000)), ((mkRat (72417) 200000), (mkRat (105673) 125000))]
theorem bittt_node_rpmpmmpppmpmStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage1CutBox5 bittt_node_rpmpmmpppmpmStage1CutData6 = some bittt_node_rpmpmmpppmpmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage1CutData7 : List Cut := (bittt_node_rpmpmmpppmpmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmpmStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (910087) 1000000)), ((mkRat (347) 500), (mkRat (910141) 1000000)), ((mkRat (102181) 1000000), (mkRat (196851) 500000)), ((mkRat (102181) 1000000), (mkRat (198161) 500000)), ((mkRat (336111) 1000000), (mkRat (336999) 500000)), ((mkRat (15917) 125000), (mkRat (358371) 1000000)), ((mkRat (12591) 50000), (mkRat (81573) 125000)), ((mkRat (16423) 50000), (mkRat (839331) 1000000)), ((mkRat (622311) 1000000), 1), ((mkRat (206467) 500000), (mkRat (438177) 500000)), ((mkRat (224267) 500000), (mkRat (106791) 125000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (109421) 125000)), ((mkRat (72417) 200000), (mkRat (845359) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage1CutBox6 bittt_node_rpmpmmpppmpmStage1CutData7 = some bittt_node_rpmpmmpppmpmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage1CutData8 : List Cut := (bittt_node_rpmpmmpppmpmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmpmStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (910087) 1000000)), ((mkRat (347) 500), (mkRat (910087) 1000000)), ((mkRat (102181) 1000000), (mkRat (196851) 500000)), ((mkRat (102181) 1000000), (mkRat (198161) 500000)), ((mkRat (336111) 1000000), (mkRat (336999) 500000)), ((mkRat (15917) 125000), (mkRat (358371) 1000000)), ((mkRat (12591) 50000), (mkRat (326261) 500000)), ((mkRat (20533) 62500), (mkRat (167827) 200000)), ((mkRat (622311) 1000000), 1), ((mkRat (206467) 500000), (mkRat (438177) 500000)), ((mkRat (224267) 500000), (mkRat (106791) 125000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (109421) 125000)), ((mkRat (362101) 1000000), (mkRat (845359) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage1CutBox7 bittt_node_rpmpmmpppmpmStage1CutData8 = some bittt_node_rpmpmmpppmpmStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage1CutData9 : List Cut := (bittt_node_rpmpmmpppmpmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmpmStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (910087) 1000000)), ((mkRat (347) 500), (mkRat (910087) 1000000)), ((mkRat (102181) 1000000), (mkRat (196851) 500000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (673943) 1000000)), ((mkRat (15917) 125000), (mkRat (179161) 500000)), ((mkRat (12591) 50000), (mkRat (326261) 500000)), ((mkRat (20533) 62500), (mkRat (167827) 200000)), ((mkRat (38897) 62500), 1), ((mkRat (206467) 500000), (mkRat (438177) 500000)), ((mkRat (224267) 500000), (mkRat (854263) 1000000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (109421) 125000)), ((mkRat (362101) 1000000), (mkRat (845359) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage1CutBox8 bittt_node_rpmpmmpppmpmStage1CutData9 = some bittt_node_rpmpmmpppmpmStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage1CutData10 : List Cut := (bittt_node_rpmpmmpppmpmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmpmStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (910087) 1000000)), ((mkRat (102181) 1000000), (mkRat (393679) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (673943) 1000000)), ((mkRat (15917) 125000), (mkRat (179161) 500000)), ((mkRat (251873) 1000000), (mkRat (326261) 500000)), ((mkRat (20533) 62500), (mkRat (167827) 200000)), ((mkRat (38897) 62500), 1), ((mkRat (206467) 500000), (mkRat (109543) 125000)), ((mkRat (224267) 500000), (mkRat (854263) 1000000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (875337) 1000000)), ((mkRat (362101) 1000000), (mkRat (845359) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage1CutBox9 bittt_node_rpmpmmpppmpmStage1CutData10 = some bittt_node_rpmpmmpppmpmStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage1CutData11 : List Cut := (bittt_node_rpmpmmpppmpmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmpmStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (393679) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (84241) 125000)), ((mkRat (15917) 125000), (mkRat (179161) 500000)), ((mkRat (251873) 1000000), (mkRat (326253) 500000)), ((mkRat (20533) 62500), (mkRat (104887) 125000)), ((mkRat (38897) 62500), 1), ((mkRat (206467) 500000), (mkRat (109543) 125000)), ((mkRat (224267) 500000), (mkRat (427123) 500000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (875337) 1000000)), ((mkRat (362101) 1000000), (mkRat (845359) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage1CutBox10 bittt_node_rpmpmmpppmpmStage1CutData11 = some bittt_node_rpmpmmpppmpmStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmStage1CutData12 : List Cut := (bittt_node_rpmpmmpppmpmStage1.coordinate.updates.drop 55).take 1
def bittt_node_rpmpmmpppmpmStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (393679) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (84241) 125000)), ((mkRat (15917) 125000), (mkRat (358311) 1000000)), ((mkRat (251873) 1000000), (mkRat (326253) 500000)), ((mkRat (20533) 62500), (mkRat (104887) 125000)), ((mkRat (38897) 62500), 1), ((mkRat (206467) 500000), (mkRat (109543) 125000)), ((mkRat (224267) 500000), (mkRat (427123) 500000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (875337) 1000000)), ((mkRat (362101) 1000000), (mkRat (845359) 1000000))]
theorem bittt_node_rpmpmmpppmpmStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage1CutBox11 bittt_node_rpmpmmpppmpmStage1CutData12 = some bittt_node_rpmpmmpppmpmStage1CutBox12 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1.coordinate.updates = some bittt_node_rpmpmmpppmpmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmpmStage1CutData1 ++ (bittt_node_rpmpmmpppmpmStage1CutData2 ++ (bittt_node_rpmpmmpppmpmStage1CutData3 ++ (bittt_node_rpmpmmpppmpmStage1CutData4 ++ (bittt_node_rpmpmmpppmpmStage1CutData5 ++ (bittt_node_rpmpmmpppmpmStage1CutData6 ++ (bittt_node_rpmpmmpppmpmStage1CutData7 ++ (bittt_node_rpmpmmpppmpmStage1CutData8 ++ (bittt_node_rpmpmmpppmpmStage1CutData9 ++ (bittt_node_rpmpmmpppmpmStage1CutData10 ++ (bittt_node_rpmpmmpppmpmStage1CutData11 ++ (bittt_node_rpmpmmpppmpmStage1CutData12)))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmpmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmpmStage1CutBox12 = bittt_node_rpmpmmpppmpmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage1Input updates = some bittt_node_rpmpmmpppmpmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmStage1Cut11_checked (bittt_node_rpmpmmpppmpmStage1Cut12_checked)))))))))))))

theorem bittt_node_rpmpmmpppmpmStage1Coordinate_checked :
    bittt_node_rpmpmmpppmpmStage1.coordinate.check .bittt bittt_node_rpmpmmpppmpmStage1Input bittt_node_rpmpmmpppmpmStage1Facts5 bittt_node_rpmpmmpppmpmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmpmStage1Factors_checked bittt_node_rpmpmmpppmpmStage1Cuts_checked

theorem bittt_node_rpmpmmpppmpmStage1_checked : bittt_node_rpmpmmpppmpmStage1.check .bittt bittt_node_rpmpmmpppmpmStage1Input (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmpmStage1Signs_checked bittt_node_rpmpmmpppmpmStage1Area_checked (bittt_node_rpmpmmpppmpmStage1Records_eq ▸ bittt_node_rpmpmmpppmpmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
