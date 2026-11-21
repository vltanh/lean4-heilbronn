module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpppmmmpm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-3649324629) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-509937641) 500000000000)),
    .box (0, 4, 5) false ((mkRat (-3572498103) 20000000000)),
    .box (0, 4, 6) false ((mkRat (-462110249) 10000000000)),
    .box (0, 4, 9) false ((mkRat (-2526516207) 10000000000)),
    .box (0, 5, 8) true ((mkRat (29473693997) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (-1321056661) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-25327730441) 125000000000)),
    .box (1, 5, 8) true ((mkRat (-93811721) 625000000)),
    .box (1, 5, 9) true ((mkRat (77797901841) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-40317954289) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-63219955593) 500000000000)),
    .box (3, 5, 9) false ((mkRat (2826629539) 200000000000)),
    .box (4, 5, 7) true ((mkRat (-58298309899) 200000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (345883297143) 500000000000)),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 3, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (18297234173) 20000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (3572498103) 20000000000))),
    (.floor (0, 4, 7) false, ((mkRat (35604311) 50000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (113192534693) 1000000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (88529148663) 500000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (312188013523) 1000000000000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (852096066423) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (953391) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (419655069861) 500000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (356990867037) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494926964101) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (196892786903) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (119512252689) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (811128572383) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (2156328231) 2500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (346759713643) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (391221900321) 500000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (345883297143) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [55, 5, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (71823) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [55, 32, 5], ⟨areaIndex (0, 4, 5), false, ((mkRat (308927) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [61, 45, 48], ⟨areaIndex (4, 5, 9), false, ((mkRat (149111) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [7, 1, 10, 0, 55], ⟨areaIndex (0, 1, 7), true, ((mkRat (262733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [5, 66, 0, 13, 56], ⟨areaIndex (0, 1, 5), true, ((mkRat (18) 125))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 13, 5, 10, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (192117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 13, 5, 16, 56], ⟨areaIndex (0, 5, 8), true, ((mkRat (7181) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [21, 1, 24, 0, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (107813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [70, 6, 20, 4, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (120791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [34, 1, 24, 4, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (68441) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [71, 68, 41, 4, 63], ⟨areaIndex (0, 4, 6), true, ((mkRat (15077) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [44, 22, 42, 24, 62], ⟨areaIndex (1, 4, 7), true, ((mkRat (105803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [32, 13, 42, 5, 64], ⟨areaIndex (3, 5, 7), true, ((mkRat (18307) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [18, 5, 22, 2, 19, 4, 52], ⟨areaIndex (2, 4, 5), true, ((mkRat (54677) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 7), [76, 7, 42, 2, 30, 5, 55], ⟨areaIndex (2, 5, 7), true, ((mkRat (125357) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [72, 15, 23, 8, 20, 11, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (6149) 50000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [32, 15, 41, 8, 78, 69, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (128979) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [4, 25, 68, 20, 5, 23, 63], ⟨areaIndex (0, 1, 6), true, ((mkRat (155379) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [72, 3, 4, 19, 1, 27, 52], ⟨areaIndex (2, 4, 5), true, ((mkRat (22333) 200000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [81, 39, 42, 29, 77, 35, 59], ⟨areaIndex (3, 5, 9), true, ((mkRat (3137) 31250))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [20, 11, 6, 24, 80, 34, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (99901) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [68, 50, 13, 46, 10, 49, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (4741) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [55, 5, 68], ⟨areaIndex (3, 4, 5), false, ((mkRat (704737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [79, 5, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (314979) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [75, 5, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (41557) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [82, 5, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (17899) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [83, 73, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (343671) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [17, 84, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (12181) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [78, 79, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (344959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 2, true⟩, [52, 20, 86, 80, 51, 54], ⟨areaIndex (0, 2, 6), false, ((mkRat (21509) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [52, 20, 86, 80, 4, 72], ⟨areaIndex (3, 4, 6), true, ((mkRat (2101) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [52, 20, 86, 80, 89, 24, 34], ⟨areaIndex (4, 6, 8), true, ((mkRat (29553) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [92, 31, 12, 3, 88, 29, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (119129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [55, 91, 68, 5, 55], ⟨areaIndex (0, 4, 5), false, ((mkRat (110379) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [55, 91, 68, 5, 52, 72], ⟨areaIndex (1, 3, 5), false, ((mkRat (665917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [56, 75, 13, 5, 8, 90], ⟨areaIndex (0, 5, 8), true, ((mkRat (11791) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [56, 75, 13, 5, 1, 72, 74], ⟨areaIndex (1, 4, 5), true, ((mkRat (99693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [57, 40, 84, 88, 1, 72, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (98439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [58, 94, 15, 73, 13, 42, 47], ⟨areaIndex (5, 6, 7), true, ((mkRat (614) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [58, 94, 15, 73, 14, 43, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (4573) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [97, 79, 25, 20, 74, 33, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (212137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [97, 79, 25, 20, 100, 35, 43], ⟨areaIndex (4, 6, 9), true, ((mkRat (120029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [85, 41, 79, 93, 0, 1, 67], ⟨areaIndex (0, 1, 6), true, ((mkRat (182041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [60, 49, 40, 95, 72, 99, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (49891) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [61, 101, 103, 41, 4, 5, 87], ⟨areaIndex (0, 3, 6), true, ((mkRat (327839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [61, 48, 45, 43, 26, 27, 28], ⟨areaIndex (2, 3, 9), true, ((mkRat (102991) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [95, 5, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (305129) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [93, 79, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (356443) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [41, 104, 102], ⟨areaIndex (4, 5, 9), true, ((mkRat (163677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [87, 1, 10, 0, 55], ⟨areaIndex (0, 1, 7), true, ((mkRat (66311) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [5, 112, 0, 13, 56], ⟨areaIndex (0, 1, 5), true, ((mkRat (144593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [72, 107, 20, 4, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (13631) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 72, 109, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (53699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [114, 68, 41, 4, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (2467) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [44, 99, 42, 24, 62], ⟨areaIndex (1, 4, 7), true, ((mkRat (53351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [110, 13, 42, 5, 96], ⟨areaIndex (3, 5, 7), true, ((mkRat (17701) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [110, 15, 41, 8, 114, 98, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (140253) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [118, 5, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (36301) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [94, 116, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (398653) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [114, 119, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (369563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [51, 19, 3, 113, 109, 115, 108], ⟨areaIndex (3, 5, 9), true, ((mkRat (125533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [52, 20, 107, 105, 121, 24, 34], ⟨areaIndex (4, 6, 8), true, ((mkRat (15833) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [55, 122, 68, 5, 55], ⟨areaIndex (0, 4, 5), false, ((mkRat (527291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [56, 118, 13, 5, 1, 72, 117], ⟨areaIndex (1, 4, 5), true, ((mkRat (99799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [58, 124, 15, 116, 13, 42, 47], ⟨areaIndex (5, 6, 7), true, ((mkRat (198113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [58, 124, 15, 116, 14, 111, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (119869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [97, 119, 25, 20, 117, 33, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (13299) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [97, 119, 25, 20, 106, 35, 111], ⟨areaIndex (4, 6, 9), true, ((mkRat (127157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [85, 41, 119, 114, 0, 1, 113], ⟨areaIndex (0, 1, 6), true, ((mkRat (182289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [60, 49, 40, 123, 72, 126, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (24949) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [61, 127, 129, 41, 4, 5, 120], ⟨areaIndex (0, 3, 6), true, ((mkRat (166593) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [124, 116, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (204609) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [41, 130, 128], ⟨areaIndex (4, 5, 9), true, ((mkRat (170013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [120, 1, 10, 0, 55], ⟨areaIndex (0, 1, 7), true, ((mkRat (533359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [5, 136, 0, 13, 56], ⟨areaIndex (0, 1, 5), true, ((mkRat (36233) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [72, 133, 20, 4, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (68539) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [138, 68, 41, 4, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (158097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [44, 126, 42, 24, 62], ⟨areaIndex (1, 4, 7), true, ((mkRat (106717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [122, 13, 42, 5, 125], ⟨areaIndex (3, 5, 7), true, ((mkRat (2931) 15625))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [72, 15, 23, 8, 20, 134, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (137409) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [122, 15, 41, 8, 142, 98, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (141917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [141, 5, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (23349) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [124, 139, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (409427) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [142, 143, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (186163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [52, 20, 133, 131, 145, 24, 34], ⟨areaIndex (4, 6, 8), true, ((mkRat (159429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [55, 146, 68, 5, 55], ⟨areaIndex (0, 4, 5), false, ((mkRat (32783) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [58, 147, 15, 139, 13, 42, 47], ⟨areaIndex (5, 6, 7), true, ((mkRat (2477) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [58, 147, 15, 139, 14, 135, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (60661) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [97, 143, 25, 20, 140, 33, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (42559) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [97, 143, 25, 20, 132, 35, 135], ⟨areaIndex (4, 6, 9), true, ((mkRat (128947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [85, 41, 143, 142, 0, 1, 137], ⟨areaIndex (0, 1, 6), true, ((mkRat (45609) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [85, 41, 143, 142, 4, 68], ⟨areaIndex (0, 4, 6), true, ((mkRat (158187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [61, 149, 151, 41, 4, 5, 144], ⟨areaIndex (0, 3, 6), true, ((mkRat (83623) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [147, 154, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (51327) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [41, 152, 150], ⟨areaIndex (4, 5, 9), true, ((mkRat (343269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [144, 1, 10, 0, 55], ⟨areaIndex (0, 1, 7), true, ((mkRat (33397) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [5, 158, 0, 13, 56], ⟨areaIndex (0, 1, 5), true, ((mkRat (145049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [146, 13, 42, 5, 148], ⟨areaIndex (3, 5, 7), true, ((mkRat (94531) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [72, 15, 23, 8, 20, 156, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (34391) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [146, 15, 41, 8, 161, 98, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (8891) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [160, 5, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (187531) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [161, 162, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (18641) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [52, 20, 155, 153, 156, 24, 34], ⟨areaIndex (4, 6, 8), true, ((mkRat (79787) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [55, 164, 68, 5, 55], ⟨areaIndex (0, 4, 5), false, ((mkRat (262017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [58, 165, 15, 154, 13, 42, 47], ⟨areaIndex (5, 6, 7), true, ((mkRat (198181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [58, 165, 15, 154, 14, 157, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (60847) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [97, 162, 25, 20, 132, 35, 157], ⟨areaIndex (4, 6, 9), true, ((mkRat (129403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [85, 41, 162, 161, 0, 1, 159], ⟨areaIndex (0, 1, 6), true, ((mkRat (18247) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [85, 41, 162, 161, 4, 68], ⟨areaIndex (0, 4, 6), true, ((mkRat (158229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [61, 167, 151, 41, 4, 5, 163], ⟨areaIndex (0, 3, 6), true, ((mkRat (33469) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [165, 171, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (410803) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [41, 169, 168], ⟨areaIndex (4, 5, 9), true, ((mkRat (344097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [163, 1, 10, 0, 55], ⟨areaIndex (0, 1, 7), true, ((mkRat (534491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [5, 175, 0, 13, 56], ⟨areaIndex (0, 1, 5), true, ((mkRat (29013) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [164, 13, 42, 5, 166], ⟨areaIndex (3, 5, 7), true, ((mkRat (189327) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [72, 15, 23, 8, 20, 173, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (27517) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [164, 15, 41, 8, 178, 98, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (35579) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [177, 5, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (375327) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [178, 179, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (372901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [52, 20, 172, 170, 173, 24, 34], ⟨areaIndex (4, 6, 8), true, ((mkRat (159599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [55, 181, 68, 5, 55], ⟨areaIndex (0, 4, 5), false, ((mkRat (523953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [58, 182, 15, 171, 13, 42, 47], ⟨areaIndex (5, 6, 7), true, ((mkRat (198191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [58, 182, 15, 171, 14, 174, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (121789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [97, 179, 25, 20, 132, 35, 174], ⟨areaIndex (4, 6, 9), true, ((mkRat (129519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [85, 41, 179, 178, 0, 1, 176], ⟨areaIndex (0, 1, 6), true, ((mkRat (7299) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [85, 41, 179, 178, 4, 68], ⟨areaIndex (0, 4, 6), true, ((mkRat (31647) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [61, 184, 151, 41, 4, 5, 180], ⟨areaIndex (0, 3, 6), true, ((mkRat (83683) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [182, 188, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (205417) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [41, 186, 185], ⟨areaIndex (4, 5, 9), true, ((mkRat (86077) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [181, 13, 42, 5, 183], ⟨areaIndex (3, 5, 7), true, ((mkRat (189371) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [72, 15, 23, 8, 20, 190, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (34397) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [181, 15, 41, 8, 193, 98, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (71163) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [192, 5, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (375371) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [193, 194, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (186457) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [52, 20, 189, 187, 190, 24, 34], ⟨areaIndex (4, 6, 8), true, ((mkRat (159603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [55, 196, 68, 5, 55], ⟨areaIndex (0, 4, 5), false, ((mkRat (26197) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [58, 197, 15, 188, 13, 42, 47], ⟨areaIndex (5, 6, 7), true, ((mkRat (12387) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [58, 197, 15, 188, 14, 191, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (121813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [97, 194, 25, 20, 132, 35, 191], ⟨areaIndex (4, 6, 9), true, ((mkRat (129549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [85, 41, 194, 193, 4, 68], ⟨areaIndex (0, 4, 6), true, ((mkRat (39559) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [61, 199, 151, 41, 4, 5, 195], ⟨areaIndex (0, 3, 6), true, ((mkRat (167369) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [65, 200, 201, 41, 44, 47, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (133399) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [197, 202, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (410839) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [41, 201, 200], ⟨areaIndex (4, 5, 9), true, ((mkRat (172181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [195, 1, 10, 0, 55], ⟨areaIndex (0, 1, 7), true, ((mkRat (13363) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [5, 207, 0, 13, 56], ⟨areaIndex (0, 1, 5), true, ((mkRat (145069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [196, 13, 42, 5, 198], ⟨areaIndex (3, 5, 7), true, ((mkRat (94689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 9⟩), [196, 48, 209, 206, 61], ⟨areaIndex (3, 5, 9), true, ((mkRat (127671) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [72, 15, 23, 8, 20, 205, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (137589) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [196, 15, 41, 8, 211, 98, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (142327) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [209, 5, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (187689) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [211, 212, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (93229) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [55, 214, 68, 5, 55], ⟨areaIndex (0, 4, 5), false, ((mkRat (261969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [56, 209, 13, 5, 15, 36, 204], ⟨areaIndex (5, 6, 8), true, ((mkRat (59867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [58, 197, 15, 202, 14, 206, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (121819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [97, 212, 25, 20, 132, 35, 206], ⟨areaIndex (4, 6, 9), true, ((mkRat (32389) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [85, 41, 212, 211, 0, 1, 208], ⟨areaIndex (0, 1, 6), true, ((mkRat (45619) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [60, 49, 40, 210, 203, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (15677) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [61, 199, 151, 41, 4, 5, 213], ⟨areaIndex (0, 3, 6), true, ((mkRat (334739) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [52, 20, 221], ⟨areaIndex (0, 1, 6), false, ((mkRat (131413) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 197, 216], ⟨areaIndex (4, 5, 8), true, ((mkRat (372337) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [41, 218, 217], ⟨areaIndex (4, 5, 9), true, ((mkRat (551) 1600))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [214, 13, 42, 5, 215], ⟨areaIndex (3, 5, 7), true, ((mkRat (189379) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [225, 5, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (375379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [52, 20, 221, 219, 1, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (32069) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [58, 197, 15, 202, 14, 224, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (121821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [97, 212, 25, 20, 132, 35, 224], ⟨areaIndex (4, 6, 9), true, ((mkRat (64779) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [41, 229, 228], ⟨areaIndex (4, 5, 9), true, ((mkRat (344379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [97, 212, 25, 20, 132, 35, 230], ⟨areaIndex (4, 6, 9), true, ((mkRat (129559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 3, false⟩, [61, 48, 45, 230, 4, 5, 226], ⟨areaIndex (0, 3, 9), true, ((mkRat (314969) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [231, 202, 220], ⟨areaIndex (0, 4, 9), true, ((mkRat (413211) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [41, 231, 228], ⟨areaIndex (4, 5, 9), true, ((mkRat (17219) 50000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 226 (0, 3, 7) true, [((mkRat (-375379) 1000000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 8 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 0 (0, 1, 3) false, [((mkRat (-347) 500), []), (1, [0])]⟩,
    ⟨.endpoint 205 (0, 4, 8) false, [((mkRat (-410839) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 28 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 38 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 24 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 223 (4, 5, 8) true, [((mkRat (-372337) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 211 (3, 4, 6) true, [((mkRat (862411) 1000000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 197 (4, 6, 8) true, [((mkRat (-159603) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 222 (0, 1, 6) false, [((mkRat (131413) 250000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 39 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 45 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 41 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 216 (5, 6, 8) false, [((mkRat (-59867) 500000), []), (-1, [4, 7]), (1, [4, 11]), (1, [5, 6]), (-1, [5, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 5 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 13 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 20 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 221 (0, 3, 6) true, [((mkRat (-334739) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 232 (0, 3, 9) true, [((mkRat (-314969) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 215 (0, 4, 5) false, [((mkRat (261969) 500000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 227 (0, 4, 6) false, [((mkRat (32069) 62500), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 233 (0, 4, 9) false, [((mkRat (-413211) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 42 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 36 (3, 6, 8) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 234 (4, 5, 9) true, [((mkRat (-17219) 50000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 44 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 40 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩],
    [⟨0, 2, true, ((mkRat (20811) 200000))⟩,
    ⟨1, 9, true, ((mkRat (469019) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (737907) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (347) 500))⟩,
    ⟨4, 10, true, ((mkRat (241399) 500000))⟩,
    ⟨5, 3, true, ((mkRat (48773) 500000))⟩,
    ⟨6, 1, false, ((mkRat (893733) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (220083) 250000))⟩,
    ⟨8, 0, false, ((mkRat (944341) 1000000))⟩,
    ⟨9, 1, true, ((mkRat (108483) 250000))⟩,
    ⟨10, 10, true, ((mkRat (518893) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (815711) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (79611) 100000))⟩,
    ⟨13, 6, false, ((mkRat (47339) 62500))⟩,
    ⟨14, 12, false, ((mkRat (220083) 250000))⟩,
    ⟨15, 13, false, ((mkRat (426303) 500000))⟩,
    ⟨16, 6, true, ((mkRat (116017) 500000))⟩,
    ⟨17, 6, false, ((mkRat (374567) 500000))⟩,
    ⟨18, 5, true, ((mkRat (5817) 50000))⟩,
    ⟨19, 4, true, ((mkRat (56087) 250000))⟩,
    ⟨20, 7, false, ((mkRat (724903) 1000000))⟩,
    ⟨21, 7, true, ((mkRat (358883) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (360169) 1000000))⟩,
    ⟨23, 4, false, ((mkRat (569621) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (333809) 500000))⟩,
    ⟨25, 12, true, ((mkRat (56043) 125000))⟩,
    ⟨26, 3, false, ((mkRat (213121) 1000000))⟩,
    ⟨26, 5, false, ((mkRat (107147) 500000))⟩,
    ⟨26, 8, true, ((mkRat (899963) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (654561) 1000000))⟩,
    ⟨28, 12, true, ((mkRat (7944) 15625))⟩,
    ⟨29, 2, false, ((mkRat (399411) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (747993) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (98481) 1000000))⟩,
    ⟨30, 9, false, ((mkRat (220263) 250000))⟩,
    ⟨8, 0, false, ((mkRat (941111) 1000000))⟩,
    ⟨9, 1, true, ((mkRat (433983) 1000000))⟩,
    ⟨10, 10, true, ((mkRat (259919) 500000))⟩,
    ⟨14, 12, false, ((mkRat (880309) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (421377) 500000))⟩,
    ⟨31, 12, false, ((mkRat (438263) 500000))⟩,
    ⟨16, 6, true, ((mkRat (242909) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (28049) 125000))⟩,
    ⟨20, 7, false, ((mkRat (44783) 62500))⟩,
    ⟨21, 7, true, ((mkRat (180007) 500000))⟩,
    ⟨22, 13, true, ((mkRat (5748) 15625))⟩,
    ⟨23, 4, false, ((mkRat (569609) 1000000))⟩,
    ⟨26, 5, false, ((mkRat (26697) 125000))⟩,
    ⟨26, 8, true, ((mkRat (900799) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (65441) 100000))⟩,
    ⟨28, 12, true, ((mkRat (255303) 500000))⟩,
    ⟨29, 2, false, ((mkRat (398789) 1000000))⟩,
    ⟨32, 10, false, ((mkRat (880309) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (469111) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (748091) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (98819) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (446797) 500000))⟩,
    ⟨30, 9, false, ((mkRat (880997) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (941077) 1000000))⟩,
    ⟨9, 1, true, ((mkRat (217721) 500000))⟩,
    ⟨10, 10, true, ((mkRat (32511) 62500))⟩,
    ⟨15, 13, false, ((mkRat (33697) 40000))⟩,
    ⟨31, 12, false, ((mkRat (869987) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (122173) 500000))⟩,
    ⟨19, 4, true, ((mkRat (224517) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (178893) 250000))⟩,
    ⟨21, 7, true, ((mkRat (90041) 250000))⟩,
    ⟨22, 13, true, ((mkRat (3681) 10000))⟩,
    ⟨23, 4, false, ((mkRat (35591) 62500))⟩,
    ⟨26, 3, false, ((mkRat (53273) 250000))⟩,
    ⟨26, 5, false, ((mkRat (213301) 1000000))⟩,
    ⟨26, 8, true, ((mkRat (225279) 250000))⟩,
    ⟨27, 6, false, ((mkRat (654383) 1000000))⟩,
    ⟨28, 12, true, ((mkRat (510953) 1000000))⟩,
    ⟨29, 2, false, ((mkRat (398563) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (941077) 1000000)), ((mkRat (217721) 500000), (mkRat (446797) 500000)), ((mkRat (20811) 200000), (mkRat (398563) 1000000)), ((mkRat (98819) 1000000), (mkRat (53273) 250000)), ((mkRat (224517) 1000000), (mkRat (35591) 62500)), ((mkRat (5817) 50000), (mkRat (213301) 1000000)), ((mkRat (122173) 500000), (mkRat (654383) 1000000)), ((mkRat (90041) 250000), (mkRat (178893) 250000)), ((mkRat (225279) 250000), 1), ((mkRat (469111) 1000000), (mkRat (880997) 1000000)), ((mkRat (32511) 62500), (mkRat (880309) 1000000)), ((mkRat (748091) 1000000), 1), ((mkRat (510953) 1000000), (mkRat (869987) 1000000)), ((mkRat (3681) 10000), (mkRat (33697) 40000))]⟩⟩

def bittt_node_rpmpmmpppmmmpmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-99351148371) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-21355371319) 1000000000000)),
    .box (0, 4, 5) false ((mkRat (-44766065827) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-5741458211) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-3314389719) 10000000000)),
    .box (0, 5, 8) true ((mkRat (9905821481) 500000000000)),
    .box (1, 2, 9) true ((mkRat (31162692957) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (-1809391001) 12500000000)),
    .box (1, 5, 7) true ((mkRat (-3051011697) 10000000000)),
    .box (1, 5, 8) true ((mkRat (-262192432071) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-2848383751) 62500000000)),
    .box (1, 6, 8) true ((mkRat (4492234379) 500000000000)),
    .box (2, 5, 7) false ((mkRat (31944709399) 500000000000)),
    .box (2, 6, 7) false ((mkRat (25167353641) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-143646662277) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-86330688637) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-462929777) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (17707685699) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-17603903259) 50000000000)),
    .box (4, 5, 9) true ((mkRat (-9140539239) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (417169283) 6250000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 2, 6), [5], 9, ((2, 6, 9), false)⟩ true ((mkRat (79928855721) 125000000000)),
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (264029335471) 1000000000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (3452857267) 5000000000)),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (42394031) 250000000))),
    (.floor (0, 1, 7) false, ((mkRat (78171813) 125000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (217721) 500000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (228767353301) 250000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (44766065827) 250000000000))),
    (.floor (0, 4, 7) false, ((mkRat (178345646819) 250000000000))),
    (.floor (0, 4, 8) false, ((mkRat (76771) 250000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (56266845483) 500000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (143646662277) 500000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (420470380369) 500000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (941077) 1000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (941077) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (828438552793) 1000000000000))),
    (.cap (0, 2, 6) true .box, ((mkRat (79928855721) 125000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197943477791) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (39361568731) 50000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (11823413579) 12500000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (27897969877) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (953642920091) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (806383395471) 1000000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (105331403) 250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (388471) 500000))),
    (.cap (2, 4, 7) false .box, ((mkRat (861121853131) 1000000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (55465577) 80000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (390689581683) 500000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (3452857267) 5000000000)))], #[⟨.relation (.fan (0, 1, 3) 6), [54, 24, 2], ⟨areaIndex (0, 3, 6), false, ((mkRat (678501) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [58, 8, 11], ⟨areaIndex (3, 4, 5), false, ((mkRat (358827) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [68, 47, 50], ⟨areaIndex (4, 5, 9), false, ((mkRat (29769) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [8, 3, 0, 15, 59], ⟨areaIndex (0, 1, 5), true, ((mkRat (31173) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 13, 5, 10, 58], ⟨areaIndex (0, 2, 8), true, ((mkRat (334191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 15, 8, 12, 59], ⟨areaIndex (0, 4, 5), true, ((mkRat (96189) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [10, 15, 8, 18, 59], ⟨areaIndex (0, 5, 8), true, ((mkRat (22989) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [23, 9, 24, 7, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (7737) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [36, 1, 27, 7, 63], ⟨areaIndex (1, 3, 4), true, ((mkRat (137711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [77, 75, 43, 7, 71], ⟨areaIndex (0, 4, 6), true, ((mkRat (151767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [46, 25, 44, 27, 69], ⟨areaIndex (1, 4, 7), true, ((mkRat (52993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 7⟩), [32, 15, 44, 6, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (16397) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [34, 15, 44, 8, 61], ⟨areaIndex (3, 5, 7), true, ((mkRat (4089) 25000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [20, 17, 24, 74, 22, 10, 56], ⟨areaIndex (2, 3, 6), true, ((mkRat (18343) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [78, 17, 26, 10, 24, 13, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (799) 6250))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [34, 17, 43, 10, 84, 76, 63], ⟨areaIndex (3, 5, 6), true, ((mkRat (26279) 200000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 7), [44, 24, 82, 26, 35, 28, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (29457) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [78, 6, 7, 21, 1, 29, 54], ⟨areaIndex (2, 4, 5), true, ((mkRat (113229) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [38, 6, 17, 29, 10, 33, 70], ⟨areaIndex (2, 5, 8), true, ((mkRat (146113) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [87, 41, 44, 31, 81, 37, 66], ⟨areaIndex (3, 5, 9), true, ((mkRat (50673) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [24, 13, 9, 27, 2, 36, 54], ⟨areaIndex (4, 6, 8), true, ((mkRat (3381) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [75, 52, 15, 48, 12, 51, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (14859) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [58, 8, 75], ⟨areaIndex (3, 4, 5), false, ((mkRat (35217) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [85, 8, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (63479) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [82, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (8739) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [89, 8, 16], ⟨areaIndex (0, 3, 9), true, ((mkRat (143673) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [90, 79, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (352959) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [19, 91, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (38109) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [83, 22, 24], ⟨areaIndex (1, 2, 3), true, ((mkRat (41593) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [84, 85, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (70447) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 4, 1) true)) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1023) 1000)⟩, [98, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (97851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [54, 24, 93, 2, 7, 78], ⟨areaIndex (3, 4, 6), true, ((mkRat (219) 1600))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 24, 93, 2, 96, 27, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (30441) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [57, 33, 14, 6, 95, 31, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (60633) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [58, 99, 75, 8, 58], ⟨areaIndex (0, 4, 5), false, ((mkRat (544483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [58, 99, 75, 8, 54, 78], ⟨areaIndex (1, 3, 5), false, ((mkRat (41049) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [59, 82, 15, 8, 10, 97], ⟨areaIndex (0, 5, 8), true, ((mkRat (59001) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [59, 82, 15, 8, 1, 78, 80], ⟨areaIndex (1, 4, 5), true, ((mkRat (12477) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [59, 82, 15, 8, 55, 65], ⟨areaIndex (1, 5, 7), false, ((mkRat (810513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [60, 42, 91, 95, 1, 78, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (98619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [63, 102, 17, 79, 15, 44, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (197319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [63, 102, 17, 79, 16, 45, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (114451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [105, 85, 28, 24, 80, 35, 44], ⟨areaIndex (4, 6, 7), true, ((mkRat (106873) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [105, 85, 28, 24, 109, 37, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (120461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 2, 3, false⟩, [108, 110, 86, 28, 98, 29, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (30273) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [92, 43, 85, 101, 0, 1, 73], ⟨areaIndex (0, 1, 6), true, ((mkRat (184571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [67, 51, 42, 103, 78, 107, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (99911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [68, 110, 112, 43, 7, 8, 94], ⟨areaIndex (0, 3, 6), true, ((mkRat (33113) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [68, 50, 47, 45, 100, 29, 30], ⟨areaIndex (2, 3, 9), true, ((mkRat (105223) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (698723472749) 1000000000000))⟩, ⟨.seed (.floor (1, 2, 4) true), ((mkRat (118653837029) 1000000000000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (21585627997) 50000000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [98, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (56027) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [54, 24, 115], ⟨areaIndex (0, 3, 6), false, ((mkRat (331753) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [88, 6, 106], ⟨areaIndex (0, 2, 8), true, ((mkRat (71423) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [103, 8, 16], ⟨areaIndex (0, 3, 9), true, ((mkRat (153633) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [114, 22, 24], ⟨areaIndex (1, 2, 3), true, ((mkRat (67473) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [101, 85, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (36127) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 113, 111], ⟨areaIndex (4, 5, 9), true, ((mkRat (40989) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [78, 117, 24, 7, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (27777) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [126, 75, 43, 7, 92], ⟨areaIndex (0, 4, 6), true, ((mkRat (79379) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [46, 107, 44, 27, 69], ⟨areaIndex (1, 4, 7), true, ((mkRat (13363) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [124, 15, 44, 8, 104], ⟨areaIndex (3, 5, 7), true, ((mkRat (45061) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [78, 19, 37, 3, 116, 94, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (111039) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [123, 17, 24, 121, 22, 10, 56], ⟨areaIndex (2, 3, 6), true, ((mkRat (155869) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [124, 17, 43, 10, 126, 106, 63], ⟨areaIndex (3, 5, 6), true, ((mkRat (142027) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [38, 6, 17, 29, 10, 33, 120], ⟨areaIndex (2, 5, 8), true, ((mkRat (29883) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [133, 6, 106], ⟨areaIndex (0, 2, 8), true, ((mkRat (360417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [129, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (91561) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [102, 127, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (403963) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [131, 22, 24], ⟨areaIndex (1, 2, 3), true, ((mkRat (341869) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [126, 132, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (46739) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [53, 21, 6, 73, 122, 130, 118], ⟨areaIndex (3, 5, 9), true, ((mkRat (12821) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 24, 117, 115, 136, 27, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (160209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [58, 138, 75, 8, 58], ⟨areaIndex (0, 4, 5), false, ((mkRat (261403) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [59, 129, 15, 8, 1, 78, 128], ⟨areaIndex (1, 4, 5), true, ((mkRat (24981) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [63, 140, 17, 127, 15, 44, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (49733) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [63, 140, 17, 127, 16, 125, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (30023) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [105, 132, 28, 24, 128, 35, 44], ⟨areaIndex (4, 6, 7), true, ((mkRat (53601) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [105, 132, 28, 24, 116, 37, 125], ⟨areaIndex (4, 6, 9), true, ((mkRat (127757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [92, 43, 132, 126, 0, 1, 73], ⟨areaIndex (0, 1, 6), true, ((mkRat (184751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [67, 51, 42, 139, 78, 142, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (49963) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [68, 143, 145, 43, 7, 8, 135], ⟨areaIndex (0, 3, 6), true, ((mkRat (83703) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [68, 50, 47, 125, 119, 29, 30], ⟨areaIndex (2, 3, 9), true, ((mkRat (27151) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (698723472749) 1000000000000))⟩, ⟨.seed (.floor (1, 2, 4) true), ((mkRat (118653837029) 1000000000000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (21585627997) 50000000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [137, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (115127) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [54, 24, 147], ⟨areaIndex (0, 3, 6), false, ((mkRat (331663) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [139, 8, 16], ⟨areaIndex (0, 3, 9), true, ((mkRat (31421) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [140, 127, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (411967) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 146, 144], ⟨areaIndex (4, 5, 9), true, ((mkRat (340849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [78, 149, 24, 7, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (4357) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [156, 75, 43, 7, 92], ⟨areaIndex (0, 4, 6), true, ((mkRat (31781) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [46, 142, 44, 27, 69], ⟨areaIndex (1, 4, 7), true, ((mkRat (53459) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [138, 15, 44, 8, 141], ⟨areaIndex (3, 5, 7), true, ((mkRat (94983) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [78, 19, 37, 3, 148, 135, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (112793) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [137, 17, 24, 134, 22, 10, 56], ⟨areaIndex (2, 3, 6), true, ((mkRat (78373) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [78, 17, 26, 10, 24, 154, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (69807) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [138, 17, 43, 10, 162, 106, 63], ⟨areaIndex (3, 5, 6), true, ((mkRat (17949) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [38, 6, 17, 29, 10, 33, 152], ⟨areaIndex (2, 5, 8), true, ((mkRat (29891) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [164, 6, 106], ⟨areaIndex (0, 2, 8), true, ((mkRat (360457) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [159, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (187983) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [140, 157, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (206057) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [161, 22, 24], ⟨areaIndex (1, 2, 3), true, ((mkRat (171373) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [162, 163, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (188103) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [53, 21, 6, 73, 153, 160, 150], ⟨areaIndex (3, 5, 9), true, ((mkRat (26361) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 24, 149, 147, 167, 27, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (161051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [58, 169, 75, 8, 58], ⟨areaIndex (0, 4, 5), false, ((mkRat (8133) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [63, 171, 17, 157, 15, 44, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (99483) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [63, 171, 17, 157, 16, 155, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (7599) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [105, 163, 28, 24, 158, 35, 44], ⟨areaIndex (4, 6, 7), true, ((mkRat (107207) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [105, 163, 28, 24, 148, 37, 155], ⟨areaIndex (4, 6, 9), true, ((mkRat (129609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [92, 43, 163, 162, 0, 1, 73], ⟨areaIndex (0, 1, 6), true, ((mkRat (11551) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [92, 43, 163, 162, 7, 75], ⟨areaIndex (0, 4, 6), true, ((mkRat (158957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [68, 173, 175, 43, 7, 8, 166], ⟨areaIndex (0, 3, 6), true, ((mkRat (67201) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [68, 50, 47, 155, 151, 29, 30], ⟨areaIndex (2, 3, 9), true, ((mkRat (13667) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (698723472749) 1000000000000))⟩, ⟨.seed (.floor (1, 2, 4) true), ((mkRat (118653837029) 1000000000000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (21585627997) 50000000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [168, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (46169) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [54, 24, 177], ⟨areaIndex (0, 3, 6), false, ((mkRat (663261) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [170, 8, 16], ⟨areaIndex (0, 3, 9), true, ((mkRat (63561) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [171, 178, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (25813) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 176, 174], ⟨areaIndex (4, 5, 9), true, ((mkRat (344193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [169, 15, 44, 8, 172], ⟨areaIndex (3, 5, 7), true, ((mkRat (191213) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [78, 19, 37, 3, 148, 166, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (113811) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [168, 17, 24, 165, 22, 10, 56], ⟨areaIndex (2, 3, 6), true, ((mkRat (156849) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [78, 17, 26, 10, 24, 184, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (139731) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [169, 17, 43, 10, 189, 106, 63], ⟨areaIndex (3, 5, 6), true, ((mkRat (71937) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [38, 6, 17, 29, 10, 33, 182], ⟨areaIndex (2, 5, 8), true, ((mkRat (14947) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [191, 6, 106], ⟨areaIndex (0, 2, 8), true, ((mkRat (45059) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [186, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (377213) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [188, 22, 24], ⟨areaIndex (1, 2, 3), true, ((mkRat (342849) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [189, 190, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (75321) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [53, 21, 6, 73, 183, 187, 180], ⟨areaIndex (3, 5, 9), true, ((mkRat (26577) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 24, 179, 177, 184, 27, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (2518) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [58, 195, 75, 8, 58], ⟨areaIndex (0, 4, 5), false, ((mkRat (520113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [63, 197, 17, 178, 15, 44, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (99489) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [63, 197, 17, 178, 16, 185, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (12197) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [105, 190, 28, 24, 148, 37, 185], ⟨areaIndex (4, 6, 9), true, ((mkRat (26017) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [92, 43, 190, 189, 0, 1, 73], ⟨areaIndex (0, 1, 6), true, ((mkRat (92413) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [92, 43, 190, 189, 7, 75], ⟨areaIndex (0, 4, 6), true, ((mkRat (158989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [68, 199, 175, 43, 7, 8, 193], ⟨areaIndex (0, 3, 6), true, ((mkRat (168083) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [68, 50, 47, 185, 181, 29, 30], ⟨areaIndex (2, 3, 9), true, ((mkRat (54703) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (698723472749) 1000000000000))⟩, ⟨.seed (.floor (1, 2, 4) true), ((mkRat (118653837029) 1000000000000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (21585627997) 50000000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [194, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (115457) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [196, 8, 16], ⟨areaIndex (0, 3, 9), true, ((mkRat (63777) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [197, 203, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (413141) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 201, 200], ⟨areaIndex (4, 5, 9), true, ((mkRat (69011) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [195, 15, 44, 8, 198], ⟨areaIndex (3, 5, 7), true, ((mkRat (191431) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [78, 19, 37, 3, 148, 193, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (56971) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [194, 17, 24, 192, 22, 10, 56], ⟨areaIndex (2, 3, 6), true, ((mkRat (78431) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [78, 17, 26, 10, 24, 208, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (69873) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [195, 17, 43, 10, 213, 106, 63], ⟨areaIndex (3, 5, 6), true, ((mkRat (71961) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [210, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (377431) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [212, 22, 24], ⟨areaIndex (1, 2, 3), true, ((mkRat (171431) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [213, 214, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (94167) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [53, 21, 6, 73, 207, 211, 205], ⟨areaIndex (3, 5, 9), true, ((mkRat (66537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 24, 204, 202, 208, 27, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (161167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [58, 217, 75, 8, 58], ⟨areaIndex (0, 4, 5), false, ((mkRat (10401) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [63, 219, 17, 203, 15, 44, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (39797) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [63, 219, 17, 203, 16, 209, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (122069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [105, 214, 28, 24, 148, 37, 209], ⟨areaIndex (4, 6, 9), true, ((mkRat (4069) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [92, 43, 214, 213, 0, 1, 73], ⟨areaIndex (0, 1, 6), true, ((mkRat (184827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [92, 43, 214, 213, 7, 75], ⟨areaIndex (0, 4, 6), true, ((mkRat (158993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [68, 221, 175, 43, 7, 8, 215], ⟨areaIndex (0, 3, 6), true, ((mkRat (1681) 5000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [68, 50, 47, 209, 206, 29, 30], ⟨areaIndex (2, 3, 9), true, ((mkRat (54707) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (698723472749) 1000000000000))⟩, ⟨.seed (.floor (1, 2, 4) true), ((mkRat (118653837029) 1000000000000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (21585627997) 50000000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [216, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (230923) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [218, 8, 16], ⟨areaIndex (0, 3, 9), true, ((mkRat (159537) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [219, 225, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (10329) 25000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 223, 222], ⟨areaIndex (4, 5, 9), true, ((mkRat (345277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [217, 15, 44, 8, 220], ⟨areaIndex (3, 5, 7), true, ((mkRat (95733) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [78, 19, 37, 3, 148, 215, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (22793) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [78, 17, 26, 10, 24, 230, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (34937) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [217, 17, 43, 10, 234, 106, 63], ⟨areaIndex (3, 5, 6), true, ((mkRat (143929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [232, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (188733) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [234, 235, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (376677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [53, 21, 6, 73, 229, 233, 227], ⟨areaIndex (3, 5, 9), true, ((mkRat (133103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 24, 226, 224, 230, 27, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (161169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [58, 237, 75, 8, 58], ⟨areaIndex (0, 4, 5), false, ((mkRat (520041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [63, 239, 17, 225, 15, 44, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (99493) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [63, 239, 17, 225, 16, 231, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (24419) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [105, 235, 28, 24, 148, 37, 231], ⟨areaIndex (4, 6, 9), true, ((mkRat (130239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [92, 43, 235, 234, 7, 75], ⟨areaIndex (0, 4, 6), true, ((mkRat (79497) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [68, 50, 47, 231, 228, 29, 30], ⟨areaIndex (2, 3, 9), true, ((mkRat (21883) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [238, 8, 16], ⟨areaIndex (0, 3, 9), true, ((mkRat (319103) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 243, 242], ⟨areaIndex (4, 5, 9), true, ((mkRat (172667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [237, 15, 44, 8, 240], ⟨areaIndex (3, 5, 7), true, ((mkRat (191471) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [78, 19, 37, 3, 148, 236, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (7123) 62500))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [237, 17, 43, 10, 234, 106, 63], ⟨areaIndex (3, 5, 6), true, ((mkRat (14393) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [248, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (377471) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [234, 250, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (188339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [53, 21, 6, 73, 246, 249, 245], ⟨areaIndex (3, 5, 9), true, ((mkRat (33277) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [63, 239, 17, 244, 16, 247, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (122101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [105, 250, 28, 24, 148, 37, 247], ⟨areaIndex (4, 6, 9), true, ((mkRat (16281) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [68, 241, 175, 43, 7, 8, 251], ⟨areaIndex (0, 3, 6), true, ((mkRat (168103) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [72, 254, 255, 43, 46, 49, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (13369) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [253, 8, 16], ⟨areaIndex (0, 3, 9), true, ((mkRat (79777) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 255, 254], ⟨areaIndex (4, 5, 9), true, ((mkRat (345349) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [252, 17, 43, 10, 234, 106, 63], ⟨areaIndex (3, 5, 6), true, ((mkRat (143931) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [234, 260, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (376679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [58, 261, 75, 8, 58], ⟨areaIndex (0, 4, 5), false, ((mkRat (520039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [59, 248, 15, 8, 17, 38, 257], ⟨areaIndex (5, 6, 8), true, ((mkRat (5989) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [63, 239, 17, 244, 16, 259, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (122103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [105, 260, 28, 24, 148, 37, 259], ⟨areaIndex (4, 6, 9), true, ((mkRat (521) 4000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [43, 239, 263], ⟨areaIndex (4, 5, 8), true, ((mkRat (373949) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [43, 265, 264], ⟨areaIndex (4, 5, 9), true, ((mkRat (345353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [261, 15, 44, 8, 262], ⟨areaIndex (3, 5, 7), true, ((mkRat (11967) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [268, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (5898) 15625))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 269 (0, 3, 7) true, [((mkRat (-5898) 15625), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 10 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 30 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 40 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 27 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 6 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 266 (4, 5, 8) true, [((mkRat (-373949) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 47 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 42 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 43 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 15 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 24 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 256 (0, 3, 6) true, [((mkRat (-168103) 500000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 258 (0, 3, 9) true, [((mkRat (-79777) 250000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 262 (0, 4, 5) false, [((mkRat (520039) 1000000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 38 (3, 6, 8) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 44 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 267 (4, 5, 9) true, [((mkRat (-345353) 1000000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩],
    [⟨0, 2, true, ((mkRat (52037) 500000))⟩,
    ⟨1, 9, true, ((mkRat (235627) 500000))⟩,
    ⟨2, 11, true, ((mkRat (93517) 125000))⟩,
    ⟨3, 1, false, ((mkRat (111693) 125000))⟩,
    ⟨4, 10, false, ((mkRat (440149) 500000))⟩,
    ⟨5, 0, false, ((mkRat (941053) 1000000))⟩,
    ⟨6, 1, true, ((mkRat (436003) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (261) 500))⟩,
    ⟨8, 13, false, ((mkRat (842379) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (434791) 500000))⟩,
    ⟨10, 6, true, ((mkRat (122261) 500000))⟩,
    ⟨11, 5, true, ((mkRat (58183) 500000))⟩,
    ⟨12, 4, true, ((mkRat (44917) 200000))⟩,
    ⟨13, 7, false, ((mkRat (715403) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (180827) 500000))⟩,
    ⟨15, 13, true, ((mkRat (93071) 250000))⟩,
    ⟨16, 4, false, ((mkRat (141373) 250000))⟩,
    ⟨17, 6, false, ((mkRat (20443) 31250))⟩,
    ⟨18, 3, false, ((mkRat (42611) 200000))⟩,
    ⟨18, 8, true, ((mkRat (901149) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (102417) 200000))⟩,
    ⟨2, 11, true, ((mkRat (374163) 500000))⟩,
    ⟨5, 0, false, ((mkRat (470491) 500000))⟩,
    ⟨7, 10, true, ((mkRat (522013) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (84223) 100000))⟩,
    ⟨9, 12, false, ((mkRat (54141) 62500))⟩,
    ⟨10, 6, true, ((mkRat (61143) 250000))⟩,
    ⟨13, 7, false, ((mkRat (357661) 500000))⟩,
    ⟨15, 13, true, ((mkRat (186201) 500000))⟩,
    ⟨19, 12, true, ((mkRat (256053) 500000))⟩,
    ⟨20, 3, true, ((mkRat (6177) 62500))⟩,
    ⟨7, 10, true, ((mkRat (261013) 500000))⟩,
    ⟨9, 12, false, ((mkRat (433081) 500000))⟩,
    ⟨10, 6, true, ((mkRat (15287) 62500))⟩,
    ⟨13, 7, false, ((mkRat (715311) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (213283) 1000000))⟩,
    ⟨18, 8, true, ((mkRat (22529) 25000))⟩,
    ⟨19, 12, true, ((mkRat (512117) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (470491) 500000)), ((mkRat (436003) 1000000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (6177) 62500), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (141373) 250000)), ((mkRat (58183) 500000), (mkRat (213283) 1000000)), ((mkRat (15287) 62500), (mkRat (20443) 31250)), ((mkRat (180827) 500000), (mkRat (715311) 1000000)), ((mkRat (22529) 25000), 1), ((mkRat (235627) 500000), (mkRat (880997) 1000000)), ((mkRat (261013) 500000), (mkRat (440149) 500000)), ((mkRat (374163) 500000), 1), ((mkRat (512117) 1000000), (mkRat (433081) 500000)), ((mkRat (186201) 500000), (mkRat (84223) 100000))]⟩⟩

def bittt_node_rpmpmmpppmmmpmStage0Input : Box := [((mkRat (436101) 1000000), (mkRat (953391) 1000000)), ((mkRat (108449) 250000), (mkRat (893753) 1000000)), ((mkRat (52021) 500000), (mkRat (399429) 1000000)), ((mkRat (97519) 1000000), (mkRat (4263) 20000)), ((mkRat (224307) 1000000), (mkRat (663921) 1000000)), ((mkRat (58159) 500000), (mkRat (214319) 1000000)), ((mkRat (225503) 1000000), (mkRat (191199) 250000)), ((mkRat (320079) 1000000), (mkRat (420577) 500000)), ((mkRat (449957) 500000), 1), ((mkRat (449641) 1000000), (mkRat (2203) 2500)), ((mkRat (105491) 250000), (mkRat (440171) 500000)), ((mkRat (709743) 1000000), 1), ((mkRat (108597) 250000), (mkRat (440171) 500000)), ((mkRat (176327) 500000), (mkRat (426311) 500000))]

def bittt_node_rpmpmmpppmmmpmStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpppmmmpmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmpmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmpmStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmStage0Facts0
theorem bittt_node_rpmpmmpppmmmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts0 bittt_node_rpmpmmpppmmmpmStage0SignData1 = some bittt_node_rpmpmmpppmmmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmpmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmpmStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmStage0Facts1
theorem bittt_node_rpmpmmpppmmmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts1 bittt_node_rpmpmmpppmmmpmStage0SignData2 = some bittt_node_rpmpmmpppmmmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmpmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmpmStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmStage0Facts2
theorem bittt_node_rpmpmmpppmmmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts2 bittt_node_rpmpmmpppmmmpmStage0SignData3 = some bittt_node_rpmpmmpppmmmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmpmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmpmStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmStage0Facts3
theorem bittt_node_rpmpmmpppmmmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts3 bittt_node_rpmpmmpppmmmpmStage0SignData4 = some bittt_node_rpmpmmpppmmmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmpmStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpppmmmpmStage0Facts5 : List SFact := bittt_node_rpmpmmpppmmmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmStage0Facts4
theorem bittt_node_rpmpmmpppmmmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts4 bittt_node_rpmpmmpppmmmpmStage0SignData5 = some bittt_node_rpmpmmpppmmmpmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0SignData6 : List SignStep := (bittt_node_rpmpmmpppmmmpmStage0.signs.drop 40).take 1
def bittt_node_rpmpmmpppmmmpmStage0Facts6 : List SFact := bittt_node_rpmpmmpppmmmpmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmStage0Facts5
theorem bittt_node_rpmpmmpppmmmpmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts5 bittt_node_rpmpmmpppmmmpmStage0SignData6 = some bittt_node_rpmpmmpppmmmpmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts0 bittt_node_rpmpmmpppmmmpmStage0.signs = some bittt_node_rpmpmmpppmmmpmStage0Facts6 := by
  let chunks := bittt_node_rpmpmmpppmmmpmStage0SignData1 ++ (bittt_node_rpmpmmpppmmmpmStage0SignData2 ++ (bittt_node_rpmpmmpppmmmpmStage0SignData3 ++ (bittt_node_rpmpmmpppmmmpmStage0SignData4 ++ (bittt_node_rpmpmmpppmmmpmStage0SignData5 ++ (bittt_node_rpmpmmpppmmmpmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts0 steps = some bittt_node_rpmpmmpppmmmpmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmpmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmStage0Signs5_checked (bittt_node_rpmpmmpppmmmpmStage0Signs6_checked))))))

theorem bittt_node_rpmpmmpppmmmpmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage0.area.seeds (56,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Seeds_checked : bittt_node_rpmpmmpppmmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmStage0Seeds0_checked, bittt_node_rpmpmmpppmmmpmStage0Seeds1_checked, bittt_node_rpmpmmpppmmmpmStage0Seeds2_checked, bittt_node_rpmpmmpppmmmpmStage0Seeds3_checked, bittt_node_rpmpmmpppmmmpmStage0Seeds4_checked, bittt_node_rpmpmmpppmmmpmStage0Seeds5_checked, bittt_node_rpmpmmpppmmmpmStage0Seeds6_checked, bittt_node_rpmpmmpppmmmpmStage0Seeds7_checked]

def bittt_node_rpmpmmpppmmmpmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (18297234173) 20000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (3572498103) 20000000000))⟩,
    ⟨47, true, ((mkRat (35604311) 50000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (113192534693) 1000000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (88529148663) 500000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (312188013523) 1000000000000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (852096066423) 1000000000000))⟩,
    ⟨13, false, ((mkRat (953391) 1000000))⟩,
    ⟨18, false, ((mkRat (419655069861) 500000000000))⟩,
    ⟨23, false, ((mkRat (356990867037) 1000000000000))⟩,
    ⟨34, false, ((mkRat (494926964101) 500000000000))⟩,
    ⟨37, false, ((mkRat (196892786903) 250000000000))⟩,
    ⟨38, false, ((mkRat (119512252689) 125000000000))⟩,
    ⟨48, false, ((mkRat (811128572383) 1000000000000))⟩,
    ⟨247, false, ((mkRat (2156328231) 2500000000))⟩,
    ⟨358, false, ((mkRat (346759713643) 500000000000))⟩,
    ⟨457, false, ((mkRat (391221900321) 500000000000))⟩,
    ⟨458, false, ((mkRat (345883297143) 500000000000))⟩,
    ⟨345, false, ((mkRat (71823) 100000))⟩,
    ⟨45, false, ((mkRat (308927) 500000))⟩,
    ⟨459, false, ((mkRat (149111) 250000))⟩,
    ⟨17, true, ((mkRat (262733) 500000))⟩,
    ⟨15, true, ((mkRat (18) 125))⟩,
    ⟨45, true, ((mkRat (192117) 1000000))⟩,
    ⟨58, true, ((mkRat (7181) 62500))⟩,
    ⟨134, true, ((mkRat (107813) 1000000))⟩,
    ⟨346, true, ((mkRat (120791) 1000000))⟩,
    ⟨134, true, ((mkRat (68441) 500000))⟩,
    ⟨46, true, ((mkRat (15077) 100000))⟩,
    ⟨147, true, ((mkRat (105803) 1000000))⟩,
    ⟨357, true, ((mkRat (18307) 125000))⟩,
    ⟨245, true, ((mkRat (54677) 500000))⟩,
    ⟨257, true, ((mkRat (125357) 1000000))⟩,
    ⟨346, true, ((mkRat (6149) 50000))⟩,
    ⟨356, true, ((mkRat (128979) 1000000))⟩,
    ⟨16, true, ((mkRat (155379) 1000000))⟩,
    ⟨245, true, ((mkRat (22333) 200000))⟩,
    ⟨359, true, ((mkRat (3137) 31250))⟩,
    ⟨468, true, ((mkRat (99901) 1000000))⟩,
    ⟨89, true, ((mkRat (4741) 40000))⟩,
    ⟨345, false, ((mkRat (704737) 1000000))⟩,
    ⟨36, true, ((mkRat (314979) 1000000))⟩,
    ⟨37, true, ((mkRat (41557) 125000))⟩,
    ⟨39, true, ((mkRat (17899) 62500))⟩,
    ⟨48, true, ((mkRat (343671) 1000000))⟩,
    ⟨78, true, ((mkRat (12181) 40000))⟩,
    ⟨345, true, ((mkRat (344959) 1000000))⟩,
    ⟨26, false, ((mkRat (21509) 31250))⟩,
    ⟨346, true, ((mkRat (2101) 15625))⟩,
    ⟨468, true, ((mkRat (29553) 200000))⟩,
    ⟨359, true, ((mkRat (119129) 1000000))⟩,
    ⟨45, false, ((mkRat (110379) 200000))⟩,
    ⟨135, false, ((mkRat (665917) 1000000))⟩,
    ⟨58, true, ((mkRat (11791) 100000))⟩,
    ⟨145, true, ((mkRat (99693) 1000000))⟩,
    ⟨149, true, ((mkRat (98439) 1000000))⟩,
    ⟨567, true, ((mkRat (614) 3125))⟩,
    ⟨569, true, ((mkRat (4573) 40000))⟩,
    ⟨467, true, ((mkRat (212137) 1000000))⟩,
    ⟨469, true, ((mkRat (120029) 1000000))⟩,
    ⟨16, true, ((mkRat (182041) 1000000))⟩,
    ⟨149, true, ((mkRat (49891) 500000))⟩,
    ⟨36, true, ((mkRat (327839) 1000000))⟩,
    ⟨239, true, ((mkRat (102991) 1000000))⟩,
    ⟨39, true, ((mkRat (305129) 1000000))⟩,
    ⟨345, true, ((mkRat (356443) 1000000))⟩,
    ⟨459, true, ((mkRat (163677) 500000))⟩,
    ⟨17, true, ((mkRat (66311) 125000))⟩,
    ⟨15, true, ((mkRat (144593) 1000000))⟩,
    ⟨346, true, ((mkRat (13631) 100000))⟩,
    ⟨139, true, ((mkRat (53699) 500000))⟩,
    ⟨46, true, ((mkRat (2467) 15625))⟩,
    ⟨147, true, ((mkRat (53351) 500000))⟩,
    ⟨357, true, ((mkRat (17701) 100000))⟩,
    ⟨356, true, ((mkRat (140253) 1000000))⟩,
    ⟨37, true, ((mkRat (36301) 100000))⟩,
    ⟨48, true, ((mkRat (398653) 1000000))⟩,
    ⟨345, true, ((mkRat (369563) 1000000))⟩,
    ⟨359, true, ((mkRat (125533) 1000000))⟩,
    ⟨468, true, ((mkRat (15833) 100000))⟩,
    ⟨45, false, ((mkRat (527291) 1000000))⟩,
    ⟨145, true, ((mkRat (99799) 1000000))⟩,
    ⟨567, true, ((mkRat (198113) 1000000))⟩,
    ⟨569, true, ((mkRat (119869) 1000000))⟩,
    ⟨467, true, ((mkRat (13299) 62500))⟩,
    ⟨469, true, ((mkRat (127157) 1000000))⟩,
    ⟨16, true, ((mkRat (182289) 1000000))⟩,
    ⟨149, true, ((mkRat (24949) 250000))⟩,
    ⟨36, true, ((mkRat (166593) 500000))⟩,
    ⟨48, true, ((mkRat (204609) 500000))⟩,
    ⟨459, true, ((mkRat (170013) 500000))⟩,
    ⟨17, true, ((mkRat (533359) 1000000))⟩,
    ⟨15, true, ((mkRat (36233) 250000))⟩,
    ⟨346, true, ((mkRat (68539) 500000))⟩,
    ⟨46, true, ((mkRat (158097) 1000000))⟩,
    ⟨147, true, ((mkRat (106717) 1000000))⟩,
    ⟨357, true, ((mkRat (2931) 15625))⟩,
    ⟨346, true, ((mkRat (137409) 1000000))⟩,
    ⟨356, true, ((mkRat (141917) 1000000))⟩,
    ⟨37, true, ((mkRat (23349) 62500))⟩,
    ⟨48, true, ((mkRat (409427) 1000000))⟩,
    ⟨345, true, ((mkRat (186163) 500000))⟩,
    ⟨468, true, ((mkRat (159429) 1000000))⟩,
    ⟨45, false, ((mkRat (32783) 62500))⟩,
    ⟨567, true, ((mkRat (2477) 12500))⟩,
    ⟨569, true, ((mkRat (60661) 500000))⟩,
    ⟨467, true, ((mkRat (42559) 200000))⟩,
    ⟨469, true, ((mkRat (128947) 1000000))⟩,
    ⟨16, true, ((mkRat (45609) 250000))⟩,
    ⟨46, true, ((mkRat (158187) 1000000))⟩,
    ⟨36, true, ((mkRat (83623) 250000))⟩,
    ⟨48, true, ((mkRat (51327) 125000))⟩,
    ⟨459, true, ((mkRat (343269) 1000000))⟩,
    ⟨17, true, ((mkRat (33397) 62500))⟩,
    ⟨15, true, ((mkRat (145049) 1000000))⟩,
    ⟨357, true, ((mkRat (94531) 500000))⟩,
    ⟨346, true, ((mkRat (34391) 250000))⟩,
    ⟨356, true, ((mkRat (8891) 62500))⟩,
    ⟨37, true, ((mkRat (187531) 500000))⟩,
    ⟨345, true, ((mkRat (18641) 50000))⟩,
    ⟨468, true, ((mkRat (79787) 500000))⟩,
    ⟨45, false, ((mkRat (262017) 500000))⟩,
    ⟨567, true, ((mkRat (198181) 1000000))⟩,
    ⟨569, true, ((mkRat (60847) 500000))⟩,
    ⟨469, true, ((mkRat (129403) 1000000))⟩,
    ⟨16, true, ((mkRat (18247) 100000))⟩,
    ⟨46, true, ((mkRat (158229) 1000000))⟩,
    ⟨36, true, ((mkRat (33469) 100000))⟩,
    ⟨48, true, ((mkRat (410803) 1000000))⟩,
    ⟨459, true, ((mkRat (344097) 1000000))⟩,
    ⟨17, true, ((mkRat (534491) 1000000))⟩,
    ⟨15, true, ((mkRat (29013) 200000))⟩,
    ⟨357, true, ((mkRat (189327) 1000000))⟩,
    ⟨346, true, ((mkRat (27517) 200000))⟩,
    ⟨356, true, ((mkRat (35579) 250000))⟩,
    ⟨37, true, ((mkRat (375327) 1000000))⟩,
    ⟨345, true, ((mkRat (372901) 1000000))⟩,
    ⟨468, true, ((mkRat (159599) 1000000))⟩,
    ⟨45, false, ((mkRat (523953) 1000000))⟩,
    ⟨567, true, ((mkRat (198191) 1000000))⟩,
    ⟨569, true, ((mkRat (121789) 1000000))⟩,
    ⟨469, true, ((mkRat (129519) 1000000))⟩,
    ⟨16, true, ((mkRat (7299) 40000))⟩,
    ⟨46, true, ((mkRat (31647) 200000))⟩,
    ⟨36, true, ((mkRat (83683) 250000))⟩,
    ⟨48, true, ((mkRat (205417) 500000))⟩,
    ⟨459, true, ((mkRat (86077) 250000))⟩,
    ⟨357, true, ((mkRat (189371) 1000000))⟩,
    ⟨346, true, ((mkRat (34397) 250000))⟩,
    ⟨356, true, ((mkRat (71163) 500000))⟩,
    ⟨37, true, ((mkRat (375371) 1000000))⟩,
    ⟨345, true, ((mkRat (186457) 500000))⟩,
    ⟨468, true, ((mkRat (159603) 1000000))⟩,
    ⟨45, false, ((mkRat (26197) 50000))⟩,
    ⟨567, true, ((mkRat (12387) 62500))⟩,
    ⟨569, true, ((mkRat (121813) 1000000))⟩,
    ⟨469, true, ((mkRat (129549) 1000000))⟩,
    ⟨46, true, ((mkRat (39559) 250000))⟩,
    ⟨36, true, ((mkRat (167369) 500000))⟩,
    ⟨678, true, ((mkRat (133399) 1000000))⟩,
    ⟨48, true, ((mkRat (410839) 1000000))⟩,
    ⟨459, true, ((mkRat (172181) 500000))⟩,
    ⟨17, true, ((mkRat (13363) 25000))⟩,
    ⟨15, true, ((mkRat (145069) 1000000))⟩,
    ⟨357, true, ((mkRat (94689) 500000))⟩,
    ⟨359, true, ((mkRat (127671) 1000000))⟩,
    ⟨346, true, ((mkRat (137589) 1000000))⟩,
    ⟨356, true, ((mkRat (142327) 1000000))⟩,
    ⟨37, true, ((mkRat (187689) 500000))⟩,
    ⟨345, true, ((mkRat (93229) 250000))⟩,
    ⟨45, false, ((mkRat (261969) 500000))⟩,
    ⟨568, true, ((mkRat (59867) 500000))⟩,
    ⟨569, true, ((mkRat (121819) 1000000))⟩,
    ⟨469, true, ((mkRat (32389) 250000))⟩,
    ⟨16, true, ((mkRat (45619) 250000))⟩,
    ⟨69, true, ((mkRat (15677) 125000))⟩,
    ⟨36, true, ((mkRat (334739) 1000000))⟩,
    ⟨16, false, ((mkRat (131413) 250000))⟩,
    ⟨458, true, ((mkRat (372337) 1000000))⟩,
    ⟨459, true, ((mkRat (551) 1600))⟩,
    ⟨357, true, ((mkRat (189379) 1000000))⟩,
    ⟨37, true, ((mkRat (375379) 1000000))⟩,
    ⟨46, false, ((mkRat (32069) 62500))⟩,
    ⟨569, true, ((mkRat (121821) 1000000))⟩,
    ⟨469, true, ((mkRat (64779) 500000))⟩,
    ⟨459, true, ((mkRat (344379) 1000000))⟩,
    ⟨469, true, ((mkRat (129559) 1000000))⟩,
    ⟨39, true, ((mkRat (314969) 1000000))⟩,
    ⟨49, true, ((mkRat (413211) 1000000))⟩,
    ⟨459, true, ((mkRat (17219) 50000))⟩]
theorem bittt_node_rpmpmmpppmmmpmStage0Records_eq : bittt_node_rpmpmmpppmmmpmStage0Records = bittt_node_rpmpmmpppmmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmpmStage0Area0_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Area1_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Area2_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Area3_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Area4_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Area5_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Area6_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Area7_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Area8_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Area9_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Area10_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Area11_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Area12_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Area13_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Area14_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records (168,4) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Area_checked :
    bittt_node_rpmpmmpppmmmpmStage0.area.check .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 4)] bittt_node_rpmpmmpppmmmpmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmStage0Area0_checked, bittt_node_rpmpmmpppmmmpmStage0Area1_checked, bittt_node_rpmpmmpppmmmpmStage0Area2_checked, bittt_node_rpmpmmpppmmmpmStage0Area3_checked, bittt_node_rpmpmmpppmmmpmStage0Area4_checked, bittt_node_rpmpmmpppmmmpmStage0Area5_checked, bittt_node_rpmpmmpppmmmpmStage0Area6_checked, bittt_node_rpmpmmpppmmmpmStage0Area7_checked, bittt_node_rpmpmmpppmmmpmStage0Area8_checked, bittt_node_rpmpmmpppmmmpmStage0Area9_checked, bittt_node_rpmpmmpppmmmpmStage0Area10_checked, bittt_node_rpmpmmpppmmmpmStage0Area11_checked, bittt_node_rpmpmmpppmmmpmStage0Area12_checked, bittt_node_rpmpmmpppmmmpmStage0Area13_checked, bittt_node_rpmpmmpppmmmpmStage0Area14_checked]

theorem bittt_node_rpmpmmpppmmmpmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors (32,1)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Factors_checked : bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmStage0Factors0_checked, bittt_node_rpmpmmpppmmmpmStage0Factors1_checked, bittt_node_rpmpmmpppmmmpmStage0Factors2_checked, bittt_node_rpmpmmpppmmmpmStage0Factors3_checked, bittt_node_rpmpmmpppmmmpmStage0Factors4_checked]

def bittt_node_rpmpmmpppmmmpmStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmpmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (953391) 1000000)), ((mkRat (108449) 250000), (mkRat (893753) 1000000)), ((mkRat (20811) 200000), (mkRat (399429) 1000000)), ((mkRat (97519) 1000000), (mkRat (4263) 20000)), ((mkRat (224307) 1000000), (mkRat (663921) 1000000)), ((mkRat (58159) 500000), (mkRat (214319) 1000000)), ((mkRat (225503) 1000000), (mkRat (191199) 250000)), ((mkRat (320079) 1000000), (mkRat (420577) 500000)), ((mkRat (449957) 500000), 1), ((mkRat (469019) 1000000), (mkRat (2203) 2500)), ((mkRat (241399) 500000), (mkRat (440171) 500000)), ((mkRat (737907) 1000000), 1), ((mkRat (108597) 250000), (mkRat (440171) 500000)), ((mkRat (176327) 500000), (mkRat (426311) 500000))]
theorem bittt_node_rpmpmmpppmmmpmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0CutData1 = some bittt_node_rpmpmmpppmmmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmpmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (944341) 1000000)), ((mkRat (108483) 250000), (mkRat (893733) 1000000)), ((mkRat (20811) 200000), (mkRat (399429) 1000000)), ((mkRat (48773) 500000), (mkRat (4263) 20000)), ((mkRat (224307) 1000000), (mkRat (663921) 1000000)), ((mkRat (58159) 500000), (mkRat (214319) 1000000)), ((mkRat (225503) 1000000), (mkRat (191199) 250000)), ((mkRat (320079) 1000000), (mkRat (420577) 500000)), ((mkRat (449957) 500000), 1), ((mkRat (469019) 1000000), (mkRat (2203) 2500)), ((mkRat (241399) 500000), (mkRat (220083) 250000)), ((mkRat (737907) 1000000), 1), ((mkRat (108597) 250000), (mkRat (440171) 500000)), ((mkRat (176327) 500000), (mkRat (426311) 500000))]
theorem bittt_node_rpmpmmpppmmmpmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0CutBox1 bittt_node_rpmpmmpppmmmpmStage0CutData2 = some bittt_node_rpmpmmpppmmmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmpmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (944341) 1000000)), ((mkRat (108483) 250000), (mkRat (893733) 1000000)), ((mkRat (20811) 200000), (mkRat (399429) 1000000)), ((mkRat (48773) 500000), (mkRat (4263) 20000)), ((mkRat (224307) 1000000), (mkRat (663921) 1000000)), ((mkRat (58159) 500000), (mkRat (214319) 1000000)), ((mkRat (225503) 1000000), (mkRat (47339) 62500)), ((mkRat (320079) 1000000), (mkRat (79611) 100000)), ((mkRat (449957) 500000), 1), ((mkRat (469019) 1000000), (mkRat (2203) 2500)), ((mkRat (518893) 1000000), (mkRat (220083) 250000)), ((mkRat (737907) 1000000), 1), ((mkRat (108597) 250000), (mkRat (220083) 250000)), ((mkRat (176327) 500000), (mkRat (426311) 500000))]
theorem bittt_node_rpmpmmpppmmmpmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0CutBox2 bittt_node_rpmpmmpppmmmpmStage0CutData3 = some bittt_node_rpmpmmpppmmmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmpmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (944341) 1000000)), ((mkRat (108483) 250000), (mkRat (893733) 1000000)), ((mkRat (20811) 200000), (mkRat (399429) 1000000)), ((mkRat (48773) 500000), (mkRat (4263) 20000)), ((mkRat (56087) 250000), (mkRat (663921) 1000000)), ((mkRat (5817) 50000), (mkRat (214319) 1000000)), ((mkRat (116017) 500000), (mkRat (374567) 500000)), ((mkRat (320079) 1000000), (mkRat (79611) 100000)), ((mkRat (449957) 500000), 1), ((mkRat (469019) 1000000), (mkRat (2203) 2500)), ((mkRat (518893) 1000000), (mkRat (220083) 250000)), ((mkRat (737907) 1000000), 1), ((mkRat (108597) 250000), (mkRat (220083) 250000)), ((mkRat (176327) 500000), (mkRat (426303) 500000))]
theorem bittt_node_rpmpmmpppmmmpmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0CutBox3 bittt_node_rpmpmmpppmmmpmStage0CutData4 = some bittt_node_rpmpmmpppmmmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmpmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (944341) 1000000)), ((mkRat (108483) 250000), (mkRat (893733) 1000000)), ((mkRat (20811) 200000), (mkRat (399429) 1000000)), ((mkRat (48773) 500000), (mkRat (4263) 20000)), ((mkRat (56087) 250000), (mkRat (569621) 1000000)), ((mkRat (5817) 50000), (mkRat (214319) 1000000)), ((mkRat (116017) 500000), (mkRat (333809) 500000)), ((mkRat (358883) 1000000), (mkRat (724903) 1000000)), ((mkRat (449957) 500000), 1), ((mkRat (469019) 1000000), (mkRat (2203) 2500)), ((mkRat (518893) 1000000), (mkRat (220083) 250000)), ((mkRat (737907) 1000000), 1), ((mkRat (108597) 250000), (mkRat (220083) 250000)), ((mkRat (360169) 1000000), (mkRat (426303) 500000))]
theorem bittt_node_rpmpmmpppmmmpmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0CutBox4 bittt_node_rpmpmmpppmmmpmStage0CutData5 = some bittt_node_rpmpmmpppmmmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmpmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (944341) 1000000)), ((mkRat (108483) 250000), (mkRat (893733) 1000000)), ((mkRat (20811) 200000), (mkRat (399429) 1000000)), ((mkRat (48773) 500000), (mkRat (213121) 1000000)), ((mkRat (56087) 250000), (mkRat (569621) 1000000)), ((mkRat (5817) 50000), (mkRat (107147) 500000)), ((mkRat (116017) 500000), (mkRat (654561) 1000000)), ((mkRat (358883) 1000000), (mkRat (724903) 1000000)), ((mkRat (899963) 1000000), 1), ((mkRat (469019) 1000000), (mkRat (2203) 2500)), ((mkRat (518893) 1000000), (mkRat (220083) 250000)), ((mkRat (737907) 1000000), 1), ((mkRat (56043) 125000), (mkRat (220083) 250000)), ((mkRat (360169) 1000000), (mkRat (426303) 500000))]
theorem bittt_node_rpmpmmpppmmmpmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0CutBox5 bittt_node_rpmpmmpppmmmpmStage0CutData6 = some bittt_node_rpmpmmpppmmmpmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0CutData7 : List Cut := (bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmpmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (944341) 1000000)), ((mkRat (108483) 250000), (mkRat (893733) 1000000)), ((mkRat (20811) 200000), (mkRat (399411) 1000000)), ((mkRat (98481) 1000000), (mkRat (213121) 1000000)), ((mkRat (56087) 250000), (mkRat (569621) 1000000)), ((mkRat (5817) 50000), (mkRat (107147) 500000)), ((mkRat (116017) 500000), (mkRat (654561) 1000000)), ((mkRat (358883) 1000000), (mkRat (724903) 1000000)), ((mkRat (899963) 1000000), 1), ((mkRat (469019) 1000000), (mkRat (220263) 250000)), ((mkRat (518893) 1000000), (mkRat (220083) 250000)), ((mkRat (747993) 1000000), 1), ((mkRat (7944) 15625), (mkRat (220083) 250000)), ((mkRat (360169) 1000000), (mkRat (426303) 500000))]
theorem bittt_node_rpmpmmpppmmmpmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0CutBox6 bittt_node_rpmpmmpppmmmpmStage0CutData7 = some bittt_node_rpmpmmpppmmmpmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0CutData8 : List Cut := (bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmpmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (941111) 1000000)), ((mkRat (433983) 1000000), (mkRat (893733) 1000000)), ((mkRat (20811) 200000), (mkRat (399411) 1000000)), ((mkRat (98481) 1000000), (mkRat (213121) 1000000)), ((mkRat (56087) 250000), (mkRat (569621) 1000000)), ((mkRat (5817) 50000), (mkRat (107147) 500000)), ((mkRat (116017) 500000), (mkRat (654561) 1000000)), ((mkRat (358883) 1000000), (mkRat (724903) 1000000)), ((mkRat (899963) 1000000), 1), ((mkRat (469019) 1000000), (mkRat (220263) 250000)), ((mkRat (259919) 500000), (mkRat (220083) 250000)), ((mkRat (747993) 1000000), 1), ((mkRat (7944) 15625), (mkRat (880309) 1000000)), ((mkRat (360169) 1000000), (mkRat (421377) 500000))]
theorem bittt_node_rpmpmmpppmmmpmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0CutBox7 bittt_node_rpmpmmpppmmmpmStage0CutData8 = some bittt_node_rpmpmmpppmmmpmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0CutData9 : List Cut := (bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmpmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (941111) 1000000)), ((mkRat (433983) 1000000), (mkRat (893733) 1000000)), ((mkRat (20811) 200000), (mkRat (399411) 1000000)), ((mkRat (98481) 1000000), (mkRat (213121) 1000000)), ((mkRat (28049) 125000), (mkRat (569621) 1000000)), ((mkRat (5817) 50000), (mkRat (107147) 500000)), ((mkRat (242909) 1000000), (mkRat (654561) 1000000)), ((mkRat (180007) 500000), (mkRat (44783) 62500)), ((mkRat (899963) 1000000), 1), ((mkRat (469019) 1000000), (mkRat (220263) 250000)), ((mkRat (259919) 500000), (mkRat (220083) 250000)), ((mkRat (747993) 1000000), 1), ((mkRat (7944) 15625), (mkRat (438263) 500000)), ((mkRat (360169) 1000000), (mkRat (421377) 500000))]
theorem bittt_node_rpmpmmpppmmmpmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0CutBox8 bittt_node_rpmpmmpppmmmpmStage0CutData9 = some bittt_node_rpmpmmpppmmmpmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0CutData10 : List Cut := (bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmmmpmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (941111) 1000000)), ((mkRat (433983) 1000000), (mkRat (893733) 1000000)), ((mkRat (20811) 200000), (mkRat (399411) 1000000)), ((mkRat (98481) 1000000), (mkRat (213121) 1000000)), ((mkRat (28049) 125000), (mkRat (569609) 1000000)), ((mkRat (5817) 50000), (mkRat (26697) 125000)), ((mkRat (242909) 1000000), (mkRat (65441) 100000)), ((mkRat (180007) 500000), (mkRat (44783) 62500)), ((mkRat (900799) 1000000), 1), ((mkRat (469019) 1000000), (mkRat (220263) 250000)), ((mkRat (259919) 500000), (mkRat (220083) 250000)), ((mkRat (747993) 1000000), 1), ((mkRat (7944) 15625), (mkRat (438263) 500000)), ((mkRat (5748) 15625), (mkRat (421377) 500000))]
theorem bittt_node_rpmpmmpppmmmpmStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0CutBox9 bittt_node_rpmpmmpppmmmpmStage0CutData10 = some bittt_node_rpmpmmpppmmmpmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0CutData11 : List Cut := (bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmmmpmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (941111) 1000000)), ((mkRat (433983) 1000000), (mkRat (893733) 1000000)), ((mkRat (20811) 200000), (mkRat (398789) 1000000)), ((mkRat (98481) 1000000), (mkRat (213121) 1000000)), ((mkRat (28049) 125000), (mkRat (569609) 1000000)), ((mkRat (5817) 50000), (mkRat (26697) 125000)), ((mkRat (242909) 1000000), (mkRat (65441) 100000)), ((mkRat (180007) 500000), (mkRat (44783) 62500)), ((mkRat (900799) 1000000), 1), ((mkRat (469111) 1000000), (mkRat (220263) 250000)), ((mkRat (259919) 500000), (mkRat (880309) 1000000)), ((mkRat (748091) 1000000), 1), ((mkRat (255303) 500000), (mkRat (438263) 500000)), ((mkRat (5748) 15625), (mkRat (421377) 500000))]
theorem bittt_node_rpmpmmpppmmmpmStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0CutBox10 bittt_node_rpmpmmpppmmmpmStage0CutData11 = some bittt_node_rpmpmmpppmmmpmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0CutData12 : List Cut := (bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmmmpmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (941077) 1000000)), ((mkRat (217721) 500000), (mkRat (446797) 500000)), ((mkRat (20811) 200000), (mkRat (398789) 1000000)), ((mkRat (98819) 1000000), (mkRat (213121) 1000000)), ((mkRat (28049) 125000), (mkRat (569609) 1000000)), ((mkRat (5817) 50000), (mkRat (26697) 125000)), ((mkRat (242909) 1000000), (mkRat (65441) 100000)), ((mkRat (180007) 500000), (mkRat (44783) 62500)), ((mkRat (900799) 1000000), 1), ((mkRat (469111) 1000000), (mkRat (880997) 1000000)), ((mkRat (259919) 500000), (mkRat (880309) 1000000)), ((mkRat (748091) 1000000), 1), ((mkRat (255303) 500000), (mkRat (438263) 500000)), ((mkRat (5748) 15625), (mkRat (421377) 500000))]
theorem bittt_node_rpmpmmpppmmmpmStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0CutBox11 bittt_node_rpmpmmpppmmmpmStage0CutData12 = some bittt_node_rpmpmmpppmmmpmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0CutData13 : List Cut := (bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmmmpmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (941077) 1000000)), ((mkRat (217721) 500000), (mkRat (446797) 500000)), ((mkRat (20811) 200000), (mkRat (398789) 1000000)), ((mkRat (98819) 1000000), (mkRat (213121) 1000000)), ((mkRat (224517) 1000000), (mkRat (569609) 1000000)), ((mkRat (5817) 50000), (mkRat (26697) 125000)), ((mkRat (122173) 500000), (mkRat (65441) 100000)), ((mkRat (180007) 500000), (mkRat (44783) 62500)), ((mkRat (900799) 1000000), 1), ((mkRat (469111) 1000000), (mkRat (880997) 1000000)), ((mkRat (32511) 62500), (mkRat (880309) 1000000)), ((mkRat (748091) 1000000), 1), ((mkRat (255303) 500000), (mkRat (869987) 1000000)), ((mkRat (5748) 15625), (mkRat (33697) 40000))]
theorem bittt_node_rpmpmmpppmmmpmStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0CutBox12 bittt_node_rpmpmmpppmmmpmStage0CutData13 = some bittt_node_rpmpmmpppmmmpmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0CutData14 : List Cut := (bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmmmpmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (941077) 1000000)), ((mkRat (217721) 500000), (mkRat (446797) 500000)), ((mkRat (20811) 200000), (mkRat (398789) 1000000)), ((mkRat (98819) 1000000), (mkRat (53273) 250000)), ((mkRat (224517) 1000000), (mkRat (35591) 62500)), ((mkRat (5817) 50000), (mkRat (26697) 125000)), ((mkRat (122173) 500000), (mkRat (65441) 100000)), ((mkRat (90041) 250000), (mkRat (178893) 250000)), ((mkRat (900799) 1000000), 1), ((mkRat (469111) 1000000), (mkRat (880997) 1000000)), ((mkRat (32511) 62500), (mkRat (880309) 1000000)), ((mkRat (748091) 1000000), 1), ((mkRat (255303) 500000), (mkRat (869987) 1000000)), ((mkRat (3681) 10000), (mkRat (33697) 40000))]
theorem bittt_node_rpmpmmpppmmmpmStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0CutBox13 bittt_node_rpmpmmpppmmmpmStage0CutData14 = some bittt_node_rpmpmmpppmmmpmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage0CutData15 : List Cut := (bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpppmmmpmStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (941077) 1000000)), ((mkRat (217721) 500000), (mkRat (446797) 500000)), ((mkRat (20811) 200000), (mkRat (398563) 1000000)), ((mkRat (98819) 1000000), (mkRat (53273) 250000)), ((mkRat (224517) 1000000), (mkRat (35591) 62500)), ((mkRat (5817) 50000), (mkRat (213301) 1000000)), ((mkRat (122173) 500000), (mkRat (654383) 1000000)), ((mkRat (90041) 250000), (mkRat (178893) 250000)), ((mkRat (225279) 250000), 1), ((mkRat (469111) 1000000), (mkRat (880997) 1000000)), ((mkRat (32511) 62500), (mkRat (880309) 1000000)), ((mkRat (748091) 1000000), 1), ((mkRat (510953) 1000000), (mkRat (869987) 1000000)), ((mkRat (3681) 10000), (mkRat (33697) 40000))]
theorem bittt_node_rpmpmmpppmmmpmStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0CutBox14 bittt_node_rpmpmmpppmmmpmStage0CutData15 = some bittt_node_rpmpmmpppmmmpmStage0CutBox15 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates = some bittt_node_rpmpmmpppmmmpmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmpmStage0CutData1 ++ (bittt_node_rpmpmmpppmmmpmStage0CutData2 ++ (bittt_node_rpmpmmpppmmmpmStage0CutData3 ++ (bittt_node_rpmpmmpppmmmpmStage0CutData4 ++ (bittt_node_rpmpmmpppmmmpmStage0CutData5 ++ (bittt_node_rpmpmmpppmmmpmStage0CutData6 ++ (bittt_node_rpmpmmpppmmmpmStage0CutData7 ++ (bittt_node_rpmpmmpppmmmpmStage0CutData8 ++ (bittt_node_rpmpmmpppmmmpmStage0CutData9 ++ (bittt_node_rpmpmmpppmmmpmStage0CutData10 ++ (bittt_node_rpmpmmpppmmmpmStage0CutData11 ++ (bittt_node_rpmpmmpppmmmpmStage0CutData12 ++ (bittt_node_rpmpmmpppmmmpmStage0CutData13 ++ (bittt_node_rpmpmmpppmmmpmStage0CutData14 ++ (bittt_node_rpmpmmpppmmmpmStage0CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmpmStage0CutBox15 = bittt_node_rpmpmmpppmmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0Input updates = some bittt_node_rpmpmmpppmmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage0Cut14_checked (bittt_node_rpmpmmpppmmmpmStage0Cut15_checked))))))))))))))))

theorem bittt_node_rpmpmmpppmmmpmStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmmpmStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmmpmStage0Input bittt_node_rpmpmmpppmmmpmStage0Facts6 bittt_node_rpmpmmpppmmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmpmStage0Factors_checked bittt_node_rpmpmmpppmmmpmStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmmpmStage0_checked : bittt_node_rpmpmmpppmmmpmStage0.check .bittt bittt_node_rpmpmmpppmmmpmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmpmStage0Signs_checked bittt_node_rpmpmmpppmmmpmStage0Area_checked (bittt_node_rpmpmmpppmmmpmStage0Records_eq ▸ bittt_node_rpmpmmpppmmmpmStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmmpmStage1Input : Box := [((mkRat (347) 500), (mkRat (941077) 1000000)), ((mkRat (217721) 500000), (mkRat (446797) 500000)), ((mkRat (20811) 200000), (mkRat (398563) 1000000)), ((mkRat (98819) 1000000), (mkRat (53273) 250000)), ((mkRat (224517) 1000000), (mkRat (35591) 62500)), ((mkRat (5817) 50000), (mkRat (213301) 1000000)), ((mkRat (122173) 500000), (mkRat (654383) 1000000)), ((mkRat (90041) 250000), (mkRat (178893) 250000)), ((mkRat (225279) 250000), 1), ((mkRat (469111) 1000000), (mkRat (880997) 1000000)), ((mkRat (32511) 62500), (mkRat (880309) 1000000)), ((mkRat (748091) 1000000), 1), ((mkRat (510953) 1000000), (mkRat (869987) 1000000)), ((mkRat (3681) 10000), (mkRat (33697) 40000))]

def bittt_node_rpmpmmpppmmmpmStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpppmmmpmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmpmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmpmStage1Facts1 : List SFact := bittt_node_rpmpmmpppmmmpmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmStage1Facts0
theorem bittt_node_rpmpmmpppmmmpmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts0 bittt_node_rpmpmmpppmmmpmStage1SignData1 = some bittt_node_rpmpmmpppmmmpmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmpmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmpmStage1Facts2 : List SFact := bittt_node_rpmpmmpppmmmpmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmStage1Facts1
theorem bittt_node_rpmpmmpppmmmpmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts1 bittt_node_rpmpmmpppmmmpmStage1SignData2 = some bittt_node_rpmpmmpppmmmpmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmpmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmpmStage1Facts3 : List SFact := bittt_node_rpmpmmpppmmmpmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmStage1Facts2
theorem bittt_node_rpmpmmpppmmmpmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts2 bittt_node_rpmpmmpppmmmpmStage1SignData3 = some bittt_node_rpmpmmpppmmmpmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmpmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmpmStage1Facts4 : List SFact := bittt_node_rpmpmmpppmmmpmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmStage1Facts3
theorem bittt_node_rpmpmmpppmmmpmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts3 bittt_node_rpmpmmpppmmmpmStage1SignData4 = some bittt_node_rpmpmmpppmmmpmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmpmStage1.signs.drop 32).take 8
def bittt_node_rpmpmmpppmmmpmStage1Facts5 : List SFact := bittt_node_rpmpmmpppmmmpmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmStage1Facts4
theorem bittt_node_rpmpmmpppmmmpmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts4 bittt_node_rpmpmmpppmmmpmStage1SignData5 = some bittt_node_rpmpmmpppmmmpmStage1Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage1SignData6 : List SignStep := (bittt_node_rpmpmmpppmmmpmStage1.signs.drop 40).take 1
def bittt_node_rpmpmmpppmmmpmStage1Facts6 : List SFact := bittt_node_rpmpmmpppmmmpmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmStage1Facts5
theorem bittt_node_rpmpmmpppmmmpmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts5 bittt_node_rpmpmmpppmmmpmStage1SignData6 = some bittt_node_rpmpmmpppmmmpmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts0 bittt_node_rpmpmmpppmmmpmStage1.signs = some bittt_node_rpmpmmpppmmmpmStage1Facts6 := by
  let chunks := bittt_node_rpmpmmpppmmmpmStage1SignData1 ++ (bittt_node_rpmpmmpppmmmpmStage1SignData2 ++ (bittt_node_rpmpmmpppmmmpmStage1SignData3 ++ (bittt_node_rpmpmmpppmmmpmStage1SignData4 ++ (bittt_node_rpmpmmpppmmmpmStage1SignData5 ++ (bittt_node_rpmpmmpppmmmpmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmpmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts0 steps = some bittt_node_rpmpmmpppmmmpmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmpmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmStage1Signs4_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmStage1Signs5_checked (bittt_node_rpmpmmpppmmmpmStage1Signs6_checked))))))

theorem bittt_node_rpmpmmpppmmmpmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Seeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage1.area.seeds (64,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Seeds_checked : bittt_node_rpmpmmpppmmmpmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmStage1Seeds0_checked, bittt_node_rpmpmmpppmmmpmStage1Seeds1_checked, bittt_node_rpmpmmpppmmmpmStage1Seeds2_checked, bittt_node_rpmpmmpppmmmpmStage1Seeds3_checked, bittt_node_rpmpmmpppmmmpmStage1Seeds4_checked, bittt_node_rpmpmmpppmmmpmStage1Seeds5_checked, bittt_node_rpmpmmpppmmmpmStage1Seeds6_checked, bittt_node_rpmpmmpppmmmpmStage1Seeds7_checked, bittt_node_rpmpmmpppmmmpmStage1Seeds8_checked]

def bittt_node_rpmpmmpppmmmpmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (42394031) 250000000))⟩,
    ⟨17, true, ((mkRat (78171813) 125000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (217721) 500000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (228767353301) 250000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (44766065827) 250000000000))⟩,
    ⟨47, true, ((mkRat (178345646819) 250000000000))⟩,
    ⟨48, true, ((mkRat (76771) 250000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (56266845483) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (143646662277) 500000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (420470380369) 500000000000))⟩,
    ⟨13, false, ((mkRat (941077) 1000000))⟩,
    ⟨17, false, ((mkRat (941077) 1000000))⟩,
    ⟨18, false, ((mkRat (828438552793) 1000000000000))⟩,
    ⟨26, false, ((mkRat (79928855721) 125000000000))⟩,
    ⟨34, false, ((mkRat (197943477791) 200000000000))⟩,
    ⟨37, false, ((mkRat (39361568731) 50000000000))⟩,
    ⟨38, false, ((mkRat (11823413579) 12500000000))⟩,
    ⟨45, false, ((mkRat (27897969877) 50000000000))⟩,
    ⟨47, false, ((mkRat (953642920091) 1000000000000))⟩,
    ⟨48, false, ((mkRat (806383395471) 1000000000000))⟩,
    ⟨124, false, ((mkRat (105331403) 250000000))⟩,
    ⟨137, false, ((mkRat (388471) 500000))⟩,
    ⟨247, false, ((mkRat (861121853131) 1000000000000))⟩,
    ⟨358, false, ((mkRat (55465577) 80000000))⟩,
    ⟨457, false, ((mkRat (390689581683) 500000000000))⟩,
    ⟨458, false, ((mkRat (3452857267) 5000000000))⟩,
    ⟨36, false, ((mkRat (678501) 1000000))⟩,
    ⟨345, false, ((mkRat (358827) 500000))⟩,
    ⟨459, false, ((mkRat (29769) 50000))⟩,
    ⟨15, true, ((mkRat (31173) 200000))⟩,
    ⟨28, true, ((mkRat (334191) 1000000))⟩,
    ⟨45, true, ((mkRat (96189) 500000))⟩,
    ⟨58, true, ((mkRat (22989) 200000))⟩,
    ⟨346, true, ((mkRat (7737) 62500))⟩,
    ⟨134, true, ((mkRat (137711) 1000000))⟩,
    ⟨46, true, ((mkRat (151767) 1000000))⟩,
    ⟨147, true, ((mkRat (52993) 500000))⟩,
    ⟨257, true, ((mkRat (16397) 125000))⟩,
    ⟨357, true, ((mkRat (4089) 25000))⟩,
    ⟨236, true, ((mkRat (18343) 125000))⟩,
    ⟨346, true, ((mkRat (799) 6250))⟩,
    ⟨356, true, ((mkRat (26279) 200000))⟩,
    ⟨167, true, ((mkRat (29457) 200000))⟩,
    ⟨245, true, ((mkRat (113229) 1000000))⟩,
    ⟨258, true, ((mkRat (146113) 1000000))⟩,
    ⟨359, true, ((mkRat (50673) 500000))⟩,
    ⟨468, true, ((mkRat (3381) 31250))⟩,
    ⟨89, true, ((mkRat (14859) 125000))⟩,
    ⟨345, false, ((mkRat (35217) 50000))⟩,
    ⟨36, true, ((mkRat (63479) 200000))⟩,
    ⟨37, true, ((mkRat (8739) 25000))⟩,
    ⟨39, true, ((mkRat (143673) 500000))⟩,
    ⟨48, true, ((mkRat (352959) 1000000))⟩,
    ⟨78, true, ((mkRat (38109) 125000))⟩,
    ⟨123, true, ((mkRat (41593) 125000))⟩,
    ⟨345, true, ((mkRat (70447) 200000))⟩,
    ⟨234, true, ((mkRat (97851) 500000))⟩,
    ⟨346, true, ((mkRat (219) 1600))⟩,
    ⟨468, true, ((mkRat (30441) 200000))⟩,
    ⟨359, true, ((mkRat (60633) 500000))⟩,
    ⟨45, false, ((mkRat (544483) 1000000))⟩,
    ⟨135, false, ((mkRat (41049) 62500))⟩,
    ⟨58, true, ((mkRat (59001) 500000))⟩,
    ⟨145, true, ((mkRat (12477) 125000))⟩,
    ⟨157, false, ((mkRat (810513) 1000000))⟩,
    ⟨149, true, ((mkRat (98619) 1000000))⟩,
    ⟨567, true, ((mkRat (197319) 1000000))⟩,
    ⟨569, true, ((mkRat (114451) 1000000))⟩,
    ⟨467, true, ((mkRat (106873) 500000))⟩,
    ⟨469, true, ((mkRat (120461) 1000000))⟩,
    ⟨236, true, ((mkRat (30273) 200000))⟩,
    ⟨16, true, ((mkRat (184571) 1000000))⟩,
    ⟨149, true, ((mkRat (99911) 1000000))⟩,
    ⟨36, true, ((mkRat (33113) 100000))⟩,
    ⟨239, true, ((mkRat (105223) 1000000))⟩,
    ⟨234, true, ((mkRat (56027) 250000))⟩,
    ⟨36, false, ((mkRat (331753) 500000))⟩,
    ⟨28, true, ((mkRat (71423) 200000))⟩,
    ⟨39, true, ((mkRat (153633) 500000))⟩,
    ⟨123, true, ((mkRat (67473) 200000))⟩,
    ⟨345, true, ((mkRat (36127) 100000))⟩,
    ⟨459, true, ((mkRat (40989) 125000))⟩,
    ⟨346, true, ((mkRat (27777) 200000))⟩,
    ⟨46, true, ((mkRat (79379) 500000))⟩,
    ⟨147, true, ((mkRat (13363) 125000))⟩,
    ⟨357, true, ((mkRat (45061) 250000))⟩,
    ⟨139, true, ((mkRat (111039) 1000000))⟩,
    ⟨236, true, ((mkRat (155869) 1000000))⟩,
    ⟨356, true, ((mkRat (142027) 1000000))⟩,
    ⟨258, true, ((mkRat (29883) 200000))⟩,
    ⟨28, true, ((mkRat (360417) 1000000))⟩,
    ⟨37, true, ((mkRat (91561) 250000))⟩,
    ⟨48, true, ((mkRat (403963) 1000000))⟩,
    ⟨123, true, ((mkRat (341869) 1000000))⟩,
    ⟨345, true, ((mkRat (46739) 125000))⟩,
    ⟨359, true, ((mkRat (12821) 100000))⟩,
    ⟨468, true, ((mkRat (160209) 1000000))⟩,
    ⟨45, false, ((mkRat (261403) 500000))⟩,
    ⟨145, true, ((mkRat (24981) 250000))⟩,
    ⟨567, true, ((mkRat (49733) 250000))⟩,
    ⟨569, true, ((mkRat (30023) 250000))⟩,
    ⟨467, true, ((mkRat (53601) 250000))⟩,
    ⟨469, true, ((mkRat (127757) 1000000))⟩,
    ⟨16, true, ((mkRat (184751) 1000000))⟩,
    ⟨149, true, ((mkRat (49963) 500000))⟩,
    ⟨36, true, ((mkRat (83703) 250000))⟩,
    ⟨239, true, ((mkRat (27151) 250000))⟩,
    ⟨234, true, ((mkRat (115127) 500000))⟩,
    ⟨36, false, ((mkRat (331663) 500000))⟩,
    ⟨39, true, ((mkRat (31421) 100000))⟩,
    ⟨48, true, ((mkRat (411967) 1000000))⟩,
    ⟨459, true, ((mkRat (340849) 1000000))⟩,
    ⟨346, true, ((mkRat (4357) 31250))⟩,
    ⟨46, true, ((mkRat (31781) 200000))⟩,
    ⟨147, true, ((mkRat (53459) 500000))⟩,
    ⟨357, true, ((mkRat (94983) 500000))⟩,
    ⟨139, true, ((mkRat (112793) 1000000))⟩,
    ⟨236, true, ((mkRat (78373) 500000))⟩,
    ⟨346, true, ((mkRat (69807) 500000))⟩,
    ⟨356, true, ((mkRat (17949) 125000))⟩,
    ⟨258, true, ((mkRat (29891) 200000))⟩,
    ⟨28, true, ((mkRat (360457) 1000000))⟩,
    ⟨37, true, ((mkRat (187983) 500000))⟩,
    ⟨48, true, ((mkRat (206057) 500000))⟩,
    ⟨123, true, ((mkRat (171373) 500000))⟩,
    ⟨345, true, ((mkRat (188103) 500000))⟩,
    ⟨359, true, ((mkRat (26361) 200000))⟩,
    ⟨468, true, ((mkRat (161051) 1000000))⟩,
    ⟨45, false, ((mkRat (8133) 15625))⟩,
    ⟨567, true, ((mkRat (99483) 500000))⟩,
    ⟨569, true, ((mkRat (7599) 62500))⟩,
    ⟨467, true, ((mkRat (107207) 500000))⟩,
    ⟨469, true, ((mkRat (129609) 1000000))⟩,
    ⟨16, true, ((mkRat (11551) 62500))⟩,
    ⟨46, true, ((mkRat (158957) 1000000))⟩,
    ⟨36, true, ((mkRat (67201) 200000))⟩,
    ⟨239, true, ((mkRat (13667) 125000))⟩,
    ⟨234, true, ((mkRat (46169) 200000))⟩,
    ⟨36, false, ((mkRat (663261) 1000000))⟩,
    ⟨39, true, ((mkRat (63561) 200000))⟩,
    ⟨48, true, ((mkRat (25813) 62500))⟩,
    ⟨459, true, ((mkRat (344193) 1000000))⟩,
    ⟨357, true, ((mkRat (191213) 1000000))⟩,
    ⟨139, true, ((mkRat (113811) 1000000))⟩,
    ⟨236, true, ((mkRat (156849) 1000000))⟩,
    ⟨346, true, ((mkRat (139731) 1000000))⟩,
    ⟨356, true, ((mkRat (71937) 500000))⟩,
    ⟨258, true, ((mkRat (14947) 100000))⟩,
    ⟨28, true, ((mkRat (45059) 125000))⟩,
    ⟨37, true, ((mkRat (377213) 1000000))⟩,
    ⟨123, true, ((mkRat (342849) 1000000))⟩,
    ⟨345, true, ((mkRat (75321) 200000))⟩,
    ⟨359, true, ((mkRat (26577) 200000))⟩,
    ⟨468, true, ((mkRat (2518) 15625))⟩,
    ⟨45, false, ((mkRat (520113) 1000000))⟩,
    ⟨567, true, ((mkRat (99489) 500000))⟩,
    ⟨569, true, ((mkRat (12197) 100000))⟩,
    ⟨469, true, ((mkRat (26017) 200000))⟩,
    ⟨16, true, ((mkRat (92413) 500000))⟩,
    ⟨46, true, ((mkRat (158989) 1000000))⟩,
    ⟨36, true, ((mkRat (168083) 500000))⟩,
    ⟨239, true, ((mkRat (54703) 500000))⟩,
    ⟨234, true, ((mkRat (115457) 500000))⟩,
    ⟨39, true, ((mkRat (63777) 200000))⟩,
    ⟨48, true, ((mkRat (413141) 1000000))⟩,
    ⟨459, true, ((mkRat (69011) 200000))⟩,
    ⟨357, true, ((mkRat (191431) 1000000))⟩,
    ⟨139, true, ((mkRat (56971) 500000))⟩,
    ⟨236, true, ((mkRat (78431) 500000))⟩,
    ⟨346, true, ((mkRat (69873) 500000))⟩,
    ⟨356, true, ((mkRat (71961) 500000))⟩,
    ⟨37, true, ((mkRat (377431) 1000000))⟩,
    ⟨123, true, ((mkRat (171431) 500000))⟩,
    ⟨345, true, ((mkRat (94167) 250000))⟩,
    ⟨359, true, ((mkRat (66537) 500000))⟩,
    ⟨468, true, ((mkRat (161167) 1000000))⟩,
    ⟨45, false, ((mkRat (10401) 20000))⟩,
    ⟨567, true, ((mkRat (39797) 200000))⟩,
    ⟨569, true, ((mkRat (122069) 1000000))⟩,
    ⟨469, true, ((mkRat (4069) 31250))⟩,
    ⟨16, true, ((mkRat (184827) 1000000))⟩,
    ⟨46, true, ((mkRat (158993) 1000000))⟩,
    ⟨36, true, ((mkRat (1681) 5000))⟩,
    ⟨239, true, ((mkRat (54707) 500000))⟩,
    ⟨234, true, ((mkRat (230923) 1000000))⟩,
    ⟨39, true, ((mkRat (159537) 500000))⟩,
    ⟨48, true, ((mkRat (10329) 25000))⟩,
    ⟨459, true, ((mkRat (345277) 1000000))⟩,
    ⟨357, true, ((mkRat (95733) 500000))⟩,
    ⟨139, true, ((mkRat (22793) 200000))⟩,
    ⟨346, true, ((mkRat (34937) 250000))⟩,
    ⟨356, true, ((mkRat (143929) 1000000))⟩,
    ⟨37, true, ((mkRat (188733) 500000))⟩,
    ⟨345, true, ((mkRat (376677) 1000000))⟩,
    ⟨359, true, ((mkRat (133103) 1000000))⟩,
    ⟨468, true, ((mkRat (161169) 1000000))⟩,
    ⟨45, false, ((mkRat (520041) 1000000))⟩,
    ⟨567, true, ((mkRat (99493) 500000))⟩,
    ⟨569, true, ((mkRat (24419) 200000))⟩,
    ⟨469, true, ((mkRat (130239) 1000000))⟩,
    ⟨46, true, ((mkRat (79497) 500000))⟩,
    ⟨239, true, ((mkRat (21883) 200000))⟩,
    ⟨39, true, ((mkRat (319103) 1000000))⟩,
    ⟨459, true, ((mkRat (172667) 500000))⟩,
    ⟨357, true, ((mkRat (191471) 1000000))⟩,
    ⟨139, true, ((mkRat (7123) 62500))⟩,
    ⟨356, true, ((mkRat (14393) 100000))⟩,
    ⟨37, true, ((mkRat (377471) 1000000))⟩,
    ⟨345, true, ((mkRat (188339) 500000))⟩,
    ⟨359, true, ((mkRat (33277) 250000))⟩,
    ⟨569, true, ((mkRat (122101) 1000000))⟩,
    ⟨469, true, ((mkRat (16281) 125000))⟩,
    ⟨36, true, ((mkRat (168103) 500000))⟩,
    ⟨678, true, ((mkRat (13369) 100000))⟩,
    ⟨39, true, ((mkRat (79777) 250000))⟩,
    ⟨459, true, ((mkRat (345349) 1000000))⟩,
    ⟨356, true, ((mkRat (143931) 1000000))⟩,
    ⟨345, true, ((mkRat (376679) 1000000))⟩,
    ⟨45, false, ((mkRat (520039) 1000000))⟩,
    ⟨568, true, ((mkRat (5989) 50000))⟩,
    ⟨569, true, ((mkRat (122103) 1000000))⟩,
    ⟨469, true, ((mkRat (521) 4000))⟩,
    ⟨458, true, ((mkRat (373949) 1000000))⟩,
    ⟨459, true, ((mkRat (345353) 1000000))⟩,
    ⟨357, true, ((mkRat (11967) 62500))⟩,
    ⟨37, true, ((mkRat (5898) 15625))⟩]
theorem bittt_node_rpmpmmpppmmmpmStage1Records_eq : bittt_node_rpmpmmpppmmmpmStage1Records = bittt_node_rpmpmmpppmmmpmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmpmStage1Area0_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area1_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area2_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area3_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area4_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area5_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area6_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area7_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area8_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area9_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area10_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area11_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area12_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area13_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area14_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area15_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area16_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records (192,8) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Area_checked :
    bittt_node_rpmpmmpppmmmpmStage1.area.check .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmpmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 8)] bittt_node_rpmpmmpppmmmpmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmpmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmStage1Area0_checked, bittt_node_rpmpmmpppmmmpmStage1Area1_checked, bittt_node_rpmpmmpppmmmpmStage1Area2_checked, bittt_node_rpmpmmpppmmmpmStage1Area3_checked, bittt_node_rpmpmmpppmmmpmStage1Area4_checked, bittt_node_rpmpmmpppmmmpmStage1Area5_checked, bittt_node_rpmpmmpppmmmpmStage1Area6_checked, bittt_node_rpmpmmpppmmmpmStage1Area7_checked, bittt_node_rpmpmmpppmmmpmStage1Area8_checked, bittt_node_rpmpmmpppmmmpmStage1Area9_checked, bittt_node_rpmpmmpppmmmpmStage1Area10_checked, bittt_node_rpmpmmpppmmmpmStage1Area11_checked, bittt_node_rpmpmmpppmmmpmStage1Area12_checked, bittt_node_rpmpmmpppmmmpmStage1Area13_checked, bittt_node_rpmpmmpppmmmpmStage1Area14_checked, bittt_node_rpmpmmpppmmmpmStage1Area15_checked, bittt_node_rpmpmmpppmmmpmStage1Area16_checked]

theorem bittt_node_rpmpmmpppmmmpmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmStage1.coordinate.factors (16,5)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Factors_checked : bittt_node_rpmpmmpppmmmpmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmStage1Factors0_checked, bittt_node_rpmpmmpppmmmpmStage1Factors1_checked, bittt_node_rpmpmmpppmmmpmStage1Factors2_checked]

def bittt_node_rpmpmmpppmmmpmStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmmmpmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmpmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (941077) 1000000)), ((mkRat (217721) 500000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (98819) 1000000), (mkRat (53273) 250000)), ((mkRat (224517) 1000000), (mkRat (35591) 62500)), ((mkRat (5817) 50000), (mkRat (213301) 1000000)), ((mkRat (122173) 500000), (mkRat (654383) 1000000)), ((mkRat (90041) 250000), (mkRat (178893) 250000)), ((mkRat (225279) 250000), 1), ((mkRat (235627) 500000), (mkRat (880997) 1000000)), ((mkRat (32511) 62500), (mkRat (440149) 500000)), ((mkRat (93517) 125000), 1), ((mkRat (510953) 1000000), (mkRat (869987) 1000000)), ((mkRat (3681) 10000), (mkRat (33697) 40000))]
theorem bittt_node_rpmpmmpppmmmpmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1CutData1 = some bittt_node_rpmpmmpppmmmpmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage1CutData2 : List Cut := (bittt_node_rpmpmmpppmmmpmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmpmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (941053) 1000000)), ((mkRat (436003) 1000000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (98819) 1000000), (mkRat (53273) 250000)), ((mkRat (224517) 1000000), (mkRat (35591) 62500)), ((mkRat (5817) 50000), (mkRat (213301) 1000000)), ((mkRat (122173) 500000), (mkRat (654383) 1000000)), ((mkRat (90041) 250000), (mkRat (178893) 250000)), ((mkRat (225279) 250000), 1), ((mkRat (235627) 500000), (mkRat (880997) 1000000)), ((mkRat (261) 500), (mkRat (440149) 500000)), ((mkRat (93517) 125000), 1), ((mkRat (510953) 1000000), (mkRat (434791) 500000)), ((mkRat (3681) 10000), (mkRat (842379) 1000000))]
theorem bittt_node_rpmpmmpppmmmpmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage1CutBox1 bittt_node_rpmpmmpppmmmpmStage1CutData2 = some bittt_node_rpmpmmpppmmmpmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage1CutData3 : List Cut := (bittt_node_rpmpmmpppmmmpmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmpmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (941053) 1000000)), ((mkRat (436003) 1000000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (98819) 1000000), (mkRat (53273) 250000)), ((mkRat (44917) 200000), (mkRat (35591) 62500)), ((mkRat (58183) 500000), (mkRat (213301) 1000000)), ((mkRat (122261) 500000), (mkRat (654383) 1000000)), ((mkRat (180827) 500000), (mkRat (715403) 1000000)), ((mkRat (225279) 250000), 1), ((mkRat (235627) 500000), (mkRat (880997) 1000000)), ((mkRat (261) 500), (mkRat (440149) 500000)), ((mkRat (93517) 125000), 1), ((mkRat (510953) 1000000), (mkRat (434791) 500000)), ((mkRat (3681) 10000), (mkRat (842379) 1000000))]
theorem bittt_node_rpmpmmpppmmmpmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage1CutBox2 bittt_node_rpmpmmpppmmmpmStage1CutData3 = some bittt_node_rpmpmmpppmmmpmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage1CutData4 : List Cut := (bittt_node_rpmpmmpppmmmpmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmpmStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (941053) 1000000)), ((mkRat (436003) 1000000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (98819) 1000000), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (141373) 250000)), ((mkRat (58183) 500000), (mkRat (213301) 1000000)), ((mkRat (122261) 500000), (mkRat (20443) 31250)), ((mkRat (180827) 500000), (mkRat (715403) 1000000)), ((mkRat (901149) 1000000), 1), ((mkRat (235627) 500000), (mkRat (880997) 1000000)), ((mkRat (261) 500), (mkRat (440149) 500000)), ((mkRat (93517) 125000), 1), ((mkRat (510953) 1000000), (mkRat (434791) 500000)), ((mkRat (93071) 250000), (mkRat (842379) 1000000))]
theorem bittt_node_rpmpmmpppmmmpmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage1CutBox3 bittt_node_rpmpmmpppmmmpmStage1CutData4 = some bittt_node_rpmpmmpppmmmpmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage1CutData5 : List Cut := (bittt_node_rpmpmmpppmmmpmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmpmStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (470491) 500000)), ((mkRat (436003) 1000000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (98819) 1000000), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (141373) 250000)), ((mkRat (58183) 500000), (mkRat (213301) 1000000)), ((mkRat (122261) 500000), (mkRat (20443) 31250)), ((mkRat (180827) 500000), (mkRat (715403) 1000000)), ((mkRat (901149) 1000000), 1), ((mkRat (235627) 500000), (mkRat (880997) 1000000)), ((mkRat (522013) 1000000), (mkRat (440149) 500000)), ((mkRat (374163) 500000), 1), ((mkRat (102417) 200000), (mkRat (434791) 500000)), ((mkRat (93071) 250000), (mkRat (84223) 100000))]
theorem bittt_node_rpmpmmpppmmmpmStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage1CutBox4 bittt_node_rpmpmmpppmmmpmStage1CutData5 = some bittt_node_rpmpmmpppmmmpmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage1CutData6 : List Cut := (bittt_node_rpmpmmpppmmmpmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmpmStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (470491) 500000)), ((mkRat (436003) 1000000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (98819) 1000000), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (141373) 250000)), ((mkRat (58183) 500000), (mkRat (213301) 1000000)), ((mkRat (61143) 250000), (mkRat (20443) 31250)), ((mkRat (180827) 500000), (mkRat (357661) 500000)), ((mkRat (901149) 1000000), 1), ((mkRat (235627) 500000), (mkRat (880997) 1000000)), ((mkRat (522013) 1000000), (mkRat (440149) 500000)), ((mkRat (374163) 500000), 1), ((mkRat (256053) 500000), (mkRat (54141) 62500)), ((mkRat (186201) 500000), (mkRat (84223) 100000))]
theorem bittt_node_rpmpmmpppmmmpmStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage1CutBox5 bittt_node_rpmpmmpppmmmpmStage1CutData6 = some bittt_node_rpmpmmpppmmmpmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage1CutData7 : List Cut := (bittt_node_rpmpmmpppmmmpmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmpmStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (470491) 500000)), ((mkRat (436003) 1000000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (6177) 62500), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (141373) 250000)), ((mkRat (58183) 500000), (mkRat (213301) 1000000)), ((mkRat (15287) 62500), (mkRat (20443) 31250)), ((mkRat (180827) 500000), (mkRat (715311) 1000000)), ((mkRat (901149) 1000000), 1), ((mkRat (235627) 500000), (mkRat (880997) 1000000)), ((mkRat (261013) 500000), (mkRat (440149) 500000)), ((mkRat (374163) 500000), 1), ((mkRat (256053) 500000), (mkRat (433081) 500000)), ((mkRat (186201) 500000), (mkRat (84223) 100000))]
theorem bittt_node_rpmpmmpppmmmpmStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage1CutBox6 bittt_node_rpmpmmpppmmmpmStage1CutData7 = some bittt_node_rpmpmmpppmmmpmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmStage1CutData8 : List Cut := (bittt_node_rpmpmmpppmmmpmStage1.coordinate.updates.drop 35).take 3
def bittt_node_rpmpmmpppmmmpmStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (470491) 500000)), ((mkRat (436003) 1000000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (6177) 62500), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (141373) 250000)), ((mkRat (58183) 500000), (mkRat (213283) 1000000)), ((mkRat (15287) 62500), (mkRat (20443) 31250)), ((mkRat (180827) 500000), (mkRat (715311) 1000000)), ((mkRat (22529) 25000), 1), ((mkRat (235627) 500000), (mkRat (880997) 1000000)), ((mkRat (261013) 500000), (mkRat (440149) 500000)), ((mkRat (374163) 500000), 1), ((mkRat (512117) 1000000), (mkRat (433081) 500000)), ((mkRat (186201) 500000), (mkRat (84223) 100000))]
theorem bittt_node_rpmpmmpppmmmpmStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage1CutBox7 bittt_node_rpmpmmpppmmmpmStage1CutData8 = some bittt_node_rpmpmmpppmmmpmStage1CutBox8 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1.coordinate.updates = some bittt_node_rpmpmmpppmmmpmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmpmStage1CutData1 ++ (bittt_node_rpmpmmpppmmmpmStage1CutData2 ++ (bittt_node_rpmpmmpppmmmpmStage1CutData3 ++ (bittt_node_rpmpmmpppmmmpmStage1CutData4 ++ (bittt_node_rpmpmmpppmmmpmStage1CutData5 ++ (bittt_node_rpmpmmpppmmmpmStage1CutData6 ++ (bittt_node_rpmpmmpppmmmpmStage1CutData7 ++ (bittt_node_rpmpmmpppmmmpmStage1CutData8)))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmpmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmpmStage1CutBox8 = bittt_node_rpmpmmpppmmmpmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage1Input updates = some bittt_node_rpmpmmpppmmmpmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmStage1Cut7_checked (bittt_node_rpmpmmpppmmmpmStage1Cut8_checked)))))))))

theorem bittt_node_rpmpmmpppmmmpmStage1Coordinate_checked :
    bittt_node_rpmpmmpppmmmpmStage1.coordinate.check .bittt bittt_node_rpmpmmpppmmmpmStage1Input bittt_node_rpmpmmpppmmmpmStage1Facts6 bittt_node_rpmpmmpppmmmpmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmpmStage1Factors_checked bittt_node_rpmpmmpppmmmpmStage1Cuts_checked

theorem bittt_node_rpmpmmpppmmmpmStage1_checked : bittt_node_rpmpmmpppmmmpmStage1.check .bittt bittt_node_rpmpmmpppmmmpmStage1Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmpmStage1Signs_checked bittt_node_rpmpmmpppmmmpmStage1Area_checked (bittt_node_rpmpmmpppmmmpmStage1Records_eq ▸ bittt_node_rpmpmmpppmmmpmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
