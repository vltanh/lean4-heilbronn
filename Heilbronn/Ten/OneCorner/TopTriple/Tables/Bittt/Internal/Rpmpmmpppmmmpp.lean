module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpppmmmpp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmppStage0 : Stage :=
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
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(3, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (345883297143) 500000000000)),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 3, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (436101) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (196226697657) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (18297234173) 20000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (3572498103) 20000000000))),
    (.floor (0, 4, 7) false, ((mkRat (35604311) 50000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (88529148663) 500000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (852096066423) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (953391) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (4064305833) 20000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (893753) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494926964101) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (196892786903) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (956151459321) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (811128572383) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (2156328231) 2500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (346759713643) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (391221900321) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [47, 6, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (71823) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [47, 23, 6], ⟨areaIndex (0, 4, 5), false, ((mkRat (308927) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [49, 37, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (96269) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [53, 37, 40], ⟨areaIndex (4, 5, 9), false, ((mkRat (149111) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [6, 2, 0, 12, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (97839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [5, 12, 6, 10, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (192117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 12, 6, 15, 48], ⟨areaIndex (0, 5, 8), true, ((mkRat (7181) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 59, 31, 5, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (143337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [23, 12, 32, 6, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (18307) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [23, 14, 31, 8, 24, 60, 50], ⟨areaIndex (3, 5, 6), true, ((mkRat (31183) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [18, 4, 5, 17, 1, 20, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (15691) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [25, 4, 10, 20, 7, 64, 47], ⟨areaIndex (2, 5, 7), true, ((mkRat (128497) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [64, 29, 32, 22, 65, 26, 51], ⟨areaIndex (3, 5, 9), true, ((mkRat (51109) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [59, 42, 12, 38, 10, 41, 53], ⟨areaIndex (0, 8, 9), true, ((mkRat (4741) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [18, 47, 45], ⟨areaIndex (0, 1, 3), false, ((mkRat (91407) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [47, 6, 59], ⟨areaIndex (3, 4, 5), false, ((mkRat (704737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [66, 6, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (144109) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [16, 67, 42], ⟨areaIndex (0, 7, 8), true, ((mkRat (12181) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 63, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (77683) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [46, 64, 59, 4, 70, 22, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (60209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [47, 72, 59, 6, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (293061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [48, 62, 12, 6, 8, 71], ⟨areaIndex (0, 5, 8), true, ((mkRat (11791) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [50, 34, 14, 61, 13, 33, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (4573) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [69, 31, 63, 24, 5, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (146081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [69, 31, 63, 24, 25, 32], ⟨areaIndex (4, 6, 7), true, ((mkRat (128401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [53, 40, 37, 33, 19, 20, 21], ⟨areaIndex (2, 3, 9), true, ((mkRat (102991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [57, 76, 35, 31, 36, 39, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (122001) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [73, 6, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (153209) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 35, 76], ⟨areaIndex (4, 5, 9), true, ((mkRat (12013) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [26, 0, 18, 81, 47], ⟨areaIndex (1, 3, 9), true, ((mkRat (6367) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [72, 12, 32, 6, 74], ⟨areaIndex (3, 5, 7), true, ((mkRat (7971) 50000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [72, 14, 31, 8, 24, 75, 50], ⟨areaIndex (3, 5, 6), true, ((mkRat (32179) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 85, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (78679) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [43, 17, 4, 58, 81, 83, 79], ⟨areaIndex (3, 5, 9), true, ((mkRat (127851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [48, 84, 12, 6, 14, 27, 80], ⟨areaIndex (5, 6, 8), true, ((mkRat (29597) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [50, 34, 14, 77, 12, 32, 39], ⟨areaIndex (5, 6, 7), true, ((mkRat (39081) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [50, 34, 14, 77, 13, 82, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (11677) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [87, 6, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (313851) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [31, 34, 88], ⟨areaIndex (4, 5, 8), true, ((mkRat (76097) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 35, 90], ⟨areaIndex (4, 5, 9), true, ((mkRat (30277) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [26, 0, 18, 91, 47], ⟨areaIndex (1, 3, 9), true, ((mkRat (25887) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [86, 14, 31, 8, 24, 75, 50], ⟨areaIndex (3, 5, 6), true, ((mkRat (129173) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 95, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (315173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [43, 17, 4, 58, 91, 94, 79], ⟨areaIndex (3, 5, 9), true, ((mkRat (12889) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [47, 96, 59, 6, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (581681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [50, 34, 14, 77, 13, 93, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (117051) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [97, 6, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (31489) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 35, 99], ⟨areaIndex (4, 5, 9), true, ((mkRat (303051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [26, 0, 18, 100, 47], ⟨areaIndex (1, 3, 9), true, ((mkRat (129727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [96, 12, 32, 6, 98], ⟨areaIndex (3, 5, 7), true, ((mkRat (40337) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [96, 14, 31, 8, 24, 75, 50], ⟨areaIndex (3, 5, 6), true, ((mkRat (5169) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [103, 6, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (86837) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 104, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (12609) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [43, 17, 4, 58, 100, 102, 79], ⟨areaIndex (3, 5, 9), true, ((mkRat (32259) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [47, 106, 59, 6, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (581629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [50, 34, 14, 77, 13, 101, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (117083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [53, 89, 78, 31, 5, 6, 105], ⟨areaIndex (0, 3, 6), true, ((mkRat (2053) 6250))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [107, 6, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (78759) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 35, 109], ⟨areaIndex (4, 5, 9), true, ((mkRat (303083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [26, 0, 18, 111, 47], ⟨areaIndex (1, 3, 9), true, ((mkRat (129769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [106, 12, 32, 6, 108], ⟨areaIndex (3, 5, 7), true, ((mkRat (16137) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [106, 14, 31, 8, 24, 75, 50], ⟨areaIndex (3, 5, 6), true, ((mkRat (129231) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [114, 6, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (34737) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 115, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (315231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [43, 17, 4, 58, 111, 113, 79], ⟨areaIndex (3, 5, 9), true, ((mkRat (4033) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [50, 34, 14, 77, 13, 112, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (117087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [52, 41, 30, 118, 110, 11, 14], ⟨areaIndex (0, 6, 9), true, ((mkRat (124577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [53, 89, 78, 31, 5, 6, 116], ⟨areaIndex (0, 3, 6), true, ((mkRat (328483) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [118, 6, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (19691) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [56, 35, 120], ⟨areaIndex (0, 4, 6), false, ((mkRat (22103) 40000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 35, 119], ⟨areaIndex (4, 5, 9), true, ((mkRat (303087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [26, 0, 18, 122, 47], ⟨areaIndex (1, 3, 9), true, ((mkRat (64887) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [117, 14, 31, 8, 24, 75, 50], ⟨areaIndex (3, 5, 6), true, ((mkRat (8077) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [24, 126, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (9851) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [43, 17, 4, 58, 122, 125, 79], ⟨areaIndex (3, 5, 9), true, ((mkRat (129059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [47, 127, 59, 6, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (290811) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [128, 6, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (315059) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 8 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 68 (0, 1, 3) false, [((mkRat (91407) 100000), []), (-1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 21 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 28 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 18 (1, 3, 4) true, [((mkRat (721) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 36 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 4 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 92 (4, 5, 8) true, [((mkRat (-76097) 250000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 29 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 37 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 31 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 6 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 12 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 121 (0, 3, 6) true, [((mkRat (-328483) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 130 (0, 3, 9) true, [((mkRat (-315059) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 129 (0, 4, 5) false, [((mkRat (290811) 500000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 123 (0, 4, 6) false, [((mkRat (22103) 40000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 32 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 27 (3, 6, 8) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 124 (4, 5, 9) true, [((mkRat (-303087) 1000000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 78 (4, 6, 7) true, [((mkRat (-128401) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 30 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩],
    [⟨0, 2, true, ((mkRat (20811) 200000))⟩,
    ⟨1, 11, true, ((mkRat (737907) 1000000))⟩,
    ⟨2, 0, false, ((mkRat (91407) 100000))⟩,
    ⟨3, 0, true, ((mkRat (54539) 125000))⟩,
    ⟨3, 3, true, ((mkRat (50871) 500000))⟩,
    ⟨4, 1, false, ((mkRat (893733) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (220083) 250000))⟩,
    ⟨6, 0, false, ((mkRat (1421) 1600))⟩,
    ⟨7, 9, false, ((mkRat (440277) 500000))⟩,
    ⟨8, 1, true, ((mkRat (108483) 250000))⟩,
    ⟨9, 10, true, ((mkRat (111549) 250000))⟩,
    ⟨10, 12, false, ((mkRat (110029) 125000))⟩,
    ⟨11, 13, false, ((mkRat (852233) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (45803) 200000))⟩,
    ⟨13, 5, true, ((mkRat (5817) 50000))⟩,
    ⟨14, 4, true, ((mkRat (224513) 1000000))⟩,
    ⟨15, 7, true, ((mkRat (352313) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (360259) 1000000))⟩,
    ⟨17, 4, false, ((mkRat (125461) 200000))⟩,
    ⟨18, 6, false, ((mkRat (731867) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (106543) 500000))⟩,
    ⟨19, 5, false, ((mkRat (52767) 250000))⟩,
    ⟨19, 8, true, ((mkRat (903707) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (655439) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (232631) 500000))⟩,
    ⟨22, 7, false, ((mkRat (210033) 250000))⟩,
    ⟨23, 1, false, ((mkRat (1421) 1600))⟩,
    ⟨24, 2, false, ((mkRat (198303) 500000))⟩,
    ⟨25, 9, true, ((mkRat (450621) 1000000))⟩,
    ⟨26, 10, false, ((mkRat (110029) 125000))⟩,
    ⟨27, 9, false, ((mkRat (440269) 500000))⟩,
    ⟨0, 2, true, ((mkRat (52357) 500000))⟩,
    ⟨1, 11, true, ((mkRat (370361) 500000))⟩,
    ⟨3, 0, true, ((mkRat (436443) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (52357) 500000))⟩,
    ⟨5, 10, false, ((mkRat (13752) 15625))⟩,
    ⟨6, 0, false, ((mkRat (887883) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (176013) 200000))⟩,
    ⟨8, 1, true, ((mkRat (55077) 125000))⟩,
    ⟨9, 10, true, ((mkRat (56147) 125000))⟩,
    ⟨10, 12, false, ((mkRat (176011) 200000))⟩,
    ⟨11, 13, false, ((mkRat (847823) 1000000))⟩,
    ⟨28, 12, false, ((mkRat (879053) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (231631) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (116509) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (7041) 31250))⟩,
    ⟨15, 7, true, ((mkRat (176369) 500000))⟩,
    ⟨16, 13, true, ((mkRat (181889) 500000))⟩,
    ⟨17, 4, false, ((mkRat (313299) 500000))⟩,
    ⟨19, 3, false, ((mkRat (212779) 1000000))⟩,
    ⟨19, 5, false, ((mkRat (104337) 500000))⟩,
    ⟨19, 8, true, ((mkRat (181321) 200000))⟩,
    ⟨20, 6, false, ((mkRat (16379) 25000))⟩,
    ⟨21, 12, true, ((mkRat (234271) 500000))⟩,
    ⟨22, 7, false, ((mkRat (839579) 1000000))⟩,
    ⟨23, 0, true, ((mkRat (55077) 125000))⟩,
    ⟨23, 1, false, ((mkRat (887883) 1000000))⟩,
    ⟨24, 2, false, ((mkRat (394603) 1000000))⟩,
    ⟨25, 9, true, ((mkRat (5637) 12500))⟩,
    ⟨26, 10, false, ((mkRat (176011) 200000))⟩,
    ⟨27, 9, false, ((mkRat (880053) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (104743) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (92631) 125000))⟩,
    ⟨3, 3, true, ((mkRat (104743) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (887569) 1000000))⟩,
    ⟨8, 1, true, ((mkRat (445671) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (449271) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (423689) 500000))⟩,
    ⟨28, 12, false, ((mkRat (109303) 125000))⟩,
    ⟨12, 6, true, ((mkRat (231899) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (116599) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (3528) 15625))⟩,
    ⟨15, 7, true, ((mkRat (88193) 250000))⟩,
    ⟨16, 13, true, ((mkRat (72827) 200000))⟩,
    ⟨17, 4, false, ((mkRat (78253) 125000))⟩,
    ⟨19, 3, false, ((mkRat (21261) 100000))⟩,
    ⟨19, 5, false, ((mkRat (104293) 500000))⟩,
    ⟨19, 8, true, ((mkRat (906779) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (81891) 125000))⟩,
    ⟨21, 12, true, ((mkRat (468747) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (41977) 50000))⟩,
    ⟨23, 0, true, ((mkRat (445671) 1000000))⟩,
    ⟨23, 1, false, ((mkRat (887569) 1000000))⟩,
    ⟨24, 2, false, ((mkRat (394583) 1000000))⟩,
    ⟨25, 9, true, ((mkRat (112753) 250000))⟩],
    [((mkRat (445671) 1000000), (mkRat (887569) 1000000)), ((mkRat (445671) 1000000), (mkRat (887569) 1000000)), ((mkRat (104743) 1000000), (mkRat (394583) 1000000)), ((mkRat (104743) 1000000), (mkRat (21261) 100000)), ((mkRat (3528) 15625), (mkRat (78253) 125000)), ((mkRat (116599) 1000000), (mkRat (104293) 500000)), ((mkRat (231899) 1000000), (mkRat (81891) 125000)), ((mkRat (88193) 250000), (mkRat (41977) 50000)), ((mkRat (906779) 1000000), 1), ((mkRat (112753) 250000), (mkRat (880053) 1000000)), ((mkRat (449271) 1000000), (mkRat (176011) 200000)), ((mkRat (92631) 125000), 1), ((mkRat (468747) 1000000), (mkRat (109303) 125000)), ((mkRat (72827) 200000), (mkRat (423689) 500000))]⟩⟩

def bittt_node_rpmpmmpppmmmppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-11783703547) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-2387769351) 125000000000)),
    .box (0, 4, 5) false ((mkRat (-9072226527) 50000000000)),
    .box (0, 4, 6) false ((mkRat (-267022003) 5000000000)),
    .box (0, 4, 9) false ((mkRat (-14429298171) 50000000000)),
    .box (0, 5, 8) true ((mkRat (8122221107) 500000000000)),
    .box (1, 2, 9) true ((mkRat (48538485903) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (-369623277) 15625000000)),
    .box (1, 5, 7) true ((mkRat (-216189654287) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-173209178619) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (1882200423) 200000000000)),
    .box (2, 6, 7) false ((mkRat (4333453969) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-241838459181) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-30375801001) 200000000000)),
    .box (3, 5, 9) false ((mkRat (27040739) 125000000000)),
    .box (4, 5, 7) true ((mkRat (-161207869967) 500000000000)),
    .box (4, 5, 9) true ((mkRat (3760317837) 62500000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (42806962257) 62500000000)),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 3, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (445671) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (404125103709) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (91610770837) 100000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (9072226527) 50000000000))),
    (.floor (0, 4, 7) false, ((mkRat (71967093167) 100000000000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (183128230537) 1000000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (787778729761) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (887569) 1000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (887569) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989028903951) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (785074247203) 1000000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (613811070943) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (100304426167) 125000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (3337358239) 3906250000))),
    (.cap (4, 5, 7) true .box, ((mkRat (388175732327) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [45, 6, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (142917) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [50, 36, 39], ⟨areaIndex (4, 5, 9), false, ((mkRat (36897) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [6, 2, 0, 11, 46], ⟨areaIndex (0, 1, 5), true, ((mkRat (50333) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [5, 11, 6, 10, 46], ⟨areaIndex (0, 4, 5), true, ((mkRat (96887) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 11, 6, 14, 46], ⟨areaIndex (0, 5, 8), true, ((mkRat (115261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [23, 54, 30, 5, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (72223) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [22, 11, 31, 6, 47], ⟨areaIndex (3, 5, 7), true, ((mkRat (147421) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [22, 13, 30, 8, 23, 55, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (63063) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [17, 4, 5, 16, 1, 19, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (16871) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [24, 4, 10, 19, 7, 59, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (6599) 50000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [59, 28, 31, 21, 60, 25, 49], ⟨areaIndex (3, 5, 9), true, ((mkRat (52301) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [54, 41, 11, 37, 10, 40, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (120563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [45, 6, 54], ⟨areaIndex (3, 4, 5), false, ((mkRat (140451) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [57, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (333421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [61, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (145301) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [15, 62, 41], ⟨areaIndex (0, 7, 8), true, ((mkRat (306563) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 58, 30], ⟨areaIndex (3, 4, 5), true, ((mkRat (156063) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [44, 59, 54, 4, 64, 20, 24], ⟨areaIndex (3, 5, 7), true, ((mkRat (18631) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [44, 59, 54, 4, 65, 21, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (15381) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [45, 67, 54, 6, 45], ⟨areaIndex (0, 4, 5), false, ((mkRat (583903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [46, 68, 11, 6, 8, 66], ⟨areaIndex (0, 5, 8), true, ((mkRat (59263) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [48, 33, 13, 56, 12, 32, 40], ⟨areaIndex (5, 6, 9), true, ((mkRat (28639) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [63, 30, 58, 23, 5, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (73491) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [63, 30, 58, 23, 24, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (64427) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [50, 39, 36, 32, 18, 19, 20], ⟨areaIndex (2, 3, 9), true, ((mkRat (25949) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [52, 72, 34, 30, 35, 38, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (122301) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [69, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (38631) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [30, 34, 72], ⟨areaIndex (4, 5, 9), true, ((mkRat (75139) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [25, 0, 17, 77, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (2017) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [67, 11, 31, 6, 70], ⟨areaIndex (3, 5, 7), true, ((mkRat (20031) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [67, 13, 30, 8, 23, 71, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (130343) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 81, 30], ⟨areaIndex (3, 4, 5), true, ((mkRat (316343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [42, 16, 4, 53, 77, 79, 75], ⟨areaIndex (3, 5, 9), true, ((mkRat (32753) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [46, 80, 11, 6, 13, 26, 76], ⟨areaIndex (5, 6, 8), true, ((mkRat (14813) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [48, 33, 13, 73, 11, 31, 38], ⟨areaIndex (5, 6, 7), true, ((mkRat (196723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [48, 33, 13, 73, 12, 78, 40], ⟨areaIndex (5, 6, 9), true, ((mkRat (23411) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [83, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (79253) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [30, 33, 84], ⟨areaIndex (4, 5, 8), true, ((mkRat (38063) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [30, 34, 86], ⟨areaIndex (4, 5, 9), true, ((mkRat (60611) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [25, 0, 17, 87, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (65667) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [82, 13, 30, 8, 23, 71, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (8177) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 91, 30], ⟨areaIndex (3, 4, 5), true, ((mkRat (9901) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [42, 16, 4, 53, 87, 90, 75], ⟨areaIndex (3, 5, 9), true, ((mkRat (132217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [48, 33, 13, 73, 12, 89, 40], ⟨areaIndex (5, 6, 9), true, ((mkRat (3667) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [93, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (318217) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [30, 34, 94], ⟨areaIndex (4, 5, 9), true, ((mkRat (18959) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [25, 0, 17, 95, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (65837) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [92, 13, 30, 8, 23, 71, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (130889) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 98, 30], ⟨areaIndex (3, 4, 5), true, ((mkRat (316889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [42, 16, 4, 53, 95, 97, 75], ⟨areaIndex (3, 5, 9), true, ((mkRat (331) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [45, 99, 54, 6, 45], ⟨areaIndex (0, 4, 5), false, ((mkRat (28957) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [48, 33, 13, 73, 12, 96, 40], ⟨areaIndex (5, 6, 9), true, ((mkRat (58689) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [100, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (199) 625))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [30, 34, 102], ⟨areaIndex (4, 5, 9), true, ((mkRat (151689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [25, 0, 17, 103, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (65863) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [99, 11, 31, 6, 101], ⟨areaIndex (3, 5, 7), true, ((mkRat (162331) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [99, 13, 30, 8, 23, 71, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (8181) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [106, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (348331) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 107, 30], ⟨areaIndex (3, 4, 5), true, ((mkRat (9903) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [42, 16, 4, 53, 103, 105, 75], ⟨areaIndex (3, 5, 9), true, ((mkRat (132427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [45, 109, 54, 6, 45], ⟨areaIndex (0, 4, 5), false, ((mkRat (579133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [48, 33, 13, 73, 12, 104, 40], ⟨areaIndex (5, 6, 9), true, ((mkRat (58691) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [50, 85, 74, 30, 5, 6, 108], ⟨areaIndex (0, 3, 6), true, ((mkRat (332157) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [110, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (318427) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [30, 34, 112], ⟨areaIndex (4, 5, 9), true, ((mkRat (151691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [25, 0, 17, 114, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (131733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [42, 16, 4, 53, 114, 116, 75], ⟨areaIndex (3, 5, 9), true, ((mkRat (132431) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [117, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (318431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [25, 0, 17, 118, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (65867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [42, 16, 4, 53, 118, 119, 75], ⟨areaIndex (3, 5, 9), true, ((mkRat (8277) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [120, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (9951) 31250))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 8 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 27 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 17 (1, 3, 4) true, [((mkRat (721) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 35 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 4 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 88 (4, 5, 8) true, [((mkRat (-38063) 125000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 36 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 29 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 30 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 6 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 11 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 113 (0, 3, 6) true, [((mkRat (-332157) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 121 (0, 3, 9) true, [((mkRat (-9951) 31250), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 111 (0, 4, 5) false, [((mkRat (579133) 1000000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 31 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 115 (4, 5, 9) true, [((mkRat (-151691) 500000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 26 (3, 6, 8) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 74 (4, 6, 7) true, [((mkRat (-64427) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩],
    [⟨0, 2, true, ((mkRat (5239) 50000))⟩,
    ⟨1, 11, true, ((mkRat (370537) 500000))⟩,
    ⟨2, 3, true, ((mkRat (5239) 50000))⟩,
    ⟨3, 10, false, ((mkRat (880043) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (887391) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (880041) 1000000))⟩,
    ⟨6, 1, true, ((mkRat (445859) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (17979) 40000))⟩,
    ⟨8, 13, false, ((mkRat (52959) 62500))⟩,
    ⟨9, 12, false, ((mkRat (34963) 40000))⟩,
    ⟨10, 6, true, ((mkRat (46407) 200000))⟩,
    ⟨11, 5, true, ((mkRat (58329) 500000))⟩,
    ⟨12, 4, true, ((mkRat (225879) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (356469) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (367547) 1000000))⟩,
    ⟨15, 4, false, ((mkRat (623481) 1000000))⟩,
    ⟨16, 3, false, ((mkRat (26567) 125000))⟩,
    ⟨16, 5, false, ((mkRat (41709) 200000))⟩,
    ⟨16, 8, true, ((mkRat (453439) 500000))⟩,
    ⟨17, 12, true, ((mkRat (93831) 200000))⟩,
    ⟨18, 6, false, ((mkRat (32731) 50000))⟩,
    ⟨19, 7, false, ((mkRat (839013) 1000000))⟩,
    ⟨20, 0, true, ((mkRat (445859) 1000000))⟩,
    ⟨20, 1, false, ((mkRat (887391) 1000000))⟩,
    ⟨21, 2, false, ((mkRat (197279) 500000))⟩,
    ⟨22, 9, true, ((mkRat (451041) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (104801) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (148221) 200000))⟩,
    ⟨2, 3, true, ((mkRat (104801) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (55457) 62500))⟩,
    ⟨6, 1, true, ((mkRat (222973) 500000))⟩,
    ⟨7, 10, true, ((mkRat (449519) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (847289) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (870953) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (232149) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (1823) 15625))⟩,
    ⟨12, 4, true, ((mkRat (112953) 500000))⟩,
    ⟨13, 7, true, ((mkRat (178243) 500000))⟩,
    ⟨14, 13, true, ((mkRat (367599) 1000000))⟩,
    ⟨15, 4, false, ((mkRat (623457) 1000000))⟩,
    ⟨16, 3, false, ((mkRat (212517) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (8341) 40000))⟩,
    ⟨16, 8, true, ((mkRat (28341) 31250))⟩,
    ⟨17, 12, true, ((mkRat (469191) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (838997) 1000000))⟩,
    ⟨20, 0, true, ((mkRat (222973) 500000))⟩,
    ⟨20, 1, false, ((mkRat (55457) 62500))⟩,
    ⟨21, 2, false, ((mkRat (24659) 62500))⟩,
    ⟨22, 9, true, ((mkRat (225527) 500000))⟩,
    ⟨4, 0, false, ((mkRat (887293) 1000000))⟩,
    ⟨6, 1, true, ((mkRat (445989) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (54431) 62500))⟩,
    ⟨20, 0, true, ((mkRat (445989) 1000000))⟩,
    ⟨20, 1, false, ((mkRat (887293) 1000000))⟩],
    [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104801) 1000000), (mkRat (24659) 62500)), ((mkRat (104801) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (623457) 1000000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (232149) 1000000), (mkRat (32731) 50000)), ((mkRat (178243) 500000), (mkRat (838997) 1000000)), ((mkRat (28341) 31250), 1), ((mkRat (225527) 500000), (mkRat (880041) 1000000)), ((mkRat (449519) 1000000), (mkRat (880043) 1000000)), ((mkRat (148221) 200000), 1), ((mkRat (469191) 1000000), (mkRat (54431) 62500)), ((mkRat (367599) 1000000), (mkRat (847289) 1000000))]⟩⟩

def bittt_node_rpmpmmpppmmmppStage0Input : Box := [((mkRat (436101) 1000000), (mkRat (953391) 1000000)), ((mkRat (108449) 250000), (mkRat (893753) 1000000)), ((mkRat (52021) 500000), (mkRat (399429) 1000000)), ((mkRat (97519) 1000000), (mkRat (4263) 20000)), ((mkRat (224307) 1000000), (mkRat (663921) 1000000)), ((mkRat (58159) 500000), (mkRat (214319) 1000000)), ((mkRat (225503) 1000000), (mkRat (191199) 250000)), ((mkRat (320079) 1000000), (mkRat (420577) 500000)), ((mkRat (449957) 500000), 1), ((mkRat (449641) 1000000), (mkRat (2203) 2500)), ((mkRat (105491) 250000), (mkRat (440171) 500000)), ((mkRat (709743) 1000000), 1), ((mkRat (108597) 250000), (mkRat (440171) 500000)), ((mkRat (176327) 500000), (mkRat (426311) 500000))]

def bittt_node_rpmpmmpppmmmppStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpppmmmppStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmppStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmppStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppStage0Facts0
theorem bittt_node_rpmpmmpppmmmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts0 bittt_node_rpmpmmpppmmmppStage0SignData1 = some bittt_node_rpmpmmpppmmmppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmppStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmppStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppStage0Facts1
theorem bittt_node_rpmpmmpppmmmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts1 bittt_node_rpmpmmpppmmmppStage0SignData2 = some bittt_node_rpmpmmpppmmmppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmppStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmppStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppStage0Facts2
theorem bittt_node_rpmpmmpppmmmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts2 bittt_node_rpmpmmpppmmmppStage0SignData3 = some bittt_node_rpmpmmpppmmmppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmppStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmppStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppStage0Facts3
theorem bittt_node_rpmpmmpppmmmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts3 bittt_node_rpmpmmpppmmmppStage0SignData4 = some bittt_node_rpmpmmpppmmmppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmppStage0.signs.drop 32).take 6
def bittt_node_rpmpmmpppmmmppStage0Facts5 : List SFact := bittt_node_rpmpmmpppmmmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppStage0Facts4
theorem bittt_node_rpmpmmpppmmmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts4 bittt_node_rpmpmmpppmmmppStage0SignData5 = some bittt_node_rpmpmmpppmmmppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts0 bittt_node_rpmpmmpppmmmppStage0.signs = some bittt_node_rpmpmmpppmmmppStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmppStage0SignData1 ++ (bittt_node_rpmpmmpppmmmppStage0SignData2 ++ (bittt_node_rpmpmmpppmmmppStage0SignData3 ++ (bittt_node_rpmpmmpppmmmppStage0SignData4 ++ (bittt_node_rpmpmmpppmmmppStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts0 steps = some bittt_node_rpmpmmpppmmmppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmppStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppStage0Signs4_checked (bittt_node_rpmpmmpppmmmppStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmppStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage0.area.seeds (48,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Seeds_checked : bittt_node_rpmpmmpppmmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppStage0Seeds0_checked, bittt_node_rpmpmmpppmmmppStage0Seeds1_checked, bittt_node_rpmpmmpppmmmppStage0Seeds2_checked, bittt_node_rpmpmmpppmmmppStage0Seeds3_checked, bittt_node_rpmpmmpppmmmppStage0Seeds4_checked, bittt_node_rpmpmmpppmmmppStage0Seeds5_checked, bittt_node_rpmpmmpppmmmppStage0Seeds6_checked]

def bittt_node_rpmpmmpppmmmppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (436101) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (196226697657) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (18297234173) 20000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (3572498103) 20000000000))⟩,
    ⟨47, true, ((mkRat (35604311) 50000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨234, true, ((mkRat (88529148663) 500000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (852096066423) 1000000000000))⟩,
    ⟨13, false, ((mkRat (953391) 1000000))⟩,
    ⟨14, false, ((mkRat (4064305833) 20000000000))⟩,
    ⟨24, false, ((mkRat (893753) 1000000))⟩,
    ⟨34, false, ((mkRat (494926964101) 500000000000))⟩,
    ⟨37, false, ((mkRat (196892786903) 250000000000))⟩,
    ⟨47, false, ((mkRat (956151459321) 1000000000000))⟩,
    ⟨48, false, ((mkRat (811128572383) 1000000000000))⟩,
    ⟨247, false, ((mkRat (2156328231) 2500000000))⟩,
    ⟨358, false, ((mkRat (346759713643) 500000000000))⟩,
    ⟨457, false, ((mkRat (391221900321) 500000000000))⟩,
    ⟨345, false, ((mkRat (71823) 100000))⟩,
    ⟨45, false, ((mkRat (308927) 500000))⟩,
    ⟨49, false, ((mkRat (96269) 125000))⟩,
    ⟨459, false, ((mkRat (149111) 250000))⟩,
    ⟨15, true, ((mkRat (97839) 1000000))⟩,
    ⟨45, true, ((mkRat (192117) 1000000))⟩,
    ⟨58, true, ((mkRat (7181) 62500))⟩,
    ⟨46, true, ((mkRat (143337) 1000000))⟩,
    ⟨357, true, ((mkRat (18307) 125000))⟩,
    ⟨356, true, ((mkRat (31183) 250000))⟩,
    ⟨245, true, ((mkRat (15691) 125000))⟩,
    ⟨257, true, ((mkRat (128497) 1000000))⟩,
    ⟨359, true, ((mkRat (51109) 500000))⟩,
    ⟨89, true, ((mkRat (4741) 40000))⟩,
    ⟨13, false, ((mkRat (91407) 100000))⟩,
    ⟨345, false, ((mkRat (704737) 1000000))⟩,
    ⟨39, true, ((mkRat (144109) 500000))⟩,
    ⟨78, true, ((mkRat (12181) 40000))⟩,
    ⟨345, true, ((mkRat (77683) 250000))⟩,
    ⟨359, true, ((mkRat (60209) 500000))⟩,
    ⟨45, false, ((mkRat (293061) 500000))⟩,
    ⟨58, true, ((mkRat (11791) 100000))⟩,
    ⟨569, true, ((mkRat (4573) 40000))⟩,
    ⟨46, true, ((mkRat (146081) 1000000))⟩,
    ⟨467, true, ((mkRat (128401) 1000000))⟩,
    ⟨239, true, ((mkRat (102991) 1000000))⟩,
    ⟨678, true, ((mkRat (122001) 1000000))⟩,
    ⟨39, true, ((mkRat (153209) 500000))⟩,
    ⟨459, true, ((mkRat (12013) 40000))⟩,
    ⟨139, true, ((mkRat (6367) 50000))⟩,
    ⟨357, true, ((mkRat (7971) 50000))⟩,
    ⟨356, true, ((mkRat (32179) 250000))⟩,
    ⟨345, true, ((mkRat (78679) 250000))⟩,
    ⟨359, true, ((mkRat (127851) 1000000))⟩,
    ⟨568, true, ((mkRat (29597) 250000))⟩,
    ⟨567, true, ((mkRat (39081) 200000))⟩,
    ⟨569, true, ((mkRat (11677) 100000))⟩,
    ⟨39, true, ((mkRat (313851) 1000000))⟩,
    ⟨458, true, ((mkRat (76097) 250000))⟩,
    ⟨459, true, ((mkRat (30277) 100000))⟩,
    ⟨139, true, ((mkRat (25887) 200000))⟩,
    ⟨356, true, ((mkRat (129173) 1000000))⟩,
    ⟨345, true, ((mkRat (315173) 1000000))⟩,
    ⟨359, true, ((mkRat (12889) 100000))⟩,
    ⟨45, false, ((mkRat (581681) 1000000))⟩,
    ⟨569, true, ((mkRat (117051) 1000000))⟩,
    ⟨39, true, ((mkRat (31489) 100000))⟩,
    ⟨459, true, ((mkRat (303051) 1000000))⟩,
    ⟨139, true, ((mkRat (129727) 1000000))⟩,
    ⟨357, true, ((mkRat (40337) 250000))⟩,
    ⟨356, true, ((mkRat (5169) 40000))⟩,
    ⟨37, true, ((mkRat (86837) 250000))⟩,
    ⟨345, true, ((mkRat (12609) 40000))⟩,
    ⟨359, true, ((mkRat (32259) 250000))⟩,
    ⟨45, false, ((mkRat (581629) 1000000))⟩,
    ⟨569, true, ((mkRat (117083) 1000000))⟩,
    ⟨36, true, ((mkRat (2053) 6250))⟩,
    ⟨39, true, ((mkRat (78759) 250000))⟩,
    ⟨459, true, ((mkRat (303083) 1000000))⟩,
    ⟨139, true, ((mkRat (129769) 1000000))⟩,
    ⟨357, true, ((mkRat (16137) 100000))⟩,
    ⟨356, true, ((mkRat (129231) 1000000))⟩,
    ⟨37, true, ((mkRat (34737) 100000))⟩,
    ⟨345, true, ((mkRat (315231) 1000000))⟩,
    ⟨359, true, ((mkRat (4033) 31250))⟩,
    ⟨569, true, ((mkRat (117087) 1000000))⟩,
    ⟨69, true, ((mkRat (124577) 1000000))⟩,
    ⟨36, true, ((mkRat (328483) 1000000))⟩,
    ⟨39, true, ((mkRat (19691) 62500))⟩,
    ⟨46, false, ((mkRat (22103) 40000))⟩,
    ⟨459, true, ((mkRat (303087) 1000000))⟩,
    ⟨139, true, ((mkRat (64887) 500000))⟩,
    ⟨356, true, ((mkRat (8077) 62500))⟩,
    ⟨345, true, ((mkRat (9851) 31250))⟩,
    ⟨359, true, ((mkRat (129059) 1000000))⟩,
    ⟨45, false, ((mkRat (290811) 500000))⟩,
    ⟨39, true, ((mkRat (315059) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmppStage0Records_eq : bittt_node_rpmpmmpppmmmppStage0Records = bittt_node_rpmpmmpppmmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmppStage0Area0_checked :
    bittt_node_rpmpmmpppmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 bittt_node_rpmpmmpppmmmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Area1_checked :
    bittt_node_rpmpmmpppmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 bittt_node_rpmpmmpppmmmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Area2_checked :
    bittt_node_rpmpmmpppmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 bittt_node_rpmpmmpppmmmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Area3_checked :
    bittt_node_rpmpmmpppmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 bittt_node_rpmpmmpppmmmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Area4_checked :
    bittt_node_rpmpmmpppmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 bittt_node_rpmpmmpppmmmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Area5_checked :
    bittt_node_rpmpmmpppmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 bittt_node_rpmpmmpppmmmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Area6_checked :
    bittt_node_rpmpmmpppmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 bittt_node_rpmpmmpppmmmppStage0Records (72,5) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Area_checked :
    bittt_node_rpmpmmpppmmmppStage0.area.check .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 5)] bittt_node_rpmpmmpppmmmppStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppStage0Area0_checked, bittt_node_rpmpmmpppmmmppStage0Area1_checked, bittt_node_rpmpmmpppmmmppStage0Area2_checked, bittt_node_rpmpmmpppmmmppStage0Area3_checked, bittt_node_rpmpmmpppmmmppStage0Area4_checked, bittt_node_rpmpmmpppmmmppStage0Area5_checked, bittt_node_rpmpmmpppmmmppStage0Area6_checked]

theorem bittt_node_rpmpmmpppmmmppStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 bittt_node_rpmpmmpppmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 bittt_node_rpmpmmpppmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 bittt_node_rpmpmmpppmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage0.coordinate.factors (24,5)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 bittt_node_rpmpmmpppmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Factors_checked : bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 bittt_node_rpmpmmpppmmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppStage0Factors0_checked, bittt_node_rpmpmmpppmmmppStage0Factors1_checked, bittt_node_rpmpmmpppmmmppStage0Factors2_checked, bittt_node_rpmpmmpppmmmppStage0Factors3_checked]

def bittt_node_rpmpmmpppmmmppStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox1 : Box := [((mkRat (54539) 125000), (mkRat (91407) 100000)), ((mkRat (108449) 250000), (mkRat (893753) 1000000)), ((mkRat (20811) 200000), (mkRat (399429) 1000000)), ((mkRat (50871) 500000), (mkRat (4263) 20000)), ((mkRat (224307) 1000000), (mkRat (663921) 1000000)), ((mkRat (58159) 500000), (mkRat (214319) 1000000)), ((mkRat (225503) 1000000), (mkRat (191199) 250000)), ((mkRat (320079) 1000000), (mkRat (420577) 500000)), ((mkRat (449957) 500000), 1), ((mkRat (449641) 1000000), (mkRat (2203) 2500)), ((mkRat (105491) 250000), (mkRat (440171) 500000)), ((mkRat (737907) 1000000), 1), ((mkRat (108597) 250000), (mkRat (440171) 500000)), ((mkRat (176327) 500000), (mkRat (426311) 500000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0CutData1 = some bittt_node_rpmpmmpppmmmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox2 : Box := [((mkRat (54539) 125000), (mkRat (1421) 1600)), ((mkRat (108483) 250000), (mkRat (893733) 1000000)), ((mkRat (20811) 200000), (mkRat (399429) 1000000)), ((mkRat (50871) 500000), (mkRat (4263) 20000)), ((mkRat (224307) 1000000), (mkRat (663921) 1000000)), ((mkRat (58159) 500000), (mkRat (214319) 1000000)), ((mkRat (225503) 1000000), (mkRat (191199) 250000)), ((mkRat (320079) 1000000), (mkRat (420577) 500000)), ((mkRat (449957) 500000), 1), ((mkRat (449641) 1000000), (mkRat (440277) 500000)), ((mkRat (105491) 250000), (mkRat (220083) 250000)), ((mkRat (737907) 1000000), 1), ((mkRat (108597) 250000), (mkRat (440171) 500000)), ((mkRat (176327) 500000), (mkRat (426311) 500000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox1 bittt_node_rpmpmmpppmmmppStage0CutData2 = some bittt_node_rpmpmmpppmmmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox3 : Box := [((mkRat (54539) 125000), (mkRat (1421) 1600)), ((mkRat (108483) 250000), (mkRat (893733) 1000000)), ((mkRat (20811) 200000), (mkRat (399429) 1000000)), ((mkRat (50871) 500000), (mkRat (4263) 20000)), ((mkRat (224307) 1000000), (mkRat (663921) 1000000)), ((mkRat (5817) 50000), (mkRat (214319) 1000000)), ((mkRat (45803) 200000), (mkRat (191199) 250000)), ((mkRat (320079) 1000000), (mkRat (420577) 500000)), ((mkRat (449957) 500000), 1), ((mkRat (449641) 1000000), (mkRat (440277) 500000)), ((mkRat (111549) 250000), (mkRat (220083) 250000)), ((mkRat (737907) 1000000), 1), ((mkRat (108597) 250000), (mkRat (110029) 125000)), ((mkRat (176327) 500000), (mkRat (852233) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox2 bittt_node_rpmpmmpppmmmppStage0CutData3 = some bittt_node_rpmpmmpppmmmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox4 : Box := [((mkRat (54539) 125000), (mkRat (1421) 1600)), ((mkRat (108483) 250000), (mkRat (893733) 1000000)), ((mkRat (20811) 200000), (mkRat (399429) 1000000)), ((mkRat (50871) 500000), (mkRat (4263) 20000)), ((mkRat (224513) 1000000), (mkRat (125461) 200000)), ((mkRat (5817) 50000), (mkRat (214319) 1000000)), ((mkRat (45803) 200000), (mkRat (731867) 1000000)), ((mkRat (352313) 1000000), (mkRat (420577) 500000)), ((mkRat (449957) 500000), 1), ((mkRat (449641) 1000000), (mkRat (440277) 500000)), ((mkRat (111549) 250000), (mkRat (220083) 250000)), ((mkRat (737907) 1000000), 1), ((mkRat (108597) 250000), (mkRat (110029) 125000)), ((mkRat (360259) 1000000), (mkRat (852233) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox3 bittt_node_rpmpmmpppmmmppStage0CutData4 = some bittt_node_rpmpmmpppmmmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox5 : Box := [((mkRat (54539) 125000), (mkRat (1421) 1600)), ((mkRat (108483) 250000), (mkRat (893733) 1000000)), ((mkRat (20811) 200000), (mkRat (399429) 1000000)), ((mkRat (50871) 500000), (mkRat (106543) 500000)), ((mkRat (224513) 1000000), (mkRat (125461) 200000)), ((mkRat (5817) 50000), (mkRat (52767) 250000)), ((mkRat (45803) 200000), (mkRat (655439) 1000000)), ((mkRat (352313) 1000000), (mkRat (420577) 500000)), ((mkRat (903707) 1000000), 1), ((mkRat (449641) 1000000), (mkRat (440277) 500000)), ((mkRat (111549) 250000), (mkRat (220083) 250000)), ((mkRat (737907) 1000000), 1), ((mkRat (232631) 500000), (mkRat (110029) 125000)), ((mkRat (360259) 1000000), (mkRat (852233) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox4 bittt_node_rpmpmmpppmmmppStage0CutData5 = some bittt_node_rpmpmmpppmmmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox6 : Box := [((mkRat (54539) 125000), (mkRat (1421) 1600)), ((mkRat (108483) 250000), (mkRat (1421) 1600)), ((mkRat (20811) 200000), (mkRat (198303) 500000)), ((mkRat (50871) 500000), (mkRat (106543) 500000)), ((mkRat (224513) 1000000), (mkRat (125461) 200000)), ((mkRat (5817) 50000), (mkRat (52767) 250000)), ((mkRat (45803) 200000), (mkRat (655439) 1000000)), ((mkRat (352313) 1000000), (mkRat (210033) 250000)), ((mkRat (903707) 1000000), 1), ((mkRat (450621) 1000000), (mkRat (440277) 500000)), ((mkRat (111549) 250000), (mkRat (110029) 125000)), ((mkRat (737907) 1000000), 1), ((mkRat (232631) 500000), (mkRat (110029) 125000)), ((mkRat (360259) 1000000), (mkRat (852233) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox5 bittt_node_rpmpmmpppmmmppStage0CutData6 = some bittt_node_rpmpmmpppmmmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData7 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox7 : Box := [((mkRat (436443) 1000000), (mkRat (1421) 1600)), ((mkRat (108483) 250000), (mkRat (1421) 1600)), ((mkRat (52357) 500000), (mkRat (198303) 500000)), ((mkRat (52357) 500000), (mkRat (106543) 500000)), ((mkRat (224513) 1000000), (mkRat (125461) 200000)), ((mkRat (5817) 50000), (mkRat (52767) 250000)), ((mkRat (45803) 200000), (mkRat (655439) 1000000)), ((mkRat (352313) 1000000), (mkRat (210033) 250000)), ((mkRat (903707) 1000000), 1), ((mkRat (450621) 1000000), (mkRat (440269) 500000)), ((mkRat (111549) 250000), (mkRat (110029) 125000)), ((mkRat (370361) 500000), 1), ((mkRat (232631) 500000), (mkRat (110029) 125000)), ((mkRat (360259) 1000000), (mkRat (852233) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox6 bittt_node_rpmpmmpppmmmppStage0CutData7 = some bittt_node_rpmpmmpppmmmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData8 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox8 : Box := [((mkRat (436443) 1000000), (mkRat (887883) 1000000)), ((mkRat (55077) 125000), (mkRat (1421) 1600)), ((mkRat (52357) 500000), (mkRat (198303) 500000)), ((mkRat (52357) 500000), (mkRat (106543) 500000)), ((mkRat (224513) 1000000), (mkRat (125461) 200000)), ((mkRat (5817) 50000), (mkRat (52767) 250000)), ((mkRat (45803) 200000), (mkRat (655439) 1000000)), ((mkRat (352313) 1000000), (mkRat (210033) 250000)), ((mkRat (903707) 1000000), 1), ((mkRat (450621) 1000000), (mkRat (176013) 200000)), ((mkRat (56147) 125000), (mkRat (13752) 15625)), ((mkRat (370361) 500000), 1), ((mkRat (232631) 500000), (mkRat (110029) 125000)), ((mkRat (360259) 1000000), (mkRat (852233) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox7 bittt_node_rpmpmmpppmmmppStage0CutData8 = some bittt_node_rpmpmmpppmmmppStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData9 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox9 : Box := [((mkRat (436443) 1000000), (mkRat (887883) 1000000)), ((mkRat (55077) 125000), (mkRat (1421) 1600)), ((mkRat (52357) 500000), (mkRat (198303) 500000)), ((mkRat (52357) 500000), (mkRat (106543) 500000)), ((mkRat (224513) 1000000), (mkRat (125461) 200000)), ((mkRat (116509) 1000000), (mkRat (52767) 250000)), ((mkRat (231631) 1000000), (mkRat (655439) 1000000)), ((mkRat (352313) 1000000), (mkRat (210033) 250000)), ((mkRat (903707) 1000000), 1), ((mkRat (450621) 1000000), (mkRat (176013) 200000)), ((mkRat (56147) 125000), (mkRat (13752) 15625)), ((mkRat (370361) 500000), 1), ((mkRat (232631) 500000), (mkRat (879053) 1000000)), ((mkRat (360259) 1000000), (mkRat (847823) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox8 bittt_node_rpmpmmpppmmmppStage0CutData9 = some bittt_node_rpmpmmpppmmmppStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData10 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox10 : Box := [((mkRat (436443) 1000000), (mkRat (887883) 1000000)), ((mkRat (55077) 125000), (mkRat (1421) 1600)), ((mkRat (52357) 500000), (mkRat (198303) 500000)), ((mkRat (52357) 500000), (mkRat (212779) 1000000)), ((mkRat (7041) 31250), (mkRat (313299) 500000)), ((mkRat (116509) 1000000), (mkRat (52767) 250000)), ((mkRat (231631) 1000000), (mkRat (655439) 1000000)), ((mkRat (176369) 500000), (mkRat (210033) 250000)), ((mkRat (903707) 1000000), 1), ((mkRat (450621) 1000000), (mkRat (176013) 200000)), ((mkRat (56147) 125000), (mkRat (13752) 15625)), ((mkRat (370361) 500000), 1), ((mkRat (232631) 500000), (mkRat (879053) 1000000)), ((mkRat (181889) 500000), (mkRat (847823) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox9 bittt_node_rpmpmmpppmmmppStage0CutData10 = some bittt_node_rpmpmmpppmmmppStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData11 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox11 : Box := [((mkRat (436443) 1000000), (mkRat (887883) 1000000)), ((mkRat (55077) 125000), (mkRat (1421) 1600)), ((mkRat (52357) 500000), (mkRat (198303) 500000)), ((mkRat (52357) 500000), (mkRat (212779) 1000000)), ((mkRat (7041) 31250), (mkRat (313299) 500000)), ((mkRat (116509) 1000000), (mkRat (104337) 500000)), ((mkRat (231631) 1000000), (mkRat (16379) 25000)), ((mkRat (176369) 500000), (mkRat (839579) 1000000)), ((mkRat (181321) 200000), 1), ((mkRat (450621) 1000000), (mkRat (176013) 200000)), ((mkRat (56147) 125000), (mkRat (13752) 15625)), ((mkRat (370361) 500000), 1), ((mkRat (234271) 500000), (mkRat (879053) 1000000)), ((mkRat (181889) 500000), (mkRat (847823) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox10 bittt_node_rpmpmmpppmmmppStage0CutData11 = some bittt_node_rpmpmmpppmmmppStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData12 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox12 : Box := [((mkRat (55077) 125000), (mkRat (887883) 1000000)), ((mkRat (55077) 125000), (mkRat (887883) 1000000)), ((mkRat (52357) 500000), (mkRat (394603) 1000000)), ((mkRat (52357) 500000), (mkRat (212779) 1000000)), ((mkRat (7041) 31250), (mkRat (313299) 500000)), ((mkRat (116509) 1000000), (mkRat (104337) 500000)), ((mkRat (231631) 1000000), (mkRat (16379) 25000)), ((mkRat (176369) 500000), (mkRat (839579) 1000000)), ((mkRat (181321) 200000), 1), ((mkRat (5637) 12500), (mkRat (176013) 200000)), ((mkRat (56147) 125000), (mkRat (176011) 200000)), ((mkRat (370361) 500000), 1), ((mkRat (234271) 500000), (mkRat (879053) 1000000)), ((mkRat (181889) 500000), (mkRat (847823) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox11 bittt_node_rpmpmmpppmmmppStage0CutData12 = some bittt_node_rpmpmmpppmmmppStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData13 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox13 : Box := [((mkRat (55077) 125000), (mkRat (887569) 1000000)), ((mkRat (55077) 125000), (mkRat (887883) 1000000)), ((mkRat (104743) 1000000), (mkRat (394603) 1000000)), ((mkRat (104743) 1000000), (mkRat (212779) 1000000)), ((mkRat (7041) 31250), (mkRat (313299) 500000)), ((mkRat (116509) 1000000), (mkRat (104337) 500000)), ((mkRat (231631) 1000000), (mkRat (16379) 25000)), ((mkRat (176369) 500000), (mkRat (839579) 1000000)), ((mkRat (181321) 200000), 1), ((mkRat (5637) 12500), (mkRat (880053) 1000000)), ((mkRat (56147) 125000), (mkRat (176011) 200000)), ((mkRat (92631) 125000), 1), ((mkRat (234271) 500000), (mkRat (879053) 1000000)), ((mkRat (181889) 500000), (mkRat (847823) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox12 bittt_node_rpmpmmpppmmmppStage0CutData13 = some bittt_node_rpmpmmpppmmmppStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData14 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox14 : Box := [((mkRat (55077) 125000), (mkRat (887569) 1000000)), ((mkRat (445671) 1000000), (mkRat (887883) 1000000)), ((mkRat (104743) 1000000), (mkRat (394603) 1000000)), ((mkRat (104743) 1000000), (mkRat (212779) 1000000)), ((mkRat (7041) 31250), (mkRat (313299) 500000)), ((mkRat (116509) 1000000), (mkRat (104337) 500000)), ((mkRat (231899) 1000000), (mkRat (16379) 25000)), ((mkRat (176369) 500000), (mkRat (839579) 1000000)), ((mkRat (181321) 200000), 1), ((mkRat (5637) 12500), (mkRat (880053) 1000000)), ((mkRat (449271) 1000000), (mkRat (176011) 200000)), ((mkRat (92631) 125000), 1), ((mkRat (234271) 500000), (mkRat (109303) 125000)), ((mkRat (181889) 500000), (mkRat (423689) 500000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox13 bittt_node_rpmpmmpppmmmppStage0CutData14 = some bittt_node_rpmpmmpppmmmppStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData15 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox15 : Box := [((mkRat (55077) 125000), (mkRat (887569) 1000000)), ((mkRat (445671) 1000000), (mkRat (887883) 1000000)), ((mkRat (104743) 1000000), (mkRat (394603) 1000000)), ((mkRat (104743) 1000000), (mkRat (212779) 1000000)), ((mkRat (3528) 15625), (mkRat (78253) 125000)), ((mkRat (116599) 1000000), (mkRat (104337) 500000)), ((mkRat (231899) 1000000), (mkRat (16379) 25000)), ((mkRat (88193) 250000), (mkRat (839579) 1000000)), ((mkRat (181321) 200000), 1), ((mkRat (5637) 12500), (mkRat (880053) 1000000)), ((mkRat (449271) 1000000), (mkRat (176011) 200000)), ((mkRat (92631) 125000), 1), ((mkRat (234271) 500000), (mkRat (109303) 125000)), ((mkRat (72827) 200000), (mkRat (423689) 500000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox14 bittt_node_rpmpmmpppmmmppStage0CutData15 = some bittt_node_rpmpmmpppmmmppStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData16 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox16 : Box := [((mkRat (55077) 125000), (mkRat (887569) 1000000)), ((mkRat (445671) 1000000), (mkRat (887883) 1000000)), ((mkRat (104743) 1000000), (mkRat (394603) 1000000)), ((mkRat (104743) 1000000), (mkRat (21261) 100000)), ((mkRat (3528) 15625), (mkRat (78253) 125000)), ((mkRat (116599) 1000000), (mkRat (104293) 500000)), ((mkRat (231899) 1000000), (mkRat (81891) 125000)), ((mkRat (88193) 250000), (mkRat (839579) 1000000)), ((mkRat (906779) 1000000), 1), ((mkRat (5637) 12500), (mkRat (880053) 1000000)), ((mkRat (449271) 1000000), (mkRat (176011) 200000)), ((mkRat (92631) 125000), 1), ((mkRat (468747) 1000000), (mkRat (109303) 125000)), ((mkRat (72827) 200000), (mkRat (423689) 500000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox15 bittt_node_rpmpmmpppmmmppStage0CutData16 = some bittt_node_rpmpmmpppmmmppStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage0CutData17 : List Cut := (bittt_node_rpmpmmpppmmmppStage0.coordinate.updates.drop 80).take 5
def bittt_node_rpmpmmpppmmmppStage0CutBox17 : Box := [((mkRat (445671) 1000000), (mkRat (887569) 1000000)), ((mkRat (445671) 1000000), (mkRat (887569) 1000000)), ((mkRat (104743) 1000000), (mkRat (394583) 1000000)), ((mkRat (104743) 1000000), (mkRat (21261) 100000)), ((mkRat (3528) 15625), (mkRat (78253) 125000)), ((mkRat (116599) 1000000), (mkRat (104293) 500000)), ((mkRat (231899) 1000000), (mkRat (81891) 125000)), ((mkRat (88193) 250000), (mkRat (41977) 50000)), ((mkRat (906779) 1000000), 1), ((mkRat (112753) 250000), (mkRat (880053) 1000000)), ((mkRat (449271) 1000000), (mkRat (176011) 200000)), ((mkRat (92631) 125000), 1), ((mkRat (468747) 1000000), (mkRat (109303) 125000)), ((mkRat (72827) 200000), (mkRat (423689) 500000))]
theorem bittt_node_rpmpmmpppmmmppStage0Cut17_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0CutBox16 bittt_node_rpmpmmpppmmmppStage0CutData17 = some bittt_node_rpmpmmpppmmmppStage0CutBox17 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0.coordinate.updates = some bittt_node_rpmpmmpppmmmppStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmppStage0CutData1 ++ (bittt_node_rpmpmmpppmmmppStage0CutData2 ++ (bittt_node_rpmpmmpppmmmppStage0CutData3 ++ (bittt_node_rpmpmmpppmmmppStage0CutData4 ++ (bittt_node_rpmpmmpppmmmppStage0CutData5 ++ (bittt_node_rpmpmmpppmmmppStage0CutData6 ++ (bittt_node_rpmpmmpppmmmppStage0CutData7 ++ (bittt_node_rpmpmmpppmmmppStage0CutData8 ++ (bittt_node_rpmpmmpppmmmppStage0CutData9 ++ (bittt_node_rpmpmmpppmmmppStage0CutData10 ++ (bittt_node_rpmpmmpppmmmppStage0CutData11 ++ (bittt_node_rpmpmmpppmmmppStage0CutData12 ++ (bittt_node_rpmpmmpppmmmppStage0CutData13 ++ (bittt_node_rpmpmmpppmmmppStage0CutData14 ++ (bittt_node_rpmpmmpppmmmppStage0CutData15 ++ (bittt_node_rpmpmmpppmmmppStage0CutData16 ++ (bittt_node_rpmpmmpppmmmppStage0CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmppStage0CutBox17 = bittt_node_rpmpmmpppmmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0Input updates = some bittt_node_rpmpmmpppmmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage0Cut16_checked (bittt_node_rpmpmmpppmmmppStage0Cut17_checked))))))))))))))))))

theorem bittt_node_rpmpmmpppmmmppStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmmppStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmmppStage0Input bittt_node_rpmpmmpppmmmppStage0Facts5 bittt_node_rpmpmmpppmmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmppStage0Factors_checked bittt_node_rpmpmmpppmmmppStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmmppStage0_checked : bittt_node_rpmpmmpppmmmppStage0.check .bittt bittt_node_rpmpmmpppmmmppStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmppStage0Signs_checked bittt_node_rpmpmmpppmmmppStage0Area_checked (bittt_node_rpmpmmpppmmmppStage0Records_eq ▸ bittt_node_rpmpmmpppmmmppStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmmppStage1Input : Box := [((mkRat (445671) 1000000), (mkRat (887569) 1000000)), ((mkRat (445671) 1000000), (mkRat (887569) 1000000)), ((mkRat (104743) 1000000), (mkRat (394583) 1000000)), ((mkRat (104743) 1000000), (mkRat (21261) 100000)), ((mkRat (3528) 15625), (mkRat (78253) 125000)), ((mkRat (116599) 1000000), (mkRat (104293) 500000)), ((mkRat (231899) 1000000), (mkRat (81891) 125000)), ((mkRat (88193) 250000), (mkRat (41977) 50000)), ((mkRat (906779) 1000000), 1), ((mkRat (112753) 250000), (mkRat (880053) 1000000)), ((mkRat (449271) 1000000), (mkRat (176011) 200000)), ((mkRat (92631) 125000), 1), ((mkRat (468747) 1000000), (mkRat (109303) 125000)), ((mkRat (72827) 200000), (mkRat (423689) 500000))]

def bittt_node_rpmpmmpppmmmppStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpppmmmppStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmppStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmppStage1Facts1 : List SFact := bittt_node_rpmpmmpppmmmppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppStage1Facts0
theorem bittt_node_rpmpmmpppmmmppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts0 bittt_node_rpmpmmpppmmmppStage1SignData1 = some bittt_node_rpmpmmpppmmmppStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmppStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmppStage1Facts2 : List SFact := bittt_node_rpmpmmpppmmmppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppStage1Facts1
theorem bittt_node_rpmpmmpppmmmppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts1 bittt_node_rpmpmmpppmmmppStage1SignData2 = some bittt_node_rpmpmmpppmmmppStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmppStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmppStage1Facts3 : List SFact := bittt_node_rpmpmmpppmmmppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppStage1Facts2
theorem bittt_node_rpmpmmpppmmmppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts2 bittt_node_rpmpmmpppmmmppStage1SignData3 = some bittt_node_rpmpmmpppmmmppStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmppStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmppStage1Facts4 : List SFact := bittt_node_rpmpmmpppmmmppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppStage1Facts3
theorem bittt_node_rpmpmmpppmmmppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts3 bittt_node_rpmpmmpppmmmppStage1SignData4 = some bittt_node_rpmpmmpppmmmppStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmppStage1.signs.drop 32).take 6
def bittt_node_rpmpmmpppmmmppStage1Facts5 : List SFact := bittt_node_rpmpmmpppmmmppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppStage1Facts4
theorem bittt_node_rpmpmmpppmmmppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts4 bittt_node_rpmpmmpppmmmppStage1SignData5 = some bittt_node_rpmpmmpppmmmppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts0 bittt_node_rpmpmmpppmmmppStage1.signs = some bittt_node_rpmpmmpppmmmppStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmppStage1SignData1 ++ (bittt_node_rpmpmmpppmmmppStage1SignData2 ++ (bittt_node_rpmpmmpppmmmppStage1SignData3 ++ (bittt_node_rpmpmmpppmmmppStage1SignData4 ++ (bittt_node_rpmpmmpppmmmppStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts0 steps = some bittt_node_rpmpmmpppmmmppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmppStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppStage1Signs4_checked (bittt_node_rpmpmmpppmmmppStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmppStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage1.area.seeds (48,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Seeds_checked : bittt_node_rpmpmmpppmmmppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppStage1Seeds0_checked, bittt_node_rpmpmmpppmmmppStage1Seeds1_checked, bittt_node_rpmpmmpppmmmppStage1Seeds2_checked, bittt_node_rpmpmmpppmmmppStage1Seeds3_checked, bittt_node_rpmpmmpppmmmppStage1Seeds4_checked, bittt_node_rpmpmmpppmmmppStage1Seeds5_checked, bittt_node_rpmpmmpppmmmppStage1Seeds6_checked]

def bittt_node_rpmpmmpppmmmppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (445671) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (404125103709) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (91610770837) 100000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (9072226527) 50000000000))⟩,
    ⟨47, true, ((mkRat (71967093167) 100000000000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨234, true, ((mkRat (183128230537) 1000000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (787778729761) 1000000000000))⟩,
    ⟨13, false, ((mkRat (887569) 1000000))⟩,
    ⟨24, false, ((mkRat (887569) 1000000))⟩,
    ⟨34, false, ((mkRat (989028903951) 1000000000000))⟩,
    ⟨37, false, ((mkRat (785074247203) 1000000000000))⟩,
    ⟨45, false, ((mkRat (613811070943) 1000000000000))⟩,
    ⟨48, false, ((mkRat (100304426167) 125000000000))⟩,
    ⟨247, false, ((mkRat (3337358239) 3906250000))⟩,
    ⟨457, false, ((mkRat (388175732327) 500000000000))⟩,
    ⟨345, false, ((mkRat (142917) 200000))⟩,
    ⟨459, false, ((mkRat (36897) 62500))⟩,
    ⟨15, true, ((mkRat (50333) 500000))⟩,
    ⟨45, true, ((mkRat (96887) 500000))⟩,
    ⟨58, true, ((mkRat (115261) 1000000))⟩,
    ⟨46, true, ((mkRat (72223) 500000))⟩,
    ⟨357, true, ((mkRat (147421) 1000000))⟩,
    ⟨356, true, ((mkRat (63063) 500000))⟩,
    ⟨245, true, ((mkRat (16871) 125000))⟩,
    ⟨257, true, ((mkRat (6599) 50000))⟩,
    ⟨359, true, ((mkRat (52301) 500000))⟩,
    ⟨89, true, ((mkRat (120563) 1000000))⟩,
    ⟨345, false, ((mkRat (140451) 200000))⟩,
    ⟨37, true, ((mkRat (333421) 1000000))⟩,
    ⟨39, true, ((mkRat (145301) 500000))⟩,
    ⟨78, true, ((mkRat (306563) 1000000))⟩,
    ⟨345, true, ((mkRat (156063) 500000))⟩,
    ⟨357, true, ((mkRat (18631) 125000))⟩,
    ⟨359, true, ((mkRat (15381) 125000))⟩,
    ⟨45, false, ((mkRat (583903) 1000000))⟩,
    ⟨58, true, ((mkRat (59263) 500000))⟩,
    ⟨569, true, ((mkRat (28639) 250000))⟩,
    ⟨46, true, ((mkRat (73491) 500000))⟩,
    ⟨467, true, ((mkRat (64427) 500000))⟩,
    ⟨239, true, ((mkRat (25949) 250000))⟩,
    ⟨678, true, ((mkRat (122301) 1000000))⟩,
    ⟨39, true, ((mkRat (38631) 125000))⟩,
    ⟨459, true, ((mkRat (75139) 250000))⟩,
    ⟨139, true, ((mkRat (2017) 15625))⟩,
    ⟨357, true, ((mkRat (20031) 125000))⟩,
    ⟨356, true, ((mkRat (130343) 1000000))⟩,
    ⟨345, true, ((mkRat (316343) 1000000))⟩,
    ⟨359, true, ((mkRat (32753) 250000))⟩,
    ⟨568, true, ((mkRat (14813) 125000))⟩,
    ⟨567, true, ((mkRat (196723) 1000000))⟩,
    ⟨569, true, ((mkRat (23411) 200000))⟩,
    ⟨39, true, ((mkRat (79253) 250000))⟩,
    ⟨458, true, ((mkRat (38063) 125000))⟩,
    ⟨459, true, ((mkRat (60611) 200000))⟩,
    ⟨139, true, ((mkRat (65667) 500000))⟩,
    ⟨356, true, ((mkRat (8177) 62500))⟩,
    ⟨345, true, ((mkRat (9901) 31250))⟩,
    ⟨359, true, ((mkRat (132217) 1000000))⟩,
    ⟨569, true, ((mkRat (3667) 31250))⟩,
    ⟨39, true, ((mkRat (318217) 1000000))⟩,
    ⟨459, true, ((mkRat (18959) 62500))⟩,
    ⟨139, true, ((mkRat (65837) 500000))⟩,
    ⟨356, true, ((mkRat (130889) 1000000))⟩,
    ⟨345, true, ((mkRat (316889) 1000000))⟩,
    ⟨359, true, ((mkRat (331) 2500))⟩,
    ⟨45, false, ((mkRat (28957) 50000))⟩,
    ⟨569, true, ((mkRat (58689) 500000))⟩,
    ⟨39, true, ((mkRat (199) 625))⟩,
    ⟨459, true, ((mkRat (151689) 500000))⟩,
    ⟨139, true, ((mkRat (65863) 500000))⟩,
    ⟨357, true, ((mkRat (162331) 1000000))⟩,
    ⟨356, true, ((mkRat (8181) 62500))⟩,
    ⟨37, true, ((mkRat (348331) 1000000))⟩,
    ⟨345, true, ((mkRat (9903) 31250))⟩,
    ⟨359, true, ((mkRat (132427) 1000000))⟩,
    ⟨45, false, ((mkRat (579133) 1000000))⟩,
    ⟨569, true, ((mkRat (58691) 500000))⟩,
    ⟨36, true, ((mkRat (332157) 1000000))⟩,
    ⟨39, true, ((mkRat (318427) 1000000))⟩,
    ⟨459, true, ((mkRat (151691) 500000))⟩,
    ⟨139, true, ((mkRat (131733) 1000000))⟩,
    ⟨359, true, ((mkRat (132431) 1000000))⟩,
    ⟨39, true, ((mkRat (318431) 1000000))⟩,
    ⟨139, true, ((mkRat (65867) 500000))⟩,
    ⟨359, true, ((mkRat (8277) 62500))⟩,
    ⟨39, true, ((mkRat (9951) 31250))⟩]
theorem bittt_node_rpmpmmpppmmmppStage1Records_eq : bittt_node_rpmpmmpppmmmppStage1Records = bittt_node_rpmpmmpppmmmppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmppStage1Area0_checked :
    bittt_node_rpmpmmpppmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 bittt_node_rpmpmmpppmmmppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Area1_checked :
    bittt_node_rpmpmmpppmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 bittt_node_rpmpmmpppmmmppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Area2_checked :
    bittt_node_rpmpmmpppmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 bittt_node_rpmpmmpppmmmppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Area3_checked :
    bittt_node_rpmpmmpppmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 bittt_node_rpmpmmpppmmmppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Area4_checked :
    bittt_node_rpmpmmpppmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 bittt_node_rpmpmmpppmmmppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Area5_checked :
    bittt_node_rpmpmmpppmmmppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 bittt_node_rpmpmmpppmmmppStage1Records (60,11) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Area_checked :
    bittt_node_rpmpmmpppmmmppStage1.area.check .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 11)] bittt_node_rpmpmmpppmmmppStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppStage1Area0_checked, bittt_node_rpmpmmpppmmmppStage1Area1_checked, bittt_node_rpmpmmpppmmmppStage1Area2_checked, bittt_node_rpmpmmpppmmmppStage1Area3_checked, bittt_node_rpmpmmpppmmmppStage1Area4_checked, bittt_node_rpmpmmpppmmmppStage1Area5_checked]

theorem bittt_node_rpmpmmpppmmmppStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 bittt_node_rpmpmmpppmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 bittt_node_rpmpmmpppmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmppStage1.coordinate.factors (16,7)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 bittt_node_rpmpmmpppmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Factors_checked : bittt_node_rpmpmmpppmmmppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 bittt_node_rpmpmmpppmmmppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppStage1Factors0_checked, bittt_node_rpmpmmpppmmmppStage1Factors1_checked, bittt_node_rpmpmmpppmmmppStage1Factors2_checked]

def bittt_node_rpmpmmpppmmmppStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmmmppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmppStage1CutBox1 : Box := [((mkRat (445671) 1000000), (mkRat (887391) 1000000)), ((mkRat (445671) 1000000), (mkRat (887569) 1000000)), ((mkRat (5239) 50000), (mkRat (394583) 1000000)), ((mkRat (5239) 50000), (mkRat (21261) 100000)), ((mkRat (3528) 15625), (mkRat (78253) 125000)), ((mkRat (116599) 1000000), (mkRat (104293) 500000)), ((mkRat (231899) 1000000), (mkRat (81891) 125000)), ((mkRat (88193) 250000), (mkRat (41977) 50000)), ((mkRat (906779) 1000000), 1), ((mkRat (112753) 250000), (mkRat (880053) 1000000)), ((mkRat (449271) 1000000), (mkRat (880043) 1000000)), ((mkRat (370537) 500000), 1), ((mkRat (468747) 1000000), (mkRat (109303) 125000)), ((mkRat (72827) 200000), (mkRat (423689) 500000))]
theorem bittt_node_rpmpmmpppmmmppStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1CutData1 = some bittt_node_rpmpmmpppmmmppStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage1CutData2 : List Cut := (bittt_node_rpmpmmpppmmmppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmppStage1CutBox2 : Box := [((mkRat (445671) 1000000), (mkRat (887391) 1000000)), ((mkRat (445859) 1000000), (mkRat (887569) 1000000)), ((mkRat (5239) 50000), (mkRat (394583) 1000000)), ((mkRat (5239) 50000), (mkRat (21261) 100000)), ((mkRat (3528) 15625), (mkRat (78253) 125000)), ((mkRat (116599) 1000000), (mkRat (104293) 500000)), ((mkRat (231899) 1000000), (mkRat (81891) 125000)), ((mkRat (88193) 250000), (mkRat (41977) 50000)), ((mkRat (906779) 1000000), 1), ((mkRat (112753) 250000), (mkRat (880041) 1000000)), ((mkRat (17979) 40000), (mkRat (880043) 1000000)), ((mkRat (370537) 500000), 1), ((mkRat (468747) 1000000), (mkRat (34963) 40000)), ((mkRat (72827) 200000), (mkRat (52959) 62500))]
theorem bittt_node_rpmpmmpppmmmppStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage1CutBox1 bittt_node_rpmpmmpppmmmppStage1CutData2 = some bittt_node_rpmpmmpppmmmppStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage1CutData3 : List Cut := (bittt_node_rpmpmmpppmmmppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmppStage1CutBox3 : Box := [((mkRat (445671) 1000000), (mkRat (887391) 1000000)), ((mkRat (445859) 1000000), (mkRat (887569) 1000000)), ((mkRat (5239) 50000), (mkRat (394583) 1000000)), ((mkRat (5239) 50000), (mkRat (21261) 100000)), ((mkRat (225879) 1000000), (mkRat (78253) 125000)), ((mkRat (58329) 500000), (mkRat (104293) 500000)), ((mkRat (46407) 200000), (mkRat (81891) 125000)), ((mkRat (356469) 1000000), (mkRat (41977) 50000)), ((mkRat (906779) 1000000), 1), ((mkRat (112753) 250000), (mkRat (880041) 1000000)), ((mkRat (17979) 40000), (mkRat (880043) 1000000)), ((mkRat (370537) 500000), 1), ((mkRat (468747) 1000000), (mkRat (34963) 40000)), ((mkRat (367547) 1000000), (mkRat (52959) 62500))]
theorem bittt_node_rpmpmmpppmmmppStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage1CutBox2 bittt_node_rpmpmmpppmmmppStage1CutData3 = some bittt_node_rpmpmmpppmmmppStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage1CutData4 : List Cut := (bittt_node_rpmpmmpppmmmppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmppStage1CutBox4 : Box := [((mkRat (445671) 1000000), (mkRat (887391) 1000000)), ((mkRat (445859) 1000000), (mkRat (887569) 1000000)), ((mkRat (5239) 50000), (mkRat (394583) 1000000)), ((mkRat (5239) 50000), (mkRat (26567) 125000)), ((mkRat (225879) 1000000), (mkRat (623481) 1000000)), ((mkRat (58329) 500000), (mkRat (41709) 200000)), ((mkRat (46407) 200000), (mkRat (81891) 125000)), ((mkRat (356469) 1000000), (mkRat (41977) 50000)), ((mkRat (453439) 500000), 1), ((mkRat (112753) 250000), (mkRat (880041) 1000000)), ((mkRat (17979) 40000), (mkRat (880043) 1000000)), ((mkRat (370537) 500000), 1), ((mkRat (93831) 200000), (mkRat (34963) 40000)), ((mkRat (367547) 1000000), (mkRat (52959) 62500))]
theorem bittt_node_rpmpmmpppmmmppStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage1CutBox3 bittt_node_rpmpmmpppmmmppStage1CutData4 = some bittt_node_rpmpmmpppmmmppStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage1CutData5 : List Cut := (bittt_node_rpmpmmpppmmmppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmppStage1CutBox5 : Box := [((mkRat (445859) 1000000), (mkRat (887391) 1000000)), ((mkRat (445859) 1000000), (mkRat (887391) 1000000)), ((mkRat (5239) 50000), (mkRat (197279) 500000)), ((mkRat (5239) 50000), (mkRat (26567) 125000)), ((mkRat (225879) 1000000), (mkRat (623481) 1000000)), ((mkRat (58329) 500000), (mkRat (41709) 200000)), ((mkRat (46407) 200000), (mkRat (32731) 50000)), ((mkRat (356469) 1000000), (mkRat (839013) 1000000)), ((mkRat (453439) 500000), 1), ((mkRat (112753) 250000), (mkRat (880041) 1000000)), ((mkRat (17979) 40000), (mkRat (880043) 1000000)), ((mkRat (370537) 500000), 1), ((mkRat (93831) 200000), (mkRat (34963) 40000)), ((mkRat (367547) 1000000), (mkRat (52959) 62500))]
theorem bittt_node_rpmpmmpppmmmppStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage1CutBox4 bittt_node_rpmpmmpppmmmppStage1CutData5 = some bittt_node_rpmpmmpppmmmppStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage1CutData6 : List Cut := (bittt_node_rpmpmmpppmmmppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmppStage1CutBox6 : Box := [((mkRat (445859) 1000000), (mkRat (55457) 62500)), ((mkRat (445859) 1000000), (mkRat (887391) 1000000)), ((mkRat (104801) 1000000), (mkRat (197279) 500000)), ((mkRat (104801) 1000000), (mkRat (26567) 125000)), ((mkRat (225879) 1000000), (mkRat (623481) 1000000)), ((mkRat (58329) 500000), (mkRat (41709) 200000)), ((mkRat (46407) 200000), (mkRat (32731) 50000)), ((mkRat (356469) 1000000), (mkRat (839013) 1000000)), ((mkRat (453439) 500000), 1), ((mkRat (451041) 1000000), (mkRat (880041) 1000000)), ((mkRat (17979) 40000), (mkRat (880043) 1000000)), ((mkRat (148221) 200000), 1), ((mkRat (93831) 200000), (mkRat (34963) 40000)), ((mkRat (367547) 1000000), (mkRat (52959) 62500))]
theorem bittt_node_rpmpmmpppmmmppStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage1CutBox5 bittt_node_rpmpmmpppmmmppStage1CutData6 = some bittt_node_rpmpmmpppmmmppStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage1CutData7 : List Cut := (bittt_node_rpmpmmpppmmmppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmppStage1CutBox7 : Box := [((mkRat (445859) 1000000), (mkRat (55457) 62500)), ((mkRat (222973) 500000), (mkRat (887391) 1000000)), ((mkRat (104801) 1000000), (mkRat (197279) 500000)), ((mkRat (104801) 1000000), (mkRat (26567) 125000)), ((mkRat (225879) 1000000), (mkRat (623481) 1000000)), ((mkRat (58329) 500000), (mkRat (41709) 200000)), ((mkRat (232149) 1000000), (mkRat (32731) 50000)), ((mkRat (356469) 1000000), (mkRat (839013) 1000000)), ((mkRat (453439) 500000), 1), ((mkRat (451041) 1000000), (mkRat (880041) 1000000)), ((mkRat (449519) 1000000), (mkRat (880043) 1000000)), ((mkRat (148221) 200000), 1), ((mkRat (93831) 200000), (mkRat (870953) 1000000)), ((mkRat (367547) 1000000), (mkRat (847289) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage1CutBox6 bittt_node_rpmpmmpppmmmppStage1CutData7 = some bittt_node_rpmpmmpppmmmppStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage1CutData8 : List Cut := (bittt_node_rpmpmmpppmmmppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmppStage1CutBox8 : Box := [((mkRat (445859) 1000000), (mkRat (55457) 62500)), ((mkRat (222973) 500000), (mkRat (887391) 1000000)), ((mkRat (104801) 1000000), (mkRat (197279) 500000)), ((mkRat (104801) 1000000), (mkRat (26567) 125000)), ((mkRat (112953) 500000), (mkRat (623457) 1000000)), ((mkRat (1823) 15625), (mkRat (41709) 200000)), ((mkRat (232149) 1000000), (mkRat (32731) 50000)), ((mkRat (178243) 500000), (mkRat (839013) 1000000)), ((mkRat (453439) 500000), 1), ((mkRat (451041) 1000000), (mkRat (880041) 1000000)), ((mkRat (449519) 1000000), (mkRat (880043) 1000000)), ((mkRat (148221) 200000), 1), ((mkRat (93831) 200000), (mkRat (870953) 1000000)), ((mkRat (367599) 1000000), (mkRat (847289) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage1CutBox7 bittt_node_rpmpmmpppmmmppStage1CutData8 = some bittt_node_rpmpmmpppmmmppStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage1CutData9 : List Cut := (bittt_node_rpmpmmpppmmmppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmppStage1CutBox9 : Box := [((mkRat (445859) 1000000), (mkRat (55457) 62500)), ((mkRat (222973) 500000), (mkRat (887391) 1000000)), ((mkRat (104801) 1000000), (mkRat (197279) 500000)), ((mkRat (104801) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (623457) 1000000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (232149) 1000000), (mkRat (32731) 50000)), ((mkRat (178243) 500000), (mkRat (838997) 1000000)), ((mkRat (28341) 31250), 1), ((mkRat (451041) 1000000), (mkRat (880041) 1000000)), ((mkRat (449519) 1000000), (mkRat (880043) 1000000)), ((mkRat (148221) 200000), 1), ((mkRat (469191) 1000000), (mkRat (870953) 1000000)), ((mkRat (367599) 1000000), (mkRat (847289) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage1CutBox8 bittt_node_rpmpmmpppmmmppStage1CutData9 = some bittt_node_rpmpmmpppmmmppStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage1CutData10 : List Cut := (bittt_node_rpmpmmpppmmmppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmmmppStage1CutBox10 : Box := [((mkRat (222973) 500000), (mkRat (887293) 1000000)), ((mkRat (222973) 500000), (mkRat (55457) 62500)), ((mkRat (104801) 1000000), (mkRat (24659) 62500)), ((mkRat (104801) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (623457) 1000000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (232149) 1000000), (mkRat (32731) 50000)), ((mkRat (178243) 500000), (mkRat (838997) 1000000)), ((mkRat (28341) 31250), 1), ((mkRat (225527) 500000), (mkRat (880041) 1000000)), ((mkRat (449519) 1000000), (mkRat (880043) 1000000)), ((mkRat (148221) 200000), 1), ((mkRat (469191) 1000000), (mkRat (870953) 1000000)), ((mkRat (367599) 1000000), (mkRat (847289) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage1CutBox9 bittt_node_rpmpmmpppmmmppStage1CutData10 = some bittt_node_rpmpmmpppmmmppStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppStage1CutData11 : List Cut := (bittt_node_rpmpmmpppmmmppStage1.coordinate.updates.drop 50).take 4
def bittt_node_rpmpmmpppmmmppStage1CutBox11 : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104801) 1000000), (mkRat (24659) 62500)), ((mkRat (104801) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (623457) 1000000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (232149) 1000000), (mkRat (32731) 50000)), ((mkRat (178243) 500000), (mkRat (838997) 1000000)), ((mkRat (28341) 31250), 1), ((mkRat (225527) 500000), (mkRat (880041) 1000000)), ((mkRat (449519) 1000000), (mkRat (880043) 1000000)), ((mkRat (148221) 200000), 1), ((mkRat (469191) 1000000), (mkRat (54431) 62500)), ((mkRat (367599) 1000000), (mkRat (847289) 1000000))]
theorem bittt_node_rpmpmmpppmmmppStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage1CutBox10 bittt_node_rpmpmmpppmmmppStage1CutData11 = some bittt_node_rpmpmmpppmmmppStage1CutBox11 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1.coordinate.updates = some bittt_node_rpmpmmpppmmmppStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmppStage1CutData1 ++ (bittt_node_rpmpmmpppmmmppStage1CutData2 ++ (bittt_node_rpmpmmpppmmmppStage1CutData3 ++ (bittt_node_rpmpmmpppmmmppStage1CutData4 ++ (bittt_node_rpmpmmpppmmmppStage1CutData5 ++ (bittt_node_rpmpmmpppmmmppStage1CutData6 ++ (bittt_node_rpmpmmpppmmmppStage1CutData7 ++ (bittt_node_rpmpmmpppmmmppStage1CutData8 ++ (bittt_node_rpmpmmpppmmmppStage1CutData9 ++ (bittt_node_rpmpmmpppmmmppStage1CutData10 ++ (bittt_node_rpmpmmpppmmmppStage1CutData11))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmppStage1CutBox11 = bittt_node_rpmpmmpppmmmppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage1Input updates = some bittt_node_rpmpmmpppmmmppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppStage1Cut10_checked (bittt_node_rpmpmmpppmmmppStage1Cut11_checked))))))))))))

theorem bittt_node_rpmpmmpppmmmppStage1Coordinate_checked :
    bittt_node_rpmpmmpppmmmppStage1.coordinate.check .bittt bittt_node_rpmpmmpppmmmppStage1Input bittt_node_rpmpmmpppmmmppStage1Facts5 bittt_node_rpmpmmpppmmmppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmppStage1Factors_checked bittt_node_rpmpmmpppmmmppStage1Cuts_checked

theorem bittt_node_rpmpmmpppmmmppStage1_checked : bittt_node_rpmpmmpppmmmppStage1.check .bittt bittt_node_rpmpmmpppmmmppStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmppStage1Signs_checked bittt_node_rpmpmmpppmmmppStage1Area_checked (bittt_node_rpmpmmpppmmmppStage1Records_eq ▸ bittt_node_rpmpmmpppmmmppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
