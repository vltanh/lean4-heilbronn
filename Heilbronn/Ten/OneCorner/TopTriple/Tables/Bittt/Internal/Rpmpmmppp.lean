module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmppp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (14255421721) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-13462689029) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 4, 5), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨4, 0, 1, 5, 6⟩ ((0, 4, 6), false),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (5631180741) 22675000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 6) true .box, ((mkRat (907) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [40, 4, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 11, 4, 9, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (122311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 7⟩), [22, 4, 20, 6, 40], ⟨areaIndex (3, 5, 7), true, ((mkRat (104693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 0, 14, 3, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 47, 29, 3, 46], ⟨areaIndex (0, 4, 6), true, ((mkRat (110901) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [49, 1, 3, 13, 0, 15, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [22, 3, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (4547) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [48, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (290693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [38, 51, 47, 1, 53, 16, 22], ⟨areaIndex (3, 5, 7), true, ((mkRat (2027) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [39, 18, 10, 1, 7, 17, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (112071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [40, 21, 50, 5, 37, 38], ⟨areaIndex (0, 2, 6), false, ((mkRat (839339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [41, 54, 11, 4, 3, 52], ⟨areaIndex (0, 4, 5), true, ((mkRat (63557) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [41, 54, 11, 4, 40, 22], ⟨areaIndex (3, 4, 5), false, ((mkRat (9209) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [58, 29, 25, 21, 3, 57], ⟨areaIndex (0, 4, 6), true, ((mkRat (60919) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [43, 33, 27, 24, 15, 51, 19], ⟨areaIndex (2, 5, 9), true, ((mkRat (46843) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [44, 34, 28, 24, 58, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (319137) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [51, 1, 57], ⟨areaIndex (0, 2, 4), true, ((mkRat (159199) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [60, 1, 12], ⟨areaIndex (0, 2, 9), true, ((mkRat (139843) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [54, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (19733) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [55, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (298071) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [62], ⟨areaIndex (0, 1, 3), true, ((mkRat (159199) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [38, 51, 57, 1, 64, 16, 22], ⟨areaIndex (3, 5, 7), true, ((mkRat (33047) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [56, 18, 10, 1, 65, 17, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (57861) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [40, 21, 59, 5, 37, 38], ⟨areaIndex (0, 2, 6), false, ((mkRat (416373) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [67, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (79547) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [68, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (150861) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [38, 51, 57, 1, 70, 16, 22], ⟨areaIndex (3, 5, 7), true, ((mkRat (13243) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [69, 18, 10, 1, 71, 17, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (116309) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [72, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (31843) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [73, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (302309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [38, 51, 57, 1, 74, 16, 22], ⟨areaIndex (3, 5, 7), true, ((mkRat (66227) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [69, 18, 10, 1, 75, 17, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (931) 8000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [76, 4, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (159227) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [77, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (2419) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [38, 51, 57, 1, 78, 16, 22], ⟨areaIndex (3, 5, 7), true, ((mkRat (16557) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [69, 18, 10, 1, 79, 17, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (58191) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [61, 35, 32, 29, 22, 80, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (2517) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [81, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (151191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [69, 18, 10, 1, 83, 17, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (116383) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [84, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (302383) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 7) true, [((mkRat (-279) 1000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 62 (0, 2, 4) true, [((mkRat (-159199) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 66 (0, 1, 3) false, [((mkRat (-159199) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 82 (3, 6, 7) false, [((mkRat (-2517) 20000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 63 (0, 2, 9) true, [((mkRat (-139843) 500000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 4 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 11 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 5 (0, 3, 6) true, [((mkRat (-279) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 85 (0, 3, 9) true, [((mkRat (-302383) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 31 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 59 (0, 4, 6) false, [((mkRat (-60919) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 13 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 30 (4, 5, 8) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 33 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 29 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩],
    [⟨0, 1, true, ((mkRat (316269) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (159199) 500000))⟩,
    ⟨2, 0, true, ((mkRat (159199) 500000))⟩,
    ⟨3, 6, false, ((mkRat (840527) 1000000))⟩,
    ⟨4, 1, true, ((mkRat (326343) 1000000))⟩,
    ⟨5, 5, true, ((mkRat (103803) 1000000))⟩,
    ⟨6, 4, true, ((mkRat (176417) 1000000))⟩,
    ⟨7, 7, true, ((mkRat (291367) 1000000))⟩,
    ⟨8, 13, true, ((mkRat (339979) 1000000))⟩,
    ⟨9, 12, true, ((mkRat (417623) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (29787) 200000))⟩,
    ⟨11, 0, true, ((mkRat (326343) 1000000))⟩,
    ⟨12, 4, false, ((mkRat (803197) 1000000))⟩,
    ⟨13, 5, false, ((mkRat (646457) 1000000))⟩,
    ⟨13, 10, true, ((mkRat (80863) 200000))⟩,
    ⟨14, 13, false, ((mkRat (855289) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (51357) 250000))⟩,
    ⟨5, 5, true, ((mkRat (54703) 500000))⟩,
    ⟨6, 4, true, ((mkRat (721) 4000))⟩,
    ⟨7, 7, true, ((mkRat (37263) 125000))⟩,
    ⟨8, 13, true, ((mkRat (341221) 1000000))⟩,
    ⟨9, 12, true, ((mkRat (420451) 1000000))⟩,
    ⟨12, 4, false, ((mkRat (398797) 500000))⟩,
    ⟨13, 10, true, ((mkRat (203137) 500000))⟩,
    ⟨4, 1, true, ((mkRat (327007) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (854921) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (41307) 200000))⟩,
    ⟨5, 5, true, ((mkRat (109763) 1000000))⟩,
    ⟨6, 4, true, ((mkRat (90247) 500000))⟩,
    ⟨7, 7, true, ((mkRat (298207) 1000000))⟩,
    ⟨8, 13, true, ((mkRat (85371) 250000))⟩,
    ⟨9, 12, true, ((mkRat (210329) 500000))⟩,
    ⟨11, 0, true, ((mkRat (327007) 1000000))⟩],
    [((mkRat (327007) 1000000), 1), ((mkRat (327007) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (90247) 500000), (mkRat (398797) 500000)), ((mkRat (109763) 1000000), (mkRat (646457) 1000000)), ((mkRat (41307) 200000), (mkRat (840527) 1000000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (203137) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (210329) 500000), (mkRat (441077) 500000)), ((mkRat (85371) 250000), (mkRat (854921) 1000000))]⟩⟩

def bittt_node_rpmpmmpppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (9078810973) 226750000000)),
    .box (0, 3, 9) true ((mkRat (1532086673) 113375000000)),
    .box (0, 4, 5) false ((mkRat (18061540293) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-17373515171) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (5631180741) 22675000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 6) true .box, ((mkRat (907) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (684930479837) 907000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (351267044749) 500000000000)))], #[⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [2, 9, 3, 7, 39], ⟨areaIndex (0, 4, 5), true, ((mkRat (122311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 7⟩), [20, 3, 18, 5, 38], ⟨areaIndex (3, 5, 7), true, ((mkRat (104693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [21, 0, 12, 2, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [19, 45, 27, 2, 41], ⟨areaIndex (0, 4, 6), true, ((mkRat (118271) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [47, 1, 2, 11, 0, 13, 34], ⟨areaIndex (2, 4, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [20, 2, 39], ⟨areaIndex (0, 4, 7), true, ((mkRat (4547) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [46, 3, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (290693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [36, 49, 45, 1, 51, 14, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (2027) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [37, 16, 8, 1, 6, 15, 24], ⟨areaIndex (3, 5, 9), true, ((mkRat (112071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [38, 19, 48, 4, 35, 36], ⟨areaIndex (0, 2, 6), false, ((mkRat (52181) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [39, 52, 9, 3, 2, 50], ⟨areaIndex (0, 4, 5), true, ((mkRat (63557) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [39, 52, 9, 3, 38, 20], ⟨areaIndex (3, 4, 5), false, ((mkRat (9209) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [56, 27, 23, 19, 2, 55], ⟨areaIndex (0, 4, 6), true, ((mkRat (60919) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [42, 31, 25, 22, 13, 49, 17], ⟨areaIndex (2, 5, 9), true, ((mkRat (46843) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [43, 32, 26, 22, 56, 44], ⟨areaIndex (4, 5, 9), false, ((mkRat (159139) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [58, 1, 10], ⟨areaIndex (0, 2, 9), true, ((mkRat (139843) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [52, 3, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (19733) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [53, 3, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (298071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [36, 49, 55, 1, 61, 14, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (33047) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [54, 16, 8, 1, 62, 15, 24], ⟨areaIndex (3, 5, 9), true, ((mkRat (115843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [38, 19, 57, 4, 35, 36], ⟨areaIndex (0, 2, 6), false, ((mkRat (416373) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [63, 3, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (79547) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [64, 3, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (301843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [36, 49, 55, 1, 66, 14, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (13243) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [65, 16, 8, 1, 67, 15, 24], ⟨areaIndex (3, 5, 9), true, ((mkRat (116323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [68, 3, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (31843) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [69, 3, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (302323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [36, 49, 55, 1, 70, 14, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (66227) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [65, 16, 8, 1, 71, 15, 24], ⟨areaIndex (3, 5, 9), true, ((mkRat (14547) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [59, 33, 30, 27, 20, 72, 25], ⟨areaIndex (3, 6, 7), true, ((mkRat (62969) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [73, 3, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (37797) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [65, 16, 8, 1, 75, 15, 24], ⟨areaIndex (3, 5, 9), true, ((mkRat (58191) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [76, 3, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (151191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [65, 16, 8, 1, 77, 15, 24], ⟨areaIndex (3, 5, 9), true, ((mkRat (116383) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [78, 3, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (302383) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 11 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 28 (4, 5, 8) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 74 (3, 6, 7) false, [((mkRat (-62969) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 60 (0, 2, 9) true, [((mkRat (-139843) 500000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 31 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 27 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 3 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 9 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 79 (0, 3, 9) true, [((mkRat (-302383) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 29 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩],
    [⟨0, 4, false, ((mkRat (797237) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (406399) 1000000))⟩,
    ⟨2, 6, false, ((mkRat (26263) 31250))⟩,
    ⟨3, 1, true, ((mkRat (81787) 250000))⟩,
    ⟨4, 13, false, ((mkRat (427447) 500000))⟩,
    ⟨5, 6, true, ((mkRat (103303) 500000))⟩,
    ⟨6, 5, true, ((mkRat (21957) 200000))⟩,
    ⟨7, 4, true, ((mkRat (180509) 1000000))⟩,
    ⟨8, 13, true, ((mkRat (5336) 15625))⟩,
    ⟨9, 12, true, ((mkRat (420671) 1000000))⟩,
    ⟨10, 0, true, ((mkRat (81787) 250000))⟩,
    ⟨0, 4, false, ((mkRat (159443) 200000))⟩,
    ⟨3, 1, true, ((mkRat (163579) 500000))⟩,
    ⟨10, 0, true, ((mkRat (163579) 500000))⟩],
    [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (646457) 1000000)), ((mkRat (103303) 500000), (mkRat (26263) 31250)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]⟩⟩

def bittt_node_rpmpmmpppStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]

def bittt_node_rpmpmmpppStage0Facts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmpppStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppStage0Facts1 : List SFact := bittt_node_rpmpmmpppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppStage0Facts0
theorem bittt_node_rpmpmmpppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts0 bittt_node_rpmpmmpppStage0SignData1 = some bittt_node_rpmpmmpppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppStage0Facts2 : List SFact := bittt_node_rpmpmmpppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppStage0Facts1
theorem bittt_node_rpmpmmpppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts1 bittt_node_rpmpmmpppStage0SignData2 = some bittt_node_rpmpmmpppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppStage0Facts3 : List SFact := bittt_node_rpmpmmpppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppStage0Facts2
theorem bittt_node_rpmpmmpppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts2 bittt_node_rpmpmmpppStage0SignData3 = some bittt_node_rpmpmmpppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppStage0Facts4 : List SFact := bittt_node_rpmpmmpppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppStage0Facts3
theorem bittt_node_rpmpmmpppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts3 bittt_node_rpmpmmpppStage0SignData4 = some bittt_node_rpmpmmpppStage0Facts4 := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts0 bittt_node_rpmpmmpppStage0.signs = some bittt_node_rpmpmmpppStage0Facts4 := by
  let chunks := bittt_node_rpmpmmpppStage0SignData1 ++ (bittt_node_rpmpmmpppStage0SignData2 ++ (bittt_node_rpmpmmpppStage0SignData3 ++ (bittt_node_rpmpmmpppStage0SignData4)))
  have hSteps : chunks = bittt_node_rpmpmmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts0 steps = some bittt_node_rpmpmmpppStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppStage0Signs3_checked (bittt_node_rpmpmmpppStage0Signs4_checked))))

theorem bittt_node_rpmpmmpppStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppStage0.area.seeds (40,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage0Seeds_checked : bittt_node_rpmpmmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppStage0Seeds0_checked, bittt_node_rpmpmmpppStage0Seeds1_checked, bittt_node_rpmpmmpppStage0Seeds2_checked, bittt_node_rpmpmmpppStage0Seeds3_checked, bittt_node_rpmpmmpppStage0Seeds4_checked, bittt_node_rpmpmmpppStage0Seeds5_checked]

def bittt_node_rpmpmmpppStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (5631180741) 22675000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨26, false, ((mkRat (907) 1000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨458, false, ((mkRat (357881339) 500000000))⟩,
    ⟨345, false, ((mkRat (805351) 1000000))⟩,
    ⟨45, true, ((mkRat (122311) 1000000))⟩,
    ⟨357, true, ((mkRat (104693) 1000000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨46, true, ((mkRat (110901) 1000000))⟩,
    ⟨245, true, ((mkRat (24571) 250000))⟩,
    ⟨47, true, ((mkRat (4547) 15625))⟩,
    ⟨37, true, ((mkRat (290693) 1000000))⟩,
    ⟨357, true, ((mkRat (2027) 15625))⟩,
    ⟨359, true, ((mkRat (112071) 1000000))⟩,
    ⟨26, false, ((mkRat (839339) 1000000))⟩,
    ⟨45, true, ((mkRat (63557) 500000))⟩,
    ⟨345, false, ((mkRat (9209) 12500))⟩,
    ⟨46, true, ((mkRat (60919) 500000))⟩,
    ⟨259, true, ((mkRat (46843) 500000))⟩,
    ⟨459, false, ((mkRat (319137) 500000))⟩,
    ⟨24, true, ((mkRat (159199) 500000))⟩,
    ⟨29, true, ((mkRat (139843) 500000))⟩,
    ⟨37, true, ((mkRat (19733) 62500))⟩,
    ⟨39, true, ((mkRat (298071) 1000000))⟩,
    ⟨13, true, ((mkRat (159199) 500000))⟩,
    ⟨357, true, ((mkRat (33047) 250000))⟩,
    ⟨359, true, ((mkRat (57861) 500000))⟩,
    ⟨26, false, ((mkRat (416373) 500000))⟩,
    ⟨37, true, ((mkRat (79547) 250000))⟩,
    ⟨39, true, ((mkRat (150861) 500000))⟩,
    ⟨357, true, ((mkRat (13243) 100000))⟩,
    ⟨359, true, ((mkRat (116309) 1000000))⟩,
    ⟨37, true, ((mkRat (31843) 100000))⟩,
    ⟨39, true, ((mkRat (302309) 1000000))⟩,
    ⟨357, true, ((mkRat (66227) 500000))⟩,
    ⟨359, true, ((mkRat (931) 8000))⟩,
    ⟨37, true, ((mkRat (159227) 500000))⟩,
    ⟨39, true, ((mkRat (2419) 8000))⟩,
    ⟨357, true, ((mkRat (16557) 125000))⟩,
    ⟨359, true, ((mkRat (58191) 500000))⟩,
    ⟨367, true, ((mkRat (2517) 20000))⟩,
    ⟨39, true, ((mkRat (151191) 500000))⟩,
    ⟨359, true, ((mkRat (116383) 1000000))⟩,
    ⟨39, true, ((mkRat (302383) 1000000))⟩]
theorem bittt_node_rpmpmmpppStage0Records_eq : bittt_node_rpmpmmpppStage0Records = bittt_node_rpmpmmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppStage0Area0_checked :
    bittt_node_rpmpmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 bittt_node_rpmpmmpppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage0Area1_checked :
    bittt_node_rpmpmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 bittt_node_rpmpmmpppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage0Area2_checked :
    bittt_node_rpmpmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 bittt_node_rpmpmmpppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage0Area3_checked :
    bittt_node_rpmpmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 bittt_node_rpmpmmpppStage0Records (36,4) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage0Area_checked :
    bittt_node_rpmpmmpppStage0.area.check .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 4)] bittt_node_rpmpmmpppStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppStage0Area0_checked, bittt_node_rpmpmmpppStage0Area1_checked, bittt_node_rpmpmmpppStage0Area2_checked, bittt_node_rpmpmmpppStage0Area3_checked]

theorem bittt_node_rpmpmmpppStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 bittt_node_rpmpmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 bittt_node_rpmpmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage0Factors_checked : bittt_node_rpmpmmpppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 bittt_node_rpmpmmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppStage0Factors0_checked, bittt_node_rpmpmmpppStage0Factors1_checked]

def bittt_node_rpmpmmpppStage0CutData1 : List Cut := (bittt_node_rpmpmmpppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppStage0CutBox1 : Box := [((mkRat (159199) 500000), 1), ((mkRat (326343) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (840527) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmpppStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0CutData1 = some bittt_node_rpmpmmpppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppStage0CutData2 : List Cut := (bittt_node_rpmpmmpppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppStage0CutBox2 : Box := [((mkRat (159199) 500000), 1), ((mkRat (326343) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (176417) 1000000), (mkRat (407) 500)), ((mkRat (103803) 1000000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (840527) 1000000)), ((mkRat (291367) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (417623) 1000000), (mkRat (441077) 500000)), ((mkRat (339979) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmpppStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage0CutBox1 bittt_node_rpmpmmpppStage0CutData2 = some bittt_node_rpmpmmpppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppStage0CutData3 : List Cut := (bittt_node_rpmpmmpppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppStage0CutBox3 : Box := [((mkRat (326343) 1000000), 1), ((mkRat (326343) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (176417) 1000000), (mkRat (803197) 1000000)), ((mkRat (103803) 1000000), (mkRat (646457) 1000000)), ((mkRat (29787) 200000), (mkRat (840527) 1000000)), ((mkRat (291367) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (80863) 200000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (417623) 1000000), (mkRat (441077) 500000)), ((mkRat (339979) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmpppStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage0CutBox2 bittt_node_rpmpmmpppStage0CutData3 = some bittt_node_rpmpmmpppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppStage0CutData4 : List Cut := (bittt_node_rpmpmmpppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppStage0CutBox4 : Box := [((mkRat (326343) 1000000), 1), ((mkRat (326343) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (721) 4000), (mkRat (803197) 1000000)), ((mkRat (54703) 500000), (mkRat (646457) 1000000)), ((mkRat (51357) 250000), (mkRat (840527) 1000000)), ((mkRat (37263) 125000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (80863) 200000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (417623) 1000000), (mkRat (441077) 500000)), ((mkRat (339979) 1000000), (mkRat (855289) 1000000))]
theorem bittt_node_rpmpmmpppStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage0CutBox3 bittt_node_rpmpmmpppStage0CutData4 = some bittt_node_rpmpmmpppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppStage0CutData5 : List Cut := (bittt_node_rpmpmmpppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppStage0CutBox5 : Box := [((mkRat (326343) 1000000), 1), ((mkRat (327007) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (721) 4000), (mkRat (398797) 500000)), ((mkRat (54703) 500000), (mkRat (646457) 1000000)), ((mkRat (51357) 250000), (mkRat (840527) 1000000)), ((mkRat (37263) 125000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (203137) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420451) 1000000), (mkRat (441077) 500000)), ((mkRat (341221) 1000000), (mkRat (855289) 1000000))]
theorem bittt_node_rpmpmmpppStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage0CutBox4 bittt_node_rpmpmmpppStage0CutData5 = some bittt_node_rpmpmmpppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppStage0CutData6 : List Cut := (bittt_node_rpmpmmpppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppStage0CutBox6 : Box := [((mkRat (326343) 1000000), 1), ((mkRat (327007) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (90247) 500000), (mkRat (398797) 500000)), ((mkRat (109763) 1000000), (mkRat (646457) 1000000)), ((mkRat (41307) 200000), (mkRat (840527) 1000000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (203137) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420451) 1000000), (mkRat (441077) 500000)), ((mkRat (341221) 1000000), (mkRat (854921) 1000000))]
theorem bittt_node_rpmpmmpppStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage0CutBox5 bittt_node_rpmpmmpppStage0CutData6 = some bittt_node_rpmpmmpppStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppStage0CutData7 : List Cut := (bittt_node_rpmpmmpppStage0.coordinate.updates.drop 30).take 3
def bittt_node_rpmpmmpppStage0CutBox7 : Box := [((mkRat (327007) 1000000), 1), ((mkRat (327007) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (90247) 500000), (mkRat (398797) 500000)), ((mkRat (109763) 1000000), (mkRat (646457) 1000000)), ((mkRat (41307) 200000), (mkRat (840527) 1000000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (203137) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (210329) 500000), (mkRat (441077) 500000)), ((mkRat (85371) 250000), (mkRat (854921) 1000000))]
theorem bittt_node_rpmpmmpppStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage0CutBox6 bittt_node_rpmpmmpppStage0CutData7 = some bittt_node_rpmpmmpppStage0CutBox7 := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0.coordinate.updates = some bittt_node_rpmpmmpppStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppStage0CutData1 ++ (bittt_node_rpmpmmpppStage0CutData2 ++ (bittt_node_rpmpmmpppStage0CutData3 ++ (bittt_node_rpmpmmpppStage0CutData4 ++ (bittt_node_rpmpmmpppStage0CutData5 ++ (bittt_node_rpmpmmpppStage0CutData6 ++ (bittt_node_rpmpmmpppStage0CutData7))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppStage0CutBox7 = bittt_node_rpmpmmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage0Input updates = some bittt_node_rpmpmmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppStage0Cut6_checked (bittt_node_rpmpmmpppStage0Cut7_checked))))))))

theorem bittt_node_rpmpmmpppStage0Coordinate_checked :
    bittt_node_rpmpmmpppStage0.coordinate.check .bittt bittt_node_rpmpmmpppStage0Input bittt_node_rpmpmmpppStage0Facts4 bittt_node_rpmpmmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppStage0Factors_checked bittt_node_rpmpmmpppStage0Cuts_checked

theorem bittt_node_rpmpmmpppStage0_checked : bittt_node_rpmpmmpppStage0.check .bittt bittt_node_rpmpmmpppStage0Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppStage0Signs_checked bittt_node_rpmpmmpppStage0Area_checked (bittt_node_rpmpmmpppStage0Records_eq ▸ bittt_node_rpmpmmpppStage0Coordinate_checked)

def bittt_node_rpmpmmpppStage1Input : Box := [((mkRat (327007) 1000000), 1), ((mkRat (327007) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (90247) 500000), (mkRat (398797) 500000)), ((mkRat (109763) 1000000), (mkRat (646457) 1000000)), ((mkRat (41307) 200000), (mkRat (840527) 1000000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (203137) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (210329) 500000), (mkRat (441077) 500000)), ((mkRat (85371) 250000), (mkRat (854921) 1000000))]

def bittt_node_rpmpmmpppStage1Facts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmpppStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppStage1Facts1 : List SFact := bittt_node_rpmpmmpppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppStage1Facts0
theorem bittt_node_rpmpmmpppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts0 bittt_node_rpmpmmpppStage1SignData1 = some bittt_node_rpmpmmpppStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppStage1Facts2 : List SFact := bittt_node_rpmpmmpppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppStage1Facts1
theorem bittt_node_rpmpmmpppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts1 bittt_node_rpmpmmpppStage1SignData2 = some bittt_node_rpmpmmpppStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppStage1Facts3 : List SFact := bittt_node_rpmpmmpppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppStage1Facts2
theorem bittt_node_rpmpmmpppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts2 bittt_node_rpmpmmpppStage1SignData3 = some bittt_node_rpmpmmpppStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppStage1Facts4 : List SFact := bittt_node_rpmpmmpppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppStage1Facts3
theorem bittt_node_rpmpmmpppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts3 bittt_node_rpmpmmpppStage1SignData4 = some bittt_node_rpmpmmpppStage1Facts4 := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts0 bittt_node_rpmpmmpppStage1.signs = some bittt_node_rpmpmmpppStage1Facts4 := by
  let chunks := bittt_node_rpmpmmpppStage1SignData1 ++ (bittt_node_rpmpmmpppStage1SignData2 ++ (bittt_node_rpmpmmpppStage1SignData3 ++ (bittt_node_rpmpmmpppStage1SignData4)))
  have hSteps : chunks = bittt_node_rpmpmmpppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts0 steps = some bittt_node_rpmpmmpppStage1Facts4)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppStage1Signs3_checked (bittt_node_rpmpmmpppStage1Signs4_checked))))

theorem bittt_node_rpmpmmpppStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppStage1.area.seeds (40,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage1Seeds_checked : bittt_node_rpmpmmpppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppStage1Seeds0_checked, bittt_node_rpmpmmpppStage1Seeds1_checked, bittt_node_rpmpmmpppStage1Seeds2_checked, bittt_node_rpmpmmpppStage1Seeds3_checked, bittt_node_rpmpmmpppStage1Seeds4_checked, bittt_node_rpmpmmpppStage1Seeds5_checked]

def bittt_node_rpmpmmpppStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (5631180741) 22675000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨26, false, ((mkRat (907) 1000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨345, false, ((mkRat (684930479837) 907000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨458, false, ((mkRat (351267044749) 500000000000))⟩,
    ⟨45, true, ((mkRat (122311) 1000000))⟩,
    ⟨357, true, ((mkRat (104693) 1000000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨46, true, ((mkRat (118271) 1000000))⟩,
    ⟨245, true, ((mkRat (24571) 250000))⟩,
    ⟨47, true, ((mkRat (4547) 15625))⟩,
    ⟨37, true, ((mkRat (290693) 1000000))⟩,
    ⟨357, true, ((mkRat (2027) 15625))⟩,
    ⟨359, true, ((mkRat (112071) 1000000))⟩,
    ⟨26, false, ((mkRat (52181) 62500))⟩,
    ⟨45, true, ((mkRat (63557) 500000))⟩,
    ⟨345, false, ((mkRat (9209) 12500))⟩,
    ⟨46, true, ((mkRat (60919) 500000))⟩,
    ⟨259, true, ((mkRat (46843) 500000))⟩,
    ⟨459, false, ((mkRat (159139) 250000))⟩,
    ⟨29, true, ((mkRat (139843) 500000))⟩,
    ⟨37, true, ((mkRat (19733) 62500))⟩,
    ⟨39, true, ((mkRat (298071) 1000000))⟩,
    ⟨357, true, ((mkRat (33047) 250000))⟩,
    ⟨359, true, ((mkRat (115843) 1000000))⟩,
    ⟨26, false, ((mkRat (416373) 500000))⟩,
    ⟨37, true, ((mkRat (79547) 250000))⟩,
    ⟨39, true, ((mkRat (301843) 1000000))⟩,
    ⟨357, true, ((mkRat (13243) 100000))⟩,
    ⟨359, true, ((mkRat (116323) 1000000))⟩,
    ⟨37, true, ((mkRat (31843) 100000))⟩,
    ⟨39, true, ((mkRat (302323) 1000000))⟩,
    ⟨357, true, ((mkRat (66227) 500000))⟩,
    ⟨359, true, ((mkRat (14547) 125000))⟩,
    ⟨367, true, ((mkRat (62969) 500000))⟩,
    ⟨39, true, ((mkRat (37797) 125000))⟩,
    ⟨359, true, ((mkRat (58191) 500000))⟩,
    ⟨39, true, ((mkRat (151191) 500000))⟩,
    ⟨359, true, ((mkRat (116383) 1000000))⟩,
    ⟨39, true, ((mkRat (302383) 1000000))⟩]
theorem bittt_node_rpmpmmpppStage1Records_eq : bittt_node_rpmpmmpppStage1Records = bittt_node_rpmpmmpppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppStage1Area0_checked :
    bittt_node_rpmpmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts4 bittt_node_rpmpmmpppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage1Area1_checked :
    bittt_node_rpmpmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts4 bittt_node_rpmpmmpppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage1Area2_checked :
    bittt_node_rpmpmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts4 bittt_node_rpmpmmpppStage1Records (24,11) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage1Area_checked :
    bittt_node_rpmpmmpppStage1.area.check .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppStage1Records [(0, 12), (12, 12), (24, 11)] bittt_node_rpmpmmpppStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppStage1Area0_checked, bittt_node_rpmpmmpppStage1Area1_checked, bittt_node_rpmpmmpppStage1Area2_checked]

theorem bittt_node_rpmpmmpppStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts4 bittt_node_rpmpmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpppStage1.coordinate.factors (8,3)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts4 bittt_node_rpmpmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage1Factors_checked : bittt_node_rpmpmmpppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts4 bittt_node_rpmpmmpppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppStage1Factors0_checked, bittt_node_rpmpmmpppStage1Factors1_checked]

def bittt_node_rpmpmmpppStage1CutData1 : List Cut := (bittt_node_rpmpmmpppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppStage1CutBox1 : Box := [((mkRat (327007) 1000000), 1), ((mkRat (81787) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (90247) 500000), (mkRat (797237) 1000000)), ((mkRat (109763) 1000000), (mkRat (646457) 1000000)), ((mkRat (41307) 200000), (mkRat (26263) 31250)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (210329) 500000), (mkRat (441077) 500000)), ((mkRat (85371) 250000), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmpppStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1CutData1 = some bittt_node_rpmpmmpppStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppStage1CutData2 : List Cut := (bittt_node_rpmpmmpppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppStage1CutBox2 : Box := [((mkRat (327007) 1000000), 1), ((mkRat (81787) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (797237) 1000000)), ((mkRat (21957) 200000), (mkRat (646457) 1000000)), ((mkRat (103303) 500000), (mkRat (26263) 31250)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmpppStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage1CutBox1 bittt_node_rpmpmmpppStage1CutData2 = some bittt_node_rpmpmmpppStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppStage1CutData3 : List Cut := (bittt_node_rpmpmmpppStage1.coordinate.updates.drop 10).take 4
def bittt_node_rpmpmmpppStage1CutBox3 : Box := [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (646457) 1000000)), ((mkRat (103303) 500000), (mkRat (26263) 31250)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmpppStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage1CutBox2 bittt_node_rpmpmmpppStage1CutData3 = some bittt_node_rpmpmmpppStage1CutBox3 := by
  decide +kernel

theorem bittt_node_rpmpmmpppStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1.coordinate.updates = some bittt_node_rpmpmmpppStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppStage1CutData1 ++ (bittt_node_rpmpmmpppStage1CutData2 ++ (bittt_node_rpmpmmpppStage1CutData3))
  have hUpdates : chunks = bittt_node_rpmpmmpppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppStage1CutBox3 = bittt_node_rpmpmmpppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage1Input updates = some bittt_node_rpmpmmpppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppStage1Cut2_checked (bittt_node_rpmpmmpppStage1Cut3_checked))))

theorem bittt_node_rpmpmmpppStage1Coordinate_checked :
    bittt_node_rpmpmmpppStage1.coordinate.check .bittt bittt_node_rpmpmmpppStage1Input bittt_node_rpmpmmpppStage1Facts4 bittt_node_rpmpmmpppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppStage1Factors_checked bittt_node_rpmpmmpppStage1Cuts_checked

theorem bittt_node_rpmpmmpppStage1_checked : bittt_node_rpmpmmpppStage1.check .bittt bittt_node_rpmpmmpppStage1Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppStage1Signs_checked bittt_node_rpmpmmpppStage1Area_checked (bittt_node_rpmpmmpppStage1Records_eq ▸ bittt_node_rpmpmmpppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
