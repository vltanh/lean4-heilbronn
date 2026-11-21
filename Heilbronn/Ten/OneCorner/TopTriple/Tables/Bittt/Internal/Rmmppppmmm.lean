module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-7634350899) 113375000000)),
    .box (0, 4, 6) false ((mkRat (2714052879) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨3, 0, 2, 5, 6⟩ ((0, 3, 6), true),
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true)],
   ⟨[(.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.floor (0, 3, 8) true, ((mkRat (7039044363) 28343750000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (8822552323) 12500000000)))], #[⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [2, 7, 3, 4, 31], ⟨areaIndex (0, 3, 5), true, ((mkRat (15289) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 14, 1, 30], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [15, 4, 12, 6, 29], ⟨areaIndex (4, 5, 8), true, ((mkRat (104693) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 9, 35, 0, 2, 8, 28], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [15, 2, 31], ⟨areaIndex (0, 3, 8), true, ((mkRat (145507) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [36, 4, 7], ⟨areaIndex (0, 4, 8), true, ((mkRat (290693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [27, 37, 34, 0, 39, 10, 15], ⟨areaIndex (4, 5, 8), true, ((mkRat (2027) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [31, 40, 7, 4, 2, 38], ⟨areaIndex (0, 3, 5), true, ((mkRat (31779) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [31, 40, 7, 4, 29, 15], ⟨areaIndex (3, 4, 5), false, ((mkRat (368359) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [42, 23, 17, 13, 2, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (121839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, false⟩, [32, 24, 21, 16, 42, 33], ⟨areaIndex (3, 5, 9), false, ((mkRat (31849) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [37, 41, 0], ⟨areaIndex (0, 1, 3), true, ((mkRat (199) 625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [40, 4, 7], ⟨areaIndex (0, 4, 8), true, ((mkRat (19733) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [27, 37, 41, 0, 46, 10, 15], ⟨areaIndex (4, 5, 8), true, ((mkRat (33047) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [47, 4, 7], ⟨areaIndex (0, 4, 8), true, ((mkRat (79547) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [27, 37, 41, 0, 48, 10, 15], ⟨areaIndex (4, 5, 8), true, ((mkRat (13243) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [49, 4, 7], ⟨areaIndex (0, 4, 8), true, ((mkRat (31843) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [27, 37, 41, 0, 50, 10, 15], ⟨areaIndex (4, 5, 8), true, ((mkRat (66227) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [44, 26, 20, 17, 15, 51, 25], ⟨areaIndex (4, 6, 8), true, ((mkRat (31479) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 45 (0, 1, 3) false, [((mkRat (-199) 625), []), (1, [0])]⟩,
    ⟨.endpoint 52 (4, 6, 8) true, [((mkRat (-31479) 250000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 7 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 19 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 43 (0, 3, 6) true, [((mkRat (-121839) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 22 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 17 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 4 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 5 (0, 4, 6) false, [((mkRat (-279) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 8 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 18 (3, 5, 7) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩],
    [⟨0, 0, true, ((mkRat (199) 625))⟩,
    ⟨1, 7, false, ((mkRat (420221) 500000))⟩,
    ⟨2, 5, true, ((mkRat (35533) 200000))⟩,
    ⟨3, 13, true, ((mkRat (418577) 1000000))⟩,
    ⟨4, 7, true, ((mkRat (14901) 100000))⟩,
    ⟨5, 12, false, ((mkRat (855163) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (205787) 1000000))⟩,
    ⟨7, 4, true, ((mkRat (54761) 500000))⟩,
    ⟨2, 5, true, ((mkRat (18033) 100000))⟩,
    ⟨8, 6, true, ((mkRat (149069) 500000))⟩,
    ⟨3, 13, true, ((mkRat (420519) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (398739) 500000))⟩,
    ⟨10, 9, true, ((mkRat (203157) 500000))⟩,
    ⟨5, 12, false, ((mkRat (85491) 100000))⟩,
    ⟨6, 7, true, ((mkRat (103279) 500000))⟩,
    ⟨7, 4, true, ((mkRat (10977) 100000))⟩,
    ⟨2, 5, true, ((mkRat (361) 2000))⟩,
    ⟨8, 6, true, ((mkRat (298209) 1000000))⟩,
    ⟨3, 13, true, ((mkRat (210331) 500000))⟩],
    [((mkRat (199) 625), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (10977) 100000), (mkRat (32323) 50000)), ((mkRat (361) 2000), (mkRat (398739) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (103279) 500000), (mkRat (420221) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (203157) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (85491) 100000)), ((mkRat (210331) 500000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmmStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (903022677) 11337500000)),
    .box (0, 3, 9) true ((mkRat (-1737542591) 22675000000)),
    .box (0, 4, 6) false ((mkRat (2267650327) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true)],
   ⟨[(.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.floor (0, 3, 8) true, ((mkRat (7039044363) 28343750000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (1756334767) 2500000000)))], #[⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [2, 6, 3, 4, 28], ⟨areaIndex (0, 3, 5), true, ((mkRat (15289) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [10, 2, 12, 1, 27], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [13, 4, 11, 5, 26], ⟨areaIndex (4, 5, 8), true, ((mkRat (104693) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 8, 32, 0, 2, 7, 25], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [13, 2, 28], ⟨areaIndex (0, 3, 8), true, ((mkRat (145507) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [33, 4, 6], ⟨areaIndex (0, 4, 8), true, ((mkRat (290693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [24, 34, 31, 0, 36, 9, 13], ⟨areaIndex (4, 5, 8), true, ((mkRat (2027) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [28, 37, 6, 4, 2, 35], ⟨areaIndex (0, 3, 5), true, ((mkRat (31779) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [28, 37, 6, 4, 26, 13], ⟨areaIndex (3, 4, 5), false, ((mkRat (368359) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, false⟩, [29, 21, 19, 14, 39, 30], ⟨areaIndex (3, 5, 9), false, ((mkRat (127311) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [37, 4, 6], ⟨areaIndex (0, 4, 8), true, ((mkRat (19733) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [24, 34, 38, 0, 41, 9, 13], ⟨areaIndex (4, 5, 8), true, ((mkRat (33047) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [42, 4, 6], ⟨areaIndex (0, 4, 8), true, ((mkRat (79547) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [24, 34, 38, 0, 43, 9, 13], ⟨areaIndex (4, 5, 8), true, ((mkRat (13243) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [44, 4, 6], ⟨areaIndex (0, 4, 8), true, ((mkRat (31843) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [24, 34, 38, 0, 45, 9, 13], ⟨areaIndex (4, 5, 8), true, ((mkRat (66227) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [40, 23, 18, 15, 13, 46, 22], ⟨areaIndex (4, 6, 8), true, ((mkRat (62969) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 7 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 16 (3, 5, 7) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 47 (4, 6, 8) true, [((mkRat (-62969) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 20 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 15 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 4 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 6 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 17 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩],
    [⟨0, 5, false, ((mkRat (79723) 100000))⟩,
    ⟨1, 9, true, ((mkRat (203201) 500000))⟩,
    ⟨2, 7, false, ((mkRat (420207) 500000))⟩,
    ⟨3, 12, false, ((mkRat (213723) 250000))⟩,
    ⟨4, 7, true, ((mkRat (12913) 62500))⟩,
    ⟨5, 4, true, ((mkRat (54893) 500000))⟩,
    ⟨6, 5, true, ((mkRat (180511) 1000000))⟩,
    ⟨7, 13, true, ((mkRat (6573) 15625))⟩,
    ⟨0, 5, false, ((mkRat (398607) 500000))⟩],
    [((mkRat (199) 625), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (32323) 50000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (420207) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmmStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (52813) 500000), (mkRat (32323) 50000)), ((mkRat (27153) 200000), (mkRat (400687) 500000)), ((mkRat (146081) 500000), (mkRat (907) 1000)), ((mkRat (1133) 8000), (mkRat (105623) 125000)), ((mkRat (603343) 1000000), 1), ((mkRat (202473) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (53503) 62500)), ((mkRat (411829) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmmStage0Facts0 : List SFact := (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmppppmmmStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmStage0Facts1 : List SFact := bittt_node_rmmppppmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmStage0Facts0
theorem bittt_node_rmmppppmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts0 bittt_node_rmmppppmmmStage0SignData1 = some bittt_node_rmmppppmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmStage0Facts2 : List SFact := bittt_node_rmmppppmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmStage0Facts1
theorem bittt_node_rmmppppmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts1 bittt_node_rmmppppmmmStage0SignData2 = some bittt_node_rmmppppmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmStage0Facts3 : List SFact := bittt_node_rmmppppmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmStage0Facts2
theorem bittt_node_rmmppppmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts2 bittt_node_rmmppppmmmStage0SignData3 = some bittt_node_rmmppppmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmStage0.signs.drop 24).take 6
def bittt_node_rmmppppmmmStage0Facts4 : List SFact := bittt_node_rmmppppmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmStage0Facts3
theorem bittt_node_rmmppppmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts3 bittt_node_rmmppppmmmStage0SignData4 = some bittt_node_rmmppppmmmStage0Facts4 := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts0 bittt_node_rmmppppmmmStage0.signs = some bittt_node_rmmppppmmmStage0Facts4 := by
  let chunks := bittt_node_rmmppppmmmStage0SignData1 ++ (bittt_node_rmmppppmmmStage0SignData2 ++ (bittt_node_rmmppppmmmStage0SignData3 ++ (bittt_node_rmmppppmmmStage0SignData4)))
  have hSteps : chunks = bittt_node_rmmppppmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts0 steps = some bittt_node_rmmppppmmmStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmStage0Signs3_checked (bittt_node_rmmppppmmmStage0Signs4_checked))))

theorem bittt_node_rmmppppmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmStage0.area.seeds (32,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage0Seeds_checked : bittt_node_rmmppppmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmStage0Seeds0_checked, bittt_node_rmmppppmmmStage0Seeds1_checked, bittt_node_rmmppppmmmStage0Seeds2_checked, bittt_node_rmmppppmmmStage0Seeds3_checked, bittt_node_rmmppppmmmStage0Seeds4_checked]

def bittt_node_rmmppppmmmStage0Records : Array Endpoint := #[⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨38, true, ((mkRat (7039044363) 28343750000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (8822552323) 12500000000))⟩,
    ⟨35, true, ((mkRat (15289) 125000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨458, true, ((mkRat (104693) 1000000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨38, true, ((mkRat (145507) 500000))⟩,
    ⟨48, true, ((mkRat (290693) 1000000))⟩,
    ⟨458, true, ((mkRat (2027) 15625))⟩,
    ⟨35, true, ((mkRat (31779) 250000))⟩,
    ⟨345, false, ((mkRat (368359) 500000))⟩,
    ⟨36, true, ((mkRat (121839) 1000000))⟩,
    ⟨359, false, ((mkRat (31849) 50000))⟩,
    ⟨13, true, ((mkRat (199) 625))⟩,
    ⟨48, true, ((mkRat (19733) 62500))⟩,
    ⟨458, true, ((mkRat (33047) 250000))⟩,
    ⟨48, true, ((mkRat (79547) 250000))⟩,
    ⟨458, true, ((mkRat (13243) 100000))⟩,
    ⟨48, true, ((mkRat (31843) 100000))⟩,
    ⟨458, true, ((mkRat (66227) 500000))⟩,
    ⟨468, true, ((mkRat (31479) 250000))⟩]
theorem bittt_node_rmmppppmmmStage0Records_eq : bittt_node_rmmppppmmmStage0Records = bittt_node_rmmppppmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmStage0Area0_checked :
    bittt_node_rmmppppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts4 bittt_node_rmmppppmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage0Area1_checked :
    bittt_node_rmmppppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts4 bittt_node_rmmppppmmmStage0Records (12,7) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage0Area_checked :
    bittt_node_rmmppppmmmStage0.area.check .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmStage0Records [(0, 12), (12, 7)] bittt_node_rmmppppmmmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmStage0Area0_checked, bittt_node_rmmppppmmmStage0Area1_checked]

theorem bittt_node_rmmppppmmmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts4 bittt_node_rmmppppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmStage0.coordinate.factors (8,3)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts4 bittt_node_rmmppppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage0Factors_checked : bittt_node_rmmppppmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts4 bittt_node_rmmppppmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmStage0Factors0_checked, bittt_node_rmmppppmmmStage0Factors1_checked]

def bittt_node_rmmppppmmmStage0CutData1 : List Cut := (bittt_node_rmmppppmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmStage0CutBox1 : Box := [((mkRat (199) 625), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (52813) 500000), (mkRat (32323) 50000)), ((mkRat (35533) 200000), (mkRat (400687) 500000)), ((mkRat (146081) 500000), (mkRat (907) 1000)), ((mkRat (14901) 100000), (mkRat (420221) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (202473) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (53503) 62500)), ((mkRat (418577) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0CutData1 = some bittt_node_rmmppppmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmStage0CutData2 : List Cut := (bittt_node_rmmppppmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmStage0CutBox2 : Box := [((mkRat (199) 625), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54761) 500000), (mkRat (32323) 50000)), ((mkRat (18033) 100000), (mkRat (400687) 500000)), ((mkRat (149069) 500000), (mkRat (907) 1000)), ((mkRat (205787) 1000000), (mkRat (420221) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (202473) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (855163) 1000000)), ((mkRat (418577) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmStage0CutBox1 bittt_node_rmmppppmmmStage0CutData2 = some bittt_node_rmmppppmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmStage0CutData3 : List Cut := (bittt_node_rmmppppmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmStage0CutBox3 : Box := [((mkRat (199) 625), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54761) 500000), (mkRat (32323) 50000)), ((mkRat (18033) 100000), (mkRat (398739) 500000)), ((mkRat (149069) 500000), (mkRat (907) 1000)), ((mkRat (103279) 500000), (mkRat (420221) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (203157) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (85491) 100000)), ((mkRat (420519) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmStage0CutBox2 bittt_node_rmmppppmmmStage0CutData3 = some bittt_node_rmmppppmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmStage0CutData4 : List Cut := (bittt_node_rmmppppmmmStage0.coordinate.updates.drop 15).take 4
def bittt_node_rmmppppmmmStage0CutBox4 : Box := [((mkRat (199) 625), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (10977) 100000), (mkRat (32323) 50000)), ((mkRat (361) 2000), (mkRat (398739) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (103279) 500000), (mkRat (420221) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (203157) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (85491) 100000)), ((mkRat (210331) 500000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmStage0CutBox3 bittt_node_rmmppppmmmStage0CutData4 = some bittt_node_rmmppppmmmStage0CutBox4 := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0.coordinate.updates = some bittt_node_rmmppppmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmStage0CutData1 ++ (bittt_node_rmmppppmmmStage0CutData2 ++ (bittt_node_rmmppppmmmStage0CutData3 ++ (bittt_node_rmmppppmmmStage0CutData4)))
  have hUpdates : chunks = bittt_node_rmmppppmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmStage0CutBox4 = bittt_node_rmmppppmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmStage0Input updates = some bittt_node_rmmppppmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmStage0Cut3_checked (bittt_node_rmmppppmmmStage0Cut4_checked)))))

theorem bittt_node_rmmppppmmmStage0Coordinate_checked :
    bittt_node_rmmppppmmmStage0.coordinate.check .bittt bittt_node_rmmppppmmmStage0Input bittt_node_rmmppppmmmStage0Facts4 bittt_node_rmmppppmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmStage0Factors_checked bittt_node_rmmppppmmmStage0Cuts_checked

theorem bittt_node_rmmppppmmmStage0_checked : bittt_node_rmmppppmmmStage0.check .bittt bittt_node_rmmppppmmmStage0Input (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmStage0Signs_checked bittt_node_rmmppppmmmStage0Area_checked (bittt_node_rmmppppmmmStage0Records_eq ▸ bittt_node_rmmppppmmmStage0Coordinate_checked)

def bittt_node_rmmppppmmmStage1Input : Box := [((mkRat (199) 625), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (10977) 100000), (mkRat (32323) 50000)), ((mkRat (361) 2000), (mkRat (398739) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (103279) 500000), (mkRat (420221) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (203157) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (85491) 100000)), ((mkRat (210331) 500000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmmStage1Facts0 : List SFact := (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmppppmmmStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmStage1Facts1 : List SFact := bittt_node_rmmppppmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmStage1Facts0
theorem bittt_node_rmmppppmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts0 bittt_node_rmmppppmmmStage1SignData1 = some bittt_node_rmmppppmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmStage1Facts2 : List SFact := bittt_node_rmmppppmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmStage1Facts1
theorem bittt_node_rmmppppmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts1 bittt_node_rmmppppmmmStage1SignData2 = some bittt_node_rmmppppmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmStage1Facts3 : List SFact := bittt_node_rmmppppmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmStage1Facts2
theorem bittt_node_rmmppppmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts2 bittt_node_rmmppppmmmStage1SignData3 = some bittt_node_rmmppppmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmStage1.signs.drop 24).take 6
def bittt_node_rmmppppmmmStage1Facts4 : List SFact := bittt_node_rmmppppmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmStage1Facts3
theorem bittt_node_rmmppppmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts3 bittt_node_rmmppppmmmStage1SignData4 = some bittt_node_rmmppppmmmStage1Facts4 := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts0 bittt_node_rmmppppmmmStage1.signs = some bittt_node_rmmppppmmmStage1Facts4 := by
  let chunks := bittt_node_rmmppppmmmStage1SignData1 ++ (bittt_node_rmmppppmmmStage1SignData2 ++ (bittt_node_rmmppppmmmStage1SignData3 ++ (bittt_node_rmmppppmmmStage1SignData4)))
  have hSteps : chunks = bittt_node_rmmppppmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts0 steps = some bittt_node_rmmppppmmmStage1Facts4)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmStage1Signs3_checked (bittt_node_rmmppppmmmStage1Signs4_checked))))

theorem bittt_node_rmmppppmmmStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmStage1.area.seeds (24,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage1Seeds_checked : bittt_node_rmmppppmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmStage1Seeds0_checked, bittt_node_rmmppppmmmStage1Seeds1_checked, bittt_node_rmmppppmmmStage1Seeds2_checked, bittt_node_rmmppppmmmStage1Seeds3_checked]

def bittt_node_rmmppppmmmStage1Records : Array Endpoint := #[⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨38, true, ((mkRat (7039044363) 28343750000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (1756334767) 2500000000))⟩,
    ⟨35, true, ((mkRat (15289) 125000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨458, true, ((mkRat (104693) 1000000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨38, true, ((mkRat (145507) 500000))⟩,
    ⟨48, true, ((mkRat (290693) 1000000))⟩,
    ⟨458, true, ((mkRat (2027) 15625))⟩,
    ⟨35, true, ((mkRat (31779) 250000))⟩,
    ⟨345, false, ((mkRat (368359) 500000))⟩,
    ⟨359, false, ((mkRat (127311) 200000))⟩,
    ⟨48, true, ((mkRat (19733) 62500))⟩,
    ⟨458, true, ((mkRat (33047) 250000))⟩,
    ⟨48, true, ((mkRat (79547) 250000))⟩,
    ⟨458, true, ((mkRat (13243) 100000))⟩,
    ⟨48, true, ((mkRat (31843) 100000))⟩,
    ⟨458, true, ((mkRat (66227) 500000))⟩,
    ⟨468, true, ((mkRat (62969) 500000))⟩]
theorem bittt_node_rmmppppmmmStage1Records_eq : bittt_node_rmmppppmmmStage1Records = bittt_node_rmmppppmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmStage1Area0_checked :
    bittt_node_rmmppppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts4 bittt_node_rmmppppmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage1Area1_checked :
    bittt_node_rmmppppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts4 bittt_node_rmmppppmmmStage1Records (12,5) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage1Area_checked :
    bittt_node_rmmppppmmmStage1.area.check .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmStage1Records [(0, 12), (12, 5)] bittt_node_rmmppppmmmStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmStage1Area0_checked, bittt_node_rmmppppmmmStage1Area1_checked]

theorem bittt_node_rmmppppmmmStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts4 bittt_node_rmmppppmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage1Factors_checked : bittt_node_rmmppppmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts4 bittt_node_rmmppppmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmStage1Factors0_checked]

def bittt_node_rmmppppmmmStage1CutData1 : List Cut := (bittt_node_rmmppppmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmStage1CutBox1 : Box := [((mkRat (199) 625), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (10977) 100000), (mkRat (32323) 50000)), ((mkRat (361) 2000), (mkRat (79723) 100000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (420207) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (213723) 250000)), ((mkRat (210331) 500000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1CutData1 = some bittt_node_rmmppppmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmStage1CutData2 : List Cut := (bittt_node_rmmppppmmmStage1.coordinate.updates.drop 5).take 4
def bittt_node_rmmppppmmmStage1CutBox2 : Box := [((mkRat (199) 625), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (32323) 50000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (420207) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmStage1CutBox1 bittt_node_rmmppppmmmStage1CutData2 = some bittt_node_rmmppppmmmStage1CutBox2 := by
  decide +kernel

theorem bittt_node_rmmppppmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1.coordinate.updates = some bittt_node_rmmppppmmmStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmStage1CutData1 ++ (bittt_node_rmmppppmmmStage1CutData2)
  have hUpdates : chunks = bittt_node_rmmppppmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmStage1CutBox2 = bittt_node_rmmppppmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmStage1Input updates = some bittt_node_rmmppppmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmStage1Cut1_checked (bittt_node_rmmppppmmmStage1Cut2_checked)))

theorem bittt_node_rmmppppmmmStage1Coordinate_checked :
    bittt_node_rmmppppmmmStage1.coordinate.check .bittt bittt_node_rmmppppmmmStage1Input bittt_node_rmmppppmmmStage1Facts4 bittt_node_rmmppppmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmStage1Factors_checked bittt_node_rmmppppmmmStage1Cuts_checked

theorem bittt_node_rmmppppmmmStage1_checked : bittt_node_rmmppppmmmStage1.check .bittt bittt_node_rmmppppmmmStage1Input (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmStage1Signs_checked bittt_node_rmmppppmmmStage1Area_checked (bittt_node_rmmppppmmmStage1Records_eq ▸ bittt_node_rmmppppmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
