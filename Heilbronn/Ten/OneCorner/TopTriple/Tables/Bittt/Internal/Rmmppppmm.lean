module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (14435182251) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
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
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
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
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [33, 5, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [33, 17, 6], ⟨areaIndex (0, 4, 6), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 9, 6, 7, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (26879) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 4, 18, 2, 34], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [17, 42, 21, 4, 40], ⟨areaIndex (0, 3, 6), true, ((mkRat (13649) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [19, 0, 14, 4, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [2, 12, 43, 1, 4, 11, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [17, 33, 44], ⟨areaIndex (0, 4, 6), false, ((mkRat (789159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [18, 4, 34], ⟨areaIndex (0, 4, 7), true, ((mkRat (4547) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [19, 4, 35], ⟨areaIndex (0, 4, 8), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [31, 46, 42, 1, 48, 13, 18], ⟨areaIndex (4, 5, 7), true, ((mkRat (129759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [31, 46, 42, 1, 49, 14, 19], ⟨areaIndex (4, 5, 8), true, ((mkRat (29081) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [47, 27, 9, 7, 4, 44], ⟨areaIndex (0, 3, 5), true, ((mkRat (11163) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [36, 50, 10, 7, 33, 18], ⟨areaIndex (3, 4, 5), false, ((mkRat (772873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [53, 27, 21, 17, 4, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (28569) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, false⟩, [38, 28, 25, 20, 53, 39], ⟨areaIndex (3, 5, 9), false, ((mkRat (332517) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [55, 30, 24, 21, 19, 51, 29], ⟨areaIndex (4, 6, 8), true, ((mkRat (3821) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [33, 17, 54], ⟨areaIndex (0, 4, 6), false, ((mkRat (31363) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 9, 54, 7, 57], ⟨areaIndex (0, 3, 5), true, ((mkRat (112957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [17, 58, 21, 4, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (22887) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [17, 33, 59], ⟨areaIndex (0, 4, 6), false, ((mkRat (195979) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [60, 27, 9, 7, 4, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (112999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [60, 27, 9, 7, 2, 43, 15], ⟨areaIndex (2, 3, 5), true, ((mkRat (48443) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [53, 27, 21, 17, 4, 61], ⟨areaIndex (0, 3, 6), true, ((mkRat (2861) 25000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [45, 3, 4, 11, 0, 62, 31], ⟨areaIndex (2, 4, 5), true, ((mkRat (19729) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [64, 3, 7], ⟨areaIndex (0, 2, 4), true, ((mkRat (56929) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 65 (0, 2, 4) true, [((mkRat (-56929) 200000), []), (1, [1])]⟩,
    ⟨.endpoint 56 (4, 6, 8) true, [((mkRat (-3821) 31250), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 7 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 10 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 8 (0, 4, 6) false, [((mkRat (-279) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 23 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 63 (0, 3, 6) true, [((mkRat (-2861) 25000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 11 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 22 (3, 5, 7) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 26 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩],
    [⟨0, 1, true, ((mkRat (56929) 200000))⟩,
    ⟨1, 7, false, ((mkRat (847173) 1000000))⟩,
    ⟨2, 4, true, ((mkRat (103803) 1000000))⟩,
    ⟨3, 5, true, ((mkRat (16823) 125000))⟩,
    ⟨4, 6, true, ((mkRat (291367) 1000000))⟩,
    ⟨5, 13, true, ((mkRat (409783) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (141537) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (803197) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (32323) 50000))⟩,
    ⟨8, 9, true, ((mkRat (80863) 200000))⟩,
    ⟨1, 7, false, ((mkRat (42253) 50000))⟩,
    ⟨9, 12, false, ((mkRat (171261) 200000))⟩,
    ⟨2, 4, true, ((mkRat (26379) 250000))⟩,
    ⟨3, 5, true, ((mkRat (135661) 1000000))⟩,
    ⟨4, 6, true, ((mkRat (146081) 500000))⟩,
    ⟨5, 13, true, ((mkRat (102941) 250000))⟩,
    ⟨6, 7, true, ((mkRat (141611) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (200371) 250000))⟩,
    ⟨8, 9, true, ((mkRat (404911) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (53503) 62500))⟩,
    ⟨2, 4, true, ((mkRat (6601) 62500))⟩,
    ⟨3, 5, true, ((mkRat (27153) 200000))⟩,
    ⟨5, 13, true, ((mkRat (411829) 1000000))⟩],
    [((mkRat (307607) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (6601) 62500), (mkRat (32323) 50000)), ((mkRat (27153) 200000), (mkRat (200371) 250000)), ((mkRat (146081) 500000), (mkRat (907) 1000)), ((mkRat (141611) 1000000), (mkRat (42253) 50000)), ((mkRat (603343) 1000000), 1), ((mkRat (404911) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (53503) 62500)), ((mkRat (411829) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-7634350899) 113375000000)),
    .box (0, 4, 6) false ((mkRat (271578661) 5668750000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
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
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962343277) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (178146325539) 226750000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (1102831371) 1562500000)))], #[⟨.relation (.fan (0, 3, 4) 6), [26, 12, 3], ⟨areaIndex (0, 4, 6), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [2, 5, 3, 4, 33], ⟨areaIndex (0, 3, 5), true, ((mkRat (26879) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 13, 1, 27], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [12, 34, 16, 2, 30], ⟨areaIndex (0, 3, 6), true, ((mkRat (11193) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 8, 35, 0, 2, 7, 25], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [12, 26, 36], ⟨areaIndex (0, 4, 6), false, ((mkRat (786421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [13, 2, 27], ⟨areaIndex (0, 4, 7), true, ((mkRat (4547) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [14, 2, 28], ⟨areaIndex (0, 4, 8), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [24, 37, 34, 0, 39, 9, 13], ⟨areaIndex (4, 5, 7), true, ((mkRat (129759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [24, 37, 34, 0, 40, 10, 14], ⟨areaIndex (4, 5, 8), true, ((mkRat (29081) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [38, 20, 5, 4, 2, 36], ⟨areaIndex (0, 3, 5), true, ((mkRat (56171) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [29, 41, 6, 4, 26, 13], ⟨areaIndex (3, 4, 5), false, ((mkRat (772783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [44, 20, 16, 12, 2, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (183) 1600))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 5, false⟩, [31, 21, 19, 15, 44, 32], ⟨areaIndex (3, 5, 9), false, ((mkRat (331837) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 4, 8, true⟩, [46, 23, 18, 16, 14, 42, 22], ⟨areaIndex (4, 6, 8), true, ((mkRat (30583) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [26, 12, 45], ⟨areaIndex (0, 4, 6), false, ((mkRat (97997) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [2, 5, 45, 4, 48], ⟨areaIndex (0, 3, 5), true, ((mkRat (112983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [12, 49, 16, 2, 44], ⟨areaIndex (0, 3, 6), true, ((mkRat (28613) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [12, 26, 50], ⟨areaIndex (0, 4, 6), false, ((mkRat (783899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [51, 20, 5, 4, 2, 50], ⟨areaIndex (0, 3, 5), true, ((mkRat (113003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [44, 20, 16, 12, 2, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (57227) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 7 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 17 (3, 5, 7) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 47 (4, 6, 8) true, [((mkRat (-30583) 250000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 4 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 53 (0, 3, 6) true, [((mkRat (-57227) 500000), []), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 5, false, ((mkRat (100173) 125000))⟩,
    ⟨1, 9, true, ((mkRat (202473) 500000))⟩,
    ⟨2, 7, false, ((mkRat (105623) 125000))⟩,
    ⟨3, 4, true, ((mkRat (52813) 500000))⟩,
    ⟨4, 7, true, ((mkRat (1133) 8000))⟩,
    ⟨0, 5, false, ((mkRat (400687) 500000))⟩],
    [((mkRat (307607) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (52813) 500000), (mkRat (32323) 50000)), ((mkRat (27153) 200000), (mkRat (400687) 500000)), ((mkRat (146081) 500000), (mkRat (907) 1000)), ((mkRat (1133) 8000), (mkRat (105623) 125000)), ((mkRat (603343) 1000000), 1), ((mkRat (202473) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (53503) 62500)), ((mkRat (411829) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmStage0Facts0 : List SFact := (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmppppmmStage0SignData1 : List SignStep := (bittt_node_rmmppppmmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmStage0Facts1 : List SFact := bittt_node_rmmppppmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmStage0Facts0
theorem bittt_node_rmmppppmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts0 bittt_node_rmmppppmmStage0SignData1 = some bittt_node_rmmppppmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmStage0SignData2 : List SignStep := (bittt_node_rmmppppmmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmStage0Facts2 : List SFact := bittt_node_rmmppppmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmStage0Facts1
theorem bittt_node_rmmppppmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts1 bittt_node_rmmppppmmStage0SignData2 = some bittt_node_rmmppppmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmStage0SignData3 : List SignStep := (bittt_node_rmmppppmmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmStage0Facts3 : List SFact := bittt_node_rmmppppmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmStage0Facts2
theorem bittt_node_rmmppppmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts2 bittt_node_rmmppppmmStage0SignData3 = some bittt_node_rmmppppmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmStage0SignData4 : List SignStep := (bittt_node_rmmppppmmStage0.signs.drop 24).take 6
def bittt_node_rmmppppmmStage0Facts4 : List SFact := bittt_node_rmmppppmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmStage0Facts3
theorem bittt_node_rmmppppmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts3 bittt_node_rmmppppmmStage0SignData4 = some bittt_node_rmmppppmmStage0Facts4 := by
  decide +kernel

theorem bittt_node_rmmppppmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts0 bittt_node_rmmppppmmStage0.signs = some bittt_node_rmmppppmmStage0Facts4 := by
  let chunks := bittt_node_rmmppppmmStage0SignData1 ++ (bittt_node_rmmppppmmStage0SignData2 ++ (bittt_node_rmmppppmmStage0SignData3 ++ (bittt_node_rmmppppmmStage0SignData4)))
  have hSteps : chunks = bittt_node_rmmppppmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts0 steps = some bittt_node_rmmppppmmStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rmmppppmmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmStage0Signs3_checked (bittt_node_rmmppppmmStage0Signs4_checked))))

theorem bittt_node_rmmppppmmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage0Seeds_checked : bittt_node_rmmppppmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmStage0Seeds0_checked, bittt_node_rmmppppmmStage0Seeds1_checked, bittt_node_rmmppppmmStage0Seeds2_checked, bittt_node_rmmppppmmStage0Seeds3_checked, bittt_node_rmmppppmmStage0Seeds4_checked]

def bittt_node_rmmppppmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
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
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (17894203) 25000000))⟩,
    ⟨345, false, ((mkRat (805351) 1000000))⟩,
    ⟨46, false, ((mkRat (805351) 1000000))⟩,
    ⟨35, true, ((mkRat (26879) 250000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨36, true, ((mkRat (13649) 125000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨46, false, ((mkRat (789159) 1000000))⟩,
    ⟨47, true, ((mkRat (4547) 15625))⟩,
    ⟨48, true, ((mkRat (154313) 1000000))⟩,
    ⟨457, true, ((mkRat (129759) 1000000))⟩,
    ⟨458, true, ((mkRat (29081) 250000))⟩,
    ⟨35, true, ((mkRat (11163) 100000))⟩,
    ⟨345, false, ((mkRat (772873) 1000000))⟩,
    ⟨36, true, ((mkRat (28569) 250000))⟩,
    ⟨359, false, ((mkRat (332517) 500000))⟩,
    ⟨468, true, ((mkRat (3821) 31250))⟩,
    ⟨46, false, ((mkRat (31363) 40000))⟩,
    ⟨35, true, ((mkRat (112957) 1000000))⟩,
    ⟨36, true, ((mkRat (22887) 200000))⟩,
    ⟨46, false, ((mkRat (195979) 250000))⟩,
    ⟨35, true, ((mkRat (112999) 1000000))⟩,
    ⟨235, true, ((mkRat (48443) 500000))⟩,
    ⟨36, true, ((mkRat (2861) 25000))⟩,
    ⟨245, true, ((mkRat (19729) 200000))⟩,
    ⟨24, true, ((mkRat (56929) 200000))⟩]
theorem bittt_node_rmmppppmmStage0Records_eq : bittt_node_rmmppppmmStage0Records = bittt_node_rmmppppmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmStage0Area0_checked :
    bittt_node_rmmppppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts4 bittt_node_rmmppppmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage0Area1_checked :
    bittt_node_rmmppppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts4 bittt_node_rmmppppmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage0Area2_checked :
    bittt_node_rmmppppmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts4 bittt_node_rmmppppmmStage0Records (24,2) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage0Area_checked :
    bittt_node_rmmppppmmStage0.area.check .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmStage0Records [(0, 12), (12, 12), (24, 2)] bittt_node_rmmppppmmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmStage0Area0_checked, bittt_node_rmmppppmmStage0Area1_checked, bittt_node_rmmppppmmStage0Area2_checked]

theorem bittt_node_rmmppppmmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts4 bittt_node_rmmppppmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmStage0.coordinate.factors (8,2)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts4 bittt_node_rmmppppmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage0Factors_checked : bittt_node_rmmppppmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts4 bittt_node_rmmppppmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmStage0Factors0_checked, bittt_node_rmmppppmmStage0Factors1_checked]

def bittt_node_rmmppppmmStage0CutData1 : List Cut := (bittt_node_rmmppppmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmStage0CutBox1 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (103803) 1000000), (mkRat (655111) 1000000)), ((mkRat (16823) 125000), (mkRat (407) 500)), ((mkRat (291367) 1000000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (847173) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0CutData1 = some bittt_node_rmmppppmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmStage0CutData2 : List Cut := (bittt_node_rmmppppmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmStage0CutBox2 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (103803) 1000000), (mkRat (32323) 50000)), ((mkRat (16823) 125000), (mkRat (803197) 1000000)), ((mkRat (291367) 1000000), (mkRat (907) 1000)), ((mkRat (141537) 1000000), (mkRat (847173) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (80863) 200000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (409783) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmStage0CutBox1 bittt_node_rmmppppmmStage0CutData2 = some bittt_node_rmmppppmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmStage0CutData3 : List Cut := (bittt_node_rmmppppmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmStage0CutBox3 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (26379) 250000), (mkRat (32323) 50000)), ((mkRat (135661) 1000000), (mkRat (803197) 1000000)), ((mkRat (146081) 500000), (mkRat (907) 1000)), ((mkRat (141537) 1000000), (mkRat (42253) 50000)), ((mkRat (603343) 1000000), 1), ((mkRat (80863) 200000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (171261) 200000)), ((mkRat (409783) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmStage0CutBox2 bittt_node_rmmppppmmStage0CutData3 = some bittt_node_rmmppppmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmStage0CutData4 : List Cut := (bittt_node_rmmppppmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmStage0CutBox4 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (26379) 250000), (mkRat (32323) 50000)), ((mkRat (135661) 1000000), (mkRat (200371) 250000)), ((mkRat (146081) 500000), (mkRat (907) 1000)), ((mkRat (141611) 1000000), (mkRat (42253) 50000)), ((mkRat (603343) 1000000), 1), ((mkRat (404911) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (53503) 62500)), ((mkRat (102941) 250000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmStage0CutBox3 bittt_node_rmmppppmmStage0CutData4 = some bittt_node_rmmppppmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmStage0CutData5 : List Cut := (bittt_node_rmmppppmmStage0.coordinate.updates.drop 20).take 3
def bittt_node_rmmppppmmStage0CutBox5 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (6601) 62500), (mkRat (32323) 50000)), ((mkRat (27153) 200000), (mkRat (200371) 250000)), ((mkRat (146081) 500000), (mkRat (907) 1000)), ((mkRat (141611) 1000000), (mkRat (42253) 50000)), ((mkRat (603343) 1000000), 1), ((mkRat (404911) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (53503) 62500)), ((mkRat (411829) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmStage0CutBox4 bittt_node_rmmppppmmStage0CutData5 = some bittt_node_rmmppppmmStage0CutBox5 := by
  decide +kernel

theorem bittt_node_rmmppppmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0.coordinate.updates = some bittt_node_rmmppppmmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmStage0CutData1 ++ (bittt_node_rmmppppmmStage0CutData2 ++ (bittt_node_rmmppppmmStage0CutData3 ++ (bittt_node_rmmppppmmStage0CutData4 ++ (bittt_node_rmmppppmmStage0CutData5))))
  have hUpdates : chunks = bittt_node_rmmppppmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmStage0CutBox5 = bittt_node_rmmppppmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmStage0Input updates = some bittt_node_rmmppppmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmStage0Cut4_checked (bittt_node_rmmppppmmStage0Cut5_checked))))))

theorem bittt_node_rmmppppmmStage0Coordinate_checked :
    bittt_node_rmmppppmmStage0.coordinate.check .bittt bittt_node_rmmppppmmStage0Input bittt_node_rmmppppmmStage0Facts4 bittt_node_rmmppppmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmStage0Factors_checked bittt_node_rmmppppmmStage0Cuts_checked

theorem bittt_node_rmmppppmmStage0_checked : bittt_node_rmmppppmmStage0.check .bittt bittt_node_rmmppppmmStage0Input (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmStage0Signs_checked bittt_node_rmmppppmmStage0Area_checked (bittt_node_rmmppppmmStage0Records_eq ▸ bittt_node_rmmppppmmStage0Coordinate_checked)

def bittt_node_rmmppppmmStage1Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (6601) 62500), (mkRat (32323) 50000)), ((mkRat (27153) 200000), (mkRat (200371) 250000)), ((mkRat (146081) 500000), (mkRat (907) 1000)), ((mkRat (141611) 1000000), (mkRat (42253) 50000)), ((mkRat (603343) 1000000), 1), ((mkRat (404911) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (53503) 62500)), ((mkRat (411829) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmStage1Facts0 : List SFact := (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmppppmmStage1SignData1 : List SignStep := (bittt_node_rmmppppmmStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmStage1Facts1 : List SFact := bittt_node_rmmppppmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmStage1Facts0
theorem bittt_node_rmmppppmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts0 bittt_node_rmmppppmmStage1SignData1 = some bittt_node_rmmppppmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmStage1SignData2 : List SignStep := (bittt_node_rmmppppmmStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmStage1Facts2 : List SFact := bittt_node_rmmppppmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmStage1Facts1
theorem bittt_node_rmmppppmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts1 bittt_node_rmmppppmmStage1SignData2 = some bittt_node_rmmppppmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmStage1SignData3 : List SignStep := (bittt_node_rmmppppmmStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmStage1Facts3 : List SFact := bittt_node_rmmppppmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmStage1Facts2
theorem bittt_node_rmmppppmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts2 bittt_node_rmmppppmmStage1SignData3 = some bittt_node_rmmppppmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmStage1SignData4 : List SignStep := (bittt_node_rmmppppmmStage1.signs.drop 24).take 6
def bittt_node_rmmppppmmStage1Facts4 : List SFact := bittt_node_rmmppppmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmStage1Facts3
theorem bittt_node_rmmppppmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts3 bittt_node_rmmppppmmStage1SignData4 = some bittt_node_rmmppppmmStage1Facts4 := by
  decide +kernel

theorem bittt_node_rmmppppmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts0 bittt_node_rmmppppmmStage1.signs = some bittt_node_rmmppppmmStage1Facts4 := by
  let chunks := bittt_node_rmmppppmmStage1SignData1 ++ (bittt_node_rmmppppmmStage1SignData2 ++ (bittt_node_rmmppppmmStage1SignData3 ++ (bittt_node_rmmppppmmStage1SignData4)))
  have hSteps : chunks = bittt_node_rmmppppmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts0 steps = some bittt_node_rmmppppmmStage1Facts4)
    hSteps (replaySigns_compose bittt_node_rmmppppmmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmStage1Signs3_checked (bittt_node_rmmppppmmStage1Signs4_checked))))

theorem bittt_node_rmmppppmmStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmStage1.area.seeds (32,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage1Seeds_checked : bittt_node_rmmppppmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmStage1Seeds0_checked, bittt_node_rmmppppmmStage1Seeds1_checked, bittt_node_rmmppppmmStage1Seeds2_checked, bittt_node_rmmppppmmStage1Seeds3_checked, bittt_node_rmmppppmmStage1Seeds4_checked]

def bittt_node_rmmppppmmStage1Records : Array Endpoint := #[⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨47, false, ((mkRat (962343277) 1000000000))⟩,
    ⟨345, false, ((mkRat (178146325539) 226750000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (1102831371) 1562500000))⟩,
    ⟨46, false, ((mkRat (805351) 1000000))⟩,
    ⟨35, true, ((mkRat (26879) 250000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨36, true, ((mkRat (11193) 100000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨46, false, ((mkRat (786421) 1000000))⟩,
    ⟨47, true, ((mkRat (4547) 15625))⟩,
    ⟨48, true, ((mkRat (154313) 1000000))⟩,
    ⟨457, true, ((mkRat (129759) 1000000))⟩,
    ⟨458, true, ((mkRat (29081) 250000))⟩,
    ⟨35, true, ((mkRat (56171) 500000))⟩,
    ⟨345, false, ((mkRat (772783) 1000000))⟩,
    ⟨36, true, ((mkRat (183) 1600))⟩,
    ⟨359, false, ((mkRat (331837) 500000))⟩,
    ⟨468, true, ((mkRat (30583) 250000))⟩,
    ⟨46, false, ((mkRat (97997) 125000))⟩,
    ⟨35, true, ((mkRat (112983) 1000000))⟩,
    ⟨36, true, ((mkRat (28613) 250000))⟩,
    ⟨46, false, ((mkRat (783899) 1000000))⟩,
    ⟨35, true, ((mkRat (113003) 1000000))⟩,
    ⟨36, true, ((mkRat (57227) 500000))⟩]
theorem bittt_node_rmmppppmmStage1Records_eq : bittt_node_rmmppppmmStage1Records = bittt_node_rmmppppmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmStage1Area0_checked :
    bittt_node_rmmppppmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts4 bittt_node_rmmppppmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage1Area1_checked :
    bittt_node_rmmppppmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts4 bittt_node_rmmppppmmStage1Records (12,9) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage1Area_checked :
    bittt_node_rmmppppmmStage1.area.check .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmStage1Records [(0, 12), (12, 9)] bittt_node_rmmppppmmStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmStage1Area0_checked, bittt_node_rmmppppmmStage1Area1_checked]

theorem bittt_node_rmmppppmmStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmStage1.coordinate.factors (0,5)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts4 bittt_node_rmmppppmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmStage1Factors_checked : bittt_node_rmmppppmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts4 bittt_node_rmmppppmmStage1Records) = true := by
  apply list_all_of_slices [(0, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmStage1Factors0_checked]

def bittt_node_rmmppppmmStage1CutData1 : List Cut := (bittt_node_rmmppppmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmStage1CutBox1 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (52813) 500000), (mkRat (32323) 50000)), ((mkRat (27153) 200000), (mkRat (100173) 125000)), ((mkRat (146081) 500000), (mkRat (907) 1000)), ((mkRat (1133) 8000), (mkRat (105623) 125000)), ((mkRat (603343) 1000000), 1), ((mkRat (202473) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (53503) 62500)), ((mkRat (411829) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1CutData1 = some bittt_node_rmmppppmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmStage1CutData2 : List Cut := (bittt_node_rmmppppmmStage1.coordinate.updates.drop 5).take 1
def bittt_node_rmmppppmmStage1CutBox2 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (52813) 500000), (mkRat (32323) 50000)), ((mkRat (27153) 200000), (mkRat (400687) 500000)), ((mkRat (146081) 500000), (mkRat (907) 1000)), ((mkRat (1133) 8000), (mkRat (105623) 125000)), ((mkRat (603343) 1000000), 1), ((mkRat (202473) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (53503) 62500)), ((mkRat (411829) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmStage1CutBox1 bittt_node_rmmppppmmStage1CutData2 = some bittt_node_rmmppppmmStage1CutBox2 := by
  decide +kernel

theorem bittt_node_rmmppppmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1.coordinate.updates = some bittt_node_rmmppppmmStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmStage1CutData1 ++ (bittt_node_rmmppppmmStage1CutData2)
  have hUpdates : chunks = bittt_node_rmmppppmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmStage1CutBox2 = bittt_node_rmmppppmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmStage1Input updates = some bittt_node_rmmppppmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmStage1Cut1_checked (bittt_node_rmmppppmmStage1Cut2_checked)))

theorem bittt_node_rmmppppmmStage1Coordinate_checked :
    bittt_node_rmmppppmmStage1.coordinate.check .bittt bittt_node_rmmppppmmStage1Input bittt_node_rmmppppmmStage1Facts4 bittt_node_rmmppppmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmStage1Factors_checked bittt_node_rmmppppmmStage1Cuts_checked

theorem bittt_node_rmmppppmmStage1_checked : bittt_node_rmmppppmmStage1.check .bittt bittt_node_rmmppppmmStage1Input (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmStage1Signs_checked bittt_node_rmmppppmmStage1Area_checked (bittt_node_rmmppppmmStage1Records_eq ▸ bittt_node_rmmppppmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
