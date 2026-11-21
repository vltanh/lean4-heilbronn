module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmmmp in the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (4512376511) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-1945793121) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-2240285613) 6250000000)),
    .box (0, 4, 6) false ((mkRat (45127052383) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-96980054881) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-48003155567) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-6469580279) 40000000000)),
    .box (1, 2, 9) true ((mkRat (988290331) 50000000000)),
    .box (1, 3, 8) true ((mkRat (9985691) 3125000000)),
    .box (2, 4, 8) false ((mkRat (-647739997) 40000000000)),
    .box (2, 7, 9) true ((mkRat (257490661) 6250000000)),
    .support ⟨(0, 1, 8), [], 7, ((1, 7, 8), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
   ⟨[(.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408503) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.floor (0, 3, 7) true, ((mkRat (129223) 200000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (33768915839) 40000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [17, 12, 7], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [10, 8, 14, 3, 11, 7, 18], ⟨areaIndex (3, 8, 9), true, ((mkRat (25973) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [9, 2, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [9, 2, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [10, 2, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (95737) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [11, 22, 14], ⟨areaIndex (3, 4, 8), true, ((mkRat (72473) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [17, 12, 7, 25, 2, 20], ⟨areaIndex (3, 4, 8), false, ((mkRat (13647) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [27, 14, 22, 11, 16, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (388031) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [27, 14, 22, 11, 2, 5], ⟨areaIndex (0, 4, 9), true, ((mkRat (279771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [0, 23, 1, 24, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (92577) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [26, 8, 14, 24, 11, 7, 18], ⟨areaIndex (3, 8, 9), true, ((mkRat (22729) 200000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [2, 15, 11, 7, 29, 12, 28], ⟨areaIndex (4, 7, 8), true, ((mkRat (19787) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [11, 31, 14], ⟨areaIndex (3, 4, 8), true, ((mkRat (59929) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [27, 14, 31, 11, 9, 32], ⟨areaIndex (4, 7, 9), true, ((mkRat (145203) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [33, 8, 14, 24, 11, 7, 18], ⟨areaIndex (3, 8, 9), true, ((mkRat (1433) 12500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [11, 35, 14], ⟨areaIndex (3, 4, 8), true, ((mkRat (1879) 6250))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [36, 8, 14, 24, 11, 7, 18], ⟨areaIndex (3, 8, 9), true, ((mkRat (57371) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [11, 37, 14], ⟨areaIndex (3, 4, 8), true, ((mkRat (150371) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [38, 8, 14, 24, 11, 7, 18], ⟨areaIndex (3, 8, 9), true, ((mkRat (1793) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [7, 11, 15, 2, 8, 38, 20], ⟨areaIndex (0, 8, 9), true, ((mkRat (154563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [14, 19, 40], ⟨areaIndex (0, 4, 9), false, ((mkRat (29833) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [11, 39, 14], ⟨areaIndex (3, 4, 8), true, ((mkRat (18797) 62500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [12, 39, 15], ⟨areaIndex (3, 7, 9), true, ((mkRat (18797) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, false⟩, [41, 13, 6, 4, 23, 8], ⟨areaIndex (0, 6, 7), true, ((mkRat (32101) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [20, 34, 43, 11, 0, 1, 30], ⟨areaIndex (0, 2, 9), true, ((mkRat (12123) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 6, 9⟩), [1, 6, 45, 4, 41], ⟨areaIndex (0, 2, 6), true, ((mkRat (12683) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [42, 8, 14, 24, 11, 7, 18], ⟨areaIndex (3, 8, 9), true, ((mkRat (114753) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [7, 11, 15, 2, 8, 42, 20], ⟨areaIndex (0, 8, 9), true, ((mkRat (38641) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [14, 19, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (596659) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [11, 47, 14], ⟨areaIndex (3, 4, 8), true, ((mkRat (300753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 4, 7, true⟩, [49, 13, 6, 4, 23, 34], ⟨areaIndex (4, 6, 7), true, ((mkRat (136541) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [50, 8, 14, 24, 11, 7, 18], ⟨areaIndex (3, 8, 9), true, ((mkRat (57377) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [11, 2, 49], ⟨areaIndex (0, 3, 9), true, ((mkRat (13891) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [11, 52, 14], ⟨areaIndex (3, 4, 8), true, ((mkRat (150377) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [12, 52, 15], ⟨areaIndex (3, 7, 9), true, ((mkRat (150377) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [7, 11, 15, 2, 8, 54, 20], ⟨areaIndex (0, 8, 9), true, ((mkRat (30913) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [14, 19, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (298329) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [57, 13, 6, 4, 2, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (8683) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [57, 13, 6, 4, 24, 9, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (429079) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 46 (0, 2, 6) true, [((mkRat (-12683) 125000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 59 (3, 6, 7) false, [((mkRat (-429079) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 51 (4, 6, 7) true, [((mkRat (-136541) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 32 (4, 7, 8) false, [((mkRat (-19787) 125000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 54 (3, 4, 8) false, [((mkRat (-650377) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 55 (3, 7, 9) true, [((mkRat (-150377) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 11 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 14 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 44 (0, 6, 7) false, [((mkRat (-32101) 250000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 6 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 58 (0, 3, 6) true, [((mkRat (-8683) 40000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 4 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 5 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩],
    [⟨0, 7, true, ((mkRat (6917) 62500))⟩,
    ⟨1, 6, false, ((mkRat (104497) 200000))⟩,
    ⟨2, 7, false, ((mkRat (424023) 500000))⟩,
    ⟨3, 11, false, ((mkRat (205959) 250000))⟩,
    ⟨4, 10, true, ((mkRat (306151) 500000))⟩,
    ⟨4, 11, true, ((mkRat (269817) 500000))⟩,
    ⟨5, 12, false, ((mkRat (41581) 62500))⟩,
    ⟨6, 12, true, ((mkRat (379977) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (134909) 250000))⟩,
    ⟨7, 13, false, ((mkRat (821313) 1000000))⟩,
    ⟨8, 7, true, ((mkRat (21883) 100000))⟩,
    ⟨9, 7, true, ((mkRat (223729) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (56893) 250000))⟩,
    ⟨11, 6, true, ((mkRat (116083) 1000000))⟩,
    ⟨12, 10, true, ((mkRat (11699) 15625))⟩,
    ⟨6, 12, true, ((mkRat (191809) 500000))⟩,
    ⟨7, 13, false, ((mkRat (410253) 500000))⟩,
    ⟨8, 7, true, ((mkRat (114917) 500000))⟩,
    ⟨9, 7, true, ((mkRat (29243) 125000))⟩,
    ⟨11, 6, true, ((mkRat (116729) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (15377) 40000))⟩,
    ⟨7, 13, false, ((mkRat (820327) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (58617) 250000))⟩,
    ⟨11, 6, true, ((mkRat (58391) 500000))⟩],
    [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104497) 200000)), ((mkRat (58617) 250000), (mkRat (424023) 500000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (15377) 40000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (820327) 1000000))]⟩⟩

def mmmm_node_rmmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1155190649) 10000000000)),
    .box (0, 3, 8) true ((mkRat (-2097099371) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-1213045977) 3125000000)),
    .box (0, 4, 6) false ((mkRat (19070614067) 250000000000)),
    .box (0, 4, 8) false ((mkRat (-70147892989) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-98835497917) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-170327876583) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-1664315491) 250000000000)),
    .box (1, 3, 8) true ((mkRat (-216903011) 1562500000)),
    .box (1, 7, 8) false ((mkRat (1046345293) 15625000000)),
    .box (2, 4, 8) false ((mkRat (-101910457197) 500000000000)),
    .box (2, 6, 7) false ((mkRat (152831397) 31250000000)),
    .box (2, 6, 8) false ((mkRat (3532180977) 250000000000)),
    .box (2, 7, 9) true ((mkRat (178608719) 31250000000)),
    .box (2, 8, 9) true ((mkRat (698833569) 25000000000)),
    .box (3, 6, 8) false ((mkRat (3454201647) 500000000000)),
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(3, 6, 8), [], 4, ((4, 6, 8), true)⟩ 7 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false)],
   ⟨[(.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.floor (0, 3, 7) true, ((mkRat (129223) 200000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (420883652239) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [15, 10, 5], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [8, 6, 12, 1, 9, 5, 16], ⟨areaIndex (3, 8, 9), true, ((mkRat (25973) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [7, 0, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [7, 0, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [8, 0, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (96351) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [9, 20, 12], ⟨areaIndex (3, 4, 8), true, ((mkRat (72473) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [15, 10, 5, 23, 0, 18], ⟨areaIndex (3, 4, 8), false, ((mkRat (13647) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [25, 12, 20, 9, 14, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (388031) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [25, 12, 20, 9, 0, 3], ⟨areaIndex (0, 4, 9), true, ((mkRat (279771) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [24, 6, 12, 22, 9, 5, 16], ⟨areaIndex (3, 8, 9), true, ((mkRat (22729) 200000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [0, 13, 9, 5, 27, 10, 26], ⟨areaIndex (4, 7, 8), true, ((mkRat (19787) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [9, 28, 12], ⟨areaIndex (3, 4, 8), true, ((mkRat (59929) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [25, 12, 28, 9, 7, 29], ⟨areaIndex (4, 7, 9), true, ((mkRat (145203) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [30, 6, 12, 22, 9, 5, 16], ⟨areaIndex (3, 8, 9), true, ((mkRat (1433) 12500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [9, 32, 12], ⟨areaIndex (3, 4, 8), true, ((mkRat (1879) 6250))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [33, 6, 12, 22, 9, 5, 16], ⟨areaIndex (3, 8, 9), true, ((mkRat (57371) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [9, 34, 12], ⟨areaIndex (3, 4, 8), true, ((mkRat (150371) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [35, 6, 12, 22, 9, 5, 16], ⟨areaIndex (3, 8, 9), true, ((mkRat (1793) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [9, 36, 12], ⟨areaIndex (3, 4, 8), true, ((mkRat (18797) 62500))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [37, 6, 12, 22, 9, 5, 16], ⟨areaIndex (3, 8, 9), true, ((mkRat (114753) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [5, 9, 13, 0, 6, 37, 18], ⟨areaIndex (0, 8, 9), true, ((mkRat (38641) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [12, 17, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (148551) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [9, 38, 12], ⟨areaIndex (3, 4, 8), true, ((mkRat (300753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 4, 7, true⟩, [40, 11, 4, 2, 21, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (27421) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [41, 6, 12, 22, 9, 5, 16], ⟨areaIndex (3, 8, 9), true, ((mkRat (57377) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [9, 43, 12], ⟨areaIndex (3, 4, 8), true, ((mkRat (150377) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [10, 43, 13], ⟨areaIndex (3, 7, 9), true, ((mkRat (150377) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [5, 9, 13, 0, 6, 44, 18], ⟨areaIndex (0, 8, 9), true, ((mkRat (30913) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [12, 17, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (594203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [47, 11, 4, 2, 22, 7, 45], ⟨areaIndex (3, 6, 7), true, ((mkRat (429609) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 48 (3, 6, 7) false, [((mkRat (-429609) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 42 (4, 6, 7) true, [((mkRat (-27421) 200000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 9 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 12 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 4 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩],
    [⟨0, 6, false, ((mkRat (104379) 200000))⟩,
    ⟨1, 7, false, ((mkRat (847419) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (96151) 250000))⟩,
    ⟨3, 13, false, ((mkRat (12817) 15625))⟩,
    ⟨4, 7, true, ((mkRat (234511) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (384643) 1000000))⟩],
    [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104379) 200000)), ((mkRat (234511) 1000000), (mkRat (847419) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))]⟩⟩

def mmmm_node_rmmmmpStage0Input : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]

def mmmm_node_rmmmmpStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))

def mmmm_node_rmmmmpStage0SignData1 : List SignStep := (mmmm_node_rmmmmpStage0.signs.drop 0).take 8
def mmmm_node_rmmmmpStage0Facts1 : List SFact := mmmm_node_rmmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpStage0Facts0
theorem mmmm_node_rmmmmpStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts0 mmmm_node_rmmmmpStage0SignData1 = some mmmm_node_rmmmmpStage0Facts1 := by
  decide +kernel

def mmmm_node_rmmmmpStage0SignData2 : List SignStep := (mmmm_node_rmmmmpStage0.signs.drop 8).take 8
def mmmm_node_rmmmmpStage0Facts2 : List SFact := mmmm_node_rmmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpStage0Facts1
theorem mmmm_node_rmmmmpStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts1 mmmm_node_rmmmmpStage0SignData2 = some mmmm_node_rmmmmpStage0Facts2 := by
  decide +kernel

def mmmm_node_rmmmmpStage0SignData3 : List SignStep := (mmmm_node_rmmmmpStage0.signs.drop 16).take 8
def mmmm_node_rmmmmpStage0Facts3 : List SFact := mmmm_node_rmmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpStage0Facts2
theorem mmmm_node_rmmmmpStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts2 mmmm_node_rmmmmpStage0SignData3 = some mmmm_node_rmmmmpStage0Facts3 := by
  decide +kernel

theorem mmmm_node_rmmmmpStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts0 mmmm_node_rmmmmpStage0.signs = some mmmm_node_rmmmmpStage0Facts3 := by
  let chunks := mmmm_node_rmmmmpStage0SignData1 ++ (mmmm_node_rmmmmpStage0SignData2 ++ (mmmm_node_rmmmmpStage0SignData3))
  have hSteps : chunks = mmmm_node_rmmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts0 steps = some mmmm_node_rmmmmpStage0Facts3)
    hSteps (replaySigns_compose mmmm_node_rmmmmpStage0Signs1_checked (replaySigns_compose mmmm_node_rmmmmpStage0Signs2_checked (mmmm_node_rmmmmpStage0Signs3_checked)))

theorem mmmm_node_rmmmmpStage0Seeds0_checked :
    (listSlice mmmm_node_rmmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage0Seeds1_checked :
    (listSlice mmmm_node_rmmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage0Seeds2_checked :
    (listSlice mmmm_node_rmmmmpStage0.area.seeds (16,5)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage0Seeds_checked : mmmm_node_rmmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpStage0Seeds0_checked, mmmm_node_rmmmmpStage0Seeds1_checked, mmmm_node_rmmmmpStage0Seeds2_checked]

def mmmm_node_rmmmmpStage0Records : Array Endpoint := #[⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408503) 1000000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨37, true, ((mkRat (129223) 200000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (33768915839) 40000000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨389, true, ((mkRat (25973) 250000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (95737) 250000))⟩,
    ⟨348, true, ((mkRat (72473) 250000))⟩,
    ⟨348, false, ((mkRat (13647) 25000))⟩,
    ⟨39, false, ((mkRat (388031) 500000))⟩,
    ⟨49, true, ((mkRat (279771) 1000000))⟩,
    ⟨27, true, ((mkRat (92577) 250000))⟩,
    ⟨389, true, ((mkRat (22729) 200000))⟩,
    ⟨478, true, ((mkRat (19787) 125000))⟩,
    ⟨348, true, ((mkRat (59929) 200000))⟩,
    ⟨479, true, ((mkRat (145203) 1000000))⟩,
    ⟨389, true, ((mkRat (1433) 12500))⟩,
    ⟨348, true, ((mkRat (1879) 6250))⟩,
    ⟨389, true, ((mkRat (57371) 500000))⟩,
    ⟨348, true, ((mkRat (150371) 500000))⟩,
    ⟨389, true, ((mkRat (1793) 15625))⟩,
    ⟨89, true, ((mkRat (154563) 1000000))⟩,
    ⟨49, false, ((mkRat (29833) 50000))⟩,
    ⟨348, true, ((mkRat (18797) 62500))⟩,
    ⟨379, true, ((mkRat (18797) 62500))⟩,
    ⟨67, true, ((mkRat (32101) 250000))⟩,
    ⟨29, true, ((mkRat (12123) 50000))⟩,
    ⟨26, true, ((mkRat (12683) 125000))⟩,
    ⟨389, true, ((mkRat (114753) 1000000))⟩,
    ⟨89, true, ((mkRat (38641) 250000))⟩,
    ⟨49, false, ((mkRat (596659) 1000000))⟩,
    ⟨348, true, ((mkRat (300753) 1000000))⟩,
    ⟨467, true, ((mkRat (136541) 1000000))⟩,
    ⟨389, true, ((mkRat (57377) 500000))⟩,
    ⟨39, true, ((mkRat (13891) 31250))⟩,
    ⟨348, true, ((mkRat (150377) 500000))⟩,
    ⟨379, true, ((mkRat (150377) 500000))⟩,
    ⟨89, true, ((mkRat (30913) 200000))⟩,
    ⟨49, false, ((mkRat (298329) 500000))⟩,
    ⟨36, true, ((mkRat (8683) 40000))⟩,
    ⟨367, true, ((mkRat (429079) 1000000))⟩]
theorem mmmm_node_rmmmmpStage0Records_eq : mmmm_node_rmmmmpStage0Records = mmmm_node_rmmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmmmpStage0Area0_checked :
    mmmm_node_rmmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts3 mmmm_node_rmmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage0Area1_checked :
    mmmm_node_rmmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts3 mmmm_node_rmmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage0Area2_checked :
    mmmm_node_rmmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts3 mmmm_node_rmmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage0Area3_checked :
    mmmm_node_rmmmmpStage0.area.checkSlice .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts3 mmmm_node_rmmmmpStage0Records (36,3) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage0Area_checked :
    mmmm_node_rmmmmpStage0.area.check .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts3 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 3)] mmmm_node_rmmmmpStage0Records_eq (by decide +kernel) mmmm_node_rmmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpStage0Area0_checked, mmmm_node_rmmmmpStage0Area1_checked, mmmm_node_rmmmmpStage0Area2_checked, mmmm_node_rmmmmpStage0Area3_checked]

theorem mmmm_node_rmmmmpStage0Factors0_checked :
    (listSlice mmmm_node_rmmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts3 mmmm_node_rmmmmpStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage0Factors1_checked :
    (listSlice mmmm_node_rmmmmpStage0.coordinate.factors (8,5)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts3 mmmm_node_rmmmmpStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage0Factors_checked : mmmm_node_rmmmmpStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts3 mmmm_node_rmmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpStage0Factors0_checked, mmmm_node_rmmmmpStage0Factors1_checked]

def mmmm_node_rmmmmpStage0CutData1 : List Cut := (mmmm_node_rmmmmpStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rmmmmpStage0CutBox1 : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (104497) 200000)), ((mkRat (6917) 62500), (mkRat (424023) 500000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (306151) 500000), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (205959) 250000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]
theorem mmmm_node_rmmmmpStage0Cut1_checked : fastRefineBox (mmmm_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0CutData1 = some mmmm_node_rmmmmpStage0CutBox1 := by
  decide +kernel

def mmmm_node_rmmmmpStage0CutData2 : List Cut := (mmmm_node_rmmmmpStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rmmmmpStage0CutBox2 : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (104497) 200000)), ((mkRat (6917) 62500), (mkRat (424023) 500000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (306151) 500000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (379977) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821313) 1000000))]
theorem mmmm_node_rmmmmpStage0Cut2_checked : fastRefineBox (mmmm_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpStage0CutBox1 mmmm_node_rmmmmpStage0CutData2 = some mmmm_node_rmmmmpStage0CutBox2 := by
  decide +kernel

def mmmm_node_rmmmmpStage0CutData3 : List Cut := (mmmm_node_rmmmmpStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rmmmmpStage0CutBox3 : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116083) 1000000), (mkRat (104497) 200000)), ((mkRat (56893) 250000), (mkRat (424023) 500000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (379977) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821313) 1000000))]
theorem mmmm_node_rmmmmpStage0Cut3_checked : fastRefineBox (mmmm_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpStage0CutBox2 mmmm_node_rmmmmpStage0CutData3 = some mmmm_node_rmmmmpStage0CutBox3 := by
  decide +kernel

def mmmm_node_rmmmmpStage0CutData4 : List Cut := (mmmm_node_rmmmmpStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rmmmmpStage0CutBox4 : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116729) 1000000), (mkRat (104497) 200000)), ((mkRat (29243) 125000), (mkRat (424023) 500000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (191809) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (410253) 500000))]
theorem mmmm_node_rmmmmpStage0Cut4_checked : fastRefineBox (mmmm_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpStage0CutBox3 mmmm_node_rmmmmpStage0CutData4 = some mmmm_node_rmmmmpStage0CutBox4 := by
  decide +kernel

def mmmm_node_rmmmmpStage0CutData5 : List Cut := (mmmm_node_rmmmmpStage0.coordinate.updates.drop 20).take 4
def mmmm_node_rmmmmpStage0CutBox5 : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104497) 200000)), ((mkRat (58617) 250000), (mkRat (424023) 500000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (15377) 40000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (820327) 1000000))]
theorem mmmm_node_rmmmmpStage0Cut5_checked : fastRefineBox (mmmm_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpStage0CutBox4 mmmm_node_rmmmmpStage0CutData5 = some mmmm_node_rmmmmpStage0CutBox5 := by
  decide +kernel

theorem mmmm_node_rmmmmpStage0Cuts_checked :
    fastRefineBox (mmmm_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0.coordinate.updates = some mmmm_node_rmmmmpStage0.coordinate.final := by
  let chunks := mmmm_node_rmmmmpStage0CutData1 ++ (mmmm_node_rmmmmpStage0CutData2 ++ (mmmm_node_rmmmmpStage0CutData3 ++ (mmmm_node_rmmmmpStage0CutData4 ++ (mmmm_node_rmmmmpStage0CutData5))))
  have hUpdates : chunks = mmmm_node_rmmmmpStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rmmmmpStage0CutBox5 = mmmm_node_rmmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpStage0Input updates = some mmmm_node_rmmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rmmmmpStage0Cut1_checked (fastRefineBox_compose mmmm_node_rmmmmpStage0Cut2_checked (fastRefineBox_compose mmmm_node_rmmmmpStage0Cut3_checked (fastRefineBox_compose mmmm_node_rmmmmpStage0Cut4_checked (mmmm_node_rmmmmpStage0Cut5_checked))))))

theorem mmmm_node_rmmmmpStage0Coordinate_checked :
    mmmm_node_rmmmmpStage0.coordinate.check .mmmm mmmm_node_rmmmmpStage0Input mmmm_node_rmmmmpStage0Facts3 mmmm_node_rmmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rmmmmpStage0Factors_checked mmmm_node_rmmmmpStage0Cuts_checked

theorem mmmm_node_rmmmmpStage0_checked : mmmm_node_rmmmmpStage0.check .mmmm mmmm_node_rmmmmpStage0Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) = true := by
  exact Stage.check_of_parts mmmm_node_rmmmmpStage0Signs_checked mmmm_node_rmmmmpStage0Area_checked (mmmm_node_rmmmmpStage0Records_eq ▸ mmmm_node_rmmmmpStage0Coordinate_checked)

def mmmm_node_rmmmmpStage1Input : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104497) 200000)), ((mkRat (58617) 250000), (mkRat (424023) 500000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (15377) 40000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (820327) 1000000))]

def mmmm_node_rmmmmpStage1Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))

def mmmm_node_rmmmmpStage1SignData1 : List SignStep := (mmmm_node_rmmmmpStage1.signs.drop 0).take 8
def mmmm_node_rmmmmpStage1Facts1 : List SFact := mmmm_node_rmmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpStage1Facts0
theorem mmmm_node_rmmmmpStage1Signs1_checked :
    replaySigns .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts0 mmmm_node_rmmmmpStage1SignData1 = some mmmm_node_rmmmmpStage1Facts1 := by
  decide +kernel

def mmmm_node_rmmmmpStage1SignData2 : List SignStep := (mmmm_node_rmmmmpStage1.signs.drop 8).take 8
def mmmm_node_rmmmmpStage1Facts2 : List SFact := mmmm_node_rmmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpStage1Facts1
theorem mmmm_node_rmmmmpStage1Signs2_checked :
    replaySigns .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts1 mmmm_node_rmmmmpStage1SignData2 = some mmmm_node_rmmmmpStage1Facts2 := by
  decide +kernel

def mmmm_node_rmmmmpStage1SignData3 : List SignStep := (mmmm_node_rmmmmpStage1.signs.drop 16).take 8
def mmmm_node_rmmmmpStage1Facts3 : List SFact := mmmm_node_rmmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpStage1Facts2
theorem mmmm_node_rmmmmpStage1Signs3_checked :
    replaySigns .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts2 mmmm_node_rmmmmpStage1SignData3 = some mmmm_node_rmmmmpStage1Facts3 := by
  decide +kernel

theorem mmmm_node_rmmmmpStage1Signs_checked :
    replaySigns .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts0 mmmm_node_rmmmmpStage1.signs = some mmmm_node_rmmmmpStage1Facts3 := by
  let chunks := mmmm_node_rmmmmpStage1SignData1 ++ (mmmm_node_rmmmmpStage1SignData2 ++ (mmmm_node_rmmmmpStage1SignData3))
  have hSteps : chunks = mmmm_node_rmmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts0 steps = some mmmm_node_rmmmmpStage1Facts3)
    hSteps (replaySigns_compose mmmm_node_rmmmmpStage1Signs1_checked (replaySigns_compose mmmm_node_rmmmmpStage1Signs2_checked (mmmm_node_rmmmmpStage1Signs3_checked)))

theorem mmmm_node_rmmmmpStage1Seeds0_checked :
    (listSlice mmmm_node_rmmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage1Seeds1_checked :
    (listSlice mmmm_node_rmmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage1Seeds2_checked :
    (listSlice mmmm_node_rmmmmpStage1.area.seeds (16,3)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage1Seeds_checked : mmmm_node_rmmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpStage1Seeds0_checked, mmmm_node_rmmmmpStage1Seeds1_checked, mmmm_node_rmmmmpStage1Seeds2_checked]

def mmmm_node_rmmmmpStage1Records : Array Endpoint := #[⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨37, true, ((mkRat (129223) 200000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (420883652239) 500000000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨389, true, ((mkRat (25973) 250000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (96351) 250000))⟩,
    ⟨348, true, ((mkRat (72473) 250000))⟩,
    ⟨348, false, ((mkRat (13647) 25000))⟩,
    ⟨39, false, ((mkRat (388031) 500000))⟩,
    ⟨49, true, ((mkRat (279771) 1000000))⟩,
    ⟨389, true, ((mkRat (22729) 200000))⟩,
    ⟨478, true, ((mkRat (19787) 125000))⟩,
    ⟨348, true, ((mkRat (59929) 200000))⟩,
    ⟨479, true, ((mkRat (145203) 1000000))⟩,
    ⟨389, true, ((mkRat (1433) 12500))⟩,
    ⟨348, true, ((mkRat (1879) 6250))⟩,
    ⟨389, true, ((mkRat (57371) 500000))⟩,
    ⟨348, true, ((mkRat (150371) 500000))⟩,
    ⟨389, true, ((mkRat (1793) 15625))⟩,
    ⟨348, true, ((mkRat (18797) 62500))⟩,
    ⟨389, true, ((mkRat (114753) 1000000))⟩,
    ⟨89, true, ((mkRat (38641) 250000))⟩,
    ⟨49, false, ((mkRat (148551) 250000))⟩,
    ⟨348, true, ((mkRat (300753) 1000000))⟩,
    ⟨467, true, ((mkRat (27421) 200000))⟩,
    ⟨389, true, ((mkRat (57377) 500000))⟩,
    ⟨348, true, ((mkRat (150377) 500000))⟩,
    ⟨379, true, ((mkRat (150377) 500000))⟩,
    ⟨89, true, ((mkRat (30913) 200000))⟩,
    ⟨49, false, ((mkRat (594203) 1000000))⟩,
    ⟨367, true, ((mkRat (429609) 1000000))⟩]
theorem mmmm_node_rmmmmpStage1Records_eq : mmmm_node_rmmmmpStage1Records = mmmm_node_rmmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmmmpStage1Area0_checked :
    mmmm_node_rmmmmpStage1.area.checkSlice .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts3 mmmm_node_rmmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage1Area1_checked :
    mmmm_node_rmmmmpStage1.area.checkSlice .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts3 mmmm_node_rmmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage1Area2_checked :
    mmmm_node_rmmmmpStage1.area.checkSlice .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts3 mmmm_node_rmmmmpStage1Records (24,6) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage1Area_checked :
    mmmm_node_rmmmmpStage1.area.check .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts3 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmmmpStage1Records [(0, 12), (12, 12), (24, 6)] mmmm_node_rmmmmpStage1Records_eq (by decide +kernel) mmmm_node_rmmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpStage1Area0_checked, mmmm_node_rmmmmpStage1Area1_checked, mmmm_node_rmmmmpStage1Area2_checked]

theorem mmmm_node_rmmmmpStage1Factors0_checked :
    (listSlice mmmm_node_rmmmmpStage1.coordinate.factors (0,5)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts3 mmmm_node_rmmmmpStage1Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpStage1Factors_checked : mmmm_node_rmmmmpStage1.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts3 mmmm_node_rmmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpStage1Factors0_checked]

def mmmm_node_rmmmmpStage1CutData1 : List Cut := (mmmm_node_rmmmmpStage1.coordinate.updates.drop 0).take 5
def mmmm_node_rmmmmpStage1CutBox1 : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104379) 200000)), ((mkRat (234511) 1000000), (mkRat (847419) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (96151) 250000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))]
theorem mmmm_node_rmmmmpStage1Cut1_checked : fastRefineBox (mmmm_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1CutData1 = some mmmm_node_rmmmmpStage1CutBox1 := by
  decide +kernel

def mmmm_node_rmmmmpStage1CutData2 : List Cut := (mmmm_node_rmmmmpStage1.coordinate.updates.drop 5).take 1
def mmmm_node_rmmmmpStage1CutBox2 : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104379) 200000)), ((mkRat (234511) 1000000), (mkRat (847419) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))]
theorem mmmm_node_rmmmmpStage1Cut2_checked : fastRefineBox (mmmm_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpStage1CutBox1 mmmm_node_rmmmmpStage1CutData2 = some mmmm_node_rmmmmpStage1CutBox2 := by
  decide +kernel

theorem mmmm_node_rmmmmpStage1Cuts_checked :
    fastRefineBox (mmmm_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1.coordinate.updates = some mmmm_node_rmmmmpStage1.coordinate.final := by
  let chunks := mmmm_node_rmmmmpStage1CutData1 ++ (mmmm_node_rmmmmpStage1CutData2)
  have hUpdates : chunks = mmmm_node_rmmmmpStage1.coordinate.updates := by rfl
  have hFinal : mmmm_node_rmmmmpStage1CutBox2 = mmmm_node_rmmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpStage1Input updates = some mmmm_node_rmmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rmmmmpStage1Cut1_checked (mmmm_node_rmmmmpStage1Cut2_checked)))

theorem mmmm_node_rmmmmpStage1Coordinate_checked :
    mmmm_node_rmmmmpStage1.coordinate.check .mmmm mmmm_node_rmmmmpStage1Input mmmm_node_rmmmmpStage1Facts3 mmmm_node_rmmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rmmmmpStage1Factors_checked mmmm_node_rmmmmpStage1Cuts_checked

theorem mmmm_node_rmmmmpStage1_checked : mmmm_node_rmmmmpStage1.check .mmmm mmmm_node_rmmmmpStage1Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) = true := by
  exact Stage.check_of_parts mmmm_node_rmmmmpStage1Signs_checked mmmm_node_rmmmmpStage1Area_checked (mmmm_node_rmmmmpStage1Records_eq ▸ mmmm_node_rmmmmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
