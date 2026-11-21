module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpppmm in the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rpppmmStage0 : Stage :=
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
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 8), [], 7, ((1, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (3155608887) 3125000000))⟩,
    .plucker ⟨0, 1, 7, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 4, 8) false, ((mkRat (96980054881) 250000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (573) 625))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (33768915839) 40000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [21, 16, 7], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [2, 6, 3, 5, 25], ⟨areaIndex (0, 4, 6), true, ((mkRat (171301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [12, 0, 10, 2, 22], ⟨areaIndex (1, 3, 4), true, ((mkRat (167573) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [13, 8, 17, 4, 14, 7, 22], ⟨areaIndex (3, 8, 9), true, ((mkRat (108779) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [12, 2, 22], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [13, 2, 23], ⟨areaIndex (0, 3, 8), true, ((mkRat (95737) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 28, 17], ⟨areaIndex (3, 4, 8), true, ((mkRat (294779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [19, 9, 3, 1, 2, 27], ⟨areaIndex (3, 4, 6), true, ((mkRat (5659) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [20, 32, 26, 3, 29, 12], ⟨areaIndex (3, 6, 7), true, ((mkRat (9299) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [21, 16, 7, 30, 2, 24], ⟨areaIndex (3, 4, 8), false, ((mkRat (13647) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [25, 15, 6, 3, 29, 7], ⟨areaIndex (0, 6, 7), true, ((mkRat (105619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [34, 17, 28, 14, 20, 25], ⟨areaIndex (0, 3, 9), false, ((mkRat (388031) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [31, 8, 17, 29, 14, 7, 22], ⟨areaIndex (3, 8, 9), true, ((mkRat (3567) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [14, 2, 36], ⟨areaIndex (0, 4, 9), true, ((mkRat (265109) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 37, 17], ⟨areaIndex (3, 4, 8), true, ((mkRat (18759) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [19, 9, 3, 1, 38, 11, 14], ⟨areaIndex (4, 6, 9), true, ((mkRat (55229) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [39, 8, 17, 29, 14, 7, 22], ⟨areaIndex (3, 8, 9), true, ((mkRat (114691) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [2, 18, 14, 7, 38, 16, 36], ⟨areaIndex (4, 7, 8), true, ((mkRat (156539) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 41, 17], ⟨areaIndex (3, 4, 8), true, ((mkRat (300691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [34, 17, 41, 14, 12, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (144903) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [43, 8, 17, 29, 14, 7, 22], ⟨areaIndex (3, 8, 9), true, ((mkRat (114747) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 45, 17], ⟨areaIndex (3, 4, 8), true, ((mkRat (300747) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [46, 8, 17, 29, 14, 7, 22], ⟨areaIndex (3, 8, 9), true, ((mkRat (114753) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 47, 17], ⟨areaIndex (3, 4, 8), true, ((mkRat (300753) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [16, 47, 18], ⟨areaIndex (3, 7, 9), true, ((mkRat (300753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [25, 15, 6, 3, 8, 49, 18], ⟨areaIndex (6, 7, 9), true, ((mkRat (29909) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 40, 50], ⟨areaIndex (4, 6, 7), true, ((mkRat (374997) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [48, 8, 17, 29, 14, 7, 22], ⟨areaIndex (3, 8, 9), true, ((mkRat (57377) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 52, 17], ⟨areaIndex (3, 4, 8), true, ((mkRat (150377) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [16, 52, 18], ⟨areaIndex (3, 7, 9), true, ((mkRat (150377) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [53, 2, 25], ⟨areaIndex (0, 4, 8), true, ((mkRat (130889) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [25, 15, 6, 3, 2, 55], ⟨areaIndex (0, 4, 6), true, ((mkRat (188691) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 33 (3, 6, 7) false, [((mkRat (-9299) 62500), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 51 (4, 6, 7) true, [((mkRat (-374997) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 42 (4, 7, 8) false, [((mkRat (-156539) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 53 (3, 4, 8) false, [((mkRat (-650377) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 54 (3, 7, 9) true, [((mkRat (-150377) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 14 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 17 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 35 (0, 6, 7) true, [((mkRat (-105619) 1000000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 3 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 56 (0, 4, 6) false, [((mkRat (-188691) 1000000), []), (-1, [3, 7]), (1, [6])]⟩],
    [⟨0, 6, false, ((mkRat (834421) 1000000))⟩,
    ⟨1, 7, false, ((mkRat (582673) 1000000))⟩,
    ⟨2, 11, false, ((mkRat (825791) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (610347) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (269817) 500000))⟩,
    ⟨4, 12, false, ((mkRat (41581) 62500))⟩,
    ⟨5, 12, true, ((mkRat (379977) 1000000))⟩,
    ⟨5, 13, true, ((mkRat (134909) 250000))⟩,
    ⟨6, 13, false, ((mkRat (410999) 500000))⟩,
    ⟨7, 6, true, ((mkRat (3921) 20000))⟩,
    ⟨8, 7, true, ((mkRat (56443) 500000))⟩,
    ⟨9, 6, true, ((mkRat (200141) 1000000))⟩,
    ⟨5, 12, true, ((mkRat (382933) 1000000))⟩,
    ⟨6, 13, false, ((mkRat (16427) 20000))⟩,
    ⟨7, 6, true, ((mkRat (40851) 200000))⟩,
    ⟨8, 7, true, ((mkRat (56859) 500000))⟩,
    ⟨5, 12, true, ((mkRat (383581) 1000000))⟩,
    ⟨6, 13, false, ((mkRat (102651) 125000))⟩,
    ⟨7, 6, true, ((mkRat (102491) 500000))⟩,
    ⟨8, 7, true, ((mkRat (1778) 15625))⟩],
    [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (102491) 500000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (383581) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (102651) 125000))]⟩⟩

def mmmm_node_rpppmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (3808614243) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-2097099371) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-1213045977) 3125000000)),
    .box (0, 4, 6) false ((mkRat (-36165915083) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-211174536261) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-12289151821) 62500000000)),
    .box (1, 2, 8) true ((mkRat (-106890358983) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-1470870691) 250000000000)),
    .box (1, 3, 8) true ((mkRat (-2172426579) 50000000000)),
    .box (1, 6, 7) true ((mkRat (9849304353) 125000000000)),
    .box (2, 4, 8) false ((mkRat (-32715957197) 500000000000)),
    .box (2, 7, 9) true ((mkRat (178608719) 31250000000)),
    .support ⟨(0, 1, 8), [], 7, ((1, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (3155608887) 3125000000))⟩,
    .plucker ⟨0, 1, 7, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [9, 7, 3], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [4, 0, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [11, 6, 2, 1, 12, 3], ⟨areaIndex (0, 6, 7), true, ((mkRat (105619) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 8 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 13 (0, 6, 7) true, [((mkRat (-105619) 1000000), []), (1, [6, 9]), (-1, [7, 8])]⟩],
    [⟨0, 12, true, ((mkRat (383723) 1000000))⟩,
    ⟨1, 13, false, ((mkRat (821177) 1000000))⟩,
    ⟨2, 6, true, ((mkRat (205047) 1000000))⟩,
    ⟨0, 12, true, ((mkRat (191877) 500000))⟩],
    [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]⟩⟩

def mmmm_node_rpppmmStage0Input : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]

def mmmm_node_rpppmmStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))

def mmmm_node_rpppmmStage0SignData1 : List SignStep := (mmmm_node_rpppmmStage0.signs.drop 0).take 8
def mmmm_node_rpppmmStage0Facts1 : List SFact := mmmm_node_rpppmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmStage0Facts0
theorem mmmm_node_rpppmmStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts0 mmmm_node_rpppmmStage0SignData1 = some mmmm_node_rpppmmStage0Facts1 := by
  decide +kernel

def mmmm_node_rpppmmStage0SignData2 : List SignStep := (mmmm_node_rpppmmStage0.signs.drop 8).take 8
def mmmm_node_rpppmmStage0Facts2 : List SFact := mmmm_node_rpppmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmStage0Facts1
theorem mmmm_node_rpppmmStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts1 mmmm_node_rpppmmStage0SignData2 = some mmmm_node_rpppmmStage0Facts2 := by
  decide +kernel

def mmmm_node_rpppmmStage0SignData3 : List SignStep := (mmmm_node_rpppmmStage0.signs.drop 16).take 8
def mmmm_node_rpppmmStage0Facts3 : List SFact := mmmm_node_rpppmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmStage0Facts2
theorem mmmm_node_rpppmmStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts2 mmmm_node_rpppmmStage0SignData3 = some mmmm_node_rpppmmStage0Facts3 := by
  decide +kernel

def mmmm_node_rpppmmStage0SignData4 : List SignStep := (mmmm_node_rpppmmStage0.signs.drop 24).take 2
def mmmm_node_rpppmmStage0Facts4 : List SFact := mmmm_node_rpppmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmStage0Facts3
theorem mmmm_node_rpppmmStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts3 mmmm_node_rpppmmStage0SignData4 = some mmmm_node_rpppmmStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rpppmmStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts0 mmmm_node_rpppmmStage0.signs = some mmmm_node_rpppmmStage0Facts4 := by
  let chunks := mmmm_node_rpppmmStage0SignData1 ++ (mmmm_node_rpppmmStage0SignData2 ++ (mmmm_node_rpppmmStage0SignData3 ++ (mmmm_node_rpppmmStage0SignData4)))
  have hSteps : chunks = mmmm_node_rpppmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts0 steps = some mmmm_node_rpppmmStage0Facts4)
    hSteps (replaySigns_compose mmmm_node_rpppmmStage0Signs1_checked (replaySigns_compose mmmm_node_rpppmmStage0Signs2_checked (replaySigns_compose mmmm_node_rpppmmStage0Signs3_checked (mmmm_node_rpppmmStage0Signs4_checked))))

theorem mmmm_node_rpppmmStage0Seeds0_checked :
    (listSlice mmmm_node_rpppmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmStage0Seeds1_checked :
    (listSlice mmmm_node_rpppmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmStage0Seeds2_checked :
    (listSlice mmmm_node_rpppmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmStage0Seeds3_checked :
    (listSlice mmmm_node_rpppmmStage0.area.seeds (24,1)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmStage0Seeds_checked : mmmm_node_rpppmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmStage0Seeds0_checked, mmmm_node_rpppmmStage0Seeds1_checked, mmmm_node_rpppmmStage0Seeds2_checked, mmmm_node_rpppmmStage0Seeds3_checked]

def mmmm_node_rpppmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (96980054881) 250000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (573) 625))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (33768915839) 40000000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨46, true, ((mkRat (171301) 1000000))⟩,
    ⟨134, true, ((mkRat (167573) 1000000))⟩,
    ⟨389, true, ((mkRat (108779) 1000000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (95737) 250000))⟩,
    ⟨348, true, ((mkRat (294779) 1000000))⟩,
    ⟨346, true, ((mkRat (5659) 50000))⟩,
    ⟨367, true, ((mkRat (9299) 62500))⟩,
    ⟨348, false, ((mkRat (13647) 25000))⟩,
    ⟨67, true, ((mkRat (105619) 1000000))⟩,
    ⟨39, false, ((mkRat (388031) 500000))⟩,
    ⟨389, true, ((mkRat (3567) 31250))⟩,
    ⟨49, true, ((mkRat (265109) 1000000))⟩,
    ⟨348, true, ((mkRat (18759) 62500))⟩,
    ⟨469, true, ((mkRat (55229) 500000))⟩,
    ⟨389, true, ((mkRat (114691) 1000000))⟩,
    ⟨478, true, ((mkRat (156539) 1000000))⟩,
    ⟨348, true, ((mkRat (300691) 1000000))⟩,
    ⟨479, true, ((mkRat (144903) 1000000))⟩,
    ⟨389, true, ((mkRat (114747) 1000000))⟩,
    ⟨348, true, ((mkRat (300747) 1000000))⟩,
    ⟨389, true, ((mkRat (114753) 1000000))⟩,
    ⟨348, true, ((mkRat (300753) 1000000))⟩,
    ⟨379, true, ((mkRat (300753) 1000000))⟩,
    ⟨679, true, ((mkRat (29909) 250000))⟩,
    ⟨467, true, ((mkRat (374997) 1000000))⟩,
    ⟨389, true, ((mkRat (57377) 500000))⟩,
    ⟨348, true, ((mkRat (150377) 500000))⟩,
    ⟨379, true, ((mkRat (150377) 500000))⟩,
    ⟨48, true, ((mkRat (130889) 250000))⟩,
    ⟨46, true, ((mkRat (188691) 1000000))⟩]
theorem mmmm_node_rpppmmStage0Records_eq : mmmm_node_rpppmmStage0Records = mmmm_node_rpppmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmStage0Area0_checked :
    mmmm_node_rpppmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts4 mmmm_node_rpppmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmStage0Area1_checked :
    mmmm_node_rpppmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts4 mmmm_node_rpppmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmStage0Area2_checked :
    mmmm_node_rpppmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts4 mmmm_node_rpppmmStage0Records (24,8) = true := by
  decide +kernel

theorem mmmm_node_rpppmmStage0Area_checked :
    mmmm_node_rpppmmStage0.area.check .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmStage0Records [(0, 12), (12, 12), (24, 8)] mmmm_node_rpppmmStage0Records_eq (by decide +kernel) mmmm_node_rpppmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmStage0Area0_checked, mmmm_node_rpppmmStage0Area1_checked, mmmm_node_rpppmmStage0Area2_checked]

theorem mmmm_node_rpppmmStage0Factors0_checked :
    (listSlice mmmm_node_rpppmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts4 mmmm_node_rpppmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmStage0Factors1_checked :
    (listSlice mmmm_node_rpppmmStage0.coordinate.factors (8,2)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts4 mmmm_node_rpppmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmStage0Factors_checked : mmmm_node_rpppmmStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts4 mmmm_node_rpppmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmStage0Factors0_checked, mmmm_node_rpppmmStage0Factors1_checked]

def mmmm_node_rpppmmStage0CutData1 : List Cut := (mmmm_node_rpppmmStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rpppmmStage0CutBox1 : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (834421) 1000000)), ((mkRat (20699) 200000), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]
theorem mmmm_node_rpppmmStage0Cut1_checked : fastRefineBox (mmmm_node_rpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0CutData1 = some mmmm_node_rpppmmStage0CutBox1 := by
  decide +kernel

def mmmm_node_rpppmmStage0CutData2 : List Cut := (mmmm_node_rpppmmStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rpppmmStage0CutBox2 : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (3921) 20000), (mkRat (834421) 1000000)), ((mkRat (20699) 200000), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (379977) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (410999) 500000))]
theorem mmmm_node_rpppmmStage0Cut2_checked : fastRefineBox (mmmm_node_rpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmStage0CutBox1 mmmm_node_rpppmmStage0CutData2 = some mmmm_node_rpppmmStage0CutBox2 := by
  decide +kernel

def mmmm_node_rpppmmStage0CutData3 : List Cut := (mmmm_node_rpppmmStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rpppmmStage0CutBox3 : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (40851) 200000), (mkRat (834421) 1000000)), ((mkRat (56443) 500000), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (382933) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (16427) 20000))]
theorem mmmm_node_rpppmmStage0Cut3_checked : fastRefineBox (mmmm_node_rpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmStage0CutBox2 mmmm_node_rpppmmStage0CutData3 = some mmmm_node_rpppmmStage0CutBox3 := by
  decide +kernel

def mmmm_node_rpppmmStage0CutData4 : List Cut := (mmmm_node_rpppmmStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rpppmmStage0CutBox4 : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (102491) 500000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (383581) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (102651) 125000))]
theorem mmmm_node_rpppmmStage0Cut4_checked : fastRefineBox (mmmm_node_rpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmStage0CutBox3 mmmm_node_rpppmmStage0CutData4 = some mmmm_node_rpppmmStage0CutBox4 := by
  decide +kernel

theorem mmmm_node_rpppmmStage0Cuts_checked :
    fastRefineBox (mmmm_node_rpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0.coordinate.updates = some mmmm_node_rpppmmStage0.coordinate.final := by
  let chunks := mmmm_node_rpppmmStage0CutData1 ++ (mmmm_node_rpppmmStage0CutData2 ++ (mmmm_node_rpppmmStage0CutData3 ++ (mmmm_node_rpppmmStage0CutData4)))
  have hUpdates : chunks = mmmm_node_rpppmmStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rpppmmStage0CutBox4 = mmmm_node_rpppmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmStage0Input updates = some mmmm_node_rpppmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rpppmmStage0Cut1_checked (fastRefineBox_compose mmmm_node_rpppmmStage0Cut2_checked (fastRefineBox_compose mmmm_node_rpppmmStage0Cut3_checked (mmmm_node_rpppmmStage0Cut4_checked)))))

theorem mmmm_node_rpppmmStage0Coordinate_checked :
    mmmm_node_rpppmmStage0.coordinate.check .mmmm mmmm_node_rpppmmStage0Input mmmm_node_rpppmmStage0Facts4 mmmm_node_rpppmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rpppmmStage0Factors_checked mmmm_node_rpppmmStage0Cuts_checked

theorem mmmm_node_rpppmmStage0_checked : mmmm_node_rpppmmStage0.check .mmmm mmmm_node_rpppmmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))) = true := by
  exact Stage.check_of_parts mmmm_node_rpppmmStage0Signs_checked mmmm_node_rpppmmStage0Area_checked (mmmm_node_rpppmmStage0Records_eq ▸ mmmm_node_rpppmmStage0Coordinate_checked)

def mmmm_node_rpppmmStage1Input : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (102491) 500000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (383581) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (102651) 125000))]

def mmmm_node_rpppmmStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))

def mmmm_node_rpppmmStage1SignData1 : List SignStep := (mmmm_node_rpppmmStage1.signs.drop 0).take 8
def mmmm_node_rpppmmStage1Facts1 : List SFact := mmmm_node_rpppmmStage1SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmStage1Facts0
theorem mmmm_node_rpppmmStage1Signs1_checked :
    replaySigns .mmmm mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1Facts0 mmmm_node_rpppmmStage1SignData1 = some mmmm_node_rpppmmStage1Facts1 := by
  decide +kernel

def mmmm_node_rpppmmStage1SignData2 : List SignStep := (mmmm_node_rpppmmStage1.signs.drop 8).take 8
def mmmm_node_rpppmmStage1Facts2 : List SFact := mmmm_node_rpppmmStage1SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmStage1Facts1
theorem mmmm_node_rpppmmStage1Signs2_checked :
    replaySigns .mmmm mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1Facts1 mmmm_node_rpppmmStage1SignData2 = some mmmm_node_rpppmmStage1Facts2 := by
  decide +kernel

def mmmm_node_rpppmmStage1SignData3 : List SignStep := (mmmm_node_rpppmmStage1.signs.drop 16).take 8
def mmmm_node_rpppmmStage1Facts3 : List SFact := mmmm_node_rpppmmStage1SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmStage1Facts2
theorem mmmm_node_rpppmmStage1Signs3_checked :
    replaySigns .mmmm mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1Facts2 mmmm_node_rpppmmStage1SignData3 = some mmmm_node_rpppmmStage1Facts3 := by
  decide +kernel

def mmmm_node_rpppmmStage1SignData4 : List SignStep := (mmmm_node_rpppmmStage1.signs.drop 24).take 2
def mmmm_node_rpppmmStage1Facts4 : List SFact := mmmm_node_rpppmmStage1SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmStage1Facts3
theorem mmmm_node_rpppmmStage1Signs4_checked :
    replaySigns .mmmm mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1Facts3 mmmm_node_rpppmmStage1SignData4 = some mmmm_node_rpppmmStage1Facts4 := by
  decide +kernel

theorem mmmm_node_rpppmmStage1Signs_checked :
    replaySigns .mmmm mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1Facts0 mmmm_node_rpppmmStage1.signs = some mmmm_node_rpppmmStage1Facts4 := by
  let chunks := mmmm_node_rpppmmStage1SignData1 ++ (mmmm_node_rpppmmStage1SignData2 ++ (mmmm_node_rpppmmStage1SignData3 ++ (mmmm_node_rpppmmStage1SignData4)))
  have hSteps : chunks = mmmm_node_rpppmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmmm mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1Facts0 steps = some mmmm_node_rpppmmStage1Facts4)
    hSteps (replaySigns_compose mmmm_node_rpppmmStage1Signs1_checked (replaySigns_compose mmmm_node_rpppmmStage1Signs2_checked (replaySigns_compose mmmm_node_rpppmmStage1Signs3_checked (mmmm_node_rpppmmStage1Signs4_checked))))

theorem mmmm_node_rpppmmStage1Seeds0_checked :
    (listSlice mmmm_node_rpppmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmStage1Seeds1_checked :
    (listSlice mmmm_node_rpppmmStage1.area.seeds (8,3)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmStage1Seeds_checked : mmmm_node_rpppmmStage1.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmStage1Seeds0_checked, mmmm_node_rpppmmStage1Seeds1_checked]

def mmmm_node_rpppmmStage1Records : Array Endpoint := #[⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨67, true, ((mkRat (105619) 1000000))⟩]
theorem mmmm_node_rpppmmStage1Records_eq : mmmm_node_rpppmmStage1Records = mmmm_node_rpppmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmStage1Area0_checked :
    mmmm_node_rpppmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1Facts4 mmmm_node_rpppmmStage1Records (0,3) = true := by
  decide +kernel

theorem mmmm_node_rpppmmStage1Area_checked :
    mmmm_node_rpppmmStage1.area.check .mmmm mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmStage1Records [(0, 3)] mmmm_node_rpppmmStage1Records_eq (by decide +kernel) mmmm_node_rpppmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmStage1Area0_checked]

theorem mmmm_node_rpppmmStage1Factors0_checked :
    (listSlice mmmm_node_rpppmmStage1.coordinate.factors (0,3)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1Facts4 mmmm_node_rpppmmStage1Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmStage1Factors_checked : mmmm_node_rpppmmStage1.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1Facts4 mmmm_node_rpppmmStage1Records) = true := by
  apply list_all_of_slices [(0, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmStage1Factors0_checked]

def mmmm_node_rpppmmStage1CutData1 : List Cut := (mmmm_node_rpppmmStage1.coordinate.updates.drop 0).take 4
def mmmm_node_rpppmmStage1CutBox1 : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205047) 1000000), (mkRat (834421) 1000000)), ((mkRat (1778) 15625), (mkRat (582673) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (610347) 1000000), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (825791) 1000000)), ((mkRat (191877) 500000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (821177) 1000000))]
theorem mmmm_node_rpppmmStage1Cut1_checked : fastRefineBox (mmmm_node_rpppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1CutData1 = some mmmm_node_rpppmmStage1CutBox1 := by
  decide +kernel

theorem mmmm_node_rpppmmStage1Cuts_checked :
    fastRefineBox (mmmm_node_rpppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1.coordinate.updates = some mmmm_node_rpppmmStage1.coordinate.final := by
  exact mmmm_node_rpppmmStage1Cut1_checked

theorem mmmm_node_rpppmmStage1Coordinate_checked :
    mmmm_node_rpppmmStage1.coordinate.check .mmmm mmmm_node_rpppmmStage1Input mmmm_node_rpppmmStage1Facts4 mmmm_node_rpppmmStage1Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rpppmmStage1Factors_checked mmmm_node_rpppmmStage1Cuts_checked

theorem mmmm_node_rpppmmStage1_checked : mmmm_node_rpppmmStage1.check .mmmm mmmm_node_rpppmmStage1Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))) = true := by
  exact Stage.check_of_parts mmmm_node_rpppmmStage1Signs_checked mmmm_node_rpppmmStage1Area_checked (mmmm_node_rpppmmStage1Records_eq ▸ mmmm_node_rpppmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
