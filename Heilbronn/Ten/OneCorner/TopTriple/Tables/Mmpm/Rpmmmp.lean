module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmmp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rpmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (9024186031) 100000000000)),
    .box (0, 3, 8) true ((mkRat (-15819592657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 6) false ((mkRat (9023686031) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-15819592657) 100000000000)),
    .box (1, 2, 8) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (572249491) 6250000000)),
    .box (1, 7, 8) false ((mkRat (3299690539) 250000000000)),
    .box (2, 4, 8) false ((mkRat (572249491) 6250000000)),
    .box (2, 7, 9) true ((mkRat (3299690539) 250000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨2, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨2, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 8⟩ ((0, 7, 8), false),
    .plucker ⟨6, 0, 1, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨8, 0, 3, 4, 9⟩ ((0, 8, 9), true),
    .plucker ⟨8, 0, 4, 6, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 1, 3, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 2, 3, 4, 9⟩ ((2, 8, 9), true),
    .capacity ⟨(0, 7, 8), [6], 9, ((0, 7, 9), true)⟩ false ((mkRat (57994315693) 100000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (5577356889) 15625000000))),
    (.cost (0, 1, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (2616218543) 6250000000))),
    (.floor (0, 4, 7) false, ((mkRat (40383) 62500))),
    (.floor (0, 4, 8) false, ((mkRat (2616218543) 6250000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (410954316123) 500000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (916791) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (916791) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 7, 8) false .box, ((mkRat (57994315693) 100000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (993076262319) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 7, 8) false .box, ((mkRat (314549183877) 500000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (272145920151) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449281) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (28651098651) 50000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (28651098651) 50000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [50, 36, 15], ⟨areaIndex (0, 3, 8), false, ((mkRat (269683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 8⟩), [2, 13, 3, 12, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (101981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 8⟩), [10, 13, 11, 12, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (170739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [18, 24, 19, 23, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (221103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 66, 9, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (131901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [29, 66, 33, 18, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (7449) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 9⟩), [29, 67, 37, 18, 56], ⟨areaIndex (2, 3, 9), true, ((mkRat (100279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [34, 23, 37, 66, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (78169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [36, 70, 38, 23, 61], ⟨areaIndex (1, 3, 8), true, ((mkRat (138007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [33, 38, 34, 36, 61], ⟨areaIndex (3, 4, 8), true, ((mkRat (7983) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [68, 24, 33, 19, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (48031) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [33, 40, 72, 39, 62], ⟨areaIndex (3, 4, 9), true, ((mkRat (33341) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [33, 27, 37, 24, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (3147) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [36, 17, 38, 15, 63], ⟨areaIndex (7, 8, 9), true, ((mkRat (24053) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 36, 65, 72, 12, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (80537) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [19, 12, 31, 2, 20, 10, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (26011) 200000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [68, 12, 31, 8, 28, 10, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (160123) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 9), [75, 22, 37, 78, 74, 25, 60], ⟨areaIndex (1, 6, 9), true, ((mkRat (102623) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [72, 27, 40, 23, 38, 24, 57], ⟨areaIndex (3, 4, 9), true, ((mkRat (16903) 125000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [33, 20, 24, 28, 23, 31, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (104123) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [2, 81, 27, 7, 16, 73, 60], ⟨areaIndex (0, 1, 9), true, ((mkRat (12291) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 72, 15, 79, 13, 33, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (61177) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [19, 37, 24, 69, 21, 81, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (100723) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 75, 68, 16, 5, 37, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (147021) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [73, 76, 24, 38, 23, 40, 60], ⟨areaIndex (1, 8, 9), true, ((mkRat (23853) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [27, 83, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (5979) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [82, 6, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (197123) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [33, 7, 50], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [33, 7, 51], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [72, 7, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (43229) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 84], ⟨areaIndex (0, 7, 8), true, ((mkRat (154177) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [31, 20, 78], ⟨areaIndex (1, 2, 4), true, ((mkRat (63211) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [32, 20, 80], ⟨areaIndex (1, 2, 9), true, ((mkRat (288623) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [27, 80, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (288623) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [27, 87, 76], ⟨areaIndex (1, 7, 8), true, ((mkRat (308477) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [36, 35, 84], ⟨areaIndex (3, 6, 7), true, ((mkRat (154177) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 38, 76], ⟨areaIndex (3, 7, 9), true, ((mkRat (70553) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [45, 26, 13, 64, 4, 18, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (57023) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [47, 31, 65, 6, 92, 30, 72], ⟨areaIndex (3, 6, 8), true, ((mkRat (54507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [49, 79, 65, 77, 17, 38, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (30773) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 1, true⟩, [50, 98, 12, 77, 0, 88], ⟨areaIndex (0, 1, 6), true, ((mkRat (27329) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [50, 98, 12, 77, 7, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (112959) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [50, 36, 93, 92, 50], ⟨areaIndex (0, 3, 8), false, ((mkRat (127503) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [50, 36, 93, 92, 90, 33], ⟨areaIndex (4, 7, 8), true, ((mkRat (61877) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [50, 36, 93, 92, 16, 99], ⟨areaIndex (7, 8, 9), true, ((mkRat (52487) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 3, true⟩, [54, 86, 27, 95, 42, 4, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (820649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [56, 36, 97, 71, 42, 44], ⟨areaIndex (0, 1, 8), false, ((mkRat (164381) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 99, 27, 85, 24, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (25259) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [60, 106, 36, 72, 4, 5, 89], ⟨areaIndex (0, 2, 8), true, ((mkRat (44249) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [60, 106, 36, 72, 50, 90], ⟨areaIndex (0, 7, 8), false, ((mkRat (578043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [60, 110, 99, 81, 18, 94, 21], ⟨areaIndex (1, 2, 9), true, ((mkRat (72291) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [60, 110, 99, 81, 22, 78, 96], ⟨areaIndex (1, 6, 9), true, ((mkRat (69357) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [60, 110, 99, 81, 100, 31, 82], ⟨areaIndex (2, 6, 9), true, ((mkRat (57467) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [60, 110, 99, 81, 60], ⟨areaIndex (3, 7, 9), false, ((mkRat (285577) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [116, 107, 38, 36, 18, 21, 113], ⟨areaIndex (1, 2, 8), true, ((mkRat (359999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [116, 107, 38, 36, 23, 85], ⟨areaIndex (1, 3, 8), true, ((mkRat (145803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [116, 107, 38, 36, 22, 96, 114], ⟨areaIndex (1, 6, 8), true, ((mkRat (16537) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [116, 107, 38, 36, 100, 82, 115], ⟨areaIndex (2, 6, 8), true, ((mkRat (129529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [116, 107, 38, 36, 33, 81], ⟨areaIndex (3, 4, 8), true, ((mkRat (135021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [62, 107, 40, 110, 94, 21, 117], ⟨areaIndex (1, 2, 9), true, ((mkRat (192571) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [62, 107, 40, 110, 73, 23, 118], ⟨areaIndex (1, 3, 9), true, ((mkRat (126029) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [62, 107, 40, 110, 78, 96, 119], ⟨areaIndex (1, 6, 9), true, ((mkRat (31237) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [62, 107, 40, 110, 31, 82, 120], ⟨areaIndex (2, 6, 9), true, ((mkRat (1846) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [62, 107, 40, 110, 33, 121], ⟨areaIndex (3, 4, 9), true, ((mkRat (136441) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [119, 103, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (83653) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [31, 6, 104], ⟨areaIndex (0, 2, 4), true, ((mkRat (205959) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [125, 6, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (19009) 62500))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [13, 14, 102], ⟨areaIndex (0, 8, 9), true, ((mkRat (77273) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [100, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (150023) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 124, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (68437) 200000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [36, 38, 107], ⟨areaIndex (3, 7, 9), true, ((mkRat (145487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 8⟩), [88, 13, 127, 12, 112], ⟨areaIndex (0, 1, 6), true, ((mkRat (115399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [131, 24, 94, 23, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (24897) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [121, 91, 36, 7, 60], ⟨areaIndex (0, 3, 8), true, ((mkRat (231423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [126, 136, 38, 7, 108], ⟨areaIndex (3, 4, 8), true, ((mkRat (18241) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [29, 135, 33, 131, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (257507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [126, 90, 110, 7, 60], ⟨areaIndex (0, 4, 9), true, ((mkRat (48429) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [137, 139, 40, 7, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (143663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [138, 24, 33, 94, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (54151) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [33, 27, 133, 24, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (101943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [36, 130, 38, 93, 105], ⟨areaIndex (7, 8, 9), true, ((mkRat (11259) 100000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 36, 104, 137, 12, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (21623) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [94, 12, 31, 88, 20, 90, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (145011) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [138, 12, 31, 91, 100, 90, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (38233) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [49, 54, 90, 131, 91, 94, 33], ⟨areaIndex (0, 1, 2), false, ((mkRat (153489) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [33, 6, 90, 100, 91, 31, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (218097) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [88, 140, 27, 7, 16, 141, 60], ⟨areaIndex (0, 1, 9), true, ((mkRat (41697) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 137, 93, 146, 13, 33, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (34621) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 142, 138, 16, 128, 133, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (154879) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [27, 149, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (78897) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [148, 6, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (404097) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [137, 7, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (46869) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [140, 7, 108], ⟨areaIndex (0, 4, 9), true, ((mkRat (271187) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 150], ⟨areaIndex (0, 7, 8), true, ((mkRat (81121) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [31, 20, 145], ⟨areaIndex (1, 2, 4), true, ((mkRat (331011) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [60, 137, 36], ⟨areaIndex (4, 7, 8), false, ((mkRat (284243) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [36, 101, 150], ⟨areaIndex (3, 6, 7), true, ((mkRat (170249) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 38, 143], ⟨areaIndex (3, 7, 9), true, ((mkRat (29859) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 2, true⟩, [44, 27, 16, 149, 147, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (404321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [109, 119, 13, 134, 4, 131, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (116427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [161, 125, 14, 6, 154, 30, 38], ⟨areaIndex (3, 6, 8), true, ((mkRat (2273) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [49, 146, 104, 144, 130, 38, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (67369) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [50, 159, 12, 144, 7, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (58867) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [50, 36, 156, 154, 50], ⟨areaIndex (0, 3, 8), false, ((mkRat (246941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [50, 36, 156, 154, 90, 33], ⟨areaIndex (4, 7, 8), true, ((mkRat (80417) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [50, 36, 156, 154, 16, 160], ⟨areaIndex (7, 8, 9), true, ((mkRat (579) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [112, 150, 13, 12, 153, 111], ⟨areaIndex (0, 2, 6), true, ((mkRat (9349) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 3, true⟩, [54, 151, 27, 122, 42, 4, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (410061) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [54, 151, 27, 122, 56, 58], ⟨areaIndex (3, 7, 9), false, ((mkRat (516899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 2, true⟩, [56, 160, 27, 123, 147, 46, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (793879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 160, 27, 123, 24, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (102731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [60, 167, 36, 137, 50, 90], ⟨areaIndex (0, 7, 8), false, ((mkRat (223) 400))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [60, 173, 160, 140, 22, 145, 132], ⟨areaIndex (1, 6, 9), true, ((mkRat (156571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [60, 173, 160, 140, 162, 31, 148], ⟨areaIndex (2, 6, 9), true, ((mkRat (118239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [171, 168, 38, 36, 4, 153, 129], ⟨areaIndex (0, 2, 8), true, ((mkRat (186961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [171, 168, 38, 36, 131, 21, 122], ⟨areaIndex (1, 2, 8), true, ((mkRat (96559) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [171, 168, 38, 36, 23, 123], ⟨areaIndex (1, 3, 8), true, ((mkRat (170213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [171, 168, 38, 36, 22, 132, 175], ⟨areaIndex (1, 6, 8), true, ((mkRat (14927) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [171, 168, 38, 36, 162, 148, 176], ⟨areaIndex (2, 6, 8), true, ((mkRat (27009) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [171, 168, 38, 36, 33, 140], ⟨areaIndex (3, 4, 8), true, ((mkRat (150711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [158, 168, 40, 173, 157, 21, 178], ⟨areaIndex (1, 2, 9), true, ((mkRat (100093) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [158, 168, 40, 173, 141, 23, 179], ⟨areaIndex (1, 3, 9), true, ((mkRat (13819) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [158, 168, 40, 173, 145, 132, 180], ⟨areaIndex (1, 6, 9), true, ((mkRat (44509) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [158, 168, 40, 173, 31, 148, 181], ⟨areaIndex (2, 6, 9), true, ((mkRat (60531) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [31, 169, 165], ⟨areaIndex (0, 2, 4), true, ((mkRat (210979) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [148, 169, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (404587) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [174, 12, 13], ⟨areaIndex (6, 7, 8), false, ((mkRat (743) 2000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [13, 14, 164], ⟨areaIndex (0, 8, 9), true, ((mkRat (160369) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [162, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (302427) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 185, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (91009) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [60, 182, 36], ⟨areaIndex (4, 7, 8), false, ((mkRat (563703) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [36, 38, 168], ⟨areaIndex (3, 7, 9), true, ((mkRat (1509) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [188, 13, 177, 12, 174], ⟨areaIndex (0, 2, 6), true, ((mkRat (98679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [182, 91, 36, 7, 60], ⟨areaIndex (0, 3, 8), true, ((mkRat (30703) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [29, 141, 33, 191, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (327) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [36, 184, 38, 23, 171], ⟨areaIndex (1, 3, 8), true, ((mkRat (174589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [182, 155, 40, 7, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (150101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [197, 24, 33, 157, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (282729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 8⟩), [192, 13, 180, 12, 189], ⟨areaIndex (0, 1, 6), true, ((mkRat (128499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [33, 27, 194, 24, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (12883) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [36, 190, 38, 156, 166], ⟨areaIndex (7, 8, 9), true, ((mkRat (121497) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 36, 165, 182, 12, 193], ⟨areaIndex (0, 3, 6), true, ((mkRat (5569) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [157, 12, 31, 152, 20, 90, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (9233) 62500))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [197, 12, 31, 91, 162, 90, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (96739) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [49, 54, 90, 191, 91, 157, 33], ⟨areaIndex (0, 1, 2), false, ((mkRat (187297) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [33, 195, 90, 162, 91, 31, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (223837) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [152, 199, 27, 7, 16, 200, 60], ⟨areaIndex (0, 1, 9), true, ((mkRat (107557) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 182, 156, 206, 13, 33, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (17851) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 202, 197, 16, 187, 194, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (162937) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [200, 203, 24, 38, 23, 40, 60], ⟨areaIndex (1, 8, 9), true, ((mkRat (16649) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [200, 49, 43], ⟨areaIndex (0, 1, 3), false, ((mkRat (457847) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [27, 209, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (200557) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [208, 195, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (103879) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [186, 195, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (312741) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [199, 7, 170], ⟨areaIndex (0, 4, 9), true, ((mkRat (34769) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 210], ⟨areaIndex (0, 7, 8), true, ((mkRat (41101) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [31, 20, 205], ⟨areaIndex (1, 2, 4), true, ((mkRat (10429) 31250))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [27, 212, 203], ⟨areaIndex (1, 7, 8), true, ((mkRat (347689) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [36, 163, 210], ⟨areaIndex (3, 6, 7), true, ((mkRat (174729) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 38, 203], ⟨areaIndex (3, 7, 9), true, ((mkRat (307497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [109, 180, 13, 201, 4, 191, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (116697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [172, 186, 14, 195, 196, 30, 38], ⟨areaIndex (3, 6, 8), true, ((mkRat (58137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [49, 206, 165, 204, 190, 38, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (1719) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [50, 221, 12, 204, 7, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (239657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [50, 36, 218, 196, 50], ⟨areaIndex (0, 3, 8), false, ((mkRat (244779) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [50, 36, 218, 196, 90, 33], ⟨areaIndex (4, 7, 8), true, ((mkRat (2031) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [174, 210, 13, 12, 215, 177], ⟨areaIndex (0, 2, 6), true, ((mkRat (50251) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 3, true⟩, [54, 211, 27, 183, 213, 4, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (819487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [54, 211, 27, 183, 56, 58], ⟨areaIndex (3, 7, 9), false, ((mkRat (251559) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [56, 36, 220, 198, 213, 44], ⟨areaIndex (0, 1, 8), false, ((mkRat (20537) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 2, true⟩, [56, 222, 27, 184, 207, 46, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (786151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 222, 27, 184, 24, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (103653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [60, 228, 36, 182, 50, 90], ⟨areaIndex (0, 7, 8), false, ((mkRat (552101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [231, 203, 38, 36, 4, 215, 216], ⟨areaIndex (0, 2, 8), true, ((mkRat (96617) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [231, 203, 38, 36, 191, 21, 183], ⟨areaIndex (1, 2, 8), true, ((mkRat (392913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [231, 203, 38, 36, 23, 184], ⟨areaIndex (1, 3, 8), true, ((mkRat (44843) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [231, 203, 38, 36, 22, 192, 185], ⟨areaIndex (1, 6, 8), true, ((mkRat (79409) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [231, 203, 38, 36, 223, 208, 186], ⟨areaIndex (2, 6, 8), true, ((mkRat (34327) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [231, 203, 38, 36, 33, 199], ⟨areaIndex (3, 4, 8), true, ((mkRat (156029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [193, 203, 40, 234, 219, 21, 237], ⟨areaIndex (1, 2, 9), true, ((mkRat (25253) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [193, 203, 40, 234, 200, 23, 238], ⟨areaIndex (1, 3, 9), true, ((mkRat (35819) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [193, 203, 40, 234, 205, 192, 239], ⟨areaIndex (1, 6, 9), true, ((mkRat (185453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [193, 203, 40, 234, 31, 208, 240], ⟨areaIndex (2, 6, 9), true, ((mkRat (30683) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [31, 229, 226], ⟨areaIndex (0, 2, 4), true, ((mkRat (433159) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [208, 229, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (417339) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [235, 12, 13], ⟨areaIndex (6, 7, 8), false, ((mkRat (366101) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [13, 14, 225], ⟨areaIndex (0, 8, 9), true, ((mkRat (1011) 3125))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [223, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (302697) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 244, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (371453) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [60, 241, 36], ⟨areaIndex (4, 7, 8), false, ((mkRat (111677) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [247, 13, 236, 12, 235], ⟨areaIndex (0, 2, 6), true, ((mkRat (102849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [241, 91, 36, 7, 60], ⟨areaIndex (0, 3, 8), true, ((mkRat (125219) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [29, 200, 33, 250, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (32881) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [36, 243, 38, 23, 231], ⟨areaIndex (1, 3, 8), true, ((mkRat (45313) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [241, 217, 40, 7, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (153043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [255, 24, 33, 219, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (142489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 8⟩), [251, 13, 239, 12, 248], ⟨areaIndex (0, 1, 6), true, ((mkRat (134703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [36, 249, 38, 218, 227], ⟨areaIndex (7, 8, 9), true, ((mkRat (1549) 12500))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 36, 226, 241, 12, 252], ⟨areaIndex (0, 3, 6), true, ((mkRat (181489) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [219, 12, 31, 214, 20, 90, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (37169) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [255, 12, 31, 91, 223, 90, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (193841) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [49, 54, 90, 250, 91, 219, 33], ⟨areaIndex (0, 1, 2), false, ((mkRat (746043) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [33, 253, 90, 223, 91, 31, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (2837) 12500))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [214, 257, 27, 7, 16, 258, 60], ⟨areaIndex (0, 1, 9), true, ((mkRat (218067) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 241, 218, 263, 13, 33, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (144273) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 234, 255, 16, 246, 222, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (169037) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [258, 260, 24, 38, 23, 40, 60], ⟨areaIndex (1, 8, 9), true, ((mkRat (67193) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [258, 49, 43], ⟨areaIndex (0, 1, 3), false, ((mkRat (182689) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [27, 266, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (404067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [265, 253, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (422809) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [245, 253, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (318581) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [257, 7, 230], ⟨areaIndex (0, 4, 9), true, ((mkRat (281729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 267], ⟨areaIndex (0, 7, 8), true, ((mkRat (330273) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [31, 20, 262], ⟨areaIndex (1, 2, 4), true, ((mkRat (83669) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [27, 269, 260], ⟨areaIndex (1, 7, 8), true, ((mkRat (175653) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [36, 224, 267], ⟨areaIndex (3, 6, 7), true, ((mkRat (353547) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 38, 260], ⟨areaIndex (3, 7, 9), true, ((mkRat (1937) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [232, 239, 13, 259, 4, 250, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (116739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [233, 245, 14, 253, 254, 30, 38], ⟨areaIndex (3, 6, 8), true, ((mkRat (58789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [49, 263, 226, 261, 249, 38, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (34537) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [50, 278, 12, 261, 7, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (15143) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [50, 36, 275, 254, 50], ⟨areaIndex (0, 3, 8), false, ((mkRat (488093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [50, 36, 275, 254, 90, 33], ⟨areaIndex (4, 7, 8), true, ((mkRat (81519) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [235, 267, 13, 12, 272, 236], ⟨areaIndex (0, 2, 6), true, ((mkRat (10377) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [54, 268, 27, 242, 56, 58], ⟨areaIndex (3, 7, 9), false, ((mkRat (31237) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [56, 36, 277, 256, 270, 44], ⟨areaIndex (0, 1, 8), false, ((mkRat (820597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 2, true⟩, [56, 279, 27, 243, 264, 46, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (392307) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [56, 279, 27, 243, 270, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (409121) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 279, 27, 243, 24, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (3247) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [60, 285, 36, 241, 50, 90], ⟨areaIndex (0, 7, 8), false, ((mkRat (546099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [287, 260, 38, 36, 4, 272, 273], ⟨areaIndex (0, 2, 8), true, ((mkRat (39269) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [287, 260, 38, 36, 250, 21, 242], ⟨areaIndex (1, 2, 8), true, ((mkRat (6162) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [287, 260, 38, 36, 23, 243], ⟨areaIndex (1, 3, 8), true, ((mkRat (91229) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [287, 260, 38, 36, 22, 251, 244], ⟨areaIndex (1, 6, 8), true, ((mkRat (162017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [287, 260, 38, 36, 280, 265, 245], ⟨areaIndex (2, 6, 8), true, ((mkRat (138363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [287, 260, 38, 36, 33, 257], ⟨areaIndex (3, 4, 8), true, ((mkRat (31523) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [252, 260, 40, 291, 276, 21, 294], ⟨areaIndex (1, 2, 9), true, ((mkRat (405629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [252, 260, 40, 291, 258, 23, 295], ⟨areaIndex (1, 3, 9), true, ((mkRat (36301) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [252, 260, 40, 291, 262, 251, 296], ⟨areaIndex (1, 6, 9), true, ((mkRat (94131) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [252, 260, 40, 291, 31, 265, 297], ⟨areaIndex (2, 6, 9), true, ((mkRat (15469) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [31, 286, 283], ⟨areaIndex (0, 2, 4), true, ((mkRat (219529) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [265, 286, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (42373) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [292, 12, 13], ⟨areaIndex (6, 7, 8), false, ((mkRat (360099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [13, 14, 282], ⟨areaIndex (0, 8, 9), true, ((mkRat (81037) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [280, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (302739) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 301, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (187131) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [60, 298, 36], ⟨areaIndex (4, 7, 8), false, ((mkRat (556799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [304, 13, 293, 12, 292], ⟨areaIndex (0, 2, 6), true, ((mkRat (52799) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [298, 91, 36, 7, 60], ⟨areaIndex (0, 3, 8), true, ((mkRat (251873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [29, 258, 33, 307, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (263313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [36, 300, 38, 23, 287], ⟨areaIndex (1, 3, 8), true, ((mkRat (22897) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [298, 274, 40, 7, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (38553) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [312, 24, 33, 276, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (285737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 8⟩), [308, 13, 296, 12, 305], ⟨areaIndex (0, 1, 6), true, ((mkRat (277) 2000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [36, 306, 38, 275, 284], ⟨areaIndex (7, 8, 9), true, ((mkRat (124691) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 36, 283, 298, 12, 309], ⟨areaIndex (0, 3, 6), true, ((mkRat (18271) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [276, 12, 31, 271, 20, 90, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (9317) 62500))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [312, 12, 31, 91, 280, 90, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (193901) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [49, 54, 90, 307, 91, 276, 33], ⟨areaIndex (0, 1, 2), false, ((mkRat (149) 200))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [33, 310, 90, 280, 91, 31, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (228919) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [271, 314, 27, 7, 16, 315, 60], ⟨areaIndex (0, 1, 9), true, ((mkRat (219299) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 298, 275, 320, 13, 33, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (144729) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 291, 312, 16, 303, 279, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (171993) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [315, 317, 24, 38, 23, 40, 60], ⟨areaIndex (1, 8, 9), true, ((mkRat (5391) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [315, 49, 43], ⟨areaIndex (0, 1, 3), false, ((mkRat (456343) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [27, 323, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (405299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [31, 310, 283], ⟨areaIndex (0, 2, 4), true, ((mkRat (220443) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [322, 310, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (427517) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [314, 7, 290], ⟨areaIndex (0, 4, 9), true, ((mkRat (284143) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 324], ⟨areaIndex (0, 7, 8), true, ((mkRat (330729) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [31, 20, 319], ⟨areaIndex (1, 2, 4), true, ((mkRat (10471) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [322, 20, 308], ⟨areaIndex (1, 2, 7), true, ((mkRat (696181) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [27, 326, 317], ⟨areaIndex (1, 7, 8), true, ((mkRat (176233) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [36, 281, 324], ⟨areaIndex (3, 6, 7), true, ((mkRat (355307) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 38, 317], ⟨areaIndex (3, 7, 9), true, ((mkRat (310691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [288, 296, 13, 316, 4, 307, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (11677) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [289, 302, 14, 310, 311, 30, 38], ⟨areaIndex (3, 6, 8), true, ((mkRat (118057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [49, 320, 283, 318, 306, 38, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (27657) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [50, 336, 12, 318, 7, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (60817) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [50, 36, 332, 311, 50], ⟨areaIndex (0, 3, 8), false, ((mkRat (487637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [50, 36, 332, 311, 90, 33], ⟨areaIndex (4, 7, 8), true, ((mkRat (326423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [292, 324, 13, 12, 330, 293], ⟨areaIndex (0, 2, 6), true, ((mkRat (53121) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [54, 325, 27, 299, 56, 58], ⟨areaIndex (3, 7, 9), false, ((mkRat (249181) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [56, 36, 335, 313, 327, 44], ⟨areaIndex (0, 1, 8), false, ((mkRat (164059) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 2, true⟩, [56, 337, 27, 300, 321, 46, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (784107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [56, 337, 27, 300, 327, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (408899) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 337, 27, 300, 24, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (6499) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [60, 343, 36, 298, 4, 329, 330], ⟨areaIndex (0, 2, 8), true, ((mkRat (198371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [60, 343, 36, 298, 50, 90], ⟨areaIndex (0, 7, 8), false, ((mkRat (544309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [345, 317, 38, 36, 307, 334, 299], ⟨areaIndex (1, 2, 8), true, ((mkRat (2471) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [345, 317, 38, 36, 23, 300], ⟨areaIndex (1, 3, 8), true, ((mkRat (183701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [345, 317, 38, 36, 22, 308, 301], ⟨areaIndex (1, 6, 8), true, ((mkRat (163263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [345, 317, 38, 36, 338, 322, 302], ⟨areaIndex (2, 6, 8), true, ((mkRat (139001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [345, 317, 38, 36, 33, 314], ⟨areaIndex (3, 4, 8), true, ((mkRat (31657) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [309, 317, 40, 349, 333, 334, 352], ⟨areaIndex (1, 2, 9), true, ((mkRat (81329) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [309, 317, 40, 349, 315, 23, 353], ⟨areaIndex (1, 3, 9), true, ((mkRat (36473) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [309, 317, 40, 349, 319, 308, 354], ⟨areaIndex (1, 6, 9), true, ((mkRat (94667) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [309, 317, 40, 349, 31, 322, 355], ⟨areaIndex (2, 6, 9), true, ((mkRat (31073) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [31, 344, 341], ⟨areaIndex (0, 2, 4), true, ((mkRat (44251) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [322, 344, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (428161) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [351, 12, 13], ⟨areaIndex (6, 7, 8), false, ((mkRat (358309) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [13, 14, 340], ⟨areaIndex (0, 8, 9), true, ((mkRat (64857) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [338, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (30277) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [337, 358, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (27819) 40000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 359, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (187667) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [60, 356, 36], ⟨areaIndex (4, 7, 8), false, ((mkRat (556129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [362, 13, 350, 12, 351], ⟨areaIndex (0, 2, 6), true, ((mkRat (13381) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [356, 91, 36, 7, 60], ⟨areaIndex (0, 3, 8), true, ((mkRat (789) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [29, 315, 33, 365, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (32927) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [36, 358, 38, 366, 345], ⟨areaIndex (1, 3, 8), true, ((mkRat (184233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [356, 331, 40, 7, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (38719) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [371, 24, 33, 333, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (143027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 8⟩), [367, 13, 354, 12, 363], ⟨areaIndex (0, 1, 6), true, ((mkRat (69897) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [36, 364, 38, 332, 342], ⟨areaIndex (7, 8, 9), true, ((mkRat (124921) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 36, 341, 356, 12, 368], ⟨areaIndex (0, 3, 6), true, ((mkRat (91603) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [333, 12, 31, 328, 20, 90, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (149237) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [371, 12, 31, 91, 338, 90, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (12121) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [49, 54, 90, 365, 91, 333, 33], ⟨areaIndex (0, 1, 2), false, ((mkRat (744551) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [33, 369, 90, 338, 91, 31, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (229959) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [328, 373, 27, 7, 16, 374, 60], ⟨areaIndex (0, 1, 9), true, ((mkRat (3436) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 356, 332, 379, 13, 33, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (144893) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 349, 371, 16, 361, 337, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (43359) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [374, 376, 24, 38, 366, 40, 60], ⟨areaIndex (1, 8, 9), true, ((mkRat (33769) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [374, 49, 43], ⟨areaIndex (0, 1, 3), false, ((mkRat (912369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [27, 382, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (25369) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [31, 369, 341], ⟨areaIndex (0, 2, 4), true, ((mkRat (110829) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [381, 369, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (430007) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [373, 7, 348], ⟨areaIndex (0, 4, 9), true, ((mkRat (285251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 383], ⟨areaIndex (0, 7, 8), true, ((mkRat (330893) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [31, 20, 378], ⟨areaIndex (1, 2, 4), true, ((mkRat (335237) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [381, 20, 367], ⟨areaIndex (1, 2, 7), true, ((mkRat (698293) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [27, 385, 376], ⟨areaIndex (1, 7, 8), true, ((mkRat (352997) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [36, 339, 383], ⟨areaIndex (3, 6, 7), true, ((mkRat (7119) 20000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 38, 376], ⟨areaIndex (3, 7, 9), true, ((mkRat (310921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [346, 354, 13, 375, 4, 365, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (58391) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [347, 360, 14, 369, 370, 30, 38], ⟨areaIndex (3, 6, 8), true, ((mkRat (118279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [49, 379, 341, 377, 364, 38, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (1729) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [50, 395, 12, 377, 7, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (48733) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [50, 36, 391, 370, 50], ⟨areaIndex (0, 3, 8), false, ((mkRat (487473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [50, 36, 391, 370, 90, 33], ⟨areaIndex (4, 7, 8), true, ((mkRat (81637) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [351, 383, 13, 12, 389, 350], ⟨areaIndex (0, 2, 6), true, ((mkRat (107363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [54, 384, 27, 357, 56, 58], ⟨areaIndex (3, 7, 9), false, ((mkRat (248721) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [56, 36, 394, 372, 386, 44], ⟨areaIndex (0, 1, 8), false, ((mkRat (102521) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 2, true⟩, [56, 396, 27, 358, 380, 46, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (195977) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [56, 396, 27, 358, 386, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (163523) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 396, 27, 358, 24, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (13001) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [60, 402, 36, 356, 4, 388, 389], ⟨areaIndex (0, 2, 8), true, ((mkRat (199417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [60, 402, 36, 356, 50, 90], ⟨areaIndex (0, 7, 8), false, ((mkRat (8493) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [404, 376, 38, 36, 365, 393, 357], ⟨areaIndex (1, 2, 8), true, ((mkRat (79227) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [404, 376, 38, 36, 366, 358], ⟨areaIndex (1, 3, 8), true, ((mkRat (92287) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [404, 376, 38, 36, 22, 367, 359], ⟨areaIndex (1, 6, 8), true, ((mkRat (81897) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [404, 376, 38, 36, 397, 381, 360], ⟨areaIndex (2, 6, 8), true, ((mkRat (27869) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [404, 376, 38, 36, 33, 373], ⟨areaIndex (3, 4, 8), true, ((mkRat (79351) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [368, 376, 40, 408, 392, 393, 411], ⟨areaIndex (1, 2, 9), true, ((mkRat (407339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [368, 376, 40, 408, 374, 366, 412], ⟨areaIndex (1, 3, 9), true, ((mkRat (58561) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [368, 376, 40, 408, 378, 367, 413], ⟨areaIndex (1, 6, 9), true, ((mkRat (189769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [368, 376, 40, 408, 31, 381, 414], ⟨areaIndex (2, 6, 9), true, ((mkRat (12457) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [31, 403, 400], ⟨areaIndex (0, 2, 4), true, ((mkRat (111007) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [381, 403, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (215161) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [410, 12, 13], ⟨areaIndex (6, 7, 8), false, ((mkRat (22347) 62500))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [13, 14, 399], ⟨areaIndex (0, 8, 9), true, ((mkRat (2027) 6250))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [397, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (151391) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [396, 417, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (348363) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 418, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (375769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [60, 415, 36], ⟨areaIndex (4, 7, 8), false, ((mkRat (8683) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [421, 13, 409, 12, 410], ⟨areaIndex (0, 2, 6), true, ((mkRat (53873) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [415, 91, 36, 7, 60], ⟨areaIndex (0, 3, 8), true, ((mkRat (252857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [29, 374, 33, 424, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (131729) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [36, 417, 38, 425, 404], ⟨areaIndex (1, 3, 8), true, ((mkRat (184999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [415, 390, 40, 7, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (77609) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [430, 24, 33, 392, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (143093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 8⟩), [426, 13, 413, 12, 422], ⟨areaIndex (0, 1, 6), true, ((mkRat (140341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [36, 423, 38, 391, 401], ⟨areaIndex (7, 8, 9), true, ((mkRat (125001) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 36, 400, 415, 12, 427], ⟨areaIndex (0, 3, 6), true, ((mkRat (4587) 25000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [392, 12, 31, 387, 20, 90, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (29863) 200000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [430, 12, 31, 91, 397, 90, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (3879) 20000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [49, 54, 90, 424, 91, 392, 33], ⟨areaIndex (0, 1, 2), false, ((mkRat (186091) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [33, 428, 90, 397, 91, 31, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (230457) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [387, 432, 27, 7, 16, 433, 60], ⟨areaIndex (0, 1, 9), true, ((mkRat (13763) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 415, 391, 438, 13, 33, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (144969) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 408, 430, 16, 420, 396, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (87011) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [433, 435, 24, 38, 425, 40, 60], ⟨areaIndex (1, 8, 9), true, ((mkRat (135269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [433, 49, 43], ⟨areaIndex (0, 1, 3), false, ((mkRat (912237) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [27, 441, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (6347) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [31, 428, 400], ⟨areaIndex (0, 2, 4), true, ((mkRat (444411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [440, 428, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (431203) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [432, 7, 407], ⟨areaIndex (0, 4, 9), true, ((mkRat (17861) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 442], ⟨areaIndex (0, 7, 8), true, ((mkRat (330969) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [31, 20, 437], ⟨areaIndex (1, 2, 4), true, ((mkRat (67063) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [440, 20, 426], ⟨areaIndex (1, 2, 7), true, ((mkRat (349613) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [27, 444, 435], ⟨areaIndex (1, 7, 8), true, ((mkRat (35327) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [36, 398, 442], ⟨areaIndex (3, 6, 7), true, ((mkRat (44531) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 38, 435], ⟨areaIndex (3, 7, 9), true, ((mkRat (311001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [405, 413, 13, 434, 4, 424, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (116787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [406, 419, 14, 428, 429, 30, 38], ⟨areaIndex (3, 6, 8), true, ((mkRat (59201) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [49, 438, 400, 436, 423, 38, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (13833) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [50, 454, 12, 436, 7, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (48777) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [50, 36, 450, 429, 50], ⟨areaIndex (0, 3, 8), false, ((mkRat (487397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [50, 36, 450, 429, 90, 33], ⟨areaIndex (4, 7, 8), true, ((mkRat (163303) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [410, 442, 13, 12, 448, 409], ⟨areaIndex (0, 2, 6), true, ((mkRat (107897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [54, 443, 27, 416, 56, 58], ⟨areaIndex (3, 7, 9), false, ((mkRat (248407) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [56, 36, 453, 431, 445, 44], ⟨areaIndex (0, 1, 8), false, ((mkRat (410057) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 2, true⟩, [56, 455, 27, 417, 439, 46, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (195957) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [56, 455, 27, 417, 445, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (408769) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 455, 27, 417, 24, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (6501) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [60, 461, 36, 415, 4, 447, 448], ⟨areaIndex (0, 2, 8), true, ((mkRat (12497) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [60, 461, 36, 415, 50, 90], ⟨areaIndex (0, 7, 8), false, ((mkRat (271541) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [463, 435, 38, 36, 424, 452, 416], ⟨areaIndex (1, 2, 8), true, ((mkRat (79313) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [463, 435, 38, 36, 425, 417], ⟨areaIndex (1, 3, 8), true, ((mkRat (185233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [463, 435, 38, 36, 22, 426, 418], ⟨areaIndex (1, 6, 8), true, ((mkRat (82023) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [463, 435, 38, 36, 456, 440, 419], ⟨areaIndex (2, 6, 8), true, ((mkRat (69761) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [463, 435, 38, 36, 33, 432], ⟨areaIndex (3, 4, 8), true, ((mkRat (158967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [427, 435, 40, 467, 451, 452, 470], ⟨areaIndex (1, 2, 9), true, ((mkRat (407681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [427, 435, 40, 467, 433, 425, 471], ⟨areaIndex (1, 3, 9), true, ((mkRat (293541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [427, 435, 40, 467, 437, 426, 472], ⟨areaIndex (1, 6, 9), true, ((mkRat (18997) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [427, 435, 40, 467, 31, 440, 473], ⟨areaIndex (2, 6, 9), true, ((mkRat (124711) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [31, 462, 459], ⟨areaIndex (0, 2, 4), true, ((mkRat (222391) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [440, 462, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (215677) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [469, 12, 13], ⟨areaIndex (6, 7, 8), false, ((mkRat (178541) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [13, 14, 458], ⟨areaIndex (0, 8, 9), true, ((mkRat (32433) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [456, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (302787) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [455, 476, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (348771) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 477, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (37597) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [60, 474, 36], ⟨areaIndex (4, 7, 8), false, ((mkRat (555447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [480, 13, 468, 12, 469], ⟨areaIndex (0, 2, 6), true, ((mkRat (108107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [474, 91, 36, 7, 60], ⟨areaIndex (0, 3, 8), true, ((mkRat (253097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [29, 433, 33, 483, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (10539) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [36, 476, 38, 484, 463], ⟨areaIndex (1, 3, 8), true, ((mkRat (185523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [474, 449, 40, 7, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (155403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [489, 24, 33, 451, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (35781) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 8⟩), [485, 13, 472, 12, 481], ⟨areaIndex (0, 1, 6), true, ((mkRat (35161) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [36, 482, 38, 450, 460], ⟨areaIndex (7, 8, 9), true, ((mkRat (125037) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 36, 459, 474, 12, 486], ⟨areaIndex (0, 3, 6), true, ((mkRat (5739) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [451, 12, 31, 446, 20, 90, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (74677) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [489, 12, 31, 91, 456, 90, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (48489) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [49, 54, 90, 483, 91, 451, 33], ⟨areaIndex (0, 1, 2), false, ((mkRat (744277) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [33, 487, 90, 456, 91, 31, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (115357) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [446, 491, 27, 7, 16, 492, 60], ⟨areaIndex (0, 1, 9), true, ((mkRat (110183) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 474, 450, 497, 13, 33, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (145011) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 467, 489, 16, 479, 455, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (174297) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [492, 494, 24, 38, 484, 40, 60], ⟨areaIndex (1, 8, 9), true, ((mkRat (27077) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [492, 49, 43], ⟨areaIndex (0, 1, 3), false, ((mkRat (36487) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [27, 500, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (203183) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [31, 487, 459], ⟨areaIndex (0, 2, 4), true, ((mkRat (6953) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [499, 487, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (431821) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [491, 7, 466], ⟨areaIndex (0, 4, 9), true, ((mkRat (143019) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 501], ⟨areaIndex (0, 7, 8), true, ((mkRat (331011) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [31, 20, 496], ⟨areaIndex (1, 2, 4), true, ((mkRat (167677) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [499, 20, 485], ⟨areaIndex (1, 2, 7), true, ((mkRat (174921) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [27, 503, 494], ⟨areaIndex (1, 7, 8), true, ((mkRat (176711) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [36, 457, 501], ⟨areaIndex (3, 6, 7), true, ((mkRat (356413) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 38, 494], ⟨areaIndex (3, 7, 9), true, ((mkRat (311037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [464, 472, 13, 493, 4, 483, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (116789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [465, 478, 14, 487, 488, 30, 38], ⟨areaIndex (3, 6, 8), true, ((mkRat (14809) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [49, 497, 459, 495, 482, 38, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (69167) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [50, 513, 12, 495, 7, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (12201) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [50, 36, 509, 488, 50], ⟨areaIndex (0, 3, 8), false, ((mkRat (97471) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [50, 36, 509, 488, 90, 33], ⟨areaIndex (4, 7, 8), true, ((mkRat (163319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [469, 501, 13, 12, 507, 468], ⟨areaIndex (0, 2, 6), true, ((mkRat (108187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [54, 502, 27, 475, 56, 58], ⟨areaIndex (3, 7, 9), false, ((mkRat (99301) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [56, 36, 512, 490, 504, 44], ⟨areaIndex (0, 1, 8), false, ((mkRat (820089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 2, true⟩, [56, 514, 27, 476, 498, 46, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (783791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [56, 514, 27, 476, 504, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (408751) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 514, 27, 476, 24, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (5201) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [60, 520, 36, 474, 4, 506, 507], ⟨areaIndex (0, 2, 8), true, ((mkRat (200251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [60, 520, 36, 474, 50, 90], ⟨areaIndex (0, 7, 8), false, ((mkRat (542783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [522, 494, 38, 36, 483, 511, 475], ⟨areaIndex (1, 2, 8), true, ((mkRat (396777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [522, 494, 38, 36, 484, 476], ⟨areaIndex (1, 3, 8), true, ((mkRat (185639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [522, 494, 38, 36, 22, 485, 477], ⟨areaIndex (1, 6, 8), true, ((mkRat (82083) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [522, 494, 38, 36, 515, 499, 478], ⟨areaIndex (2, 6, 8), true, ((mkRat (34903) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [522, 494, 38, 36, 33, 491], ⟨areaIndex (3, 4, 8), true, ((mkRat (159101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [486, 494, 40, 526, 510, 511, 529], ⟨areaIndex (1, 2, 9), true, ((mkRat (407857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [486, 494, 40, 526, 492, 484, 530], ⟨areaIndex (1, 3, 9), true, ((mkRat (73499) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [486, 494, 40, 526, 496, 485, 531], ⟨areaIndex (1, 6, 9), true, ((mkRat (19007) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [486, 494, 40, 526, 31, 499, 532], ⟨areaIndex (2, 6, 9), true, ((mkRat (62393) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [31, 521, 518], ⟨areaIndex (0, 2, 4), true, ((mkRat (445207) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [499, 521, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (431901) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [528, 12, 13], ⟨areaIndex (6, 7, 8), false, ((mkRat (356783) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [13, 14, 517], ⟨areaIndex (0, 8, 9), true, ((mkRat (162167) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [515, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (302789) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [514, 535, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (698033) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 536, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (37607) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [60, 533, 36], ⟨areaIndex (4, 7, 8), false, ((mkRat (555313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [539, 13, 527, 12, 528], ⟨areaIndex (0, 2, 6), true, ((mkRat (13539) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [533, 91, 36, 7, 60], ⟨areaIndex (0, 3, 8), true, ((mkRat (126609) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [29, 492, 33, 542, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (263483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [533, 508, 40, 7, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (19437) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [548, 24, 33, 510, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (286279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 8⟩), [544, 13, 531, 12, 540], ⟨areaIndex (0, 1, 6), true, ((mkRat (140819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [36, 541, 38, 509, 519], ⟨areaIndex (7, 8, 9), true, ((mkRat (1954) 15625))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 36, 518, 533, 12, 545], ⟨areaIndex (0, 3, 6), true, ((mkRat (91869) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [510, 12, 31, 505, 20, 90, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (74687) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [548, 12, 31, 91, 515, 90, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (96979) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [33, 546, 90, 515, 91, 31, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (230859) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [505, 549, 27, 7, 16, 550, 60], ⟨areaIndex (0, 1, 9), true, ((mkRat (220447) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 533, 509, 555, 13, 33, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (18129) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 526, 548, 16, 538, 514, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (10903) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [550, 49, 43], ⟨areaIndex (0, 1, 3), false, ((mkRat (57009) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [27, 557, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (406447) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [31, 546, 518], ⟨areaIndex (0, 2, 4), true, ((mkRat (111333) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [556, 546, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (432171) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [549, 7, 525], ⟨areaIndex (0, 4, 9), true, ((mkRat (286167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 558], ⟨areaIndex (0, 7, 8), true, ((mkRat (41379) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [31, 20, 554], ⟨areaIndex (1, 2, 4), true, ((mkRat (167687) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [556, 20, 544], ⟨areaIndex (1, 2, 7), true, ((mkRat (699929) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [36, 516, 558], ⟨areaIndex (3, 6, 7), true, ((mkRat (44563) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 38, 552], ⟨areaIndex (3, 7, 9), true, ((mkRat (19441) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [523, 531, 13, 551, 4, 542, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (11679) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [524, 537, 14, 546, 547, 30, 38], ⟨areaIndex (3, 6, 8), true, ((mkRat (29627) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [49, 555, 518, 553, 541, 38, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (27667) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [50, 568, 12, 553, 7, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (61023) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [50, 36, 565, 547, 50], ⟨areaIndex (0, 3, 8), false, ((mkRat (243667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [50, 36, 565, 547, 90, 33], ⟨areaIndex (4, 7, 8), true, ((mkRat (163327) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [528, 558, 13, 12, 563, 527], ⟨areaIndex (0, 2, 6), true, ((mkRat (54179) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [54, 559, 27, 534, 56, 58], ⟨areaIndex (3, 7, 9), false, ((mkRat (248173) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [56, 569, 27, 535, 560, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (204371) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 569, 27, 535, 24, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (104021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [60, 575, 36, 533, 4, 562, 563], ⟨areaIndex (0, 2, 8), true, ((mkRat (6263) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [60, 575, 36, 533, 50, 90], ⟨areaIndex (0, 7, 8), false, ((mkRat (542631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [577, 552, 38, 36, 542, 567, 534], ⟨areaIndex (1, 2, 8), true, ((mkRat (396887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [577, 552, 38, 36, 543, 535], ⟨areaIndex (1, 3, 8), true, ((mkRat (1487) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [577, 552, 38, 36, 22, 544, 536], ⟨areaIndex (1, 6, 8), true, ((mkRat (82113) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [577, 552, 38, 36, 33, 549], ⟨areaIndex (3, 4, 8), true, ((mkRat (159169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [545, 552, 40, 579, 566, 567, 582], ⟨areaIndex (1, 2, 9), true, ((mkRat (407949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [545, 552, 40, 579, 550, 543, 583], ⟨areaIndex (1, 3, 9), true, ((mkRat (147129) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [545, 552, 40, 579, 554, 544, 584], ⟨areaIndex (1, 6, 9), true, ((mkRat (190121) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [31, 576, 573], ⟨areaIndex (0, 2, 4), true, ((mkRat (8909) 20000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [556, 576, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (432217) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [581, 12, 13], ⟨areaIndex (6, 7, 8), false, ((mkRat (356631) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [13, 14, 572], ⟨areaIndex (0, 8, 9), true, ((mkRat (64867) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [570, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (30279) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [569, 587, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (349157) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 588, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (376121) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [60, 585, 36], ⟨areaIndex (4, 7, 8), false, ((mkRat (111049) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [590, 13, 580, 12, 581], ⟨areaIndex (0, 2, 6), true, ((mkRat (4337) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [585, 91, 36, 7, 60], ⟨areaIndex (0, 3, 8), true, ((mkRat (1583) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [29, 550, 33, 593, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (263487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [585, 564, 40, 7, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (77771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [599, 24, 33, 566, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (57259) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 8⟩), [595, 13, 584, 12, 591], ⟨areaIndex (0, 1, 6), true, ((mkRat (35227) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [36, 592, 38, 565, 574], ⟨areaIndex (7, 8, 9), true, ((mkRat (62533) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 36, 573, 585, 12, 596], ⟨areaIndex (0, 3, 6), true, ((mkRat (22973) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [566, 12, 31, 561, 20, 90, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (18673) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [599, 12, 31, 91, 570, 90, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (193959) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [33, 597, 90, 570, 91, 31, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (230939) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [12, 585, 565, 606, 13, 33, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (145043) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 579, 599, 16, 589, 569, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (87267) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [601, 603, 24, 38, 594, 40, 60], ⟨areaIndex (1, 8, 9), true, ((mkRat (135491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [601, 49, 43], ⟨areaIndex (0, 1, 3), false, ((mkRat (14252) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [31, 597, 573], ⟨areaIndex (0, 2, 4), true, ((mkRat (445517) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [607, 597, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (108091) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [585, 7, 574], ⟨areaIndex (0, 4, 8), true, ((mkRat (77501) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [600, 7, 578], ⟨areaIndex (0, 4, 9), true, ((mkRat (286231) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 608], ⟨areaIndex (0, 7, 8), true, ((mkRat (331043) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [31, 20, 605], ⟨areaIndex (1, 2, 4), true, ((mkRat (41923) 125000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [27, 610, 603], ⟨areaIndex (1, 7, 8), true, ((mkRat (353557) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [36, 571, 608], ⟨areaIndex (3, 6, 7), true, ((mkRat (356551) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 38, 603], ⟨areaIndex (3, 7, 9), true, ((mkRat (155533) 500000))⟩⟩,
    ⟨.relation (.contact 0), [612], ⟨areaIndex (0, 1, 3), true, ((mkRat (445517) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [611], ⟨areaIndex (0, 2, 4), false, ((mkRat (14252) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [50, 619, 12, 604, 7, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (244129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 7, true⟩, [50, 619, 12, 604, 90, 33], ⟨areaIndex (4, 6, 7), true, ((mkRat (356731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [50, 36, 616, 598, 50], ⟨areaIndex (0, 3, 8), false, ((mkRat (487323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [50, 36, 616, 598, 7, 60], ⟨areaIndex (3, 4, 8), false, ((mkRat (167491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [50, 36, 616, 598, 90, 33], ⟨areaIndex (4, 7, 8), true, ((mkRat (163331) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [581, 608, 13, 12, 613, 580], ⟨areaIndex (0, 2, 6), true, ((mkRat (2169) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [54, 609, 27, 586, 56, 58], ⟨areaIndex (3, 7, 9), false, ((mkRat (248131) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [56, 620, 27, 587, 611, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (32699) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [56, 620, 27, 587, 601, 60], ⟨areaIndex (3, 4, 9), false, ((mkRat (172613) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 620, 27, 587, 24, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (104023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [629, 603, 38, 36, 33, 600], ⟨areaIndex (3, 4, 8), true, ((mkRat (31841) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 613 (0, 2, 7) true, [((mkRat (-108091) 250000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 612 (0, 2, 4) true, [((mkRat (-445517) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 622 (0, 2, 4) true, [((mkRat (14252) 15625), []), (-1, [1])]⟩,
    ⟨.endpoint 621 (0, 1, 3) false, [((mkRat (-445517) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 611 (0, 1, 3) false, [((mkRat (14252) 15625), []), (-1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 593 (1, 2, 3) true, [((mkRat (-30279) 100000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 617 (1, 2, 4) true, [((mkRat (-41923) 125000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 33 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 628 (0, 2, 6) true, [((mkRat (-2169) 20000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 619 (3, 6, 7) false, [((mkRat (-356551) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 624 (4, 6, 7) true, [((mkRat (-356731) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 602 (0, 1, 6) false, [((mkRat (-35227) 250000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 627 (4, 7, 8) false, [((mkRat (-163331) 500000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 633 (3, 4, 8) false, [((mkRat (-231841) 200000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 620 (3, 7, 9) true, [((mkRat (-155533) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 632 (4, 7, 9) false, [((mkRat (-104023) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 600 (3, 4, 9) false, [((mkRat (-577771) 500000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 12 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 13 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 27 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 604 (0, 3, 6) true, [((mkRat (-22973) 125000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 623 (0, 4, 6) false, [((mkRat (-244129) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 614 (0, 4, 8) false, [((mkRat (-77501) 125000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 618 (1, 7, 8) false, [((mkRat (-353557) 1000000), []), (1, [0, 8]), (-1, [0, 10]), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.endpoint 595 (1, 6, 7) true, [((mkRat (-376121) 1000000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 616 (0, 7, 8) false, [((mkRat (-331043) 1000000), []), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (629) 1250), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 598, (mkRat (1583) 6250)⟩, ⟨.record 38, (mkRat (93) 1000)⟩, ⟨.record 40, (mkRat (93) 1000)⟩, ⟨.record 7, (mkRat (37926928039) 40000000000)⟩, ⟨.record 630, (mkRat (32699) 40000)⟩, ⟨.record 615, (mkRat (286231) 1000000)⟩, ⟨.record 631, (mkRat (172613) 500000)⟩⟩, true, ⟨.record 49, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-54778688039) 40000000000), []), ((mkRat (54778688039) 40000000000), [2, 3]), ((mkRat (-54778688039) 40000000000), [2, 12]), ((mkRat (-247427583039) 250000000000), [3, 13]), ((mkRat (247427583039) 250000000000), [12]), ((mkRat (54778688039) 40000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (107) 200)), ⟨.record 38, (mkRat (93) 1000)⟩, ⟨.record 40, (mkRat (93) 1000)⟩, ⟨.record 615, (mkRat (286231) 1000000)⟩, ⟨.record 598, (mkRat (1583) 6250)⟩, ⟨.record 626, (mkRat (167491) 500000)⟩, ⟨.record 7, (mkRat (37926928039) 40000000000)⟩, ⟨.record 52, (mkRat (42987801349) 50000000000)⟩⟩, true, ⟨.record 625, (mkRat (487323) 1000000)⟩⟩, [((mkRat (-182332242799) 200000000000), []), ((mkRat (182332242799) 200000000000), [2, 3]), ((mkRat (-279796842799) 200000000000), [3, 11]), ((mkRat (279796842799) 200000000000), [10])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 36 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 22 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 31 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩],
    [⟨0, 1, true, ((mkRat (108091) 250000))⟩,
    ⟨1, 1, true, ((mkRat (445517) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (14252) 15625))⟩,
    ⟨3, 0, true, ((mkRat (445517) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (14252) 15625))⟩,
    ⟨5, 3, true, ((mkRat (101959) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (89023) 100000))⟩,
    ⟨7, 0, false, ((mkRat (837409) 1000000))⟩,
    ⟨8, 2, false, ((mkRat (227207) 1000000))⟩,
    ⟨8, 8, true, ((mkRat (13661) 15625))⟩,
    ⟨8, 9, true, ((mkRat (874231) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (60911) 500000))⟩,
    ⟨10, 6, false, ((mkRat (603199) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (37673) 62500))⟩,
    ⟨12, 6, true, ((mkRat (84133) 500000))⟩,
    ⟨13, 11, false, ((mkRat (636251) 1000000))⟩,
    ⟨14, 10, true, ((mkRat (321337) 500000))⟩,
    ⟨14, 11, true, ((mkRat (5973) 15625))⟩,
    ⟨15, 12, false, ((mkRat (326909) 500000))⟩,
    ⟨16, 13, false, ((mkRat (884167) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (15633) 40000))⟩,
    ⟨17, 13, true, ((mkRat (310511) 500000))⟩,
    ⟨18, 6, true, ((mkRat (199509) 1000000))⟩,
    ⟨18, 7, false, ((mkRat (583549) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (188807) 1000000))⟩,
    ⟨20, 13, false, ((mkRat (852627) 1000000))⟩,
    ⟨21, 7, true, ((mkRat (204021) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (26493) 100000))⟩,
    ⟨23, 10, true, ((mkRat (82373) 125000))⟩,
    ⟨24, 11, false, ((mkRat (39351) 62500))⟩,
    ⟨25, 7, false, ((mkRat (559363) 1000000))⟩,
    ⟨26, 10, true, ((mkRat (41579) 62500))⟩,
    ⟨27, 1, false, ((mkRat (837409) 1000000))⟩,
    ⟨28, 13, true, ((mkRat (629879) 1000000))⟩,
    ⟨29, 10, true, ((mkRat (675539) 1000000))⟩,
    ⟨30, 2, true, ((mkRat (6941) 62500))⟩,
    ⟨5, 3, true, ((mkRat (6941) 62500))⟩,
    ⟨7, 0, false, ((mkRat (205831) 250000))⟩,
    ⟨8, 2, false, ((mkRat (219299) 1000000))⟩,
    ⟨8, 3, false, ((mkRat (219299) 1000000))⟩,
    ⟨8, 8, true, ((mkRat (891757) 1000000))⟩,
    ⟨8, 9, true, ((mkRat (891757) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (119781) 200000))⟩,
    ⟨31, 10, false, ((mkRat (447691) 500000))⟩,
    ⟨14, 11, true, ((mkRat (24673) 62500))⟩,
    ⟨15, 12, false, ((mkRat (650073) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (216701) 500000))⟩,
    ⟨17, 13, true, ((mkRat (158989) 250000))⟩,
    ⟨18, 6, true, ((mkRat (274937) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (56271) 250000))⟩,
    ⟨20, 13, false, ((mkRat (847829) 1000000))⟩,
    ⟨24, 11, false, ((mkRat (15699) 25000))⟩,
    ⟨25, 7, false, ((mkRat (69127) 125000))⟩,
    ⟨26, 10, true, ((mkRat (17077) 25000))⟩,
    ⟨27, 1, false, ((mkRat (205831) 250000))⟩,
    ⟨28, 13, true, ((mkRat (128309) 200000))⟩,
    ⟨30, 2, true, ((mkRat (28239) 250000))⟩,
    ⟨5, 3, true, ((mkRat (28239) 250000))⟩,
    ⟨7, 0, false, ((mkRat (161563) 200000))⟩,
    ⟨8, 2, false, ((mkRat (217627) 1000000))⟩,
    ⟨8, 3, false, ((mkRat (217627) 1000000))⟩,
    ⟨8, 8, true, ((mkRat (895329) 1000000))⟩,
    ⟨8, 9, true, ((mkRat (895329) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (299023) 500000))⟩,
    ⟨31, 10, false, ((mkRat (447579) 500000))⟩,
    ⟨14, 11, true, ((mkRat (99319) 250000))⟩,
    ⟨15, 12, false, ((mkRat (649323) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (17619) 40000))⟩,
    ⟨18, 6, true, ((mkRat (73631) 250000))⟩,
    ⟨19, 7, true, ((mkRat (234603) 1000000))⟩,
    ⟨32, 7, false, ((mkRat (540991) 1000000))⟩,
    ⟨20, 13, false, ((mkRat (421661) 500000))⟩,
    ⟨33, 6, false, ((mkRat (294113) 500000))⟩,
    ⟨24, 11, false, ((mkRat (313147) 500000))⟩,
    ⟨26, 10, true, ((mkRat (137347) 200000))⟩,
    ⟨27, 1, false, ((mkRat (161563) 200000))⟩,
    ⟨28, 13, true, ((mkRat (160971) 250000))⟩],
    [((mkRat (445517) 1000000), (mkRat (161563) 200000)), ((mkRat (445517) 1000000), (mkRat (161563) 200000)), ((mkRat (28239) 250000), (mkRat (217627) 1000000)), ((mkRat (28239) 250000), (mkRat (217627) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73631) 250000), (mkRat (294113) 500000)), ((mkRat (234603) 1000000), (mkRat (540991) 1000000)), ((mkRat (895329) 1000000), 1), ((mkRat (895329) 1000000), 1), ((mkRat (137347) 200000), (mkRat (447579) 500000)), ((mkRat (99319) 250000), (mkRat (313147) 500000)), ((mkRat (17619) 40000), (mkRat (649323) 1000000)), ((mkRat (160971) 250000), (mkRat (421661) 500000))]⟩⟩

def mmpm_node_rpmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-53294570149) 500000000000)),
    .box (0, 3, 8) true ((mkRat (-101232724967) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-502573783479) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-176789751643) 1000000000000)),
    .box (0, 4, 8) false ((mkRat (-275218257831) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-128472681553) 500000000000)),
    .box (0, 7, 8) false ((mkRat (2288047837) 200000000000)),
    .box (0, 7, 9) true ((mkRat (18208745541) 250000000000)),
    .box (0, 8, 9) true ((mkRat (-17755289889) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-11155763587) 50000000000)),
    .box (1, 2, 9) true ((mkRat (-698113723) 3125000000)),
    .box (1, 3, 8) true ((mkRat (261812191) 50000000000)),
    .box (1, 3, 9) true ((mkRat (-960320593) 10000000000)),
    .box (1, 6, 7) true ((mkRat (-2312901843) 62500000000)),
    .box (1, 6, 9) true ((mkRat (1784810897) 500000000000)),
    .box (1, 7, 8) false ((mkRat (-6406232191) 50000000000)),
    .box (1, 8, 9) true ((mkRat (66788683623) 1000000000000)),
    .box (2, 4, 8) false ((mkRat (-7086720493) 62500000000)),
    .box (2, 4, 9) false ((mkRat (-792038137) 62500000000)),
    .box (2, 6, 7) false ((mkRat (9295438841) 250000000000)),
    .box (2, 6, 8) false ((mkRat (4098415499) 125000000000)),
    .box (2, 7, 9) true ((mkRat (-5363796863) 62500000000)),
    .box (2, 8, 9) true ((mkRat (1223261249) 31250000000)),
    .box (3, 6, 8) false ((mkRat (13661918067) 500000000000)),
    .box (3, 6, 9) false ((mkRat (20873937103) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (23086910469) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (7421748963) 250000000000)),
    .box (6, 8, 9) true ((mkRat (2774537107) 250000000000)),
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(4, 6, 9), [], 2, ((2, 6, 9), false)⟩ 0 2 true,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (445517) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (32803862227) 250000000000))),
    (.floor (0, 1, 7) false, ((mkRat (398884290093) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (952638488871) 1000000000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (502573783479) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (338851) 500000))),
    (.floor (0, 4, 8) false, ((mkRat (275218257831) 500000000000))),
    (.floor (0, 4, 9) false, ((mkRat (128472681553) 500000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (16178142233) 62500000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.floor (1, 4, 7) false, ((mkRat (13024415887) 100000000000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (16178142233) 62500000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 7) true, ((mkRat (13024415887) 100000000000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 9) true, ((mkRat (35411867223) 250000000000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (161563) 200000))),
    (.cap (0, 1, 4) false .box, ((mkRat (35160471001) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (161563) 200000))),
    (.cap (0, 1, 8) false .box, ((mkRat (72312205977) 100000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (35160471001) 200000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (161563) 200000))),
    (.cap (0, 2, 7) true .box, ((mkRat (161563) 200000))),
    (.cap (0, 2, 9) true .box, ((mkRat (68124816143) 100000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (61702558879) 62500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (224716804369) 250000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (7935677059) 10000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (224716804369) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (53142705759) 62500000000))),
    (.cap (0, 7, 8) false .box, ((mkRat (134866319049) 250000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (136219053201) 250000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (38522597031) 40000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (626857252747) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (221761) 250000))),
    (.cap (1, 7, 8) false .box, ((mkRat (58257494023) 100000000000))),
    (.cap (2, 3, 6) true .box, ((mkRat (41603808283) 125000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (31479627233) 62500000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (221761) 250000))),
    (.cap (3, 4, 7) false .box, ((mkRat (49177941121) 62500000000))),
    (.cap (3, 4, 9) false .box, ((mkRat (84200212329) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (4963232941) 10000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (33415169241) 62500000000)))], #[⟨.relation (.plucker ⟨0, 4, 6, 7, 8⟩), [8, 12, 9, 11, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (105861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [34, 7, 36, 6, 63], ⟨areaIndex (0, 3, 8), true, ((mkRat (224211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [32, 22, 35, 20, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (173809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [34, 67, 36, 22, 63], ⟨areaIndex (1, 3, 8), true, ((mkRat (10163) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [31, 36, 32, 34, 63], ⟨areaIndex (3, 4, 8), true, ((mkRat (73733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [69, 10, 37, 5, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (148757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [31, 24, 35, 23, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (56863) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [35, 37, 36, 71, 62], ⟨areaIndex (7, 8, 9), true, ((mkRat (54221) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [31, 12, 34, 65, 69, 11, 64], ⟨areaIndex (0, 3, 6), true, ((mkRat (183199) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [17, 11, 30, 3, 18, 8, 45], ⟨areaIndex (1, 4, 6), true, ((mkRat (78031) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [25, 11, 30, 6, 26, 8, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (187717) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [69, 2, 9, 21, 66, 74, 47], ⟨areaIndex (1, 6, 8), true, ((mkRat (21379) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [70, 2, 10, 21, 7, 74, 47], ⟨areaIndex (1, 6, 9), true, ((mkRat (61711) 500000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [69, 24, 37, 22, 36, 23, 57], ⟨areaIndex (3, 4, 9), true, ((mkRat (1939) 12500))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [0, 30, 5, 18, 40, 58, 55], ⟨areaIndex (0, 2, 6), true, ((mkRat (57043) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [31, 18, 23, 26, 22, 30, 55], ⟨areaIndex (2, 6, 7), true, ((mkRat (45049) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [11, 69, 14, 75, 12, 31, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (132317) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [17, 35, 23, 29, 19, 78, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (229913) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 72, 8, 36, 6, 37, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (293417) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [20, 72, 23, 36, 22, 37, 61], ⟨areaIndex (1, 8, 9), true, ((mkRat (66547) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [31, 5, 48], ⟨areaIndex (0, 4, 7), true, ((mkRat (747771) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [31, 5, 50], ⟨areaIndex (0, 3, 7), true, ((mkRat (747771) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [69, 5, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (249821) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [78, 5, 49], ⟨areaIndex (0, 4, 9), true, ((mkRat (31419) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [11, 12, 81], ⟨areaIndex (0, 7, 8), true, ((mkRat (318317) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [30, 18, 74], ⟨areaIndex (1, 2, 4), true, ((mkRat (171031) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 77, 38], ⟨areaIndex (1, 6, 7), true, ((mkRat (154711) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [24, 84, 72], ⟨areaIndex (1, 7, 8), true, ((mkRat (41817) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [34, 33, 81], ⟨areaIndex (3, 6, 7), true, ((mkRat (318317) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [34, 36, 72], ⟨areaIndex (3, 7, 9), true, ((mkRat (147221) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [42, 76, 12, 2, 4, 16, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (116921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [44, 30, 65, 79, 87, 28, 69], ⟨areaIndex (3, 6, 8), true, ((mkRat (59373) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [47, 75, 65, 73, 83, 36, 37], ⟨areaIndex (6, 8, 9), true, ((mkRat (131107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [48, 93, 11, 73, 5, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (250967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [48, 34, 89, 87, 48], ⟨areaIndex (0, 3, 8), false, ((mkRat (487551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [48, 34, 89, 87, 85, 31], ⟨areaIndex (4, 7, 8), true, ((mkRat (161567) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [48, 34, 89, 87, 15, 94], ⟨areaIndex (7, 8, 9), true, ((mkRat (113893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [56, 34, 92, 68, 39, 41], ⟨areaIndex (0, 1, 8), false, ((mkRat (361561) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [56, 94, 24, 82, 39, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (154881) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 94, 24, 82, 23, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (115993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [61, 100, 34, 69, 48, 85], ⟨areaIndex (0, 7, 8), false, ((mkRat (267893) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [61, 104, 94, 78, 16, 90, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (384411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 3, false⟩, [61, 104, 94, 78, 20, 22], ⟨areaIndex (1, 3, 9), true, ((mkRat (233679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [61, 104, 94, 78, 21, 74, 91], ⟨areaIndex (1, 6, 9), true, ((mkRat (159263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [61, 104, 94, 78, 95, 30, 80], ⟨areaIndex (2, 6, 9), true, ((mkRat (122597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [63, 101, 36, 34, 16, 19, 106], ⟨areaIndex (1, 2, 8), true, ((mkRat (376513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [63, 101, 36, 34, 22, 107], ⟨areaIndex (1, 3, 8), true, ((mkRat (86913) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [63, 101, 36, 34, 21, 91, 108], ⟨areaIndex (1, 6, 8), true, ((mkRat (9123) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [63, 101, 36, 34, 95, 80, 109], ⟨areaIndex (2, 6, 8), true, ((mkRat (69141) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [63, 101, 36, 34, 31, 78], ⟨areaIndex (3, 4, 8), true, ((mkRat (79553) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [64, 101, 37, 104, 90, 19, 110], ⟨areaIndex (1, 2, 9), true, ((mkRat (82151) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [64, 101, 37, 104, 20, 22, 111], ⟨areaIndex (1, 3, 9), true, ((mkRat (282421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [64, 101, 37, 104, 74, 91, 112], ⟨areaIndex (1, 6, 9), true, ((mkRat (3531) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [64, 101, 37, 104, 30, 80, 113], ⟨areaIndex (2, 6, 9), true, ((mkRat (125827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [64, 101, 37, 104, 31, 114], ⟨areaIndex (3, 4, 9), true, ((mkRat (77619) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [30, 79, 98], ⟨areaIndex (0, 2, 4), true, ((mkRat (458053) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [105, 11, 12], ⟨areaIndex (6, 7, 8), false, ((mkRat (174893) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [12, 13, 97], ⟨areaIndex (0, 8, 9), true, ((mkRat (317107) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [95, 18, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (302921) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 117, 38], ⟨areaIndex (1, 6, 7), true, ((mkRat (7251) 20000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [34, 36, 101], ⟨areaIndex (3, 7, 9), true, ((mkRat (299893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [86, 1, 85, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (407891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [123, 23, 90, 22, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (143731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [114, 86, 34, 5, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (263799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [119, 128, 36, 5, 103], ⟨areaIndex (3, 4, 8), true, ((mkRat (33457) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [27, 127, 31, 123, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (55841) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [129, 88, 37, 5, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (20751) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [130, 23, 31, 90, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (61723) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 8⟩), [124, 12, 112, 11, 121], ⟨areaIndex (0, 1, 6), true, ((mkRat (135203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [31, 24, 125, 23, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (116793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [34, 122, 36, 89, 99], ⟨areaIndex (7, 8, 9), true, ((mkRat (60603) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [31, 12, 34, 98, 129, 11, 64], ⟨areaIndex (0, 3, 6), true, ((mkRat (193473) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [90, 11, 30, 126, 18, 85, 45], ⟨areaIndex (1, 4, 6), true, ((mkRat (86213) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [130, 11, 30, 86, 95, 85, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (226461) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [31, 79, 85, 95, 86, 30, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (299) 1250))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [126, 131, 24, 5, 15, 132, 61], ⟨areaIndex (0, 1, 9), true, ((mkRat (235127) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [11, 129, 89, 138, 12, 31, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (19269) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 134, 130, 15, 120, 125, 47], ⟨areaIndex (2, 7, 9), true, ((mkRat (35289) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 135, 85, 36, 86, 37, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (323507) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [24, 140, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (421127) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [139, 79, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (223143) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [129, 5, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (6741) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [131, 5, 103], ⟨areaIndex (0, 4, 9), true, ((mkRat (344241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [11, 12, 141], ⟨areaIndex (0, 7, 8), true, ((mkRat (42519) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [30, 18, 137], ⟨areaIndex (1, 2, 4), true, ((mkRat (179213) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [139, 18, 124], ⟨areaIndex (1, 2, 7), true, ((mkRat (2779) 4000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [61, 129, 34], ⟨areaIndex (4, 7, 8), false, ((mkRat (526563) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [34, 96, 141], ⟨areaIndex (3, 6, 7), true, ((mkRat (182949) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [34, 36, 135], ⟨areaIndex (3, 7, 9), true, ((mkRat (153603) 500000))⟩⟩,
    ⟨.relation (.contact 0), [120], ⟨areaIndex (0, 1, 3), true, ((mkRat (458053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [102, 112, 12, 133, 4, 123, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (119997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [46, 118, 13, 79, 146, 28, 36], ⟨areaIndex (3, 6, 8), true, ((mkRat (201) 1600))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [47, 138, 98, 136, 143, 36, 37], ⟨areaIndex (6, 8, 9), true, ((mkRat (1167) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [48, 152, 11, 136, 5, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (129757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [48, 152, 11, 136, 43, 59], ⟨areaIndex (2, 3, 6), false, ((mkRat (318097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [48, 34, 148, 146, 48], ⟨areaIndex (0, 3, 8), false, ((mkRat (116429) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [48, 34, 148, 146, 85, 31], ⟨areaIndex (4, 7, 8), true, ((mkRat (42499) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [48, 34, 148, 146, 15, 153], ⟨areaIndex (7, 8, 9), true, ((mkRat (1007) 8000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [54, 142, 24, 115, 56, 59], ⟨areaIndex (3, 7, 9), false, ((mkRat (117923) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [56, 153, 24, 116, 39, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (386547) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 153, 24, 116, 23, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (117867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [61, 161, 34, 129, 4, 120, 145], ⟨areaIndex (0, 2, 8), true, ((mkRat (42251) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [61, 161, 34, 129, 48, 85], ⟨areaIndex (0, 7, 8), false, ((mkRat (256573) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [61, 165, 153, 131, 21, 137, 124], ⟨areaIndex (1, 6, 9), true, ((mkRat (180879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [61, 165, 153, 131, 155, 30, 139], ⟨areaIndex (2, 6, 9), true, ((mkRat (127889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [163, 162, 36, 34, 123, 150, 115], ⟨areaIndex (1, 2, 8), true, ((mkRat (80287) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [163, 162, 36, 34, 22, 116], ⟨areaIndex (1, 3, 8), true, ((mkRat (192513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [163, 162, 36, 34, 21, 124, 168], ⟨areaIndex (1, 6, 8), true, ((mkRat (163471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [163, 162, 36, 34, 155, 139, 169], ⟨areaIndex (2, 6, 8), true, ((mkRat (29011) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [163, 162, 36, 34, 31, 131], ⟨areaIndex (3, 4, 8), true, ((mkRat (169561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [151, 162, 37, 165, 149, 150, 170], ⟨areaIndex (1, 2, 9), true, ((mkRat (427453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [151, 162, 37, 165, 132, 22, 171], ⟨areaIndex (1, 3, 9), true, ((mkRat (154419) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [151, 162, 37, 165, 137, 124, 172], ⟨areaIndex (1, 6, 9), true, ((mkRat (50193) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [151, 162, 37, 165, 30, 139, 173], ⟨areaIndex (2, 6, 9), true, ((mkRat (130473) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [30, 79, 158], ⟨areaIndex (0, 2, 4), true, ((mkRat (2333) 5000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [167, 11, 12], ⟨areaIndex (6, 7, 8), false, ((mkRat (163573) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [12, 13, 157], ⟨areaIndex (0, 8, 9), true, ((mkRat (531) 1600))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [155, 18, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (305997) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 177, 38], ⟨areaIndex (1, 6, 7), true, ((mkRat (96693) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [61, 174, 34], ⟨areaIndex (4, 7, 8), false, ((mkRat (524287) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [34, 36, 162], ⟨areaIndex (3, 7, 9), true, ((mkRat (499) 1600))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [174, 86, 34, 5, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (54747) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [131, 186, 36, 5, 164], ⟨areaIndex (3, 4, 8), true, ((mkRat (86689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [27, 132, 31, 182, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (284717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [149, 85, 60, 40, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (138739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [187, 147, 37, 5, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (174387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [188, 189, 31, 149, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (162477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 8⟩), [183, 12, 172, 11, 180], ⟨areaIndex (0, 1, 6), true, ((mkRat (156421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [31, 24, 185, 189, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (121539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [34, 181, 36, 148, 160], ⟨areaIndex (7, 8, 9), true, ((mkRat (67099) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [31, 12, 34, 158, 187, 11, 184], ⟨areaIndex (0, 3, 6), true, ((mkRat (49973) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [149, 11, 30, 144, 18, 85, 45], ⟨areaIndex (1, 4, 6), true, ((mkRat (175833) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [188, 11, 30, 86, 155, 85, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (229943) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [154, 30, 5, 18, 40, 159, 55], ⟨areaIndex (0, 2, 6), true, ((mkRat (60039) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [31, 198, 85, 155, 86, 30, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (122871) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [144, 190, 24, 5, 15, 191, 61], ⟨areaIndex (0, 1, 9), true, ((mkRat (15271) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [11, 187, 148, 197, 12, 31, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (32187) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 193, 188, 15, 179, 185, 47], ⟨areaIndex (2, 7, 9), true, ((mkRat (185671) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 194, 85, 36, 86, 37, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (84809) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 4)), [149, 44, 40], ⟨areaIndex (0, 1, 2), false, ((mkRat (78149) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [24, 200, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (6724) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [199, 198, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (22941) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [178, 198, 13], ⟨areaIndex (0, 2, 9), true, ((mkRat (343551) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [187, 5, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (275733) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [190, 5, 164], ⟨areaIndex (0, 4, 9), true, ((mkRat (353931) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [11, 12, 201], ⟨areaIndex (0, 7, 8), true, ((mkRat (69387) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [30, 18, 196], ⟨areaIndex (1, 2, 4), true, ((mkRat (361833) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [199, 18, 183], ⟨areaIndex (1, 2, 7), true, ((mkRat (362757) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [185, 176, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (713713) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [61, 187, 34], ⟨areaIndex (4, 7, 8), false, ((mkRat (52047) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [34, 156, 201], ⟨areaIndex (3, 6, 7), true, ((mkRat (9489) 25000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [34, 36, 194], ⟨areaIndex (3, 7, 9), true, ((mkRat (160099) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [193, 37, 194], ⟨areaIndex (4, 7, 8), true, ((mkRat (348737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [102, 172, 12, 192, 4, 182, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (120393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [46, 178, 13, 198, 208, 28, 36], ⟨areaIndex (3, 6, 8), true, ((mkRat (127997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [48, 215, 11, 195, 5, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (132427) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [48, 34, 210, 208, 48], ⟨areaIndex (0, 3, 8), false, ((mkRat (458933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [167, 201, 12, 11, 206, 166], ⟨areaIndex (0, 2, 6), true, ((mkRat (121441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [54, 202, 24, 175, 56, 59], ⟨areaIndex (3, 7, 9), false, ((mkRat (57039) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 2, true⟩, [56, 216, 24, 176, 204, 43, 45], ⟨areaIndex (0, 2, 9), false, ((mkRat (42227) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [56, 216, 24, 176, 39, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (771761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 216, 24, 176, 189, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (122841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [61, 217, 34, 187, 48, 85], ⟨areaIndex (0, 7, 8), false, ((mkRat (101237) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [61, 226, 216, 190, 218, 30, 199], ⟨areaIndex (2, 6, 9), true, ((mkRat (16391) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [223, 194, 36, 34, 4, 206, 207], ⟨areaIndex (0, 2, 8), true, ((mkRat (218621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [223, 194, 36, 34, 182, 212, 175], ⟨areaIndex (1, 2, 8), true, ((mkRat (416251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [223, 194, 36, 34, 213, 176], ⟨areaIndex (1, 3, 8), true, ((mkRat (208403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [223, 194, 36, 34, 21, 183, 177], ⟨areaIndex (1, 6, 8), true, ((mkRat (174837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [223, 194, 36, 34, 218, 199, 228], ⟨areaIndex (2, 6, 8), true, ((mkRat (148127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [223, 194, 36, 34, 31, 190], ⟨areaIndex (3, 4, 8), true, ((mkRat (22123) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [214, 194, 37, 226, 211, 212, 230], ⟨areaIndex (1, 2, 9), true, ((mkRat (21983) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [214, 194, 37, 226, 191, 213, 231], ⟨areaIndex (1, 3, 9), true, ((mkRat (65749) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [214, 194, 37, 226, 196, 183, 232], ⟨areaIndex (1, 6, 9), true, ((mkRat (212963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [214, 194, 37, 226, 30, 199, 233], ⟨areaIndex (2, 6, 9), true, ((mkRat (133303) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [30, 222, 220], ⟨areaIndex (0, 2, 4), true, ((mkRat (95859) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [199, 222, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (460183) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [227, 11, 12], ⟨areaIndex (6, 7, 8), false, ((mkRat (64037) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [218, 18, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (306393) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [216, 236, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (741943) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 237, 38], ⟨areaIndex (1, 6, 7), true, ((mkRat (398963) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [61, 234, 34], ⟨areaIndex (4, 7, 8), false, ((mkRat (8076) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [240, 12, 229, 11, 227], ⟨areaIndex (0, 2, 6), true, ((mkRat (62357) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [234, 86, 34, 5, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (28079) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [190, 247, 36, 5, 225], ⟨areaIndex (3, 4, 8), true, ((mkRat (178243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [27, 191, 31, 242, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (143713) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [211, 85, 60, 40, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (141893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [248, 209, 37, 5, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (44597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [249, 250, 31, 211, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (65813) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 8⟩), [244, 12, 232, 11, 241], ⟨areaIndex (0, 1, 6), true, ((mkRat (20833) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [31, 24, 216, 250, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (6199) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [34, 203, 36, 210, 221], ⟨areaIndex (7, 8, 9), true, ((mkRat (17381) 125000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [31, 12, 34, 220, 248, 11, 245], ⟨areaIndex (0, 3, 6), true, ((mkRat (204599) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [211, 11, 30, 205, 18, 85, 45], ⟨areaIndex (1, 4, 6), true, ((mkRat (88643) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [249, 11, 30, 86, 218, 85, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (230621) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [31, 246, 85, 218, 86, 30, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (249301) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [11, 248, 210, 258, 12, 31, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (163211) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 254, 249, 15, 239, 216, 47], ⟨areaIndex (2, 7, 9), true, ((mkRat (194207) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [30, 246, 220], ⟨areaIndex (0, 2, 4), true, ((mkRat (60321) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [259, 246, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (93403) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [238, 246, 13], ⟨areaIndex (0, 2, 9), true, ((mkRat (351017) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [251, 5, 225], ⟨areaIndex (0, 4, 9), true, ((mkRat (71853) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [11, 12, 260], ⟨areaIndex (0, 7, 8), true, ((mkRat (349211) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [30, 18, 257], ⟨areaIndex (1, 2, 4), true, ((mkRat (181643) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [259, 18, 244], ⟨areaIndex (1, 2, 7), true, ((mkRat (46329) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [61, 248, 34], ⟨areaIndex (4, 7, 8), false, ((mkRat (103121) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [34, 219, 260], ⟨areaIndex (3, 6, 7), true, ((mkRat (24013) 62500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [34, 36, 255], ⟨areaIndex (3, 7, 9), true, ((mkRat (40631) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [254, 37, 255], ⟨areaIndex (4, 7, 8), true, ((mkRat (89007) 250000))⟩⟩,
    ⟨.relation (.contact 0), [262], ⟨areaIndex (0, 1, 3), true, ((mkRat (60321) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [102, 232, 12, 253, 4, 242, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (30111) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [224, 238, 13, 246, 247, 28, 36], ⟨areaIndex (3, 6, 8), true, ((mkRat (130051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [48, 270, 11, 256, 5, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (26877) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [227, 260, 12, 11, 263, 229], ⟨areaIndex (0, 2, 6), true, ((mkRat (12597) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [54, 261, 24, 235, 56, 59], ⟨areaIndex (3, 7, 9), false, ((mkRat (445069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [56, 271, 24, 236, 252, 61], ⟨areaIndex (3, 4, 9), false, ((mkRat (147719) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 271, 24, 236, 250, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (24951) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [61, 272, 34, 248, 48, 85], ⟨areaIndex (0, 7, 8), false, ((mkRat (500627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [278, 255, 36, 34, 4, 263, 264], ⟨areaIndex (0, 2, 8), true, ((mkRat (225067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [278, 255, 36, 34, 242, 268, 235], ⟨areaIndex (1, 2, 8), true, ((mkRat (425109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [278, 255, 36, 34, 243, 236], ⟨areaIndex (1, 3, 8), true, ((mkRat (223727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [278, 255, 36, 34, 21, 244, 237], ⟨areaIndex (1, 6, 8), true, ((mkRat (181999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [278, 255, 36, 34, 274, 259, 238], ⟨areaIndex (2, 6, 8), true, ((mkRat (18757) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [278, 255, 36, 34, 31, 251], ⟨areaIndex (3, 4, 8), true, ((mkRat (182291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [269, 255, 37, 280, 267, 268, 283], ⟨areaIndex (1, 2, 9), true, ((mkRat (22321) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [269, 255, 37, 280, 252, 243, 284], ⟨areaIndex (1, 3, 9), true, ((mkRat (69121) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [269, 255, 37, 280, 257, 244, 285], ⟨areaIndex (1, 6, 9), true, ((mkRat (21841) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [269, 255, 37, 280, 30, 259, 286], ⟨areaIndex (2, 6, 9), true, ((mkRat (134997) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [30, 277, 276], ⟨areaIndex (0, 2, 4), true, ((mkRat (24387) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [259, 277, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (468271) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [281, 11, 12], ⟨areaIndex (6, 7, 8), false, ((mkRat (314627) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [274, 18, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (76611) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [271, 289, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (763653) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 290, 38], ⟨areaIndex (1, 6, 7), true, ((mkRat (40441) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [61, 287, 34], ⟨areaIndex (4, 7, 8), false, ((mkRat (511557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [86, 1, 85, 273, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (87191) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [293, 12, 282, 11, 281], ⟨areaIndex (0, 2, 6), true, ((mkRat (128799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [295, 250, 267, 296, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (333213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [27, 301, 31, 295, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (288679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [34, 289, 36, 296, 278], ⟨areaIndex (1, 3, 8), true, ((mkRat (115893) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [267, 85, 60, 40, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (71619) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [287, 265, 37, 5, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (181217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 8⟩), [297, 12, 285, 11, 294], ⟨areaIndex (0, 1, 6), true, ((mkRat (34667) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [31, 24, 271, 304, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (1957) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [271, 37, 36, 307, 279], ⟨areaIndex (7, 8, 9), true, ((mkRat (141747) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [31, 12, 34, 276, 287, 11, 298], ⟨areaIndex (0, 3, 6), true, ((mkRat (208169) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [267, 11, 30, 299, 18, 85, 45], ⟨areaIndex (1, 4, 6), true, ((mkRat (1781) 10000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [302, 11, 30, 86, 274, 85, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (230813) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [31, 300, 85, 274, 86, 30, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (252211) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [11, 287, 266, 311, 12, 31, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (5131) 31250))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 307, 302, 15, 292, 271, 47], ⟨areaIndex (2, 7, 9), true, ((mkRat (9979) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [30, 300, 276], ⟨areaIndex (0, 2, 4), true, ((mkRat (490569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [312, 300, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (47401) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [291, 300, 13], ⟨areaIndex (0, 2, 9), true, ((mkRat (89199) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [11, 12, 313], ⟨areaIndex (0, 7, 8), true, ((mkRat (21887) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [30, 18, 310], ⟨areaIndex (1, 2, 4), true, ((mkRat (3641) 10000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [312, 18, 297], ⟨areaIndex (1, 2, 7), true, ((mkRat (749621) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [34, 275, 313], ⟨areaIndex (3, 6, 7), true, ((mkRat (387243) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [34, 36, 308], ⟨areaIndex (3, 7, 9), true, ((mkRat (327747) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [307, 37, 308], ⟨areaIndex (4, 7, 8), true, ((mkRat (71999) 200000))⟩⟩,
    ⟨.relation (.contact 0), [315], ⟨areaIndex (0, 1, 3), true, ((mkRat (490569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [102, 285, 12, 306, 4, 295, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (2409) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [48, 321, 11, 309, 5, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (271739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [281, 313, 12, 11, 316, 282], ⟨areaIndex (0, 2, 6), true, ((mkRat (25973) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [53, 30, 310, 18, 303, 28, 287], ⟨areaIndex (3, 6, 8), true, ((mkRat (16491) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [54, 314, 24, 288, 56, 59], ⟨areaIndex (3, 7, 9), false, ((mkRat (438843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 7, false⟩, [56, 322, 24, 289, 56], ⟨areaIndex (1, 7, 9), false, ((mkRat (53423) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [56, 322, 24, 289, 301, 61], ⟨areaIndex (3, 4, 9), false, ((mkRat (29051) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 322, 24, 289, 304, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (31421) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [61, 323, 34, 287, 48, 85], ⟨areaIndex (0, 7, 8), false, ((mkRat (496003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [329, 308, 36, 34, 4, 316, 317], ⟨areaIndex (0, 2, 8), true, ((mkRat (229647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [329, 308, 36, 34, 295, 320, 288], ⟨areaIndex (1, 2, 8), true, ((mkRat (215013) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [329, 308, 36, 34, 296, 289], ⟨areaIndex (1, 3, 8), true, ((mkRat (117537) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [329, 308, 36, 34, 21, 297, 290], ⟨areaIndex (1, 6, 8), true, ((mkRat (185571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, false⟩, [329, 308, 36, 34, 56, 330], ⟨areaIndex (1, 7, 8), false, ((mkRat (139091) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [329, 308, 36, 34, 325, 312, 291], ⟨areaIndex (2, 6, 8), true, ((mkRat (30291) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [329, 308, 36, 34, 31, 305], ⟨areaIndex (3, 4, 8), true, ((mkRat (46369) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [298, 308, 37, 332, 319, 320, 335], ⟨areaIndex (1, 2, 9), true, ((mkRat (28149) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [298, 308, 37, 332, 301, 296, 336], ⟨areaIndex (1, 3, 9), true, ((mkRat (358361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [298, 308, 37, 332, 310, 297, 337], ⟨areaIndex (1, 6, 9), true, ((mkRat (110539) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [298, 308, 37, 332, 30, 312, 339], ⟨areaIndex (2, 6, 9), true, ((mkRat (27261) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [30, 327, 326], ⟨areaIndex (0, 2, 4), true, ((mkRat (123651) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [312, 327, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (118769) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [333, 11, 12], ⟨areaIndex (6, 7, 8), false, ((mkRat (310003) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [325, 18, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (6129) 20000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [322, 342, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (194777) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [56, 342, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (435683) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 343, 38], ⟨areaIndex (1, 6, 7), true, ((mkRat (203539) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [61, 340, 34], ⟨areaIndex (4, 7, 8), false, ((mkRat (127093) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [86, 1, 85, 324, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (88403) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [346, 12, 334, 11, 333], ⟨areaIndex (0, 2, 6), true, ((mkRat (66067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [348, 304, 319, 349, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (340131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [27, 355, 31, 348, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (289699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [31, 36, 305, 34, 350], ⟨areaIndex (3, 4, 8), true, ((mkRat (93411) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [319, 85, 60, 40, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (17999) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 8⟩), [351, 12, 337, 11, 347], ⟨areaIndex (0, 1, 6), true, ((mkRat (2778) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [31, 24, 322, 358, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (125963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [322, 37, 36, 360, 331], ⟨areaIndex (7, 8, 9), true, ((mkRat (36311) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [31, 12, 34, 326, 357, 11, 352], ⟨areaIndex (0, 3, 6), true, ((mkRat (42169) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [319, 11, 30, 353, 18, 85, 45], ⟨areaIndex (1, 4, 6), true, ((mkRat (178891) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [356, 11, 30, 86, 325, 85, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (28867) 125000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [357, 24, 37, 349, 36, 358, 338], ⟨areaIndex (3, 4, 9), true, ((mkRat (18553) 100000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [31, 354, 85, 325, 86, 30, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (1591) 6250))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [353, 365, 24, 5, 15, 355, 61], ⟨areaIndex (0, 1, 9), true, ((mkRat (128509) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [11, 357, 318, 364, 12, 31, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (41223) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 360, 356, 15, 345, 322, 47], ⟨areaIndex (2, 7, 9), true, ((mkRat (50839) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 361, 85, 36, 86, 37, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (35261) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [30, 354, 326], ⟨areaIndex (0, 2, 4), true, ((mkRat (496873) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [366, 354, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (239847) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [344, 354, 13], ⟨areaIndex (0, 2, 9), true, ((mkRat (361439) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [30, 18, 363], ⟨areaIndex (1, 2, 4), true, ((mkRat (364891) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [31, 355, 56], ⟨areaIndex (1, 4, 7), true, ((mkRat (147087) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [61, 357, 34], ⟨areaIndex (4, 7, 8), false, ((mkRat (253513) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [34, 328, 368], ⟨areaIndex (3, 6, 7), true, ((mkRat (19491) 50000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [34, 36, 361], ⟨areaIndex (3, 7, 9), true, ((mkRat (82811) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [360, 37, 361], ⟨areaIndex (4, 7, 8), true, ((mkRat (364207) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [371], ⟨areaIndex (0, 1, 3), true, ((mkRat (496873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 3, false⟩, [102, 337, 12, 359, 4, 348, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (120451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [48, 377, 11, 362, 5, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (136983) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 2, false⟩, [333, 368, 12, 11, 372, 334], ⟨areaIndex (0, 2, 6), true, ((mkRat (133) 1000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [54, 369, 24, 341, 56, 59], ⟨areaIndex (3, 7, 9), false, ((mkRat (435191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [56, 378, 24, 342, 1, 47, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (10963) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [56, 378, 24, 342, 56], ⟨areaIndex (1, 3, 9), false, ((mkRat (1157) 2500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 7, false⟩, [56, 378, 24, 342, 56], ⟨areaIndex (1, 7, 9), false, ((mkRat (197439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [56, 378, 24, 342, 355, 61], ⟨areaIndex (3, 4, 9), false, ((mkRat (283511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 378, 24, 342, 375, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (63843) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [61, 379, 34, 357, 48, 85], ⟨areaIndex (0, 7, 8), false, ((mkRat (490827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [384, 361, 36, 34, 4, 372, 373], ⟨areaIndex (0, 2, 8), true, ((mkRat (233001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [384, 361, 36, 34, 349, 342], ⟨areaIndex (1, 3, 8), true, ((mkRat (60769) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [384, 361, 36, 34, 21, 351, 343], ⟨areaIndex (1, 6, 8), true, ((mkRat (5859) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, false⟩, [384, 361, 36, 34, 56, 387], ⟨areaIndex (1, 7, 8), false, ((mkRat (137529) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [384, 361, 36, 34, 386, 24], ⟨areaIndex (1, 8, 9), false, ((mkRat (122563) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [376, 361, 37, 389, 355, 349, 392], ⟨areaIndex (1, 3, 9), true, ((mkRat (184599) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [376, 361, 37, 389, 363, 351, 393], ⟨areaIndex (1, 6, 9), true, ((mkRat (22291) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [366, 383, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (6007) 12500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [381, 18, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (306451) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [378, 396, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (396721) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [56, 396, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (212423) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 397, 38], ⟨areaIndex (1, 6, 7), true, ((mkRat (40891) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [86, 1, 85, 380, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (44679) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [398, 12, 391, 11, 390], ⟨areaIndex (0, 2, 6), true, ((mkRat (67601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [399, 375, 374, 400, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (347427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [34, 396, 36, 400, 401], ⟨areaIndex (1, 3, 8), true, ((mkRat (50901) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [31, 36, 365, 34, 401], ⟨areaIndex (3, 4, 8), true, ((mkRat (192531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [395, 385, 37, 367, 370], ⟨areaIndex (1, 4, 9), false, ((mkRat (313273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [378, 37, 36, 389, 388], ⟨areaIndex (7, 8, 9), true, ((mkRat (75271) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [374, 11, 30, 403, 18, 85, 45], ⟨areaIndex (1, 4, 6), true, ((mkRat (44883) 250000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [407, 24, 37, 400, 36, 375, 394], ⟨areaIndex (3, 4, 9), true, ((mkRat (191549) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [30, 404, 382], ⟨areaIndex (0, 2, 4), true, ((mkRat (62771) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [30, 18, 410], ⟨areaIndex (1, 2, 4), true, ((mkRat (91383) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [31, 405, 56], ⟨areaIndex (1, 4, 7), true, ((mkRat (154383) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 9)), [411, 386, 408], ⟨areaIndex (1, 3, 4), false, ((mkRat (146131) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [61, 407, 34], ⟨areaIndex (4, 7, 8), false, ((mkRat (501317) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [34, 36, 409], ⟨areaIndex (3, 7, 9), true, ((mkRat (168271) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [416, 37, 409], ⟨areaIndex (4, 7, 9), false, ((mkRat (10311) 40000))⟩⟩,
    ⟨.relation (.contact 0), [412], ⟨areaIndex (0, 1, 3), true, ((mkRat (62771) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 7, false⟩, [56, 417, 24, 396, 56], ⟨areaIndex (1, 7, 9), false, ((mkRat (22663) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [56, 417, 24, 396, 405, 61], ⟨areaIndex (3, 4, 9), false, ((mkRat (68503) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 417, 24, 396, 414, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (131333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [401, 409, 36, 34, 21, 402, 397], ⟨areaIndex (1, 6, 8), true, ((mkRat (190591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, false⟩, [401, 409, 36, 34, 56, 420], ⟨areaIndex (1, 7, 8), false, ((mkRat (26919) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [401, 409, 36, 34, 61, 418], ⟨areaIndex (4, 7, 8), false, ((mkRat (498789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [425, 409, 37, 422, 405, 400, 406], ⟨areaIndex (1, 3, 9), true, ((mkRat (76607) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [425, 409, 37, 422, 410, 402, 423], ⟨areaIndex (1, 6, 9), true, ((mkRat (225211) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [417, 426, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (812577) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [56, 426, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (411009) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 427, 38], ⟨areaIndex (1, 6, 7), true, ((mkRat (411211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [86, 1, 85, 419, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (450801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [399, 414, 413, 428, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (357539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [34, 426, 36, 428, 429], ⟨areaIndex (1, 3, 8), true, ((mkRat (135267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [31, 36, 411, 34, 429], ⟨areaIndex (3, 4, 8), true, ((mkRat (1603) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [417, 37, 36, 422, 421], ⟨areaIndex (7, 8, 9), true, ((mkRat (158797) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [413, 11, 30, 431, 18, 85, 45], ⟨areaIndex (1, 4, 6), true, ((mkRat (45017) 250000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [434, 24, 37, 428, 36, 414, 424], ⟨areaIndex (3, 4, 9), true, ((mkRat (40329) 200000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [31, 18, 414, 381, 428, 30, 415], ⟨areaIndex (2, 6, 7), true, ((mkRat (54303) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [432, 435, 414, 36, 428, 37, 61], ⟨areaIndex (1, 8, 9), true, ((mkRat (46611) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [30, 18, 436], ⟨areaIndex (1, 2, 4), true, ((mkRat (91517) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [31, 432, 56], ⟨areaIndex (1, 4, 7), true, ((mkRat (32899) 200000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [24, 439, 435], ⟨areaIndex (1, 7, 8), true, ((mkRat (438241) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [34, 36, 435], ⟨areaIndex (3, 7, 9), true, ((mkRat (344797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [56, 443, 24, 426, 56], ⟨areaIndex (1, 3, 9), false, ((mkRat (449247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [56, 443, 24, 426, 432, 61], ⟨areaIndex (3, 4, 9), false, ((mkRat (129763) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 443, 24, 426, 441, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (1367) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [61, 446, 443, 437, 381, 30, 438], ⟨areaIndex (2, 6, 9), true, ((mkRat (143517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 7, false⟩, [61, 446, 443, 437, 61], ⟨areaIndex (4, 7, 9), false, ((mkRat (120203) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [429, 435, 36, 34, 21, 430, 427], ⟨areaIndex (1, 6, 8), true, ((mkRat (97459) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [429, 435, 36, 34, 444, 24], ⟨areaIndex (1, 8, 9), false, ((mkRat (2249) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [429, 435, 36, 34, 381, 438, 447], ⟨areaIndex (2, 6, 8), true, ((mkRat (159851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [429, 435, 36, 34, 61, 448], ⟨areaIndex (4, 7, 8), false, ((mkRat (485161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [452, 435, 37, 446, 432, 428, 433], ⟨areaIndex (1, 3, 9), true, ((mkRat (80583) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [451, 18, 449], ⟨areaIndex (1, 2, 8), true, ((mkRat (447769) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [443, 453, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (105089) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [56, 453, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (391129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [399, 441, 440, 455, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (371903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [440, 442, 454, 441, 54], ⟨areaIndex (1, 4, 8), true, ((mkRat (243059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [34, 453, 36, 455, 456], ⟨areaIndex (1, 3, 8), true, ((mkRat (295701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [36, 458, 37, 459, 450], ⟨areaIndex (3, 4, 8), true, ((mkRat (111393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [443, 37, 36, 446, 445], ⟨areaIndex (7, 8, 9), true, ((mkRat (86271) 500000))⟩⟩,
    ⟨.relation (.six 1 3 4 7 8 9), [461, 457, 37, 455, 446, 459, 444], ⟨areaIndex (4, 7, 8), true, ((mkRat (101713) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [457, 461, 441, 36, 455, 37, 450], ⟨areaIndex (3, 4, 7), true, ((mkRat (10953) 15625))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [457, 461, 441, 36, 455, 37, 61], ⟨areaIndex (1, 8, 9), true, ((mkRat (5009) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [463, 457, 56], ⟨areaIndex (1, 4, 7), true, ((mkRat (185851) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [34, 56, 459], ⟨areaIndex (1, 7, 8), false, ((mkRat (498343) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [24, 464, 461], ⟨areaIndex (1, 7, 8), true, ((mkRat (232951) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [460, 34, 462], ⟨areaIndex (3, 4, 7), true, ((mkRat (361319) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [34, 36, 461], ⟨areaIndex (3, 7, 9), true, ((mkRat (179271) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 7, true⟩, [56, 34, 467, 459, 56], ⟨areaIndex (3, 7, 8), false, ((mkRat (125441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [56, 469, 24, 453, 457, 61], ⟨areaIndex (3, 4, 9), false, ((mkRat (235987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [56, 469, 24, 453, 465, 468], ⟨areaIndex (4, 7, 9), true, ((mkRat (150883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 9, 3, 7, true⟩, [466, 461, 464, 24, 56, 470], ⟨areaIndex (3, 7, 9), false, ((mkRat (388277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 9, false⟩, [473, 461, 36, 34, 471, 472], ⟨areaIndex (4, 8, 9), false, ((mkRat (86801) 1000000))⟩⟩]⟩, .interval 37 474⟩

def mmpm_node_rpmmmpStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rpmmmpStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rpmmmpStage0SignData1 : List SignStep := (mmpm_node_rpmmmpStage0.signs.drop 0).take 8
def mmpm_node_rpmmmpStage0Facts1 : List SFact := mmpm_node_rpmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmpStage0Facts0
theorem mmpm_node_rpmmmpStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts0 mmpm_node_rpmmmpStage0SignData1 = some mmpm_node_rpmmmpStage0Facts1 := by
  decide +kernel

def mmpm_node_rpmmmpStage0SignData2 : List SignStep := (mmpm_node_rpmmmpStage0.signs.drop 8).take 8
def mmpm_node_rpmmmpStage0Facts2 : List SFact := mmpm_node_rpmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmpStage0Facts1
theorem mmpm_node_rpmmmpStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts1 mmpm_node_rpmmmpStage0SignData2 = some mmpm_node_rpmmmpStage0Facts2 := by
  decide +kernel

def mmpm_node_rpmmmpStage0SignData3 : List SignStep := (mmpm_node_rpmmmpStage0.signs.drop 16).take 8
def mmpm_node_rpmmmpStage0Facts3 : List SFact := mmpm_node_rpmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmpStage0Facts2
theorem mmpm_node_rpmmmpStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts2 mmpm_node_rpmmmpStage0SignData3 = some mmpm_node_rpmmmpStage0Facts3 := by
  decide +kernel

def mmpm_node_rpmmmpStage0SignData4 : List SignStep := (mmpm_node_rpmmmpStage0.signs.drop 24).take 8
def mmpm_node_rpmmmpStage0Facts4 : List SFact := mmpm_node_rpmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmpStage0Facts3
theorem mmpm_node_rpmmmpStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts3 mmpm_node_rpmmmpStage0SignData4 = some mmpm_node_rpmmmpStage0Facts4 := by
  decide +kernel

def mmpm_node_rpmmmpStage0SignData5 : List SignStep := (mmpm_node_rpmmmpStage0.signs.drop 32).take 1
def mmpm_node_rpmmmpStage0Facts5 : List SFact := mmpm_node_rpmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmpStage0Facts4
theorem mmpm_node_rpmmmpStage0Signs5_checked :
    replaySigns .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts4 mmpm_node_rpmmmpStage0SignData5 = some mmpm_node_rpmmmpStage0Facts5 := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts0 mmpm_node_rpmmmpStage0.signs = some mmpm_node_rpmmmpStage0Facts5 := by
  let chunks := mmpm_node_rpmmmpStage0SignData1 ++ (mmpm_node_rpmmmpStage0SignData2 ++ (mmpm_node_rpmmmpStage0SignData3 ++ (mmpm_node_rpmmmpStage0SignData4 ++ (mmpm_node_rpmmmpStage0SignData5))))
  have hSteps : chunks = mmpm_node_rpmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts0 steps = some mmpm_node_rpmmmpStage0Facts5)
    hSteps (replaySigns_compose mmpm_node_rpmmmpStage0Signs1_checked (replaySigns_compose mmpm_node_rpmmmpStage0Signs2_checked (replaySigns_compose mmpm_node_rpmmmpStage0Signs3_checked (replaySigns_compose mmpm_node_rpmmmpStage0Signs4_checked (mmpm_node_rpmmmpStage0Signs5_checked)))))

theorem mmpm_node_rpmmmpStage0Seeds0_checked :
    (listSlice mmpm_node_rpmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Seeds1_checked :
    (listSlice mmpm_node_rpmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Seeds2_checked :
    (listSlice mmpm_node_rpmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Seeds3_checked :
    (listSlice mmpm_node_rpmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Seeds4_checked :
    (listSlice mmpm_node_rpmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Seeds5_checked :
    (listSlice mmpm_node_rpmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Seeds6_checked :
    (listSlice mmpm_node_rpmmmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Seeds7_checked :
    (listSlice mmpm_node_rpmmmpStage0.area.seeds (56,7)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Seeds_checked : mmpm_node_rpmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmpStage0Seeds0_checked, mmpm_node_rpmmmpStage0Seeds1_checked, mmpm_node_rpmmmpStage0Seeds2_checked, mmpm_node_rpmmmpStage0Seeds3_checked, mmpm_node_rpmmmpStage0Seeds4_checked, mmpm_node_rpmmmpStage0Seeds5_checked, mmpm_node_rpmmmpStage0Seeds6_checked, mmpm_node_rpmmmpStage0Seeds7_checked]

def mmpm_node_rpmmmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨18, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (2616218543) 6250000000))⟩,
    ⟨47, true, ((mkRat (40383) 62500))⟩,
    ⟨48, true, ((mkRat (2616218543) 6250000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (916791) 1000000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨17, false, ((mkRat (916791) 1000000))⟩,
    ⟨18, false, ((mkRat (410954316123) 500000000000))⟩,
    ⟨23, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨24, false, ((mkRat (916791) 1000000))⟩,
    ⟨27, false, ((mkRat (916791) 1000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨78, false, ((mkRat (57994315693) 100000000000))⟩,
    ⟨127, false, ((mkRat (993076262319) 1000000000000))⟩,
    ⟨134, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨178, false, ((mkRat (314549183877) 500000000000))⟩,
    ⟨237, false, ((mkRat (272145920151) 500000000000))⟩,
    ⟨247, false, ((mkRat (449281) 500000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨478, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨38, false, ((mkRat (269683) 500000))⟩,
    ⟨16, true, ((mkRat (101981) 1000000))⟩,
    ⟨46, true, ((mkRat (170739) 1000000))⟩,
    ⟨134, true, ((mkRat (221103) 1000000))⟩,
    ⟨139, true, ((mkRat (131901) 1000000))⟩,
    ⟨234, true, ((mkRat (7449) 31250))⟩,
    ⟨239, true, ((mkRat (100279) 1000000))⟩,
    ⟨139, true, ((mkRat (78169) 500000))⟩,
    ⟨138, true, ((mkRat (138007) 1000000))⟩,
    ⟨348, true, ((mkRat (7983) 62500))⟩,
    ⟨134, true, ((mkRat (48031) 200000))⟩,
    ⟨349, true, ((mkRat (33341) 250000))⟩,
    ⟨479, true, ((mkRat (3147) 31250))⟩,
    ⟨789, true, ((mkRat (24053) 250000))⟩,
    ⟨36, true, ((mkRat (80537) 500000))⟩,
    ⟨146, true, ((mkRat (26011) 200000))⟩,
    ⟨346, true, ((mkRat (160123) 1000000))⟩,
    ⟨169, true, ((mkRat (102623) 1000000))⟩,
    ⟨349, true, ((mkRat (16903) 125000))⟩,
    ⟨267, true, ((mkRat (104123) 500000))⟩,
    ⟨19, true, ((mkRat (12291) 62500))⟩,
    ⟨678, true, ((mkRat (61177) 500000))⟩,
    ⟨139, true, ((mkRat (100723) 500000))⟩,
    ⟨279, true, ((mkRat (147021) 1000000))⟩,
    ⟨189, true, ((mkRat (23853) 200000))⟩,
    ⟨17, true, ((mkRat (5979) 15625))⟩,
    ⟨27, true, ((mkRat (197123) 500000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨38, true, ((mkRat (43229) 200000))⟩,
    ⟨78, true, ((mkRat (154177) 500000))⟩,
    ⟨124, true, ((mkRat (63211) 200000))⟩,
    ⟨129, true, ((mkRat (288623) 1000000))⟩,
    ⟨167, true, ((mkRat (288623) 1000000))⟩,
    ⟨178, true, ((mkRat (308477) 1000000))⟩,
    ⟨367, true, ((mkRat (154177) 500000))⟩,
    ⟨379, true, ((mkRat (70553) 250000))⟩,
    ⟨236, true, ((mkRat (57023) 500000))⟩,
    ⟨368, true, ((mkRat (54507) 500000))⟩,
    ⟨689, true, ((mkRat (30773) 250000))⟩,
    ⟨16, true, ((mkRat (27329) 250000))⟩,
    ⟨46, true, ((mkRat (112959) 500000))⟩,
    ⟨38, false, ((mkRat (127503) 250000))⟩,
    ⟨478, true, ((mkRat (61877) 200000))⟩,
    ⟨789, true, ((mkRat (52487) 500000))⟩,
    ⟨39, false, ((mkRat (820649) 1000000))⟩,
    ⟨18, false, ((mkRat (164381) 200000))⟩,
    ⟨479, true, ((mkRat (25259) 250000))⟩,
    ⟨28, true, ((mkRat (44249) 250000))⟩,
    ⟨78, false, ((mkRat (578043) 1000000))⟩,
    ⟨129, true, ((mkRat (72291) 200000))⟩,
    ⟨169, true, ((mkRat (69357) 500000))⟩,
    ⟨269, true, ((mkRat (57467) 500000))⟩,
    ⟨379, false, ((mkRat (285577) 500000))⟩,
    ⟨128, true, ((mkRat (359999) 1000000))⟩,
    ⟨138, true, ((mkRat (145803) 1000000))⟩,
    ⟨168, true, ((mkRat (16537) 125000))⟩,
    ⟨268, true, ((mkRat (129529) 1000000))⟩,
    ⟨348, true, ((mkRat (135021) 1000000))⟩,
    ⟨129, true, ((mkRat (192571) 500000))⟩,
    ⟨139, true, ((mkRat (126029) 500000))⟩,
    ⟨169, true, ((mkRat (31237) 200000))⟩,
    ⟨269, true, ((mkRat (1846) 15625))⟩,
    ⟨349, true, ((mkRat (136441) 1000000))⟩,
    ⟨18, true, ((mkRat (83653) 250000))⟩,
    ⟨24, true, ((mkRat (205959) 500000))⟩,
    ⟨29, true, ((mkRat (19009) 62500))⟩,
    ⟨89, true, ((mkRat (77273) 250000))⟩,
    ⟨123, true, ((mkRat (150023) 500000))⟩,
    ⟨167, true, ((mkRat (68437) 200000))⟩,
    ⟨379, true, ((mkRat (145487) 500000))⟩,
    ⟨16, true, ((mkRat (115399) 1000000))⟩,
    ⟨134, true, ((mkRat (24897) 100000))⟩,
    ⟨38, true, ((mkRat (231423) 1000000))⟩,
    ⟨348, true, ((mkRat (18241) 125000))⟩,
    ⟨234, true, ((mkRat (257507) 1000000))⟩,
    ⟨49, true, ((mkRat (48429) 200000))⟩,
    ⟨349, true, ((mkRat (143663) 1000000))⟩,
    ⟨134, true, ((mkRat (54151) 200000))⟩,
    ⟨479, true, ((mkRat (101943) 1000000))⟩,
    ⟨789, true, ((mkRat (11259) 100000))⟩,
    ⟨36, true, ((mkRat (21623) 125000))⟩,
    ⟨146, true, ((mkRat (145011) 1000000))⟩,
    ⟨346, true, ((mkRat (38233) 200000))⟩,
    ⟨12, false, ((mkRat (153489) 200000))⟩,
    ⟨267, true, ((mkRat (218097) 1000000))⟩,
    ⟨19, true, ((mkRat (41697) 200000))⟩,
    ⟨678, true, ((mkRat (34621) 250000))⟩,
    ⟨279, true, ((mkRat (154879) 1000000))⟩,
    ⟨17, true, ((mkRat (78897) 200000))⟩,
    ⟨27, true, ((mkRat (404097) 1000000))⟩,
    ⟨38, true, ((mkRat (46869) 200000))⟩,
    ⟨49, true, ((mkRat (271187) 1000000))⟩,
    ⟨78, true, ((mkRat (81121) 250000))⟩,
    ⟨124, true, ((mkRat (331011) 1000000))⟩,
    ⟨478, false, ((mkRat (284243) 500000))⟩,
    ⟨367, true, ((mkRat (170249) 500000))⟩,
    ⟨379, true, ((mkRat (29859) 100000))⟩,
    ⟨29, false, ((mkRat (404321) 500000))⟩,
    ⟨236, true, ((mkRat (116427) 1000000))⟩,
    ⟨368, true, ((mkRat (2273) 20000))⟩,
    ⟨689, true, ((mkRat (67369) 500000))⟩,
    ⟨46, true, ((mkRat (58867) 250000))⟩,
    ⟨38, false, ((mkRat (246941) 500000))⟩,
    ⟨478, true, ((mkRat (80417) 250000))⟩,
    ⟨789, true, ((mkRat (579) 5000))⟩,
    ⟨26, true, ((mkRat (9349) 100000))⟩,
    ⟨39, false, ((mkRat (410061) 500000))⟩,
    ⟨379, false, ((mkRat (516899) 1000000))⟩,
    ⟨29, false, ((mkRat (793879) 1000000))⟩,
    ⟨479, true, ((mkRat (102731) 1000000))⟩,
    ⟨78, false, ((mkRat (223) 400))⟩,
    ⟨169, true, ((mkRat (156571) 1000000))⟩,
    ⟨269, true, ((mkRat (118239) 1000000))⟩,
    ⟨28, true, ((mkRat (186961) 1000000))⟩,
    ⟨128, true, ((mkRat (96559) 250000))⟩,
    ⟨138, true, ((mkRat (170213) 1000000))⟩,
    ⟨168, true, ((mkRat (14927) 100000))⟩,
    ⟨268, true, ((mkRat (27009) 200000))⟩,
    ⟨348, true, ((mkRat (150711) 1000000))⟩,
    ⟨129, true, ((mkRat (100093) 250000))⟩,
    ⟨139, true, ((mkRat (13819) 50000))⟩,
    ⟨169, true, ((mkRat (44509) 250000))⟩,
    ⟨269, true, ((mkRat (60531) 500000))⟩,
    ⟨24, true, ((mkRat (210979) 500000))⟩,
    ⟨27, true, ((mkRat (404587) 1000000))⟩,
    ⟨678, false, ((mkRat (743) 2000))⟩,
    ⟨89, true, ((mkRat (160369) 500000))⟩,
    ⟨123, true, ((mkRat (302427) 1000000))⟩,
    ⟨167, true, ((mkRat (91009) 250000))⟩,
    ⟨478, false, ((mkRat (563703) 1000000))⟩,
    ⟨379, true, ((mkRat (1509) 5000))⟩,
    ⟨26, true, ((mkRat (98679) 1000000))⟩,
    ⟨38, true, ((mkRat (30703) 125000))⟩,
    ⟨234, true, ((mkRat (327) 1250))⟩,
    ⟨138, true, ((mkRat (174589) 1000000))⟩,
    ⟨349, true, ((mkRat (150101) 1000000))⟩,
    ⟨134, true, ((mkRat (282729) 1000000))⟩,
    ⟨16, true, ((mkRat (128499) 1000000))⟩,
    ⟨479, true, ((mkRat (12883) 125000))⟩,
    ⟨789, true, ((mkRat (121497) 1000000))⟩,
    ⟨36, true, ((mkRat (5569) 31250))⟩,
    ⟨146, true, ((mkRat (9233) 62500))⟩,
    ⟨346, true, ((mkRat (96739) 500000))⟩,
    ⟨12, false, ((mkRat (187297) 250000))⟩,
    ⟨267, true, ((mkRat (223837) 1000000))⟩,
    ⟨19, true, ((mkRat (107557) 500000))⟩,
    ⟨678, true, ((mkRat (17851) 125000))⟩,
    ⟨279, true, ((mkRat (162937) 1000000))⟩,
    ⟨189, true, ((mkRat (16649) 125000))⟩,
    ⟨13, false, ((mkRat (457847) 500000))⟩,
    ⟨17, true, ((mkRat (200557) 500000))⟩,
    ⟨27, true, ((mkRat (103879) 250000))⟩,
    ⟨29, true, ((mkRat (312741) 1000000))⟩,
    ⟨49, true, ((mkRat (34769) 125000))⟩,
    ⟨78, true, ((mkRat (41101) 125000))⟩,
    ⟨124, true, ((mkRat (10429) 31250))⟩,
    ⟨178, true, ((mkRat (347689) 1000000))⟩,
    ⟨367, true, ((mkRat (174729) 500000))⟩,
    ⟨379, true, ((mkRat (307497) 1000000))⟩,
    ⟨236, true, ((mkRat (116697) 1000000))⟩,
    ⟨368, true, ((mkRat (58137) 500000))⟩,
    ⟨689, true, ((mkRat (1719) 12500))⟩,
    ⟨46, true, ((mkRat (239657) 1000000))⟩,
    ⟨38, false, ((mkRat (244779) 500000))⟩,
    ⟨478, true, ((mkRat (2031) 6250))⟩,
    ⟨26, true, ((mkRat (50251) 500000))⟩,
    ⟨39, false, ((mkRat (819487) 1000000))⟩,
    ⟨379, false, ((mkRat (251559) 500000))⟩,
    ⟨18, false, ((mkRat (20537) 25000))⟩,
    ⟨29, false, ((mkRat (786151) 1000000))⟩,
    ⟨479, true, ((mkRat (103653) 1000000))⟩,
    ⟨78, false, ((mkRat (552101) 1000000))⟩,
    ⟨28, true, ((mkRat (96617) 500000))⟩,
    ⟨128, true, ((mkRat (392913) 1000000))⟩,
    ⟨138, true, ((mkRat (44843) 250000))⟩,
    ⟨168, true, ((mkRat (79409) 500000))⟩,
    ⟨268, true, ((mkRat (34327) 250000))⟩,
    ⟨348, true, ((mkRat (156029) 1000000))⟩,
    ⟨129, true, ((mkRat (25253) 62500))⟩,
    ⟨139, true, ((mkRat (35819) 125000))⟩,
    ⟨169, true, ((mkRat (185453) 1000000))⟩,
    ⟨269, true, ((mkRat (30683) 250000))⟩,
    ⟨24, true, ((mkRat (433159) 1000000))⟩,
    ⟨27, true, ((mkRat (417339) 1000000))⟩,
    ⟨678, false, ((mkRat (366101) 1000000))⟩,
    ⟨89, true, ((mkRat (1011) 3125))⟩,
    ⟨123, true, ((mkRat (302697) 1000000))⟩,
    ⟨167, true, ((mkRat (371453) 1000000))⟩,
    ⟨478, false, ((mkRat (111677) 200000))⟩,
    ⟨26, true, ((mkRat (102849) 1000000))⟩,
    ⟨38, true, ((mkRat (125219) 500000))⟩,
    ⟨234, true, ((mkRat (32881) 125000))⟩,
    ⟨138, true, ((mkRat (45313) 250000))⟩,
    ⟨349, true, ((mkRat (153043) 1000000))⟩,
    ⟨134, true, ((mkRat (142489) 500000))⟩,
    ⟨16, true, ((mkRat (134703) 1000000))⟩,
    ⟨789, true, ((mkRat (1549) 12500))⟩,
    ⟨36, true, ((mkRat (181489) 1000000))⟩,
    ⟨146, true, ((mkRat (37169) 250000))⟩,
    ⟨346, true, ((mkRat (193841) 1000000))⟩,
    ⟨12, false, ((mkRat (746043) 1000000))⟩,
    ⟨267, true, ((mkRat (2837) 12500))⟩,
    ⟨19, true, ((mkRat (218067) 1000000))⟩,
    ⟨678, true, ((mkRat (144273) 1000000))⟩,
    ⟨279, true, ((mkRat (169037) 1000000))⟩,
    ⟨189, true, ((mkRat (67193) 500000))⟩,
    ⟨13, false, ((mkRat (182689) 200000))⟩,
    ⟨17, true, ((mkRat (404067) 1000000))⟩,
    ⟨27, true, ((mkRat (422809) 1000000))⟩,
    ⟨29, true, ((mkRat (318581) 1000000))⟩,
    ⟨49, true, ((mkRat (281729) 1000000))⟩,
    ⟨78, true, ((mkRat (330273) 1000000))⟩,
    ⟨124, true, ((mkRat (83669) 250000))⟩,
    ⟨178, true, ((mkRat (175653) 500000))⟩,
    ⟨367, true, ((mkRat (353547) 1000000))⟩,
    ⟨379, true, ((mkRat (1937) 6250))⟩,
    ⟨236, true, ((mkRat (116739) 1000000))⟩,
    ⟨368, true, ((mkRat (58789) 500000))⟩,
    ⟨689, true, ((mkRat (34537) 250000))⟩,
    ⟨46, true, ((mkRat (15143) 62500))⟩,
    ⟨38, false, ((mkRat (488093) 1000000))⟩,
    ⟨478, true, ((mkRat (81519) 250000))⟩,
    ⟨26, true, ((mkRat (10377) 100000))⟩,
    ⟨379, false, ((mkRat (31237) 62500))⟩,
    ⟨18, false, ((mkRat (820597) 1000000))⟩,
    ⟨29, false, ((mkRat (392307) 500000))⟩,
    ⟨39, false, ((mkRat (409121) 500000))⟩,
    ⟨479, true, ((mkRat (3247) 31250))⟩,
    ⟨78, false, ((mkRat (546099) 1000000))⟩,
    ⟨28, true, ((mkRat (39269) 200000))⟩,
    ⟨128, true, ((mkRat (6162) 15625))⟩,
    ⟨138, true, ((mkRat (91229) 500000))⟩,
    ⟨168, true, ((mkRat (162017) 1000000))⟩,
    ⟨268, true, ((mkRat (138363) 1000000))⟩,
    ⟨348, true, ((mkRat (31523) 200000))⟩,
    ⟨129, true, ((mkRat (405629) 1000000))⟩,
    ⟨139, true, ((mkRat (36301) 125000))⟩,
    ⟨169, true, ((mkRat (94131) 500000))⟩,
    ⟨269, true, ((mkRat (15469) 125000))⟩,
    ⟨24, true, ((mkRat (219529) 500000))⟩,
    ⟨27, true, ((mkRat (42373) 100000))⟩,
    ⟨678, false, ((mkRat (360099) 1000000))⟩,
    ⟨89, true, ((mkRat (81037) 250000))⟩,
    ⟨123, true, ((mkRat (302739) 1000000))⟩,
    ⟨167, true, ((mkRat (187131) 500000))⟩,
    ⟨478, false, ((mkRat (556799) 1000000))⟩,
    ⟨26, true, ((mkRat (52799) 500000))⟩,
    ⟨38, true, ((mkRat (251873) 1000000))⟩,
    ⟨234, true, ((mkRat (263313) 1000000))⟩,
    ⟨138, true, ((mkRat (22897) 125000))⟩,
    ⟨349, true, ((mkRat (38553) 250000))⟩,
    ⟨134, true, ((mkRat (285737) 1000000))⟩,
    ⟨16, true, ((mkRat (277) 2000))⟩,
    ⟨789, true, ((mkRat (124691) 1000000))⟩,
    ⟨36, true, ((mkRat (18271) 100000))⟩,
    ⟨146, true, ((mkRat (9317) 62500))⟩,
    ⟨346, true, ((mkRat (193901) 1000000))⟩,
    ⟨12, false, ((mkRat (149) 200))⟩,
    ⟨267, true, ((mkRat (228919) 1000000))⟩,
    ⟨19, true, ((mkRat (219299) 1000000))⟩,
    ⟨678, true, ((mkRat (144729) 1000000))⟩,
    ⟨279, true, ((mkRat (171993) 1000000))⟩,
    ⟨189, true, ((mkRat (5391) 40000))⟩,
    ⟨13, false, ((mkRat (456343) 500000))⟩,
    ⟨17, true, ((mkRat (405299) 1000000))⟩,
    ⟨24, true, ((mkRat (220443) 500000))⟩,
    ⟨27, true, ((mkRat (427517) 1000000))⟩,
    ⟨49, true, ((mkRat (284143) 1000000))⟩,
    ⟨78, true, ((mkRat (330729) 1000000))⟩,
    ⟨124, true, ((mkRat (10471) 31250))⟩,
    ⟨127, true, ((mkRat (696181) 1000000))⟩,
    ⟨178, true, ((mkRat (176233) 500000))⟩,
    ⟨367, true, ((mkRat (355307) 1000000))⟩,
    ⟨379, true, ((mkRat (310691) 1000000))⟩,
    ⟨236, true, ((mkRat (11677) 100000))⟩,
    ⟨368, true, ((mkRat (118057) 1000000))⟩,
    ⟨689, true, ((mkRat (27657) 200000))⟩,
    ⟨46, true, ((mkRat (60817) 250000))⟩,
    ⟨38, false, ((mkRat (487637) 1000000))⟩,
    ⟨478, true, ((mkRat (326423) 1000000))⟩,
    ⟨26, true, ((mkRat (53121) 500000))⟩,
    ⟨379, false, ((mkRat (249181) 500000))⟩,
    ⟨18, false, ((mkRat (164059) 200000))⟩,
    ⟨29, false, ((mkRat (784107) 1000000))⟩,
    ⟨39, false, ((mkRat (408899) 500000))⟩,
    ⟨479, true, ((mkRat (6499) 62500))⟩,
    ⟨28, true, ((mkRat (198371) 1000000))⟩,
    ⟨78, false, ((mkRat (544309) 1000000))⟩,
    ⟨128, true, ((mkRat (2471) 6250))⟩,
    ⟨138, true, ((mkRat (183701) 1000000))⟩,
    ⟨168, true, ((mkRat (163263) 1000000))⟩,
    ⟨268, true, ((mkRat (139001) 1000000))⟩,
    ⟨348, true, ((mkRat (31657) 200000))⟩,
    ⟨129, true, ((mkRat (81329) 200000))⟩,
    ⟨139, true, ((mkRat (36473) 125000))⟩,
    ⟨169, true, ((mkRat (94667) 500000))⟩,
    ⟨269, true, ((mkRat (31073) 250000))⟩,
    ⟨24, true, ((mkRat (44251) 100000))⟩,
    ⟨27, true, ((mkRat (428161) 1000000))⟩,
    ⟨678, false, ((mkRat (358309) 1000000))⟩,
    ⟨89, true, ((mkRat (64857) 200000))⟩,
    ⟨123, true, ((mkRat (30277) 100000))⟩,
    ⟨137, true, ((mkRat (27819) 40000))⟩,
    ⟨167, true, ((mkRat (187667) 500000))⟩,
    ⟨478, false, ((mkRat (556129) 1000000))⟩,
    ⟨26, true, ((mkRat (13381) 125000))⟩,
    ⟨38, true, ((mkRat (789) 3125))⟩,
    ⟨234, true, ((mkRat (32927) 125000))⟩,
    ⟨138, true, ((mkRat (184233) 1000000))⟩,
    ⟨349, true, ((mkRat (38719) 250000))⟩,
    ⟨134, true, ((mkRat (143027) 500000))⟩,
    ⟨16, true, ((mkRat (69897) 500000))⟩,
    ⟨789, true, ((mkRat (124921) 1000000))⟩,
    ⟨36, true, ((mkRat (91603) 500000))⟩,
    ⟨146, true, ((mkRat (149237) 1000000))⟩,
    ⟨346, true, ((mkRat (12121) 62500))⟩,
    ⟨12, false, ((mkRat (744551) 1000000))⟩,
    ⟨267, true, ((mkRat (229959) 1000000))⟩,
    ⟨19, true, ((mkRat (3436) 15625))⟩,
    ⟨678, true, ((mkRat (144893) 1000000))⟩,
    ⟨279, true, ((mkRat (43359) 250000))⟩,
    ⟨189, true, ((mkRat (33769) 250000))⟩,
    ⟨13, false, ((mkRat (912369) 1000000))⟩,
    ⟨17, true, ((mkRat (25369) 62500))⟩,
    ⟨24, true, ((mkRat (110829) 250000))⟩,
    ⟨27, true, ((mkRat (430007) 1000000))⟩,
    ⟨49, true, ((mkRat (285251) 1000000))⟩,
    ⟨78, true, ((mkRat (330893) 1000000))⟩,
    ⟨124, true, ((mkRat (335237) 1000000))⟩,
    ⟨127, true, ((mkRat (698293) 1000000))⟩,
    ⟨178, true, ((mkRat (352997) 1000000))⟩,
    ⟨367, true, ((mkRat (7119) 20000))⟩,
    ⟨379, true, ((mkRat (310921) 1000000))⟩,
    ⟨236, true, ((mkRat (58391) 500000))⟩,
    ⟨368, true, ((mkRat (118279) 1000000))⟩,
    ⟨689, true, ((mkRat (1729) 12500))⟩,
    ⟨46, true, ((mkRat (48733) 200000))⟩,
    ⟨38, false, ((mkRat (487473) 1000000))⟩,
    ⟨478, true, ((mkRat (81637) 250000))⟩,
    ⟨26, true, ((mkRat (107363) 1000000))⟩,
    ⟨379, false, ((mkRat (248721) 500000))⟩,
    ⟨18, false, ((mkRat (102521) 125000))⟩,
    ⟨29, false, ((mkRat (195977) 250000))⟩,
    ⟨39, false, ((mkRat (163523) 200000))⟩,
    ⟨479, true, ((mkRat (13001) 125000))⟩,
    ⟨28, true, ((mkRat (199417) 1000000))⟩,
    ⟨78, false, ((mkRat (8493) 15625))⟩,
    ⟨128, true, ((mkRat (79227) 200000))⟩,
    ⟨138, true, ((mkRat (92287) 500000))⟩,
    ⟨168, true, ((mkRat (81897) 500000))⟩,
    ⟨268, true, ((mkRat (27869) 200000))⟩,
    ⟨348, true, ((mkRat (79351) 500000))⟩,
    ⟨129, true, ((mkRat (407339) 1000000))⟩,
    ⟨139, true, ((mkRat (58561) 200000))⟩,
    ⟨169, true, ((mkRat (189769) 1000000))⟩,
    ⟨269, true, ((mkRat (12457) 100000))⟩,
    ⟨24, true, ((mkRat (111007) 250000))⟩,
    ⟨27, true, ((mkRat (215161) 500000))⟩,
    ⟨678, false, ((mkRat (22347) 62500))⟩,
    ⟨89, true, ((mkRat (2027) 6250))⟩,
    ⟨123, true, ((mkRat (151391) 500000))⟩,
    ⟨137, true, ((mkRat (348363) 500000))⟩,
    ⟨167, true, ((mkRat (375769) 1000000))⟩,
    ⟨478, false, ((mkRat (8683) 15625))⟩,
    ⟨26, true, ((mkRat (53873) 500000))⟩,
    ⟨38, true, ((mkRat (252857) 1000000))⟩,
    ⟨234, true, ((mkRat (131729) 500000))⟩,
    ⟨138, true, ((mkRat (184999) 1000000))⟩,
    ⟨349, true, ((mkRat (77609) 500000))⟩,
    ⟨134, true, ((mkRat (143093) 500000))⟩,
    ⟨16, true, ((mkRat (140341) 1000000))⟩,
    ⟨789, true, ((mkRat (125001) 1000000))⟩,
    ⟨36, true, ((mkRat (4587) 25000))⟩,
    ⟨146, true, ((mkRat (29863) 200000))⟩,
    ⟨346, true, ((mkRat (3879) 20000))⟩,
    ⟨12, false, ((mkRat (186091) 250000))⟩,
    ⟨267, true, ((mkRat (230457) 1000000))⟩,
    ⟨19, true, ((mkRat (13763) 62500))⟩,
    ⟨678, true, ((mkRat (144969) 1000000))⟩,
    ⟨279, true, ((mkRat (87011) 500000))⟩,
    ⟨189, true, ((mkRat (135269) 1000000))⟩,
    ⟨13, false, ((mkRat (912237) 1000000))⟩,
    ⟨17, true, ((mkRat (6347) 15625))⟩,
    ⟨24, true, ((mkRat (444411) 1000000))⟩,
    ⟨27, true, ((mkRat (431203) 1000000))⟩,
    ⟨49, true, ((mkRat (17861) 62500))⟩,
    ⟨78, true, ((mkRat (330969) 1000000))⟩,
    ⟨124, true, ((mkRat (67063) 200000))⟩,
    ⟨127, true, ((mkRat (349613) 500000))⟩,
    ⟨178, true, ((mkRat (35327) 100000))⟩,
    ⟨367, true, ((mkRat (44531) 125000))⟩,
    ⟨379, true, ((mkRat (311001) 1000000))⟩,
    ⟨236, true, ((mkRat (116787) 1000000))⟩,
    ⟨368, true, ((mkRat (59201) 500000))⟩,
    ⟨689, true, ((mkRat (13833) 100000))⟩,
    ⟨46, true, ((mkRat (48777) 200000))⟩,
    ⟨38, false, ((mkRat (487397) 1000000))⟩,
    ⟨478, true, ((mkRat (163303) 500000))⟩,
    ⟨26, true, ((mkRat (107897) 1000000))⟩,
    ⟨379, false, ((mkRat (248407) 500000))⟩,
    ⟨18, false, ((mkRat (410057) 500000))⟩,
    ⟨29, false, ((mkRat (195957) 250000))⟩,
    ⟨39, false, ((mkRat (408769) 500000))⟩,
    ⟨479, true, ((mkRat (6501) 62500))⟩,
    ⟨28, true, ((mkRat (12497) 62500))⟩,
    ⟨78, false, ((mkRat (271541) 500000))⟩,
    ⟨128, true, ((mkRat (79313) 200000))⟩,
    ⟨138, true, ((mkRat (185233) 1000000))⟩,
    ⟨168, true, ((mkRat (82023) 500000))⟩,
    ⟨268, true, ((mkRat (69761) 500000))⟩,
    ⟨348, true, ((mkRat (158967) 1000000))⟩,
    ⟨129, true, ((mkRat (407681) 1000000))⟩,
    ⟨139, true, ((mkRat (293541) 1000000))⟩,
    ⟨169, true, ((mkRat (18997) 100000))⟩,
    ⟨269, true, ((mkRat (124711) 1000000))⟩,
    ⟨24, true, ((mkRat (222391) 500000))⟩,
    ⟨27, true, ((mkRat (215677) 500000))⟩,
    ⟨678, false, ((mkRat (178541) 500000))⟩,
    ⟨89, true, ((mkRat (32433) 100000))⟩,
    ⟨123, true, ((mkRat (302787) 1000000))⟩,
    ⟨137, true, ((mkRat (348771) 500000))⟩,
    ⟨167, true, ((mkRat (37597) 100000))⟩,
    ⟨478, false, ((mkRat (555447) 1000000))⟩,
    ⟨26, true, ((mkRat (108107) 1000000))⟩,
    ⟨38, true, ((mkRat (253097) 1000000))⟩,
    ⟨234, true, ((mkRat (10539) 40000))⟩,
    ⟨138, true, ((mkRat (185523) 1000000))⟩,
    ⟨349, true, ((mkRat (155403) 1000000))⟩,
    ⟨134, true, ((mkRat (35781) 125000))⟩,
    ⟨16, true, ((mkRat (35161) 250000))⟩,
    ⟨789, true, ((mkRat (125037) 1000000))⟩,
    ⟨36, true, ((mkRat (5739) 31250))⟩,
    ⟨146, true, ((mkRat (74677) 500000))⟩,
    ⟨346, true, ((mkRat (48489) 250000))⟩,
    ⟨12, false, ((mkRat (744277) 1000000))⟩,
    ⟨267, true, ((mkRat (115357) 500000))⟩,
    ⟨19, true, ((mkRat (110183) 500000))⟩,
    ⟨678, true, ((mkRat (145011) 1000000))⟩,
    ⟨279, true, ((mkRat (174297) 1000000))⟩,
    ⟨189, true, ((mkRat (27077) 200000))⟩,
    ⟨13, false, ((mkRat (36487) 40000))⟩,
    ⟨17, true, ((mkRat (203183) 500000))⟩,
    ⟨24, true, ((mkRat (6953) 15625))⟩,
    ⟨27, true, ((mkRat (431821) 1000000))⟩,
    ⟨49, true, ((mkRat (143019) 500000))⟩,
    ⟨78, true, ((mkRat (331011) 1000000))⟩,
    ⟨124, true, ((mkRat (167677) 500000))⟩,
    ⟨127, true, ((mkRat (174921) 250000))⟩,
    ⟨178, true, ((mkRat (176711) 500000))⟩,
    ⟨367, true, ((mkRat (356413) 1000000))⟩,
    ⟨379, true, ((mkRat (311037) 1000000))⟩,
    ⟨236, true, ((mkRat (116789) 1000000))⟩,
    ⟨368, true, ((mkRat (14809) 125000))⟩,
    ⟨689, true, ((mkRat (69167) 500000))⟩,
    ⟨46, true, ((mkRat (12201) 50000))⟩,
    ⟨38, false, ((mkRat (97471) 200000))⟩,
    ⟨478, true, ((mkRat (163319) 500000))⟩,
    ⟨26, true, ((mkRat (108187) 1000000))⟩,
    ⟨379, false, ((mkRat (99301) 200000))⟩,
    ⟨18, false, ((mkRat (820089) 1000000))⟩,
    ⟨29, false, ((mkRat (783791) 1000000))⟩,
    ⟨39, false, ((mkRat (408751) 500000))⟩,
    ⟨479, true, ((mkRat (5201) 50000))⟩,
    ⟨28, true, ((mkRat (200251) 1000000))⟩,
    ⟨78, false, ((mkRat (542783) 1000000))⟩,
    ⟨128, true, ((mkRat (396777) 1000000))⟩,
    ⟨138, true, ((mkRat (185639) 1000000))⟩,
    ⟨168, true, ((mkRat (82083) 500000))⟩,
    ⟨268, true, ((mkRat (34903) 250000))⟩,
    ⟨348, true, ((mkRat (159101) 1000000))⟩,
    ⟨129, true, ((mkRat (407857) 1000000))⟩,
    ⟨139, true, ((mkRat (73499) 250000))⟩,
    ⟨169, true, ((mkRat (19007) 100000))⟩,
    ⟨269, true, ((mkRat (62393) 500000))⟩,
    ⟨24, true, ((mkRat (445207) 1000000))⟩,
    ⟨27, true, ((mkRat (431901) 1000000))⟩,
    ⟨678, false, ((mkRat (356783) 1000000))⟩,
    ⟨89, true, ((mkRat (162167) 500000))⟩,
    ⟨123, true, ((mkRat (302789) 1000000))⟩,
    ⟨137, true, ((mkRat (698033) 1000000))⟩,
    ⟨167, true, ((mkRat (37607) 100000))⟩,
    ⟨478, false, ((mkRat (555313) 1000000))⟩,
    ⟨26, true, ((mkRat (13539) 125000))⟩,
    ⟨38, true, ((mkRat (126609) 500000))⟩,
    ⟨234, true, ((mkRat (263483) 1000000))⟩,
    ⟨349, true, ((mkRat (19437) 125000))⟩,
    ⟨134, true, ((mkRat (286279) 1000000))⟩,
    ⟨16, true, ((mkRat (140819) 1000000))⟩,
    ⟨789, true, ((mkRat (1954) 15625))⟩,
    ⟨36, true, ((mkRat (91869) 500000))⟩,
    ⟨146, true, ((mkRat (74687) 500000))⟩,
    ⟨346, true, ((mkRat (96979) 500000))⟩,
    ⟨267, true, ((mkRat (230859) 1000000))⟩,
    ⟨19, true, ((mkRat (220447) 1000000))⟩,
    ⟨678, true, ((mkRat (18129) 125000))⟩,
    ⟨279, true, ((mkRat (10903) 62500))⟩,
    ⟨13, false, ((mkRat (57009) 62500))⟩,
    ⟨17, true, ((mkRat (406447) 1000000))⟩,
    ⟨24, true, ((mkRat (111333) 250000))⟩,
    ⟨27, true, ((mkRat (432171) 1000000))⟩,
    ⟨49, true, ((mkRat (286167) 1000000))⟩,
    ⟨78, true, ((mkRat (41379) 125000))⟩,
    ⟨124, true, ((mkRat (167687) 500000))⟩,
    ⟨127, true, ((mkRat (699929) 1000000))⟩,
    ⟨367, true, ((mkRat (44563) 125000))⟩,
    ⟨379, true, ((mkRat (19441) 62500))⟩,
    ⟨236, true, ((mkRat (11679) 100000))⟩,
    ⟨368, true, ((mkRat (29627) 250000))⟩,
    ⟨689, true, ((mkRat (27667) 200000))⟩,
    ⟨46, true, ((mkRat (61023) 250000))⟩,
    ⟨38, false, ((mkRat (243667) 500000))⟩,
    ⟨478, true, ((mkRat (163327) 500000))⟩,
    ⟨26, true, ((mkRat (54179) 500000))⟩,
    ⟨379, false, ((mkRat (248173) 500000))⟩,
    ⟨39, false, ((mkRat (204371) 250000))⟩,
    ⟨479, true, ((mkRat (104021) 1000000))⟩,
    ⟨28, true, ((mkRat (6263) 31250))⟩,
    ⟨78, false, ((mkRat (542631) 1000000))⟩,
    ⟨128, true, ((mkRat (396887) 1000000))⟩,
    ⟨138, true, ((mkRat (1487) 8000))⟩,
    ⟨168, true, ((mkRat (82113) 500000))⟩,
    ⟨348, true, ((mkRat (159169) 1000000))⟩,
    ⟨129, true, ((mkRat (407949) 1000000))⟩,
    ⟨139, true, ((mkRat (147129) 500000))⟩,
    ⟨169, true, ((mkRat (190121) 1000000))⟩,
    ⟨24, true, ((mkRat (8909) 20000))⟩,
    ⟨27, true, ((mkRat (432217) 1000000))⟩,
    ⟨678, false, ((mkRat (356631) 1000000))⟩,
    ⟨89, true, ((mkRat (64867) 200000))⟩,
    ⟨123, true, ((mkRat (30279) 100000))⟩,
    ⟨137, true, ((mkRat (349157) 500000))⟩,
    ⟨167, true, ((mkRat (376121) 1000000))⟩,
    ⟨478, false, ((mkRat (111049) 200000))⟩,
    ⟨26, true, ((mkRat (4337) 40000))⟩,
    ⟨38, true, ((mkRat (1583) 6250))⟩,
    ⟨234, true, ((mkRat (263487) 1000000))⟩,
    ⟨349, true, ((mkRat (77771) 500000))⟩,
    ⟨134, true, ((mkRat (57259) 200000))⟩,
    ⟨16, true, ((mkRat (35227) 250000))⟩,
    ⟨789, true, ((mkRat (62533) 500000))⟩,
    ⟨36, true, ((mkRat (22973) 125000))⟩,
    ⟨146, true, ((mkRat (18673) 125000))⟩,
    ⟨346, true, ((mkRat (193959) 1000000))⟩,
    ⟨267, true, ((mkRat (230939) 1000000))⟩,
    ⟨678, true, ((mkRat (145043) 1000000))⟩,
    ⟨279, true, ((mkRat (87267) 500000))⟩,
    ⟨189, true, ((mkRat (135491) 1000000))⟩,
    ⟨13, false, ((mkRat (14252) 15625))⟩,
    ⟨24, true, ((mkRat (445517) 1000000))⟩,
    ⟨27, true, ((mkRat (108091) 250000))⟩,
    ⟨48, true, ((mkRat (77501) 125000))⟩,
    ⟨49, true, ((mkRat (286231) 1000000))⟩,
    ⟨78, true, ((mkRat (331043) 1000000))⟩,
    ⟨124, true, ((mkRat (41923) 125000))⟩,
    ⟨178, true, ((mkRat (353557) 1000000))⟩,
    ⟨367, true, ((mkRat (356551) 1000000))⟩,
    ⟨379, true, ((mkRat (155533) 500000))⟩,
    ⟨13, true, ((mkRat (445517) 1000000))⟩,
    ⟨24, false, ((mkRat (14252) 15625))⟩,
    ⟨46, true, ((mkRat (244129) 1000000))⟩,
    ⟨467, true, ((mkRat (356731) 1000000))⟩,
    ⟨38, false, ((mkRat (487323) 1000000))⟩,
    ⟨348, false, ((mkRat (167491) 500000))⟩,
    ⟨478, true, ((mkRat (163331) 500000))⟩,
    ⟨26, true, ((mkRat (2169) 20000))⟩,
    ⟨379, false, ((mkRat (248131) 500000))⟩,
    ⟨39, false, ((mkRat (32699) 40000))⟩,
    ⟨349, false, ((mkRat (172613) 500000))⟩,
    ⟨479, true, ((mkRat (104023) 1000000))⟩,
    ⟨348, true, ((mkRat (31841) 200000))⟩]
theorem mmpm_node_rpmmmpStage0Records_eq : mmpm_node_rpmmmpStage0Records = mmpm_node_rpmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmmmpStage0Area0_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area1_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area2_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area3_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area4_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area5_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area6_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area7_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area8_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area9_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area10_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area11_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area12_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area13_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area14_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area15_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area16_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area17_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area18_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area19_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area20_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area21_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area22_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area23_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area24_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area25_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area26_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area27_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (324,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area28_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (336,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area29_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (348,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area30_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (360,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area31_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (372,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area32_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (384,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area33_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (396,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area34_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (408,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area35_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (420,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area36_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (432,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area37_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (444,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area38_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (456,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area39_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (468,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area40_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (480,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area41_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (492,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area42_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (504,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area43_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (516,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area44_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (528,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area45_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (540,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area46_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (552,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area47_checked :
    mmpm_node_rpmmmpStage0.area.checkSlice .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records (564,7) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Area_checked :
    mmpm_node_rpmmmpStage0.area.check .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 7)] mmpm_node_rpmmmpStage0Records_eq (by decide +kernel) mmpm_node_rpmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmpStage0Area0_checked, mmpm_node_rpmmmpStage0Area1_checked, mmpm_node_rpmmmpStage0Area2_checked, mmpm_node_rpmmmpStage0Area3_checked, mmpm_node_rpmmmpStage0Area4_checked, mmpm_node_rpmmmpStage0Area5_checked, mmpm_node_rpmmmpStage0Area6_checked, mmpm_node_rpmmmpStage0Area7_checked, mmpm_node_rpmmmpStage0Area8_checked, mmpm_node_rpmmmpStage0Area9_checked, mmpm_node_rpmmmpStage0Area10_checked, mmpm_node_rpmmmpStage0Area11_checked, mmpm_node_rpmmmpStage0Area12_checked, mmpm_node_rpmmmpStage0Area13_checked, mmpm_node_rpmmmpStage0Area14_checked, mmpm_node_rpmmmpStage0Area15_checked, mmpm_node_rpmmmpStage0Area16_checked, mmpm_node_rpmmmpStage0Area17_checked, mmpm_node_rpmmmpStage0Area18_checked, mmpm_node_rpmmmpStage0Area19_checked, mmpm_node_rpmmmpStage0Area20_checked, mmpm_node_rpmmmpStage0Area21_checked, mmpm_node_rpmmmpStage0Area22_checked, mmpm_node_rpmmmpStage0Area23_checked, mmpm_node_rpmmmpStage0Area24_checked, mmpm_node_rpmmmpStage0Area25_checked, mmpm_node_rpmmmpStage0Area26_checked, mmpm_node_rpmmmpStage0Area27_checked, mmpm_node_rpmmmpStage0Area28_checked, mmpm_node_rpmmmpStage0Area29_checked, mmpm_node_rpmmmpStage0Area30_checked, mmpm_node_rpmmmpStage0Area31_checked, mmpm_node_rpmmmpStage0Area32_checked, mmpm_node_rpmmmpStage0Area33_checked, mmpm_node_rpmmmpStage0Area34_checked, mmpm_node_rpmmmpStage0Area35_checked, mmpm_node_rpmmmpStage0Area36_checked, mmpm_node_rpmmmpStage0Area37_checked, mmpm_node_rpmmmpStage0Area38_checked, mmpm_node_rpmmmpStage0Area39_checked, mmpm_node_rpmmmpStage0Area40_checked, mmpm_node_rpmmmpStage0Area41_checked, mmpm_node_rpmmmpStage0Area42_checked, mmpm_node_rpmmmpStage0Area43_checked, mmpm_node_rpmmmpStage0Area44_checked, mmpm_node_rpmmmpStage0Area45_checked, mmpm_node_rpmmmpStage0Area46_checked, mmpm_node_rpmmmpStage0Area47_checked]

theorem mmpm_node_rpmmmpStage0Factors0_checked :
    (listSlice mmpm_node_rpmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Factors1_checked :
    (listSlice mmpm_node_rpmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Factors2_checked :
    (listSlice mmpm_node_rpmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Factors3_checked :
    (listSlice mmpm_node_rpmmmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Factors4_checked :
    (listSlice mmpm_node_rpmmmpStage0.coordinate.factors (32,2)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Factors_checked : mmpm_node_rpmmmpStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmpStage0Factors0_checked, mmpm_node_rpmmmpStage0Factors1_checked, mmpm_node_rpmmmpStage0Factors2_checked, mmpm_node_rpmmmpStage0Factors3_checked, mmpm_node_rpmmmpStage0Factors4_checked]

def mmpm_node_rpmmmpStage0CutData1 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rpmmmpStage0CutBox1 : Box := [((mkRat (445517) 1000000), (mkRat (14252) 15625)), ((mkRat (445517) 1000000), (mkRat (14252) 15625)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmmmpStage0Cut1_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0CutData1 = some mmpm_node_rpmmmpStage0CutBox1 := by
  decide +kernel

def mmpm_node_rpmmmpStage0CutData2 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rpmmmpStage0CutBox2 : Box := [((mkRat (445517) 1000000), (mkRat (837409) 1000000)), ((mkRat (445517) 1000000), (mkRat (89023) 100000)), ((mkRat (50719) 500000), (mkRat (227207) 1000000)), ((mkRat (101959) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (13661) 15625), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmmmpStage0Cut2_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0CutBox1 mmpm_node_rpmmmpStage0CutData2 = some mmpm_node_rpmmmpStage0CutBox2 := by
  decide +kernel

def mmpm_node_rpmmmpStage0CutData3 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rpmmmpStage0CutBox3 : Box := [((mkRat (445517) 1000000), (mkRat (837409) 1000000)), ((mkRat (445517) 1000000), (mkRat (89023) 100000)), ((mkRat (50719) 500000), (mkRat (227207) 1000000)), ((mkRat (101959) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (84133) 500000), (mkRat (603199) 1000000)), ((mkRat (60911) 500000), (mkRat (37673) 62500)), ((mkRat (13661) 15625), 1), ((mkRat (874231) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmmmpStage0Cut3_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0CutBox2 mmpm_node_rpmmmpStage0CutData3 = some mmpm_node_rpmmmpStage0CutBox3 := by
  decide +kernel

def mmpm_node_rpmmmpStage0CutData4 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rpmmmpStage0CutBox4 : Box := [((mkRat (445517) 1000000), (mkRat (837409) 1000000)), ((mkRat (445517) 1000000), (mkRat (89023) 100000)), ((mkRat (50719) 500000), (mkRat (227207) 1000000)), ((mkRat (101959) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (84133) 500000), (mkRat (603199) 1000000)), ((mkRat (60911) 500000), (mkRat (37673) 62500)), ((mkRat (13661) 15625), 1), ((mkRat (874231) 1000000), 1), ((mkRat (321337) 500000), (mkRat (448253) 500000)), ((mkRat (5973) 15625), (mkRat (636251) 1000000)), ((mkRat (36229) 100000), (mkRat (326909) 500000)), ((mkRat (143891) 250000), (mkRat (884167) 1000000))]
theorem mmpm_node_rpmmmpStage0Cut4_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0CutBox3 mmpm_node_rpmmmpStage0CutData4 = some mmpm_node_rpmmmpStage0CutBox4 := by
  decide +kernel

def mmpm_node_rpmmmpStage0CutData5 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rpmmmpStage0CutBox5 : Box := [((mkRat (445517) 1000000), (mkRat (837409) 1000000)), ((mkRat (445517) 1000000), (mkRat (89023) 100000)), ((mkRat (50719) 500000), (mkRat (227207) 1000000)), ((mkRat (101959) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (199509) 1000000), (mkRat (603199) 1000000)), ((mkRat (188807) 1000000), (mkRat (583549) 1000000)), ((mkRat (13661) 15625), 1), ((mkRat (874231) 1000000), 1), ((mkRat (321337) 500000), (mkRat (448253) 500000)), ((mkRat (5973) 15625), (mkRat (636251) 1000000)), ((mkRat (15633) 40000), (mkRat (326909) 500000)), ((mkRat (310511) 500000), (mkRat (884167) 1000000))]
theorem mmpm_node_rpmmmpStage0Cut5_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0CutBox4 mmpm_node_rpmmmpStage0CutData5 = some mmpm_node_rpmmmpStage0CutBox5 := by
  decide +kernel

def mmpm_node_rpmmmpStage0CutData6 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rpmmmpStage0CutBox6 : Box := [((mkRat (445517) 1000000), (mkRat (837409) 1000000)), ((mkRat (445517) 1000000), (mkRat (89023) 100000)), ((mkRat (50719) 500000), (mkRat (227207) 1000000)), ((mkRat (101959) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (26493) 100000), (mkRat (603199) 1000000)), ((mkRat (204021) 1000000), (mkRat (583549) 1000000)), ((mkRat (13661) 15625), 1), ((mkRat (874231) 1000000), 1), ((mkRat (82373) 125000), (mkRat (448253) 500000)), ((mkRat (5973) 15625), (mkRat (39351) 62500)), ((mkRat (15633) 40000), (mkRat (326909) 500000)), ((mkRat (310511) 500000), (mkRat (852627) 1000000))]
theorem mmpm_node_rpmmmpStage0Cut6_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0CutBox5 mmpm_node_rpmmmpStage0CutData6 = some mmpm_node_rpmmmpStage0CutBox6 := by
  decide +kernel

def mmpm_node_rpmmmpStage0CutData7 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rpmmmpStage0CutBox7 : Box := [((mkRat (445517) 1000000), (mkRat (837409) 1000000)), ((mkRat (445517) 1000000), (mkRat (837409) 1000000)), ((mkRat (50719) 500000), (mkRat (227207) 1000000)), ((mkRat (101959) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (26493) 100000), (mkRat (603199) 1000000)), ((mkRat (204021) 1000000), (mkRat (559363) 1000000)), ((mkRat (13661) 15625), 1), ((mkRat (874231) 1000000), 1), ((mkRat (675539) 1000000), (mkRat (448253) 500000)), ((mkRat (5973) 15625), (mkRat (39351) 62500)), ((mkRat (15633) 40000), (mkRat (326909) 500000)), ((mkRat (629879) 1000000), (mkRat (852627) 1000000))]
theorem mmpm_node_rpmmmpStage0Cut7_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0CutBox6 mmpm_node_rpmmmpStage0CutData7 = some mmpm_node_rpmmmpStage0CutBox7 := by
  decide +kernel

def mmpm_node_rpmmmpStage0CutData8 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rpmmmpStage0CutBox8 : Box := [((mkRat (445517) 1000000), (mkRat (205831) 250000)), ((mkRat (445517) 1000000), (mkRat (837409) 1000000)), ((mkRat (6941) 62500), (mkRat (219299) 1000000)), ((mkRat (6941) 62500), (mkRat (219299) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (26493) 100000), (mkRat (603199) 1000000)), ((mkRat (204021) 1000000), (mkRat (559363) 1000000)), ((mkRat (13661) 15625), 1), ((mkRat (874231) 1000000), 1), ((mkRat (675539) 1000000), (mkRat (448253) 500000)), ((mkRat (5973) 15625), (mkRat (39351) 62500)), ((mkRat (15633) 40000), (mkRat (326909) 500000)), ((mkRat (629879) 1000000), (mkRat (852627) 1000000))]
theorem mmpm_node_rpmmmpStage0Cut8_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0CutBox7 mmpm_node_rpmmmpStage0CutData8 = some mmpm_node_rpmmmpStage0CutBox8 := by
  decide +kernel

def mmpm_node_rpmmmpStage0CutData9 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rpmmmpStage0CutBox9 : Box := [((mkRat (445517) 1000000), (mkRat (205831) 250000)), ((mkRat (445517) 1000000), (mkRat (837409) 1000000)), ((mkRat (6941) 62500), (mkRat (219299) 1000000)), ((mkRat (6941) 62500), (mkRat (219299) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (26493) 100000), (mkRat (119781) 200000)), ((mkRat (204021) 1000000), (mkRat (559363) 1000000)), ((mkRat (891757) 1000000), 1), ((mkRat (891757) 1000000), 1), ((mkRat (675539) 1000000), (mkRat (447691) 500000)), ((mkRat (24673) 62500), (mkRat (39351) 62500)), ((mkRat (15633) 40000), (mkRat (326909) 500000)), ((mkRat (629879) 1000000), (mkRat (852627) 1000000))]
theorem mmpm_node_rpmmmpStage0Cut9_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0CutBox8 mmpm_node_rpmmmpStage0CutData9 = some mmpm_node_rpmmmpStage0CutBox9 := by
  decide +kernel

def mmpm_node_rpmmmpStage0CutData10 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rpmmmpStage0CutBox10 : Box := [((mkRat (445517) 1000000), (mkRat (205831) 250000)), ((mkRat (445517) 1000000), (mkRat (837409) 1000000)), ((mkRat (6941) 62500), (mkRat (219299) 1000000)), ((mkRat (6941) 62500), (mkRat (219299) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (274937) 1000000), (mkRat (119781) 200000)), ((mkRat (56271) 250000), (mkRat (559363) 1000000)), ((mkRat (891757) 1000000), 1), ((mkRat (891757) 1000000), 1), ((mkRat (675539) 1000000), (mkRat (447691) 500000)), ((mkRat (24673) 62500), (mkRat (39351) 62500)), ((mkRat (216701) 500000), (mkRat (650073) 1000000)), ((mkRat (158989) 250000), (mkRat (852627) 1000000))]
theorem mmpm_node_rpmmmpStage0Cut10_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0CutBox9 mmpm_node_rpmmmpStage0CutData10 = some mmpm_node_rpmmmpStage0CutBox10 := by
  decide +kernel

def mmpm_node_rpmmmpStage0CutData11 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rpmmmpStage0CutBox11 : Box := [((mkRat (445517) 1000000), (mkRat (205831) 250000)), ((mkRat (445517) 1000000), (mkRat (205831) 250000)), ((mkRat (6941) 62500), (mkRat (219299) 1000000)), ((mkRat (6941) 62500), (mkRat (219299) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (274937) 1000000), (mkRat (119781) 200000)), ((mkRat (56271) 250000), (mkRat (69127) 125000)), ((mkRat (891757) 1000000), 1), ((mkRat (891757) 1000000), 1), ((mkRat (17077) 25000), (mkRat (447691) 500000)), ((mkRat (24673) 62500), (mkRat (15699) 25000)), ((mkRat (216701) 500000), (mkRat (650073) 1000000)), ((mkRat (158989) 250000), (mkRat (847829) 1000000))]
theorem mmpm_node_rpmmmpStage0Cut11_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0CutBox10 mmpm_node_rpmmmpStage0CutData11 = some mmpm_node_rpmmmpStage0CutBox11 := by
  decide +kernel

def mmpm_node_rpmmmpStage0CutData12 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rpmmmpStage0CutBox12 : Box := [((mkRat (445517) 1000000), (mkRat (161563) 200000)), ((mkRat (445517) 1000000), (mkRat (205831) 250000)), ((mkRat (28239) 250000), (mkRat (217627) 1000000)), ((mkRat (28239) 250000), (mkRat (219299) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (274937) 1000000), (mkRat (119781) 200000)), ((mkRat (56271) 250000), (mkRat (69127) 125000)), ((mkRat (891757) 1000000), 1), ((mkRat (891757) 1000000), 1), ((mkRat (17077) 25000), (mkRat (447691) 500000)), ((mkRat (24673) 62500), (mkRat (15699) 25000)), ((mkRat (216701) 500000), (mkRat (650073) 1000000)), ((mkRat (128309) 200000), (mkRat (847829) 1000000))]
theorem mmpm_node_rpmmmpStage0Cut12_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0CutBox11 mmpm_node_rpmmmpStage0CutData12 = some mmpm_node_rpmmmpStage0CutBox12 := by
  decide +kernel

def mmpm_node_rpmmmpStage0CutData13 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rpmmmpStage0CutBox13 : Box := [((mkRat (445517) 1000000), (mkRat (161563) 200000)), ((mkRat (445517) 1000000), (mkRat (205831) 250000)), ((mkRat (28239) 250000), (mkRat (217627) 1000000)), ((mkRat (28239) 250000), (mkRat (217627) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (274937) 1000000), (mkRat (299023) 500000)), ((mkRat (56271) 250000), (mkRat (69127) 125000)), ((mkRat (895329) 1000000), 1), ((mkRat (895329) 1000000), 1), ((mkRat (17077) 25000), (mkRat (447579) 500000)), ((mkRat (24673) 62500), (mkRat (15699) 25000)), ((mkRat (216701) 500000), (mkRat (650073) 1000000)), ((mkRat (128309) 200000), (mkRat (847829) 1000000))]
theorem mmpm_node_rpmmmpStage0Cut13_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0CutBox12 mmpm_node_rpmmmpStage0CutData13 = some mmpm_node_rpmmmpStage0CutBox13 := by
  decide +kernel

def mmpm_node_rpmmmpStage0CutData14 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 65).take 5
def mmpm_node_rpmmmpStage0CutBox14 : Box := [((mkRat (445517) 1000000), (mkRat (161563) 200000)), ((mkRat (445517) 1000000), (mkRat (205831) 250000)), ((mkRat (28239) 250000), (mkRat (217627) 1000000)), ((mkRat (28239) 250000), (mkRat (217627) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73631) 250000), (mkRat (299023) 500000)), ((mkRat (234603) 1000000), (mkRat (69127) 125000)), ((mkRat (895329) 1000000), 1), ((mkRat (895329) 1000000), 1), ((mkRat (17077) 25000), (mkRat (447579) 500000)), ((mkRat (99319) 250000), (mkRat (15699) 25000)), ((mkRat (17619) 40000), (mkRat (649323) 1000000)), ((mkRat (128309) 200000), (mkRat (847829) 1000000))]
theorem mmpm_node_rpmmmpStage0Cut14_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0CutBox13 mmpm_node_rpmmmpStage0CutData14 = some mmpm_node_rpmmmpStage0CutBox14 := by
  decide +kernel

def mmpm_node_rpmmmpStage0CutData15 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 70).take 5
def mmpm_node_rpmmmpStage0CutBox15 : Box := [((mkRat (445517) 1000000), (mkRat (161563) 200000)), ((mkRat (445517) 1000000), (mkRat (205831) 250000)), ((mkRat (28239) 250000), (mkRat (217627) 1000000)), ((mkRat (28239) 250000), (mkRat (217627) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73631) 250000), (mkRat (294113) 500000)), ((mkRat (234603) 1000000), (mkRat (540991) 1000000)), ((mkRat (895329) 1000000), 1), ((mkRat (895329) 1000000), 1), ((mkRat (137347) 200000), (mkRat (447579) 500000)), ((mkRat (99319) 250000), (mkRat (313147) 500000)), ((mkRat (17619) 40000), (mkRat (649323) 1000000)), ((mkRat (128309) 200000), (mkRat (421661) 500000))]
theorem mmpm_node_rpmmmpStage0Cut15_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0CutBox14 mmpm_node_rpmmmpStage0CutData15 = some mmpm_node_rpmmmpStage0CutBox15 := by
  decide +kernel

def mmpm_node_rpmmmpStage0CutData16 : List Cut := (mmpm_node_rpmmmpStage0.coordinate.updates.drop 75).take 2
def mmpm_node_rpmmmpStage0CutBox16 : Box := [((mkRat (445517) 1000000), (mkRat (161563) 200000)), ((mkRat (445517) 1000000), (mkRat (161563) 200000)), ((mkRat (28239) 250000), (mkRat (217627) 1000000)), ((mkRat (28239) 250000), (mkRat (217627) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73631) 250000), (mkRat (294113) 500000)), ((mkRat (234603) 1000000), (mkRat (540991) 1000000)), ((mkRat (895329) 1000000), 1), ((mkRat (895329) 1000000), 1), ((mkRat (137347) 200000), (mkRat (447579) 500000)), ((mkRat (99319) 250000), (mkRat (313147) 500000)), ((mkRat (17619) 40000), (mkRat (649323) 1000000)), ((mkRat (160971) 250000), (mkRat (421661) 500000))]
theorem mmpm_node_rpmmmpStage0Cut16_checked : fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0CutBox15 mmpm_node_rpmmmpStage0CutData16 = some mmpm_node_rpmmmpStage0CutBox16 := by
  decide +kernel

theorem mmpm_node_rpmmmpStage0Cuts_checked :
    fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0.coordinate.updates = some mmpm_node_rpmmmpStage0.coordinate.final := by
  let chunks := mmpm_node_rpmmmpStage0CutData1 ++ (mmpm_node_rpmmmpStage0CutData2 ++ (mmpm_node_rpmmmpStage0CutData3 ++ (mmpm_node_rpmmmpStage0CutData4 ++ (mmpm_node_rpmmmpStage0CutData5 ++ (mmpm_node_rpmmmpStage0CutData6 ++ (mmpm_node_rpmmmpStage0CutData7 ++ (mmpm_node_rpmmmpStage0CutData8 ++ (mmpm_node_rpmmmpStage0CutData9 ++ (mmpm_node_rpmmmpStage0CutData10 ++ (mmpm_node_rpmmmpStage0CutData11 ++ (mmpm_node_rpmmmpStage0CutData12 ++ (mmpm_node_rpmmmpStage0CutData13 ++ (mmpm_node_rpmmmpStage0CutData14 ++ (mmpm_node_rpmmmpStage0CutData15 ++ (mmpm_node_rpmmmpStage0CutData16)))))))))))))))
  have hUpdates : chunks = mmpm_node_rpmmmpStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rpmmmpStage0CutBox16 = mmpm_node_rpmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0Input updates = some mmpm_node_rpmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rpmmmpStage0Cut1_checked (fastRefineBox_compose mmpm_node_rpmmmpStage0Cut2_checked (fastRefineBox_compose mmpm_node_rpmmmpStage0Cut3_checked (fastRefineBox_compose mmpm_node_rpmmmpStage0Cut4_checked (fastRefineBox_compose mmpm_node_rpmmmpStage0Cut5_checked (fastRefineBox_compose mmpm_node_rpmmmpStage0Cut6_checked (fastRefineBox_compose mmpm_node_rpmmmpStage0Cut7_checked (fastRefineBox_compose mmpm_node_rpmmmpStage0Cut8_checked (fastRefineBox_compose mmpm_node_rpmmmpStage0Cut9_checked (fastRefineBox_compose mmpm_node_rpmmmpStage0Cut10_checked (fastRefineBox_compose mmpm_node_rpmmmpStage0Cut11_checked (fastRefineBox_compose mmpm_node_rpmmmpStage0Cut12_checked (fastRefineBox_compose mmpm_node_rpmmmpStage0Cut13_checked (fastRefineBox_compose mmpm_node_rpmmmpStage0Cut14_checked (fastRefineBox_compose mmpm_node_rpmmmpStage0Cut15_checked (mmpm_node_rpmmmpStage0Cut16_checked)))))))))))))))))

theorem mmpm_node_rpmmmpStage0Coordinate_checked :
    mmpm_node_rpmmmpStage0.coordinate.check .mmpm mmpm_node_rpmmmpStage0Input mmpm_node_rpmmmpStage0Facts5 mmpm_node_rpmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rpmmmpStage0Factors_checked mmpm_node_rpmmmpStage0Cuts_checked

theorem mmpm_node_rpmmmpStage0_checked : mmpm_node_rpmmmpStage0.check .mmpm mmpm_node_rpmmmpStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rpmmmpStage0Signs_checked mmpm_node_rpmmmpStage0Area_checked (mmpm_node_rpmmmpStage0Records_eq ▸ mmpm_node_rpmmmpStage0Coordinate_checked)

def mmpm_node_rpmmmpEndInput : Box := [((mkRat (445517) 1000000), (mkRat (161563) 200000)), ((mkRat (445517) 1000000), (mkRat (161563) 200000)), ((mkRat (28239) 250000), (mkRat (217627) 1000000)), ((mkRat (28239) 250000), (mkRat (217627) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73631) 250000), (mkRat (294113) 500000)), ((mkRat (234603) 1000000), (mkRat (540991) 1000000)), ((mkRat (895329) 1000000), 1), ((mkRat (895329) 1000000), 1), ((mkRat (137347) 200000), (mkRat (447579) 500000)), ((mkRat (99319) 250000), (mkRat (313147) 500000)), ((mkRat (17619) 40000), (mkRat (649323) 1000000)), ((mkRat (160971) 250000), (mkRat (421661) 500000))]

def mmpm_node_rpmmmpEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rpmmmpEndSignData1 : List SignStep := (mmpm_node_rpmmmpEnd.signs.drop 0).take 8
def mmpm_node_rpmmmpEndFacts1 : List SFact := mmpm_node_rpmmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmpEndFacts0
theorem mmpm_node_rpmmmpEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts0 mmpm_node_rpmmmpEndSignData1 = some mmpm_node_rpmmmpEndFacts1 := by
  decide +kernel

def mmpm_node_rpmmmpEndSignData2 : List SignStep := (mmpm_node_rpmmmpEnd.signs.drop 8).take 8
def mmpm_node_rpmmmpEndFacts2 : List SFact := mmpm_node_rpmmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmpEndFacts1
theorem mmpm_node_rpmmmpEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts1 mmpm_node_rpmmmpEndSignData2 = some mmpm_node_rpmmmpEndFacts2 := by
  decide +kernel

def mmpm_node_rpmmmpEndSignData3 : List SignStep := (mmpm_node_rpmmmpEnd.signs.drop 16).take 8
def mmpm_node_rpmmmpEndFacts3 : List SFact := mmpm_node_rpmmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmpEndFacts2
theorem mmpm_node_rpmmmpEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts2 mmpm_node_rpmmmpEndSignData3 = some mmpm_node_rpmmmpEndFacts3 := by
  decide +kernel

def mmpm_node_rpmmmpEndSignData4 : List SignStep := (mmpm_node_rpmmmpEnd.signs.drop 24).take 8
def mmpm_node_rpmmmpEndFacts4 : List SFact := mmpm_node_rpmmmpEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmpEndFacts3
theorem mmpm_node_rpmmmpEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts3 mmpm_node_rpmmmpEndSignData4 = some mmpm_node_rpmmmpEndFacts4 := by
  decide +kernel

def mmpm_node_rpmmmpEndSignData5 : List SignStep := (mmpm_node_rpmmmpEnd.signs.drop 32).take 1
def mmpm_node_rpmmmpEndFacts5 : List SFact := mmpm_node_rpmmmpEndSignData5.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmpEndFacts4
theorem mmpm_node_rpmmmpEndSigns5_checked :
    replaySigns .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts4 mmpm_node_rpmmmpEndSignData5 = some mmpm_node_rpmmmpEndFacts5 := by
  decide +kernel

theorem mmpm_node_rpmmmpEndSigns_checked :
    replaySigns .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts0 mmpm_node_rpmmmpEnd.signs = some mmpm_node_rpmmmpEndFacts5 := by
  let chunks := mmpm_node_rpmmmpEndSignData1 ++ (mmpm_node_rpmmmpEndSignData2 ++ (mmpm_node_rpmmmpEndSignData3 ++ (mmpm_node_rpmmmpEndSignData4 ++ (mmpm_node_rpmmmpEndSignData5))))
  have hSteps : chunks = mmpm_node_rpmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts0 steps = some mmpm_node_rpmmmpEndFacts5)
    hSteps (replaySigns_compose mmpm_node_rpmmmpEndSigns1_checked (replaySigns_compose mmpm_node_rpmmmpEndSigns2_checked (replaySigns_compose mmpm_node_rpmmmpEndSigns3_checked (replaySigns_compose mmpm_node_rpmmmpEndSigns4_checked (mmpm_node_rpmmmpEndSigns5_checked)))))

theorem mmpm_node_rpmmmpEndSeeds0_checked :
    (listSlice mmpm_node_rpmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndSeeds1_checked :
    (listSlice mmpm_node_rpmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndSeeds2_checked :
    (listSlice mmpm_node_rpmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndSeeds3_checked :
    (listSlice mmpm_node_rpmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndSeeds4_checked :
    (listSlice mmpm_node_rpmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndSeeds5_checked :
    (listSlice mmpm_node_rpmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndSeeds6_checked :
    (listSlice mmpm_node_rpmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndSeeds7_checked :
    (listSlice mmpm_node_rpmmmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndSeeds8_checked :
    (listSlice mmpm_node_rpmmmpEnd.area.seeds (64,1)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndSeeds_checked : mmpm_node_rpmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmpEndSeeds0_checked, mmpm_node_rpmmmpEndSeeds1_checked, mmpm_node_rpmmmpEndSeeds2_checked, mmpm_node_rpmmmpEndSeeds3_checked, mmpm_node_rpmmmpEndSeeds4_checked, mmpm_node_rpmmmpEndSeeds5_checked, mmpm_node_rpmmmpEndSeeds6_checked, mmpm_node_rpmmmpEndSeeds7_checked, mmpm_node_rpmmmpEndSeeds8_checked]

def mmpm_node_rpmmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (445517) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (32803862227) 250000000000))⟩,
    ⟨17, true, ((mkRat (398884290093) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (952638488871) 1000000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (502573783479) 1000000000000))⟩,
    ⟨47, true, ((mkRat (338851) 500000))⟩,
    ⟨48, true, ((mkRat (275218257831) 500000000000))⟩,
    ⟨49, true, ((mkRat (128472681553) 500000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (16178142233) 62500000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (13024415887) 100000000000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (16178142233) 62500000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (13024415887) 100000000000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (35411867223) 250000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (161563) 200000))⟩,
    ⟨14, false, ((mkRat (35160471001) 200000000000))⟩,
    ⟨17, false, ((mkRat (161563) 200000))⟩,
    ⟨18, false, ((mkRat (72312205977) 100000000000))⟩,
    ⟨23, false, ((mkRat (35160471001) 200000000000))⟩,
    ⟨24, false, ((mkRat (161563) 200000))⟩,
    ⟨27, false, ((mkRat (161563) 200000))⟩,
    ⟨29, false, ((mkRat (68124816143) 100000000000))⟩,
    ⟨34, false, ((mkRat (61702558879) 62500000000))⟩,
    ⟨37, false, ((mkRat (224716804369) 250000000000))⟩,
    ⟨39, false, ((mkRat (7935677059) 10000000000))⟩,
    ⟨47, false, ((mkRat (224716804369) 250000000000))⟩,
    ⟨48, false, ((mkRat (53142705759) 62500000000))⟩,
    ⟨78, false, ((mkRat (134866319049) 250000000000))⟩,
    ⟨124, false, ((mkRat (136219053201) 250000000000))⟩,
    ⟨127, false, ((mkRat (38522597031) 40000000000))⟩,
    ⟨134, false, ((mkRat (626857252747) 1000000000000))⟩,
    ⟨137, false, ((mkRat (221761) 250000))⟩,
    ⟨178, false, ((mkRat (58257494023) 100000000000))⟩,
    ⟨236, false, ((mkRat (41603808283) 125000000000))⟩,
    ⟨237, false, ((mkRat (31479627233) 62500000000))⟩,
    ⟨247, false, ((mkRat (221761) 250000))⟩,
    ⟨347, false, ((mkRat (49177941121) 62500000000))⟩,
    ⟨349, false, ((mkRat (84200212329) 250000000000))⟩,
    ⟨379, false, ((mkRat (4963232941) 10000000000))⟩,
    ⟨478, false, ((mkRat (33415169241) 62500000000))⟩,
    ⟨46, true, ((mkRat (105861) 500000))⟩,
    ⟨38, true, ((mkRat (224211) 1000000))⟩,
    ⟨139, true, ((mkRat (173809) 1000000))⟩,
    ⟨138, true, ((mkRat (10163) 62500))⟩,
    ⟨348, true, ((mkRat (73733) 500000))⟩,
    ⟨349, true, ((mkRat (148757) 1000000))⟩,
    ⟨479, true, ((mkRat (56863) 500000))⟩,
    ⟨789, true, ((mkRat (54221) 500000))⟩,
    ⟨36, true, ((mkRat (183199) 1000000))⟩,
    ⟨146, true, ((mkRat (78031) 500000))⟩,
    ⟨346, true, ((mkRat (187717) 1000000))⟩,
    ⟨168, true, ((mkRat (21379) 200000))⟩,
    ⟨169, true, ((mkRat (61711) 500000))⟩,
    ⟨349, true, ((mkRat (1939) 12500))⟩,
    ⟨26, true, ((mkRat (57043) 500000))⟩,
    ⟨267, true, ((mkRat (45049) 200000))⟩,
    ⟨678, true, ((mkRat (132317) 1000000))⟩,
    ⟨139, true, ((mkRat (229913) 1000000))⟩,
    ⟨89, true, ((mkRat (293417) 1000000))⟩,
    ⟨189, true, ((mkRat (66547) 500000))⟩,
    ⟨47, true, ((mkRat (747771) 1000000))⟩,
    ⟨37, true, ((mkRat (747771) 1000000))⟩,
    ⟨38, true, ((mkRat (249821) 1000000))⟩,
    ⟨49, true, ((mkRat (31419) 100000))⟩,
    ⟨78, true, ((mkRat (318317) 1000000))⟩,
    ⟨124, true, ((mkRat (171031) 500000))⟩,
    ⟨167, true, ((mkRat (154711) 500000))⟩,
    ⟨178, true, ((mkRat (41817) 125000))⟩,
    ⟨367, true, ((mkRat (318317) 1000000))⟩,
    ⟨379, true, ((mkRat (147221) 500000))⟩,
    ⟨236, true, ((mkRat (116921) 1000000))⟩,
    ⟨368, true, ((mkRat (59373) 500000))⟩,
    ⟨689, true, ((mkRat (131107) 1000000))⟩,
    ⟨46, true, ((mkRat (250967) 1000000))⟩,
    ⟨38, false, ((mkRat (487551) 1000000))⟩,
    ⟨478, true, ((mkRat (161567) 500000))⟩,
    ⟨789, true, ((mkRat (113893) 1000000))⟩,
    ⟨18, false, ((mkRat (361561) 500000))⟩,
    ⟨39, false, ((mkRat (154881) 200000))⟩,
    ⟨479, true, ((mkRat (115993) 1000000))⟩,
    ⟨78, false, ((mkRat (267893) 500000))⟩,
    ⟨129, true, ((mkRat (384411) 1000000))⟩,
    ⟨139, true, ((mkRat (233679) 1000000))⟩,
    ⟨169, true, ((mkRat (159263) 1000000))⟩,
    ⟨269, true, ((mkRat (122597) 1000000))⟩,
    ⟨128, true, ((mkRat (376513) 1000000))⟩,
    ⟨138, true, ((mkRat (86913) 500000))⟩,
    ⟨168, true, ((mkRat (9123) 62500))⟩,
    ⟨268, true, ((mkRat (69141) 500000))⟩,
    ⟨348, true, ((mkRat (79553) 500000))⟩,
    ⟨129, true, ((mkRat (82151) 200000))⟩,
    ⟨139, true, ((mkRat (282421) 1000000))⟩,
    ⟨169, true, ((mkRat (3531) 20000))⟩,
    ⟨269, true, ((mkRat (125827) 1000000))⟩,
    ⟨349, true, ((mkRat (77619) 500000))⟩,
    ⟨24, true, ((mkRat (458053) 1000000))⟩,
    ⟨678, false, ((mkRat (174893) 500000))⟩,
    ⟨89, true, ((mkRat (317107) 1000000))⟩,
    ⟨123, true, ((mkRat (302921) 1000000))⟩,
    ⟨167, true, ((mkRat (7251) 20000))⟩,
    ⟨379, true, ((mkRat (299893) 1000000))⟩,
    ⟨17, true, ((mkRat (407891) 1000000))⟩,
    ⟨134, true, ((mkRat (143731) 500000))⟩,
    ⟨38, true, ((mkRat (263799) 1000000))⟩,
    ⟨348, true, ((mkRat (33457) 200000))⟩,
    ⟨234, true, ((mkRat (55841) 200000))⟩,
    ⟨349, true, ((mkRat (20751) 125000))⟩,
    ⟨134, true, ((mkRat (61723) 200000))⟩,
    ⟨16, true, ((mkRat (135203) 1000000))⟩,
    ⟨479, true, ((mkRat (116793) 1000000))⟩,
    ⟨789, true, ((mkRat (60603) 500000))⟩,
    ⟨36, true, ((mkRat (193473) 1000000))⟩,
    ⟨146, true, ((mkRat (86213) 500000))⟩,
    ⟨346, true, ((mkRat (226461) 1000000))⟩,
    ⟨267, true, ((mkRat (299) 1250))⟩,
    ⟨19, true, ((mkRat (235127) 1000000))⟩,
    ⟨678, true, ((mkRat (19269) 125000))⟩,
    ⟨279, true, ((mkRat (35289) 200000))⟩,
    ⟨89, true, ((mkRat (323507) 1000000))⟩,
    ⟨17, true, ((mkRat (421127) 1000000))⟩,
    ⟨27, true, ((mkRat (223143) 500000))⟩,
    ⟨38, true, ((mkRat (6741) 25000))⟩,
    ⟨49, true, ((mkRat (344241) 1000000))⟩,
    ⟨78, true, ((mkRat (42519) 125000))⟩,
    ⟨124, true, ((mkRat (179213) 500000))⟩,
    ⟨127, true, ((mkRat (2779) 4000))⟩,
    ⟨478, false, ((mkRat (526563) 1000000))⟩,
    ⟨367, true, ((mkRat (182949) 500000))⟩,
    ⟨379, true, ((mkRat (153603) 500000))⟩,
    ⟨13, true, ((mkRat (458053) 1000000))⟩,
    ⟨236, true, ((mkRat (119997) 1000000))⟩,
    ⟨368, true, ((mkRat (201) 1600))⟩,
    ⟨689, true, ((mkRat (1167) 8000))⟩,
    ⟨46, true, ((mkRat (129757) 500000))⟩,
    ⟨236, false, ((mkRat (318097) 1000000))⟩,
    ⟨38, false, ((mkRat (116429) 250000))⟩,
    ⟨478, true, ((mkRat (42499) 125000))⟩,
    ⟨789, true, ((mkRat (1007) 8000))⟩,
    ⟨379, false, ((mkRat (117923) 250000))⟩,
    ⟨39, false, ((mkRat (386547) 500000))⟩,
    ⟨479, true, ((mkRat (117867) 1000000))⟩,
    ⟨28, true, ((mkRat (42251) 200000))⟩,
    ⟨78, false, ((mkRat (256573) 500000))⟩,
    ⟨169, true, ((mkRat (180879) 1000000))⟩,
    ⟨269, true, ((mkRat (127889) 1000000))⟩,
    ⟨128, true, ((mkRat (80287) 200000))⟩,
    ⟨138, true, ((mkRat (192513) 1000000))⟩,
    ⟨168, true, ((mkRat (163471) 1000000))⟩,
    ⟨268, true, ((mkRat (29011) 200000))⟩,
    ⟨348, true, ((mkRat (169561) 1000000))⟩,
    ⟨129, true, ((mkRat (427453) 1000000))⟩,
    ⟨139, true, ((mkRat (154419) 500000))⟩,
    ⟨169, true, ((mkRat (50193) 250000))⟩,
    ⟨269, true, ((mkRat (130473) 1000000))⟩,
    ⟨24, true, ((mkRat (2333) 5000))⟩,
    ⟨678, false, ((mkRat (163573) 500000))⟩,
    ⟨89, true, ((mkRat (531) 1600))⟩,
    ⟨123, true, ((mkRat (305997) 1000000))⟩,
    ⟨167, true, ((mkRat (96693) 250000))⟩,
    ⟨478, false, ((mkRat (524287) 1000000))⟩,
    ⟨379, true, ((mkRat (499) 1600))⟩,
    ⟨38, true, ((mkRat (54747) 200000))⟩,
    ⟨348, true, ((mkRat (86689) 500000))⟩,
    ⟨234, true, ((mkRat (284717) 1000000))⟩,
    ⟨147, true, ((mkRat (138739) 1000000))⟩,
    ⟨349, true, ((mkRat (174387) 1000000))⟩,
    ⟨134, true, ((mkRat (162477) 500000))⟩,
    ⟨16, true, ((mkRat (156421) 1000000))⟩,
    ⟨479, true, ((mkRat (121539) 1000000))⟩,
    ⟨789, true, ((mkRat (67099) 500000))⟩,
    ⟨36, true, ((mkRat (49973) 250000))⟩,
    ⟨146, true, ((mkRat (175833) 1000000))⟩,
    ⟨346, true, ((mkRat (229943) 1000000))⟩,
    ⟨26, true, ((mkRat (60039) 500000))⟩,
    ⟨267, true, ((mkRat (122871) 500000))⟩,
    ⟨19, true, ((mkRat (15271) 62500))⟩,
    ⟨678, true, ((mkRat (32187) 200000))⟩,
    ⟨279, true, ((mkRat (185671) 1000000))⟩,
    ⟨89, true, ((mkRat (84809) 250000))⟩,
    ⟨12, false, ((mkRat (78149) 125000))⟩,
    ⟨17, true, ((mkRat (6724) 15625))⟩,
    ⟨27, true, ((mkRat (22941) 50000))⟩,
    ⟨29, true, ((mkRat (343551) 1000000))⟩,
    ⟨38, true, ((mkRat (275733) 1000000))⟩,
    ⟨49, true, ((mkRat (353931) 1000000))⟩,
    ⟨78, true, ((mkRat (69387) 200000))⟩,
    ⟨124, true, ((mkRat (361833) 1000000))⟩,
    ⟨127, true, ((mkRat (362757) 500000))⟩,
    ⟨137, true, ((mkRat (713713) 1000000))⟩,
    ⟨478, false, ((mkRat (52047) 100000))⟩,
    ⟨367, true, ((mkRat (9489) 25000))⟩,
    ⟨379, true, ((mkRat (160099) 500000))⟩,
    ⟨478, true, ((mkRat (348737) 1000000))⟩,
    ⟨236, true, ((mkRat (120393) 1000000))⟩,
    ⟨368, true, ((mkRat (127997) 1000000))⟩,
    ⟨46, true, ((mkRat (132427) 500000))⟩,
    ⟨38, false, ((mkRat (458933) 1000000))⟩,
    ⟨26, true, ((mkRat (121441) 1000000))⟩,
    ⟨379, false, ((mkRat (57039) 125000))⟩,
    ⟨29, false, ((mkRat (42227) 62500))⟩,
    ⟨39, false, ((mkRat (771761) 1000000))⟩,
    ⟨479, true, ((mkRat (122841) 1000000))⟩,
    ⟨78, false, ((mkRat (101237) 200000))⟩,
    ⟨269, true, ((mkRat (16391) 125000))⟩,
    ⟨28, true, ((mkRat (218621) 1000000))⟩,
    ⟨128, true, ((mkRat (416251) 1000000))⟩,
    ⟨138, true, ((mkRat (208403) 1000000))⟩,
    ⟨168, true, ((mkRat (174837) 1000000))⟩,
    ⟨268, true, ((mkRat (148127) 1000000))⟩,
    ⟨348, true, ((mkRat (22123) 125000))⟩,
    ⟨129, true, ((mkRat (21983) 50000))⟩,
    ⟨139, true, ((mkRat (65749) 200000))⟩,
    ⟨169, true, ((mkRat (212963) 1000000))⟩,
    ⟨269, true, ((mkRat (133303) 1000000))⟩,
    ⟨24, true, ((mkRat (95859) 200000))⟩,
    ⟨27, true, ((mkRat (460183) 1000000))⟩,
    ⟨678, false, ((mkRat (64037) 200000))⟩,
    ⟨123, true, ((mkRat (306393) 1000000))⟩,
    ⟨137, true, ((mkRat (741943) 1000000))⟩,
    ⟨167, true, ((mkRat (398963) 1000000))⟩,
    ⟨478, false, ((mkRat (8076) 15625))⟩,
    ⟨26, true, ((mkRat (62357) 500000))⟩,
    ⟨38, true, ((mkRat (28079) 100000))⟩,
    ⟨348, true, ((mkRat (178243) 1000000))⟩,
    ⟨234, true, ((mkRat (143713) 500000))⟩,
    ⟨147, true, ((mkRat (141893) 1000000))⟩,
    ⟨349, true, ((mkRat (44597) 250000))⟩,
    ⟨134, true, ((mkRat (65813) 200000))⟩,
    ⟨16, true, ((mkRat (20833) 125000))⟩,
    ⟨479, true, ((mkRat (6199) 50000))⟩,
    ⟨789, true, ((mkRat (17381) 125000))⟩,
    ⟨36, true, ((mkRat (204599) 1000000))⟩,
    ⟨146, true, ((mkRat (88643) 500000))⟩,
    ⟨346, true, ((mkRat (230621) 1000000))⟩,
    ⟨267, true, ((mkRat (249301) 1000000))⟩,
    ⟨678, true, ((mkRat (163211) 1000000))⟩,
    ⟨279, true, ((mkRat (194207) 1000000))⟩,
    ⟨24, true, ((mkRat (60321) 125000))⟩,
    ⟨27, true, ((mkRat (93403) 200000))⟩,
    ⟨29, true, ((mkRat (351017) 1000000))⟩,
    ⟨49, true, ((mkRat (71853) 200000))⟩,
    ⟨78, true, ((mkRat (349211) 1000000))⟩,
    ⟨124, true, ((mkRat (181643) 500000))⟩,
    ⟨127, true, ((mkRat (46329) 62500))⟩,
    ⟨478, false, ((mkRat (103121) 200000))⟩,
    ⟨367, true, ((mkRat (24013) 62500))⟩,
    ⟨379, true, ((mkRat (40631) 125000))⟩,
    ⟨478, true, ((mkRat (89007) 250000))⟩,
    ⟨13, true, ((mkRat (60321) 125000))⟩,
    ⟨236, true, ((mkRat (30111) 250000))⟩,
    ⟨368, true, ((mkRat (130051) 1000000))⟩,
    ⟨46, true, ((mkRat (26877) 100000))⟩,
    ⟨26, true, ((mkRat (12597) 100000))⟩,
    ⟨379, false, ((mkRat (445069) 1000000))⟩,
    ⟨349, false, ((mkRat (147719) 500000))⟩,
    ⟨479, true, ((mkRat (24951) 200000))⟩,
    ⟨78, false, ((mkRat (500627) 1000000))⟩,
    ⟨28, true, ((mkRat (225067) 1000000))⟩,
    ⟨128, true, ((mkRat (425109) 1000000))⟩,
    ⟨138, true, ((mkRat (223727) 1000000))⟩,
    ⟨168, true, ((mkRat (181999) 1000000))⟩,
    ⟨268, true, ((mkRat (18757) 125000))⟩,
    ⟨348, true, ((mkRat (182291) 1000000))⟩,
    ⟨129, true, ((mkRat (22321) 50000))⟩,
    ⟨139, true, ((mkRat (69121) 200000))⟩,
    ⟨169, true, ((mkRat (21841) 100000))⟩,
    ⟨269, true, ((mkRat (134997) 1000000))⟩,
    ⟨24, true, ((mkRat (24387) 50000))⟩,
    ⟨27, true, ((mkRat (468271) 1000000))⟩,
    ⟨678, false, ((mkRat (314627) 1000000))⟩,
    ⟨123, true, ((mkRat (76611) 250000))⟩,
    ⟨137, true, ((mkRat (763653) 1000000))⟩,
    ⟨167, true, ((mkRat (40441) 100000))⟩,
    ⟨478, false, ((mkRat (511557) 1000000))⟩,
    ⟨17, true, ((mkRat (87191) 200000))⟩,
    ⟨26, true, ((mkRat (128799) 1000000))⟩,
    ⟨134, true, ((mkRat (333213) 1000000))⟩,
    ⟨234, true, ((mkRat (288679) 1000000))⟩,
    ⟨138, true, ((mkRat (115893) 500000))⟩,
    ⟨147, true, ((mkRat (71619) 500000))⟩,
    ⟨349, true, ((mkRat (181217) 1000000))⟩,
    ⟨16, true, ((mkRat (34667) 200000))⟩,
    ⟨479, true, ((mkRat (1957) 15625))⟩,
    ⟨789, true, ((mkRat (141747) 1000000))⟩,
    ⟨36, true, ((mkRat (208169) 1000000))⟩,
    ⟨146, true, ((mkRat (1781) 10000))⟩,
    ⟨346, true, ((mkRat (230813) 1000000))⟩,
    ⟨267, true, ((mkRat (252211) 1000000))⟩,
    ⟨678, true, ((mkRat (5131) 31250))⟩,
    ⟨279, true, ((mkRat (9979) 50000))⟩,
    ⟨24, true, ((mkRat (490569) 1000000))⟩,
    ⟨27, true, ((mkRat (47401) 100000))⟩,
    ⟨29, true, ((mkRat (89199) 250000))⟩,
    ⟨78, true, ((mkRat (21887) 62500))⟩,
    ⟨124, true, ((mkRat (3641) 10000))⟩,
    ⟨127, true, ((mkRat (749621) 1000000))⟩,
    ⟨367, true, ((mkRat (387243) 1000000))⟩,
    ⟨379, true, ((mkRat (327747) 1000000))⟩,
    ⟨478, true, ((mkRat (71999) 200000))⟩,
    ⟨13, true, ((mkRat (490569) 1000000))⟩,
    ⟨236, true, ((mkRat (2409) 20000))⟩,
    ⟨46, true, ((mkRat (271739) 1000000))⟩,
    ⟨26, true, ((mkRat (25973) 200000))⟩,
    ⟨368, true, ((mkRat (16491) 125000))⟩,
    ⟨379, false, ((mkRat (438843) 1000000))⟩,
    ⟨179, false, ((mkRat (53423) 250000))⟩,
    ⟨349, false, ((mkRat (29051) 100000))⟩,
    ⟨479, true, ((mkRat (31421) 250000))⟩,
    ⟨78, false, ((mkRat (496003) 1000000))⟩,
    ⟨28, true, ((mkRat (229647) 1000000))⟩,
    ⟨128, true, ((mkRat (215013) 500000))⟩,
    ⟨138, true, ((mkRat (117537) 500000))⟩,
    ⟨168, true, ((mkRat (185571) 1000000))⟩,
    ⟨178, false, ((mkRat (139091) 250000))⟩,
    ⟨268, true, ((mkRat (30291) 200000))⟩,
    ⟨348, true, ((mkRat (46369) 250000))⟩,
    ⟨129, true, ((mkRat (28149) 62500))⟩,
    ⟨139, true, ((mkRat (358361) 1000000))⟩,
    ⟨169, true, ((mkRat (110539) 500000))⟩,
    ⟨269, true, ((mkRat (27261) 200000))⟩,
    ⟨24, true, ((mkRat (123651) 250000))⟩,
    ⟨27, true, ((mkRat (118769) 250000))⟩,
    ⟨678, false, ((mkRat (310003) 1000000))⟩,
    ⟨123, true, ((mkRat (6129) 20000))⟩,
    ⟨137, true, ((mkRat (194777) 250000))⟩,
    ⟨379, false, ((mkRat (435683) 1000000))⟩,
    ⟨167, true, ((mkRat (203539) 500000))⟩,
    ⟨478, false, ((mkRat (127093) 250000))⟩,
    ⟨17, true, ((mkRat (88403) 200000))⟩,
    ⟨26, true, ((mkRat (66067) 500000))⟩,
    ⟨134, true, ((mkRat (340131) 1000000))⟩,
    ⟨234, true, ((mkRat (289699) 1000000))⟩,
    ⟨348, true, ((mkRat (93411) 500000))⟩,
    ⟨147, true, ((mkRat (17999) 125000))⟩,
    ⟨16, true, ((mkRat (2778) 15625))⟩,
    ⟨479, true, ((mkRat (125963) 1000000))⟩,
    ⟨789, true, ((mkRat (36311) 250000))⟩,
    ⟨36, true, ((mkRat (42169) 200000))⟩,
    ⟨146, true, ((mkRat (178891) 1000000))⟩,
    ⟨346, true, ((mkRat (28867) 125000))⟩,
    ⟨349, true, ((mkRat (18553) 100000))⟩,
    ⟨267, true, ((mkRat (1591) 6250))⟩,
    ⟨19, true, ((mkRat (128509) 500000))⟩,
    ⟨678, true, ((mkRat (41223) 250000))⟩,
    ⟨279, true, ((mkRat (50839) 250000))⟩,
    ⟨89, true, ((mkRat (35261) 100000))⟩,
    ⟨24, true, ((mkRat (496873) 1000000))⟩,
    ⟨27, true, ((mkRat (239847) 500000))⟩,
    ⟨29, true, ((mkRat (361439) 1000000))⟩,
    ⟨124, true, ((mkRat (364891) 1000000))⟩,
    ⟨147, true, ((mkRat (147087) 1000000))⟩,
    ⟨478, false, ((mkRat (253513) 500000))⟩,
    ⟨367, true, ((mkRat (19491) 50000))⟩,
    ⟨379, true, ((mkRat (82811) 250000))⟩,
    ⟨478, true, ((mkRat (364207) 1000000))⟩,
    ⟨13, true, ((mkRat (496873) 1000000))⟩,
    ⟨236, true, ((mkRat (120451) 1000000))⟩,
    ⟨46, true, ((mkRat (136983) 500000))⟩,
    ⟨26, true, ((mkRat (133) 1000))⟩,
    ⟨379, false, ((mkRat (435191) 1000000))⟩,
    ⟨49, false, ((mkRat (10963) 20000))⟩,
    ⟨139, false, ((mkRat (1157) 2500))⟩,
    ⟨179, false, ((mkRat (197439) 1000000))⟩,
    ⟨349, false, ((mkRat (283511) 1000000))⟩,
    ⟨479, true, ((mkRat (63843) 500000))⟩,
    ⟨78, false, ((mkRat (490827) 1000000))⟩,
    ⟨28, true, ((mkRat (233001) 1000000))⟩,
    ⟨138, true, ((mkRat (60769) 250000))⟩,
    ⟨168, true, ((mkRat (5859) 31250))⟩,
    ⟨178, false, ((mkRat (137529) 250000))⟩,
    ⟨189, false, ((mkRat (122563) 500000))⟩,
    ⟨139, true, ((mkRat (184599) 500000))⟩,
    ⟨169, true, ((mkRat (22291) 100000))⟩,
    ⟨27, true, ((mkRat (6007) 12500))⟩,
    ⟨123, true, ((mkRat (306451) 1000000))⟩,
    ⟨137, true, ((mkRat (396721) 500000))⟩,
    ⟨379, false, ((mkRat (212423) 500000))⟩,
    ⟨167, true, ((mkRat (40891) 100000))⟩,
    ⟨17, true, ((mkRat (44679) 100000))⟩,
    ⟨26, true, ((mkRat (67601) 500000))⟩,
    ⟨134, true, ((mkRat (347427) 1000000))⟩,
    ⟨138, true, ((mkRat (50901) 200000))⟩,
    ⟨348, true, ((mkRat (192531) 1000000))⟩,
    ⟨149, false, ((mkRat (313273) 1000000))⟩,
    ⟨789, true, ((mkRat (75271) 500000))⟩,
    ⟨146, true, ((mkRat (44883) 250000))⟩,
    ⟨349, true, ((mkRat (191549) 1000000))⟩,
    ⟨24, true, ((mkRat (62771) 125000))⟩,
    ⟨124, true, ((mkRat (91383) 250000))⟩,
    ⟨147, true, ((mkRat (154383) 1000000))⟩,
    ⟨134, false, ((mkRat (146131) 250000))⟩,
    ⟨478, false, ((mkRat (501317) 1000000))⟩,
    ⟨379, true, ((mkRat (168271) 500000))⟩,
    ⟨479, false, ((mkRat (10311) 40000))⟩,
    ⟨13, true, ((mkRat (62771) 125000))⟩,
    ⟨179, false, ((mkRat (22663) 125000))⟩,
    ⟨349, false, ((mkRat (68503) 250000))⟩,
    ⟨479, true, ((mkRat (131333) 1000000))⟩,
    ⟨168, true, ((mkRat (190591) 1000000))⟩,
    ⟨178, false, ((mkRat (26919) 50000))⟩,
    ⟨478, false, ((mkRat (498789) 1000000))⟩,
    ⟨139, true, ((mkRat (76607) 200000))⟩,
    ⟨169, true, ((mkRat (225211) 1000000))⟩,
    ⟨137, true, ((mkRat (812577) 1000000))⟩,
    ⟨379, false, ((mkRat (411009) 1000000))⟩,
    ⟨167, true, ((mkRat (411211) 1000000))⟩,
    ⟨17, true, ((mkRat (450801) 1000000))⟩,
    ⟨134, true, ((mkRat (357539) 1000000))⟩,
    ⟨138, true, ((mkRat (135267) 500000))⟩,
    ⟨348, true, ((mkRat (1603) 8000))⟩,
    ⟨789, true, ((mkRat (158797) 1000000))⟩,
    ⟨146, true, ((mkRat (45017) 250000))⟩,
    ⟨349, true, ((mkRat (40329) 200000))⟩,
    ⟨267, true, ((mkRat (54303) 200000))⟩,
    ⟨189, true, ((mkRat (46611) 250000))⟩,
    ⟨124, true, ((mkRat (91517) 250000))⟩,
    ⟨147, true, ((mkRat (32899) 200000))⟩,
    ⟨178, true, ((mkRat (438241) 1000000))⟩,
    ⟨379, true, ((mkRat (344797) 1000000))⟩,
    ⟨139, false, ((mkRat (449247) 1000000))⟩,
    ⟨349, false, ((mkRat (129763) 500000))⟩,
    ⟨479, true, ((mkRat (1367) 10000))⟩,
    ⟨269, true, ((mkRat (143517) 1000000))⟩,
    ⟨479, false, ((mkRat (120203) 500000))⟩,
    ⟨168, true, ((mkRat (97459) 500000))⟩,
    ⟨189, false, ((mkRat (2249) 10000))⟩,
    ⟨268, true, ((mkRat (159851) 1000000))⟩,
    ⟨478, false, ((mkRat (485161) 1000000))⟩,
    ⟨139, true, ((mkRat (80583) 200000))⟩,
    ⟨128, true, ((mkRat (447769) 1000000))⟩,
    ⟨137, true, ((mkRat (105089) 125000))⟩,
    ⟨379, false, ((mkRat (391129) 1000000))⟩,
    ⟨134, true, ((mkRat (371903) 1000000))⟩,
    ⟨148, true, ((mkRat (243059) 1000000))⟩,
    ⟨138, true, ((mkRat (295701) 1000000))⟩,
    ⟨348, true, ((mkRat (111393) 500000))⟩,
    ⟨789, true, ((mkRat (86271) 500000))⟩,
    ⟨478, true, ((mkRat (101713) 250000))⟩,
    ⟨347, true, ((mkRat (10953) 15625))⟩,
    ⟨189, true, ((mkRat (5009) 25000))⟩,
    ⟨147, true, ((mkRat (185851) 1000000))⟩,
    ⟨178, false, ((mkRat (498343) 1000000))⟩,
    ⟨178, true, ((mkRat (232951) 500000))⟩,
    ⟨347, true, ((mkRat (361319) 500000))⟩,
    ⟨379, true, ((mkRat (179271) 500000))⟩,
    ⟨378, false, ((mkRat (125441) 1000000))⟩,
    ⟨349, false, ((mkRat (235987) 1000000))⟩,
    ⟨479, true, ((mkRat (150883) 1000000))⟩,
    ⟨379, false, ((mkRat (388277) 1000000))⟩,
    ⟨489, false, ((mkRat (86801) 1000000))⟩]
theorem mmpm_node_rpmmmpEndRecords_eq : mmpm_node_rpmmmpEndRecords = mmpm_node_rpmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmmmpEndArea0_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea1_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea2_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea3_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea4_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea5_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea6_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea7_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea8_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea9_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea10_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (120,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea11_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (132,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea12_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (144,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea13_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (156,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea14_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (168,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea15_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (180,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea16_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (192,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea17_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (204,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea18_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (216,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea19_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (228,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea20_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (240,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea21_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (252,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea22_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (264,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea23_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (276,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea24_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (288,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea25_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (300,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea26_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (312,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea27_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (324,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea28_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (336,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea29_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (348,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea30_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (360,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea31_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (372,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea32_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (384,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea33_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (396,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea34_checked :
    mmpm_node_rpmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 mmpm_node_rpmmmpEndRecords (408,2) = true := by
  decide +kernel

theorem mmpm_node_rpmmmpEndArea_checked :
    mmpm_node_rpmmmpEnd.area.check .mmpm mmpm_node_rpmmmpEndInput mmpm_node_rpmmmpEndFacts5 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 2)] mmpm_node_rpmmmpEndRecords_eq (by decide +kernel) mmpm_node_rpmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmpEndArea0_checked, mmpm_node_rpmmmpEndArea1_checked, mmpm_node_rpmmmpEndArea2_checked, mmpm_node_rpmmmpEndArea3_checked, mmpm_node_rpmmmpEndArea4_checked, mmpm_node_rpmmmpEndArea5_checked, mmpm_node_rpmmmpEndArea6_checked, mmpm_node_rpmmmpEndArea7_checked, mmpm_node_rpmmmpEndArea8_checked, mmpm_node_rpmmmpEndArea9_checked, mmpm_node_rpmmmpEndArea10_checked, mmpm_node_rpmmmpEndArea11_checked, mmpm_node_rpmmmpEndArea12_checked, mmpm_node_rpmmmpEndArea13_checked, mmpm_node_rpmmmpEndArea14_checked, mmpm_node_rpmmmpEndArea15_checked, mmpm_node_rpmmmpEndArea16_checked, mmpm_node_rpmmmpEndArea17_checked, mmpm_node_rpmmmpEndArea18_checked, mmpm_node_rpmmmpEndArea19_checked, mmpm_node_rpmmmpEndArea20_checked, mmpm_node_rpmmmpEndArea21_checked, mmpm_node_rpmmmpEndArea22_checked, mmpm_node_rpmmmpEndArea23_checked, mmpm_node_rpmmmpEndArea24_checked, mmpm_node_rpmmmpEndArea25_checked, mmpm_node_rpmmmpEndArea26_checked, mmpm_node_rpmmmpEndArea27_checked, mmpm_node_rpmmmpEndArea28_checked, mmpm_node_rpmmmpEndArea29_checked, mmpm_node_rpmmmpEndArea30_checked, mmpm_node_rpmmmpEndArea31_checked, mmpm_node_rpmmmpEndArea32_checked, mmpm_node_rpmmmpEndArea33_checked, mmpm_node_rpmmmpEndArea34_checked]

theorem mmpm_node_rpmmmpEnd_checked : mmpm_node_rpmmmpEnd.check .mmpm mmpm_node_rpmmmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rpmmmpEndSigns_checked mmpm_node_rpmmmpEndArea_checked
  rw [← mmpm_node_rpmmmpEndRecords_eq]
  decide +kernel

def mmpm_node_rpmmmp : Branch :=
  .refine mmpm_node_rpmmmpStage0 (.area mmpm_node_rpmmmpEnd)

theorem mmpm_node_rpmmmp_checked : mmpm_node_rpmmmp.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  change mmpm_node_rpmmmpStage0.check .mmpm mmpm_node_rpmmmpStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) && (mmpm_node_rpmmmpEnd.check .mmpm mmpm_node_rpmmmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))) = true
  rw [mmpm_node_rpmmmpStage0_checked, mmpm_node_rpmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
