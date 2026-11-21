module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmppp in the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rpmpppStage0 : Stage :=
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
    .support ⟨(0, 1, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), true)⟩ 4 1 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 8⟩ ((0, 7, 8), false),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40742689) 244140625))),
    (.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (5577356889) 15625000000))),
    (.cost (0, 1, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (139071420861) 250000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (272145920151) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (28651098651) 50000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (28651098651) 50000000000)))], #[⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 4, 16, 1, 35], ⟨areaIndex (0, 1, 6), true, ((mkRat (57469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [21, 1, 12, 8, 34], ⟨areaIndex (0, 3, 6), true, ((mkRat (198669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [23, 1, 14, 8, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (64441) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [20, 42, 25, 7, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (65223) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [19, 2, 15, 7, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (361087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [19, 27, 43, 26, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (26761) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [24, 3, 17, 8, 34], ⟨areaIndex (0, 7, 9), true, ((mkRat (182659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 46, 24, 11, 30], ⟨areaIndex (7, 8, 9), true, ((mkRat (2081) 20000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [9, 43, 11, 18, 10, 19, 29], ⟨areaIndex (6, 7, 8), true, ((mkRat (103687) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 26, 7, 17, 2, 24, 33], ⟨areaIndex (0, 7, 9), true, ((mkRat (57499) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [44, 29, 28], ⟨areaIndex (0, 1, 3), false, ((mkRat (104667) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [16, 40, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (150469) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [19, 7, 30], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [19, 7, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [9, 10, 48], ⟨areaIndex (0, 7, 8), true, ((mkRat (289687) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [23, 22, 48], ⟨areaIndex (3, 6, 7), true, ((mkRat (289687) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [23, 25, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (5801) 20000))⟩⟩,
    ⟨.relation (.contact 0), [50], ⟨areaIndex (0, 2, 4), false, ((mkRat (104667) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [30, 55, 9, 41, 2, 44, 15], ⟨areaIndex (1, 4, 6), true, ((mkRat (160903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 3, true⟩, [30, 23, 54, 42, 1, 34], ⟨areaIndex (1, 3, 8), false, ((mkRat (95913) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 7, true⟩, [30, 23, 54, 42, 3, 13], ⟨areaIndex (1, 7, 8), true, ((mkRat (12851) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [30, 23, 54, 42, 49, 56], ⟨areaIndex (7, 8, 9), true, ((mkRat (23133) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [33, 18, 58, 12, 0, 5, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (147753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [34, 23, 60, 14, 1, 53], ⟨areaIndex (0, 3, 8), true, ((mkRat (269193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [34, 23, 60, 14, 36, 37], ⟨areaIndex (4, 7, 8), false, ((mkRat (529483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [59, 22, 16, 12, 1, 51], ⟨areaIndex (0, 1, 6), true, ((mkRat (6879) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [38, 61, 25, 23, 19, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (2687) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [64, 61, 27, 26, 19, 66], ⟨areaIndex (3, 4, 9), true, ((mkRat (145493) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [16, 65, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (16179) 50000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [23, 25, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (60333) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 68, 16, 1, 59], ⟨areaIndex (0, 1, 6), true, ((mkRat (141971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [67, 63, 25, 7, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (74059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [19, 27, 71, 26, 64], ⟨areaIndex (3, 4, 9), true, ((mkRat (18489) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 49, 69, 54, 30], ⟨areaIndex (7, 8, 9), true, ((mkRat (119357) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [9, 71, 54, 18, 10, 19, 29], ⟨areaIndex (6, 7, 8), true, ((mkRat (6647) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 26, 7, 17, 2, 69, 33], ⟨areaIndex (0, 7, 9), true, ((mkRat (233183) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [16, 70, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (327971) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [9, 10, 74], ⟨areaIndex (0, 7, 8), true, ((mkRat (4568) 15625))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [23, 25, 73], ⟨areaIndex (3, 7, 9), true, ((mkRat (305357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 3, true⟩, [30, 23, 77, 63, 1, 34], ⟨areaIndex (1, 3, 8), false, ((mkRat (238469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [30, 23, 77, 63, 75, 78], ⟨areaIndex (7, 8, 9), true, ((mkRat (30437) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [79, 22, 16, 12, 1, 76], ⟨areaIndex (0, 1, 6), true, ((mkRat (143609) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [16, 81, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (329609) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [23, 25, 80], ⟨areaIndex (3, 7, 9), true, ((mkRat (76937) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 82, 16, 1, 79], ⟨areaIndex (0, 1, 6), true, ((mkRat (143929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [72, 63, 25, 7, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (1191) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [19, 27, 85, 26, 64], ⟨areaIndex (3, 4, 9), true, ((mkRat (29609) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 75, 83, 77, 30], ⟨areaIndex (7, 8, 9), true, ((mkRat (24503) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [9, 85, 77, 18, 10, 19, 29], ⟨areaIndex (6, 7, 8), true, ((mkRat (106673) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 26, 7, 17, 2, 83, 33], ⟨areaIndex (0, 7, 9), true, ((mkRat (234039) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [16, 84, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (329929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [9, 10, 88], ⟨areaIndex (0, 7, 8), true, ((mkRat (292673) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [23, 25, 87], ⟨areaIndex (3, 7, 9), true, ((mkRat (61703) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 3, true⟩, [30, 23, 91, 63, 1, 34], ⟨areaIndex (1, 3, 8), false, ((mkRat (476621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [30, 23, 91, 63, 89, 92], ⟨areaIndex (7, 8, 9), true, ((mkRat (122957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [93, 22, 16, 12, 1, 90], ⟨areaIndex (0, 1, 6), true, ((mkRat (144087) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [16, 95, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (330087) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [23, 25, 94], ⟨areaIndex (3, 7, 9), true, ((mkRat (308957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 96, 16, 1, 93], ⟨areaIndex (0, 1, 6), true, ((mkRat (72059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [86, 63, 25, 7, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (148917) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [19, 27, 99, 26, 64], ⟨areaIndex (3, 4, 9), true, ((mkRat (37013) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 89, 97, 91, 30], ⟨areaIndex (7, 8, 9), true, ((mkRat (123099) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [9, 99, 91, 18, 10, 19, 29], ⟨areaIndex (6, 7, 8), true, ((mkRat (106707) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 26, 7, 17, 2, 97, 33], ⟨areaIndex (0, 7, 9), true, ((mkRat (234209) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [16, 98, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (165059) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [9, 10, 102], ⟨areaIndex (0, 7, 8), true, ((mkRat (292707) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [23, 25, 101], ⟨areaIndex (3, 7, 9), true, ((mkRat (309099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 3, true⟩, [30, 23, 105, 63, 1, 34], ⟨areaIndex (1, 3, 8), false, ((mkRat (119147) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [30, 23, 105, 63, 103, 106], ⟨areaIndex (7, 8, 9), true, ((mkRat (61587) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [107, 22, 16, 12, 1, 104], ⟨areaIndex (0, 1, 6), true, ((mkRat (72067) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [16, 109, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (165067) 500000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [23, 25, 108], ⟨areaIndex (3, 7, 9), true, ((mkRat (154587) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 110, 16, 1, 107], ⟨areaIndex (0, 1, 6), true, ((mkRat (144137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [100, 63, 25, 7, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (148919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 103, 111, 105, 30], ⟨areaIndex (7, 8, 9), true, ((mkRat (61599) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [9, 113, 105, 18, 10, 19, 29], ⟨areaIndex (6, 7, 8), true, ((mkRat (106711) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 26, 7, 17, 2, 111, 33], ⟨areaIndex (0, 7, 9), true, ((mkRat (234239) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [16, 112, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (330137) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [9, 10, 115], ⟨areaIndex (0, 7, 8), true, ((mkRat (292711) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [23, 22, 115], ⟨areaIndex (3, 6, 7), true, ((mkRat (292711) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [23, 25, 114], ⟨areaIndex (3, 7, 9), true, ((mkRat (154599) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 3, true⟩, [30, 23, 118, 63, 1, 34], ⟨areaIndex (1, 3, 8), false, ((mkRat (59573) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [30, 23, 118, 63, 116, 120], ⟨areaIndex (7, 8, 9), true, ((mkRat (12321) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [121, 22, 16, 12, 1, 117], ⟨areaIndex (0, 1, 6), true, ((mkRat (144139) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [23, 25, 122], ⟨areaIndex (3, 7, 9), true, ((mkRat (30921) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 116, 124, 118, 30], ⟨areaIndex (7, 8, 9), true, ((mkRat (61607) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 26, 7, 17, 2, 124, 33], ⟨areaIndex (0, 7, 9), true, ((mkRat (58561) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [23, 25, 125], ⟨areaIndex (3, 7, 9), true, ((mkRat (154607) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [26, 27, 125], ⟨areaIndex (4, 7, 8), true, ((mkRat (154607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [30, 23, 118, 63, 126, 127], ⟨areaIndex (7, 8, 9), true, ((mkRat (7701) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [121, 22, 16, 12, 15, 19, 128], ⟨areaIndex (4, 6, 7), true, ((mkRat (182939) 500000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [23, 25, 129], ⟨areaIndex (3, 7, 9), true, ((mkRat (9663) 31250))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [130, 1, 9, 44, 52, 12, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (69837) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 26, 7, 17, 2, 131, 33], ⟨areaIndex (0, 7, 9), true, ((mkRat (46849) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [30, 23, 118, 63, 133, 131], ⟨areaIndex (7, 8, 9), true, ((mkRat (123217) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [23, 25, 134], ⟨areaIndex (3, 7, 9), true, ((mkRat (309217) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [26, 27, 134], ⟨areaIndex (4, 7, 8), true, ((mkRat (309217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [121, 22, 16, 12, 15, 19, 136], ⟨areaIndex (4, 6, 7), true, ((mkRat (365879) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 57 (0, 2, 4) true, [((mkRat (104667) 125000), []), (-1, [1])]⟩,
    ⟨.endpoint 50 (0, 1, 3) false, [((mkRat (104667) 125000), []), (-1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 19 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 44 (1, 3, 4) true, [((mkRat (638913) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 15 (1, 4, 7) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 62 (0, 2, 6) true, [((mkRat (-147753) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 119 (3, 6, 7) false, [((mkRat (-292711) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 137 (4, 6, 7) true, [((mkRat (-365879) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 123 (0, 1, 6) false, [((mkRat (-144139) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 136 (4, 7, 8) false, [((mkRat (-309217) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 113 (3, 4, 8) false, [((mkRat (-1148919) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 135 (3, 7, 9) true, [((mkRat (-309217) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 26 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 100 (3, 4, 9) false, [((mkRat (-287013) 250000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 10 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 12 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 16 (1, 6, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 17 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 132 (0, 4, 6) false, [((mkRat (-69837) 250000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 14 (1, 3, 8) true, [((mkRat (-279) 1000), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 118 (0, 7, 8) false, [((mkRat (-292711) 1000000), []), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 23 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩],
    [⟨0, 1, false, ((mkRat (104667) 125000))⟩,
    ⟨1, 0, false, ((mkRat (104667) 125000))⟩,
    ⟨2, 3, true, ((mkRat (55533) 500000))⟩,
    ⟨3, 2, false, ((mkRat (21929) 100000))⟩,
    ⟨3, 8, true, ((mkRat (883411) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (220537) 250000))⟩,
    ⟨4, 0, false, ((mkRat (797339) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (350433) 500000))⟩,
    ⟨6, 7, true, ((mkRat (22057) 125000))⟩,
    ⟨7, 6, false, ((mkRat (337123) 500000))⟩,
    ⟨8, 7, false, ((mkRat (589411) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (102829) 500000))⟩,
    ⟨10, 11, false, ((mkRat (652149) 1000000))⟩,
    ⟨11, 10, true, ((mkRat (15523) 25000))⟩,
    ⟨11, 11, true, ((mkRat (186789) 500000))⟩,
    ⟨12, 12, false, ((mkRat (163969) 250000))⟩,
    ⟨13, 13, false, ((mkRat (895381) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (379329) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (615839) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (248883) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (103723) 500000))⟩,
    ⟨17, 7, true, ((mkRat (73617) 250000))⟩,
    ⟨18, 7, false, ((mkRat (291803) 500000))⟩,
    ⟨19, 13, true, ((mkRat (27247) 40000))⟩,
    ⟨20, 6, true, ((mkRat (312053) 1000000))⟩,
    ⟨21, 11, true, ((mkRat (206109) 500000))⟩,
    ⟨22, 10, true, ((mkRat (164217) 250000))⟩,
    ⟨23, 1, false, ((mkRat (350433) 500000))⟩,
    ⟨24, 1, true, ((mkRat (84819) 200000))⟩,
    ⟨24, 2, true, ((mkRat (33173) 250000))⟩,
    ⟨2, 3, true, ((mkRat (33173) 250000))⟩,
    ⟨3, 2, false, ((mkRat (199823) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (199823) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (932869) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (932869) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (344293) 500000))⟩,
    ⟨7, 6, false, ((mkRat (662507) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (115629) 200000))⟩,
    ⟨25, 10, false, ((mkRat (223193) 250000))⟩,
    ⟨10, 11, false, ((mkRat (25739) 40000))⟩,
    ⟨11, 10, true, ((mkRat (660919) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (25739) 40000))⟩,
    ⟨13, 13, false, ((mkRat (223193) 250000))⟩,
    ⟨14, 12, true, ((mkRat (205311) 500000))⟩,
    ⟨15, 6, true, ((mkRat (3677) 10000))⟩,
    ⟨17, 7, true, ((mkRat (318779) 1000000))⟩,
    ⟨18, 7, false, ((mkRat (565837) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (89603) 125000))⟩,
    ⟨21, 11, true, ((mkRat (441267) 1000000))⟩,
    ⟨22, 10, true, ((mkRat (140871) 200000))⟩,
    ⟨22, 11, false, ((mkRat (643243) 1000000))⟩,
    ⟨23, 0, true, ((mkRat (84819) 200000))⟩,
    ⟨23, 1, false, ((mkRat (344293) 500000))⟩,
    ⟨24, 1, true, ((mkRat (465411) 1000000))⟩,
    ⟨24, 2, true, ((mkRat (135059) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (465411) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (135059) 1000000))⟩,
    ⟨3, 2, false, ((mkRat (98817) 500000))⟩,
    ⟨3, 3, false, ((mkRat (98817) 500000))⟩,
    ⟨3, 8, true, ((mkRat (37497) 40000))⟩,
    ⟨3, 9, true, ((mkRat (37497) 40000))⟩,
    ⟨5, 0, false, ((mkRat (343603) 500000))⟩,
    ⟨7, 6, false, ((mkRat (661583) 1000000))⟩,
    ⟨25, 10, false, ((mkRat (892479) 1000000))⟩,
    ⟨10, 11, false, ((mkRat (257) 400))⟩,
    ⟨12, 12, false, ((mkRat (257) 400))⟩,
    ⟨13, 13, false, ((mkRat (892479) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (331) 800))⟩,
    ⟨15, 6, true, ((mkRat (391831) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (67971) 200000))⟩,
    ⟨18, 7, false, ((mkRat (4507) 8000))⟩,
    ⟨19, 13, true, ((mkRat (376853) 500000))⟩,
    ⟨21, 11, true, ((mkRat (224789) 500000))⟩,
    ⟨22, 10, true, ((mkRat (178539) 250000))⟩,
    ⟨22, 11, false, ((mkRat (159951) 250000))⟩,
    ⟨23, 1, false, ((mkRat (343603) 500000))⟩],
    [((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391831) 1000000), (mkRat (661583) 1000000)), ((mkRat (67971) 200000), (mkRat (4507) 8000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (178539) 250000), (mkRat (892479) 1000000)), ((mkRat (224789) 500000), (mkRat (159951) 250000)), ((mkRat (331) 800), (mkRat (257) 400)), ((mkRat (376853) 500000), (mkRat (892479) 1000000))]⟩⟩

def mmpm_node_rpmpppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-104551852689) 500000000000)),
    .box (0, 3, 8) true ((mkRat (-136596902657) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-125345231) 200000000)),
    .box (0, 4, 6) false ((mkRat (-1121955781) 4000000000)),
    .box (0, 4, 8) false ((mkRat (-73463622033) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-118682902657) 500000000000)),
    .box (0, 6, 9) true ((mkRat (33321530907) 500000000000)),
    .box (0, 7, 8) false ((mkRat (-296636883) 10000000000)),
    .box (0, 7, 9) true ((mkRat (-1280856941) 20000000000)),
    .box (0, 8, 9) true ((mkRat (-15898699017) 125000000000)),
    .box (1, 2, 8) true ((mkRat (-160747762759) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-157640657) 500000000)),
    .box (1, 3, 8) true ((mkRat (-7000173827) 62500000000)),
    .box (1, 3, 9) true ((mkRat (-53812083) 200000000)),
    .box (1, 6, 7) true ((mkRat (-43492858817) 500000000000)),
    .box (1, 6, 9) true ((mkRat (-10004209629) 200000000000)),
    .box (1, 7, 8) false ((mkRat (-20337328773) 125000000000)),
    .box (1, 8, 9) true ((mkRat (-134207903) 2000000000)),
    .box (2, 4, 8) false ((mkRat (-30881350077) 125000000000)),
    .box (2, 4, 9) false ((mkRat (-11942169229) 125000000000)),
    .box (2, 6, 7) false ((mkRat (3575568203) 100000000000)),
    .box (2, 6, 8) false ((mkRat (40974398313) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-44667695971) 250000000000)),
    .box (2, 8, 9) true ((mkRat (-2525700673) 62500000000)),
    .box (3, 6, 8) false ((mkRat (4820684439) 250000000000)),
    .box (3, 6, 9) false ((mkRat (41739593201) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (36962165503) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (9953103253) 500000000000)),
    .box (6, 7, 8) false ((mkRat (70091793123) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (5604900511) 1000000000000)),
    .box (6, 8, 9) true ((mkRat (9098190119) 500000000000)),
    .capacity ⟨(0, 2, 7), [6], 8, ((2, 7, 8), false)⟩ true ((mkRat (343603) 500000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (465411) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (17451516267) 40000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (240235200511) 250000000000))),
    (.floor (0, 3, 7) true, ((mkRat (739791) 1000000))),
    (.floor (0, 4, 7) false, ((mkRat (739791) 1000000))),
    (.floor (0, 4, 9) false, ((mkRat (118682902657) 500000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (7449722609) 31250000000))),
    (.floor (1, 2, 4) true, ((mkRat (7449722609) 31250000000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (7091560321) 10000000000))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 8) true, ((mkRat (2001127537) 20000000000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (981759066519) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (34935692677) 40000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (34935692677) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (415879722449) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (18746180849) 31250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (864941) 1000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (235419630587) 500000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (235419630587) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (748122933481) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (405657329) 800000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (238041277551) 500000000000)))], #[⟨.relation (.fan (2, 3, 7) 8), [19, 20, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (35757) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [25, 0, 15, 5, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (9021) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [41, 15, 25, 11, 35], ⟨areaIndex (2, 3, 8), true, ((mkRat (117903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [22, 27, 23, 25, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (7217) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [22, 1, 16, 4, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (5951) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [44, 7, 29, 4, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (29727) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [46, 16, 28, 45, 38], ⟨areaIndex (1, 4, 9), true, ((mkRat (12847) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [22, 29, 44, 28, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (40941) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [28, 2, 18, 6, 36], ⟨areaIndex (0, 7, 9), true, ((mkRat (116149) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [25, 49, 26, 10, 31], ⟨areaIndex (7, 8, 9), true, ((mkRat (5693) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [8, 44, 10, 21, 9, 22, 30], ⟨areaIndex (6, 7, 8), true, ((mkRat (105843) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 28, 4, 18, 1, 26, 34], ⟨areaIndex (0, 7, 9), true, ((mkRat (264383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [22, 4, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (195387) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [22, 4, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (195387) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [8, 9, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (291843) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [28, 47, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (36097) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [43, 20, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (303903) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 48, 28], ⟨areaIndex (3, 7, 9), false, ((mkRat (491359) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [25, 27, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (14993) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 7, true⟩, [31, 25, 55, 42, 2, 14], ⟨areaIndex (1, 7, 8), true, ((mkRat (14171) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [31, 25, 55, 42, 52, 59], ⟨areaIndex (7, 8, 9), true, ((mkRat (128349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [35, 25, 60, 15, 0, 54], ⟨areaIndex (0, 3, 8), true, ((mkRat (151071) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 3, false⟩, [35, 25, 60, 15, 11, 57], ⟨areaIndex (2, 3, 8), true, ((mkRat (6183) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 1, 4, true⟩, [37, 25, 20, 63, 12, 45, 56], ⟨areaIndex (1, 4, 8), true, ((mkRat (55953) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [38, 28, 59, 48, 30, 31], ⟨areaIndex (0, 3, 9), false, ((mkRat (167199) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [58, 61, 27, 25, 22, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (162349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 4, true⟩, [40, 61, 29, 28, 56, 64], ⟨areaIndex (1, 4, 9), true, ((mkRat (111061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [40, 61, 29, 28, 22, 66], ⟨areaIndex (3, 4, 9), true, ((mkRat (83641) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [28, 67, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (297061) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [63, 20, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (15483) 50000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [25, 27, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (314349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [54, 1, 53, 0, 30], ⟨areaIndex (0, 1, 7), true, ((mkRat (444533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [70, 0, 14, 3, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (120261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [68, 62, 27, 4, 65], ⟨areaIndex (3, 4, 8), true, ((mkRat (167357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [70, 15, 25, 73, 35], ⟨areaIndex (2, 3, 8), true, ((mkRat (62873) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [22, 1, 69, 4, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (12523) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [68, 69, 28, 76, 38], ⟨areaIndex (1, 4, 9), true, ((mkRat (116239) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [22, 29, 74, 28, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (168261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [25, 52, 71, 55, 31], ⟨areaIndex (7, 8, 9), true, ((mkRat (133191) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [8, 74, 55, 21, 9, 22, 30], ⟨areaIndex (6, 7, 8), true, ((mkRat (2731) 25000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 28, 4, 18, 1, 71, 34], ⟨areaIndex (0, 7, 9), true, ((mkRat (269863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [8, 9, 80], ⟨areaIndex (0, 7, 8), true, ((mkRat (7381) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [28, 77, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (302239) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [75, 20, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (155873) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [25, 27, 79], ⟨areaIndex (3, 7, 9), true, ((mkRat (319191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 7, true⟩, [31, 25, 82, 62, 72, 14], ⟨areaIndex (1, 7, 8), true, ((mkRat (17941) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [31, 25, 82, 62, 81, 85], ⟨areaIndex (7, 8, 9), true, ((mkRat (68317) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 3, false⟩, [35, 25, 86, 15, 73, 84], ⟨areaIndex (2, 3, 8), true, ((mkRat (126419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [38, 28, 85, 78, 30, 31], ⟨areaIndex (0, 3, 9), false, ((mkRat (835343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [38, 28, 85, 78, 76, 83], ⟨areaIndex (1, 4, 9), true, ((mkRat (3681) 31250))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [28, 90, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (18987) 62500))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [88, 20, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (312419) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [25, 27, 87], ⟨areaIndex (3, 7, 9), true, ((mkRat (161317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [92, 0, 14, 3, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (30249) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [78, 62, 27, 4, 89], ⟨areaIndex (3, 4, 8), true, ((mkRat (83921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [92, 15, 25, 94, 35], ⟨areaIndex (2, 3, 8), true, ((mkRat (63397) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [22, 1, 91, 4, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (204071) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [78, 91, 28, 97, 38], ⟨areaIndex (1, 4, 9), true, ((mkRat (59531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [22, 29, 95, 28, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (33671) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [25, 81, 93, 82, 31], ⟨areaIndex (7, 8, 9), true, ((mkRat (68899) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [8, 95, 82, 21, 9, 22, 30], ⟨areaIndex (6, 7, 8), true, ((mkRat (109607) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 28, 4, 18, 1, 93, 34], ⟨areaIndex (0, 7, 9), true, ((mkRat (67787) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [8, 9, 101], ⟨areaIndex (0, 7, 8), true, ((mkRat (295607) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [28, 98, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (152531) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [96, 20, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (156397) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [25, 27, 100], ⟨areaIndex (3, 7, 9), true, ((mkRat (161899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 7, true⟩, [31, 25, 103, 62, 72, 14], ⟨areaIndex (1, 7, 8), true, ((mkRat (143677) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [31, 25, 103, 62, 102, 106], ⟨areaIndex (7, 8, 9), true, ((mkRat (4327) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 3, false⟩, [35, 25, 107, 15, 94, 105], ⟨areaIndex (2, 3, 8), true, ((mkRat (25383) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [38, 28, 106, 99, 30, 31], ⟨areaIndex (0, 3, 9), false, ((mkRat (83533) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [38, 28, 106, 99, 97, 104], ⟨areaIndex (1, 4, 9), true, ((mkRat (59693) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [28, 111, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (152693) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [109, 20, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (62583) 200000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [25, 27, 108], ⟨areaIndex (3, 7, 9), true, ((mkRat (20279) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [113, 0, 14, 3, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (242257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [99, 62, 27, 4, 110], ⟨areaIndex (3, 4, 8), true, ((mkRat (167879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [113, 15, 25, 115, 35], ⟨areaIndex (2, 3, 8), true, ((mkRat (126983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [22, 1, 112, 4, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (81979) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [99, 112, 28, 118, 38], ⟨areaIndex (1, 4, 9), true, ((mkRat (119677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [22, 29, 116, 28, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (168363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [25, 102, 114, 103, 31], ⟨areaIndex (7, 8, 9), true, ((mkRat (138689) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [8, 116, 103, 21, 9, 22, 30], ⟨areaIndex (6, 7, 8), true, ((mkRat (54823) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 28, 4, 18, 1, 114, 34], ⟨areaIndex (0, 7, 9), true, ((mkRat (271431) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [8, 9, 122], ⟨areaIndex (0, 7, 8), true, ((mkRat (147823) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [28, 119, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (305677) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [117, 20, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (312983) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [25, 27, 121], ⟨areaIndex (3, 7, 9), true, ((mkRat (324689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 7, true⟩, [31, 25, 124, 62, 72, 14], ⟨areaIndex (1, 7, 8), true, ((mkRat (57477) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [31, 25, 124, 62, 123, 127], ⟨areaIndex (7, 8, 9), true, ((mkRat (13881) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 3, false⟩, [35, 25, 128, 15, 115, 126], ⟨areaIndex (2, 3, 8), true, ((mkRat (25401) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [38, 28, 127, 120, 30, 31], ⟨areaIndex (0, 3, 9), false, ((mkRat (13052) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [38, 28, 127, 120, 118, 125], ⟨areaIndex (1, 4, 9), true, ((mkRat (59873) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [28, 132, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (152873) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [130, 20, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (62601) 200000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [25, 27, 129], ⟨areaIndex (3, 7, 9), true, ((mkRat (32481) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [134, 0, 14, 3, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (48461) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [120, 62, 27, 4, 131], ⟨areaIndex (3, 4, 8), true, ((mkRat (83941) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [134, 15, 25, 136, 35], ⟨areaIndex (2, 3, 8), true, ((mkRat (127017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [22, 1, 133, 4, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (410291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [120, 133, 28, 139, 38], ⟨areaIndex (1, 4, 9), true, ((mkRat (119811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [25, 123, 135, 124, 31], ⟨areaIndex (7, 8, 9), true, ((mkRat (138851) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [8, 137, 124, 21, 9, 22, 30], ⟨areaIndex (6, 7, 8), true, ((mkRat (2193) 20000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 28, 4, 18, 1, 135, 34], ⟨areaIndex (0, 7, 9), true, ((mkRat (54297) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [8, 9, 142], ⟨areaIndex (0, 7, 8), true, ((mkRat (5913) 20000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [28, 140, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (305811) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [138, 20, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (313017) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [25, 24, 142], ⟨areaIndex (3, 6, 7), true, ((mkRat (5913) 20000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [25, 27, 141], ⟨areaIndex (3, 7, 9), true, ((mkRat (324851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 3, true⟩, [31, 25, 144, 62, 0, 35], ⟨areaIndex (1, 3, 8), false, ((mkRat (86099) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 7, true⟩, [31, 25, 144, 62, 72, 14], ⟨areaIndex (1, 7, 8), true, ((mkRat (287389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [31, 25, 144, 62, 143, 148], ⟨areaIndex (7, 8, 9), true, ((mkRat (17359) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 3, false⟩, [35, 25, 150, 15, 136, 146], ⟨areaIndex (2, 3, 8), true, ((mkRat (127021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [38, 28, 148, 120, 139, 145], ⟨areaIndex (1, 4, 9), true, ((mkRat (4793) 40000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [28, 153, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (12233) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [152, 20, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (313021) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [25, 27, 151], ⟨areaIndex (3, 7, 9), true, ((mkRat (40609) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [155, 0, 14, 3, 31], ⟨areaIndex (1, 2, 3), true, ((mkRat (242313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [155, 15, 25, 157, 35], ⟨areaIndex (2, 3, 8), true, ((mkRat (127023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [22, 1, 154, 4, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (205189) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [120, 154, 28, 159, 38], ⟨areaIndex (1, 4, 9), true, ((mkRat (119839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [25, 143, 156, 144, 31], ⟨areaIndex (7, 8, 9), true, ((mkRat (138879) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 28, 4, 18, 1, 156, 34], ⟨areaIndex (0, 7, 9), true, ((mkRat (135747) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [28, 160, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (305839) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [158, 20, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (313023) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [25, 27, 161], ⟨areaIndex (3, 7, 9), true, ((mkRat (324879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [31, 25, 144, 62, 162, 165], ⟨areaIndex (7, 8, 9), true, ((mkRat (138883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 3, false⟩, [35, 25, 150, 15, 157, 164], ⟨areaIndex (2, 3, 8), true, ((mkRat (7939) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [38, 28, 165, 120, 159, 163], ⟨areaIndex (1, 4, 9), true, ((mkRat (59921) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [28, 168, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (152921) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [167, 20, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (4891) 15625))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [25, 27, 166], ⟨areaIndex (3, 7, 9), true, ((mkRat (324883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [22, 1, 169, 4, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (410397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [120, 169, 28, 172, 38], ⟨areaIndex (1, 4, 9), true, ((mkRat (23969) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [25, 162, 171, 144, 31], ⟨areaIndex (7, 8, 9), true, ((mkRat (34721) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [28, 173, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (61169) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [25, 27, 174], ⟨areaIndex (3, 7, 9), true, ((mkRat (81221) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 174], ⟨areaIndex (4, 7, 8), true, ((mkRat (81221) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [38, 28, 176, 120, 172, 175], ⟨areaIndex (1, 4, 9), true, ((mkRat (59923) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [28, 178, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (152923) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [22, 1, 179, 4, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (410401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [120, 179, 28, 180, 38], ⟨areaIndex (1, 4, 9), true, ((mkRat (119847) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [28, 181, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (305847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [149, 24, 17, 13, 182, 22, 177], ⟨areaIndex (4, 6, 7), true, ((mkRat (98453) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 170 (2, 3, 7) true, [((mkRat (-4891) 15625), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 22 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 182 (1, 4, 7) false, [((mkRat (-305847) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 147 (3, 6, 7) false, [((mkRat (-5913) 20000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 183 (4, 6, 7) true, [((mkRat (-98453) 250000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 25 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 177 (4, 7, 8) false, [((mkRat (-81221) 250000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 176 (3, 7, 9) true, [((mkRat (-81221) 250000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 28 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 120 (3, 4, 9) false, [((mkRat (-1168363) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 8 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 13 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 17 (1, 6, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 18 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 144 (0, 7, 8) false, [((mkRat (-5913) 20000), []), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.endpoint 15 (1, 3, 8) true, [((mkRat (-279) 1000), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 20 (2, 7, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 9]), (1, [1, 11]), (-1, [8, 11]), (1, [9, 10])]⟩],
    [⟨0, 1, true, ((mkRat (235283) 500000))⟩,
    ⟨0, 2, true, ((mkRat (13533) 100000))⟩,
    ⟨1, 0, true, ((mkRat (235283) 500000))⟩,
    ⟨1, 3, true, ((mkRat (13533) 100000))⟩,
    ⟨2, 1, false, ((mkRat (647779) 1000000))⟩,
    ⟨3, 2, false, ((mkRat (98691) 500000))⟩,
    ⟨3, 3, false, ((mkRat (98691) 500000))⟩,
    ⟨3, 8, true, ((mkRat (234487) 250000))⟩,
    ⟨3, 9, true, ((mkRat (234487) 250000))⟩,
    ⟨4, 0, false, ((mkRat (655997) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (329039) 500000))⟩,
    ⟨6, 7, false, ((mkRat (544553) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (178489) 200000))⟩,
    ⟨8, 11, false, ((mkRat (624269) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (624269) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (178489) 200000))⟩,
    ⟨11, 12, true, ((mkRat (218799) 500000))⟩,
    ⟨12, 6, true, ((mkRat (205883) 500000))⟩,
    ⟨13, 7, true, ((mkRat (171477) 500000))⟩,
    ⟨14, 7, false, ((mkRat (10743) 20000))⟩,
    ⟨15, 13, true, ((mkRat (768091) 1000000))⟩,
    ⟨16, 10, true, ((mkRat (71733) 100000))⟩,
    ⟨17, 11, true, ((mkRat (225193) 500000))⟩,
    ⟨18, 10, true, ((mkRat (193517) 250000))⟩,
    ⟨0, 1, true, ((mkRat (471167) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (143567) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (471167) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (17721) 125000))⟩,
    ⟨2, 1, false, ((mkRat (128981) 200000))⟩,
    ⟨3, 2, false, ((mkRat (191361) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (189663) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (190421) 200000))⟩,
    ⟨3, 9, true, ((mkRat (476103) 500000))⟩,
    ⟨4, 0, false, ((mkRat (651527) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (65479) 100000))⟩,
    ⟨7, 10, false, ((mkRat (891411) 1000000))⟩,
    ⟨8, 11, false, ((mkRat (12429) 20000))⟩,
    ⟨9, 12, false, ((mkRat (124131) 200000))⟩,
    ⟨10, 13, false, ((mkRat (445819) 500000))⟩,
    ⟨11, 12, true, ((mkRat (446943) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (52441) 125000))⟩,
    ⟨13, 7, true, ((mkRat (349657) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (533043) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (194791) 250000))⟩,
    ⟨17, 11, true, ((mkRat (22907) 50000))⟩,
    ⟨18, 10, true, ((mkRat (784503) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (60749) 125000))⟩,
    ⟨0, 2, true, ((mkRat (144207) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (490343) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (142741) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (6423) 10000))⟩,
    ⟨3, 2, false, ((mkRat (47611) 250000))⟩,
    ⟨3, 3, false, ((mkRat (189057) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (238421) 250000))⟩,
    ⟨3, 9, true, ((mkRat (953763) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (325463) 500000))⟩,
    ⟨5, 6, false, ((mkRat (654531) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (891329) 1000000))⟩,
    ⟨8, 11, false, ((mkRat (621021) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (620371) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (178303) 200000))⟩,
    ⟨11, 12, true, ((mkRat (89629) 200000))⟩,
    ⟨12, 6, true, ((mkRat (213231) 500000))⟩,
    ⟨13, 7, true, ((mkRat (178393) 500000))⟩,
    ⟨14, 7, false, ((mkRat (13307) 25000))⟩,
    ⟨15, 13, true, ((mkRat (395511) 500000))⟩,
    ⟨17, 11, true, ((mkRat (460821) 1000000))⟩,
    ⟨18, 10, true, ((mkRat (397257) 500000))⟩],
    [((mkRat (490343) 1000000), (mkRat (325463) 500000)), ((mkRat (60749) 125000), (mkRat (6423) 10000)), ((mkRat (144207) 1000000), (mkRat (47611) 250000)), ((mkRat (142741) 1000000), (mkRat (189057) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (213231) 500000), (mkRat (654531) 1000000)), ((mkRat (178393) 500000), (mkRat (13307) 25000)), ((mkRat (238421) 250000), 1), ((mkRat (953763) 1000000), 1), ((mkRat (397257) 500000), (mkRat (891329) 1000000)), ((mkRat (460821) 1000000), (mkRat (621021) 1000000)), ((mkRat (89629) 200000), (mkRat (620371) 1000000)), ((mkRat (395511) 500000), (mkRat (178303) 200000))]⟩⟩

def mmpm_node_rpmpppStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rpmpppStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rpmpppStage0SignData1 : List SignStep := (mmpm_node_rpmpppStage0.signs.drop 0).take 8
def mmpm_node_rpmpppStage0Facts1 : List SFact := mmpm_node_rpmpppStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpppStage0Facts0
theorem mmpm_node_rpmpppStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts0 mmpm_node_rpmpppStage0SignData1 = some mmpm_node_rpmpppStage0Facts1 := by
  decide +kernel

def mmpm_node_rpmpppStage0SignData2 : List SignStep := (mmpm_node_rpmpppStage0.signs.drop 8).take 8
def mmpm_node_rpmpppStage0Facts2 : List SFact := mmpm_node_rpmpppStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpppStage0Facts1
theorem mmpm_node_rpmpppStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts1 mmpm_node_rpmpppStage0SignData2 = some mmpm_node_rpmpppStage0Facts2 := by
  decide +kernel

def mmpm_node_rpmpppStage0SignData3 : List SignStep := (mmpm_node_rpmpppStage0.signs.drop 16).take 8
def mmpm_node_rpmpppStage0Facts3 : List SFact := mmpm_node_rpmpppStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpppStage0Facts2
theorem mmpm_node_rpmpppStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts2 mmpm_node_rpmpppStage0SignData3 = some mmpm_node_rpmpppStage0Facts3 := by
  decide +kernel

def mmpm_node_rpmpppStage0SignData4 : List SignStep := (mmpm_node_rpmpppStage0.signs.drop 24).take 6
def mmpm_node_rpmpppStage0Facts4 : List SFact := mmpm_node_rpmpppStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpppStage0Facts3
theorem mmpm_node_rpmpppStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts3 mmpm_node_rpmpppStage0SignData4 = some mmpm_node_rpmpppStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts0 mmpm_node_rpmpppStage0.signs = some mmpm_node_rpmpppStage0Facts4 := by
  let chunks := mmpm_node_rpmpppStage0SignData1 ++ (mmpm_node_rpmpppStage0SignData2 ++ (mmpm_node_rpmpppStage0SignData3 ++ (mmpm_node_rpmpppStage0SignData4)))
  have hSteps : chunks = mmpm_node_rpmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts0 steps = some mmpm_node_rpmpppStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rpmpppStage0Signs1_checked (replaySigns_compose mmpm_node_rpmpppStage0Signs2_checked (replaySigns_compose mmpm_node_rpmpppStage0Signs3_checked (mmpm_node_rpmpppStage0Signs4_checked))))

theorem mmpm_node_rpmpppStage0Seeds0_checked :
    (listSlice mmpm_node_rpmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Seeds1_checked :
    (listSlice mmpm_node_rpmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Seeds2_checked :
    (listSlice mmpm_node_rpmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Seeds3_checked :
    (listSlice mmpm_node_rpmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Seeds4_checked :
    (listSlice mmpm_node_rpmpppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Seeds_checked : mmpm_node_rpmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmpppStage0Seeds0_checked, mmpm_node_rpmpppStage0Seeds1_checked, mmpm_node_rpmpppStage0Seeds2_checked, mmpm_node_rpmpppStage0Seeds3_checked, mmpm_node_rpmpppStage0Seeds4_checked]

def mmpm_node_rpmpppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40742689) 244140625))⟩,
    ⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨18, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨39, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨134, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨138, false, ((mkRat (139071420861) 250000000000))⟩,
    ⟨147, false, ((mkRat (272145920151) 500000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨478, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨16, true, ((mkRat (57469) 500000))⟩,
    ⟨36, true, ((mkRat (198669) 1000000))⟩,
    ⟨38, true, ((mkRat (64441) 250000))⟩,
    ⟨348, true, ((mkRat (65223) 500000))⟩,
    ⟨134, true, ((mkRat (361087) 1000000))⟩,
    ⟨349, true, ((mkRat (26761) 200000))⟩,
    ⟨79, true, ((mkRat (182659) 1000000))⟩,
    ⟨789, true, ((mkRat (2081) 20000))⟩,
    ⟨678, true, ((mkRat (103687) 1000000))⟩,
    ⟨79, true, ((mkRat (57499) 250000))⟩,
    ⟨13, false, ((mkRat (104667) 125000))⟩,
    ⟨18, true, ((mkRat (150469) 500000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨78, true, ((mkRat (289687) 1000000))⟩,
    ⟨367, true, ((mkRat (289687) 1000000))⟩,
    ⟨379, true, ((mkRat (5801) 20000))⟩,
    ⟨24, false, ((mkRat (104667) 125000))⟩,
    ⟨146, true, ((mkRat (160903) 1000000))⟩,
    ⟨138, false, ((mkRat (95913) 200000))⟩,
    ⟨178, true, ((mkRat (12851) 50000))⟩,
    ⟨789, true, ((mkRat (23133) 200000))⟩,
    ⟨26, true, ((mkRat (147753) 1000000))⟩,
    ⟨38, true, ((mkRat (269193) 1000000))⟩,
    ⟨478, false, ((mkRat (529483) 1000000))⟩,
    ⟨16, true, ((mkRat (6879) 50000))⟩,
    ⟨348, true, ((mkRat (2687) 20000))⟩,
    ⟨349, true, ((mkRat (145493) 1000000))⟩,
    ⟨18, true, ((mkRat (16179) 50000))⟩,
    ⟨379, true, ((mkRat (60333) 200000))⟩,
    ⟨16, true, ((mkRat (141971) 1000000))⟩,
    ⟨348, true, ((mkRat (74059) 500000))⟩,
    ⟨349, true, ((mkRat (18489) 125000))⟩,
    ⟨789, true, ((mkRat (119357) 1000000))⟩,
    ⟨678, true, ((mkRat (6647) 62500))⟩,
    ⟨79, true, ((mkRat (233183) 1000000))⟩,
    ⟨18, true, ((mkRat (327971) 1000000))⟩,
    ⟨78, true, ((mkRat (4568) 15625))⟩,
    ⟨379, true, ((mkRat (305357) 1000000))⟩,
    ⟨138, false, ((mkRat (238469) 500000))⟩,
    ⟨789, true, ((mkRat (30437) 250000))⟩,
    ⟨16, true, ((mkRat (143609) 1000000))⟩,
    ⟨18, true, ((mkRat (329609) 1000000))⟩,
    ⟨379, true, ((mkRat (76937) 250000))⟩,
    ⟨16, true, ((mkRat (143929) 1000000))⟩,
    ⟨348, true, ((mkRat (1191) 8000))⟩,
    ⟨349, true, ((mkRat (29609) 200000))⟩,
    ⟨789, true, ((mkRat (24503) 200000))⟩,
    ⟨678, true, ((mkRat (106673) 1000000))⟩,
    ⟨79, true, ((mkRat (234039) 1000000))⟩,
    ⟨18, true, ((mkRat (329929) 1000000))⟩,
    ⟨78, true, ((mkRat (292673) 1000000))⟩,
    ⟨379, true, ((mkRat (61703) 200000))⟩,
    ⟨138, false, ((mkRat (476621) 1000000))⟩,
    ⟨789, true, ((mkRat (122957) 1000000))⟩,
    ⟨16, true, ((mkRat (144087) 1000000))⟩,
    ⟨18, true, ((mkRat (330087) 1000000))⟩,
    ⟨379, true, ((mkRat (308957) 1000000))⟩,
    ⟨16, true, ((mkRat (72059) 500000))⟩,
    ⟨348, true, ((mkRat (148917) 1000000))⟩,
    ⟨349, true, ((mkRat (37013) 250000))⟩,
    ⟨789, true, ((mkRat (123099) 1000000))⟩,
    ⟨678, true, ((mkRat (106707) 1000000))⟩,
    ⟨79, true, ((mkRat (234209) 1000000))⟩,
    ⟨18, true, ((mkRat (165059) 500000))⟩,
    ⟨78, true, ((mkRat (292707) 1000000))⟩,
    ⟨379, true, ((mkRat (309099) 1000000))⟩,
    ⟨138, false, ((mkRat (119147) 250000))⟩,
    ⟨789, true, ((mkRat (61587) 500000))⟩,
    ⟨16, true, ((mkRat (72067) 500000))⟩,
    ⟨18, true, ((mkRat (165067) 500000))⟩,
    ⟨379, true, ((mkRat (154587) 500000))⟩,
    ⟨16, true, ((mkRat (144137) 1000000))⟩,
    ⟨348, true, ((mkRat (148919) 1000000))⟩,
    ⟨789, true, ((mkRat (61599) 500000))⟩,
    ⟨678, true, ((mkRat (106711) 1000000))⟩,
    ⟨79, true, ((mkRat (234239) 1000000))⟩,
    ⟨18, true, ((mkRat (330137) 1000000))⟩,
    ⟨78, true, ((mkRat (292711) 1000000))⟩,
    ⟨367, true, ((mkRat (292711) 1000000))⟩,
    ⟨379, true, ((mkRat (154599) 500000))⟩,
    ⟨138, false, ((mkRat (59573) 125000))⟩,
    ⟨789, true, ((mkRat (12321) 100000))⟩,
    ⟨16, true, ((mkRat (144139) 1000000))⟩,
    ⟨379, true, ((mkRat (30921) 100000))⟩,
    ⟨789, true, ((mkRat (61607) 500000))⟩,
    ⟨79, true, ((mkRat (58561) 250000))⟩,
    ⟨379, true, ((mkRat (154607) 500000))⟩,
    ⟨478, true, ((mkRat (154607) 500000))⟩,
    ⟨789, true, ((mkRat (7701) 62500))⟩,
    ⟨467, true, ((mkRat (182939) 500000))⟩,
    ⟨379, true, ((mkRat (9663) 31250))⟩,
    ⟨46, true, ((mkRat (69837) 250000))⟩,
    ⟨79, true, ((mkRat (46849) 200000))⟩,
    ⟨789, true, ((mkRat (123217) 1000000))⟩,
    ⟨379, true, ((mkRat (309217) 1000000))⟩,
    ⟨478, true, ((mkRat (309217) 1000000))⟩,
    ⟨467, true, ((mkRat (365879) 1000000))⟩]
theorem mmpm_node_rpmpppStage0Records_eq : mmpm_node_rpmpppStage0Records = mmpm_node_rpmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmpppStage0Area0_checked :
    mmpm_node_rpmpppStage0.area.checkSlice .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 mmpm_node_rpmpppStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Area1_checked :
    mmpm_node_rpmpppStage0.area.checkSlice .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 mmpm_node_rpmpppStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Area2_checked :
    mmpm_node_rpmpppStage0.area.checkSlice .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 mmpm_node_rpmpppStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Area3_checked :
    mmpm_node_rpmpppStage0.area.checkSlice .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 mmpm_node_rpmpppStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Area4_checked :
    mmpm_node_rpmpppStage0.area.checkSlice .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 mmpm_node_rpmpppStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Area5_checked :
    mmpm_node_rpmpppStage0.area.checkSlice .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 mmpm_node_rpmpppStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Area6_checked :
    mmpm_node_rpmpppStage0.area.checkSlice .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 mmpm_node_rpmpppStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Area7_checked :
    mmpm_node_rpmpppStage0.area.checkSlice .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 mmpm_node_rpmpppStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Area8_checked :
    mmpm_node_rpmpppStage0.area.checkSlice .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 mmpm_node_rpmpppStage0Records (96,2) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Area_checked :
    mmpm_node_rpmpppStage0.area.check .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 2)] mmpm_node_rpmpppStage0Records_eq (by decide +kernel) mmpm_node_rpmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmpppStage0Area0_checked, mmpm_node_rpmpppStage0Area1_checked, mmpm_node_rpmpppStage0Area2_checked, mmpm_node_rpmpppStage0Area3_checked, mmpm_node_rpmpppStage0Area4_checked, mmpm_node_rpmpppStage0Area5_checked, mmpm_node_rpmpppStage0Area6_checked, mmpm_node_rpmpppStage0Area7_checked, mmpm_node_rpmpppStage0Area8_checked]

theorem mmpm_node_rpmpppStage0Factors0_checked :
    (listSlice mmpm_node_rpmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 mmpm_node_rpmpppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Factors1_checked :
    (listSlice mmpm_node_rpmpppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 mmpm_node_rpmpppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Factors2_checked :
    (listSlice mmpm_node_rpmpppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 mmpm_node_rpmpppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Factors3_checked :
    (listSlice mmpm_node_rpmpppStage0.coordinate.factors (24,2)).all (CoordinateFactor.check .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 mmpm_node_rpmpppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Factors_checked : mmpm_node_rpmpppStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 mmpm_node_rpmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmpppStage0Factors0_checked, mmpm_node_rpmpppStage0Factors1_checked, mmpm_node_rpmpppStage0Factors2_checked, mmpm_node_rpmpppStage0Factors3_checked]

def mmpm_node_rpmpppStage0CutData1 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rpmpppStage0CutBox1 : Box := [((mkRat (6383) 15625), (mkRat (104667) 125000)), ((mkRat (6383) 15625), (mkRat (104667) 125000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (883411) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmpppStage0Cut1_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0CutData1 = some mmpm_node_rpmpppStage0CutBox1 := by
  decide +kernel

def mmpm_node_rpmpppStage0CutData2 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rpmpppStage0CutBox2 : Box := [((mkRat (6383) 15625), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (104667) 125000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (337123) 500000)), ((mkRat (22057) 125000), (mkRat (425501) 500000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmpppStage0Cut2_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0CutBox1 mmpm_node_rpmpppStage0CutData2 = some mmpm_node_rpmpppStage0CutBox2 := by
  decide +kernel

def mmpm_node_rpmpppStage0CutData3 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rpmpppStage0CutBox3 : Box := [((mkRat (6383) 15625), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (104667) 125000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (102829) 500000), (mkRat (337123) 500000)), ((mkRat (22057) 125000), (mkRat (589411) 1000000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (15523) 25000), (mkRat (448253) 500000)), ((mkRat (186789) 500000), (mkRat (652149) 1000000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmpppStage0Cut3_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0CutBox2 mmpm_node_rpmpppStage0CutData3 = some mmpm_node_rpmpppStage0CutBox3 := by
  decide +kernel

def mmpm_node_rpmpppStage0CutData4 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rpmpppStage0CutBox4 : Box := [((mkRat (6383) 15625), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (104667) 125000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (248883) 1000000), (mkRat (337123) 500000)), ((mkRat (22057) 125000), (mkRat (589411) 1000000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (15523) 25000), (mkRat (448253) 500000)), ((mkRat (186789) 500000), (mkRat (652149) 1000000)), ((mkRat (379329) 1000000), (mkRat (163969) 250000)), ((mkRat (615839) 1000000), (mkRat (895381) 1000000))]
theorem mmpm_node_rpmpppStage0Cut4_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0CutBox3 mmpm_node_rpmpppStage0CutData4 = some mmpm_node_rpmpppStage0CutBox4 := by
  decide +kernel

def mmpm_node_rpmpppStage0CutData5 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rpmpppStage0CutBox5 : Box := [((mkRat (6383) 15625), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (104667) 125000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (312053) 1000000), (mkRat (337123) 500000)), ((mkRat (73617) 250000), (mkRat (291803) 500000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (15523) 25000), (mkRat (448253) 500000)), ((mkRat (186789) 500000), (mkRat (652149) 1000000)), ((mkRat (379329) 1000000), (mkRat (163969) 250000)), ((mkRat (27247) 40000), (mkRat (895381) 1000000))]
theorem mmpm_node_rpmpppStage0Cut5_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0CutBox4 mmpm_node_rpmpppStage0CutData5 = some mmpm_node_rpmpppStage0CutBox5 := by
  decide +kernel

def mmpm_node_rpmpppStage0CutData6 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rpmpppStage0CutBox6 : Box := [((mkRat (6383) 15625), (mkRat (350433) 500000)), ((mkRat (84819) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (312053) 1000000), (mkRat (337123) 500000)), ((mkRat (73617) 250000), (mkRat (291803) 500000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (164217) 250000), (mkRat (448253) 500000)), ((mkRat (206109) 500000), (mkRat (652149) 1000000)), ((mkRat (379329) 1000000), (mkRat (163969) 250000)), ((mkRat (27247) 40000), (mkRat (895381) 1000000))]
theorem mmpm_node_rpmpppStage0Cut6_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0CutBox5 mmpm_node_rpmpppStage0CutData6 = some mmpm_node_rpmpppStage0CutBox6 := by
  decide +kernel

def mmpm_node_rpmpppStage0CutData7 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rpmpppStage0CutBox7 : Box := [((mkRat (6383) 15625), (mkRat (350433) 500000)), ((mkRat (84819) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (312053) 1000000), (mkRat (337123) 500000)), ((mkRat (73617) 250000), (mkRat (291803) 500000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (164217) 250000), (mkRat (448253) 500000)), ((mkRat (206109) 500000), (mkRat (652149) 1000000)), ((mkRat (379329) 1000000), (mkRat (163969) 250000)), ((mkRat (27247) 40000), (mkRat (895381) 1000000))]
theorem mmpm_node_rpmpppStage0Cut7_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0CutBox6 mmpm_node_rpmpppStage0CutData7 = some mmpm_node_rpmpppStage0CutBox7 := by
  decide +kernel

def mmpm_node_rpmpppStage0CutData8 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rpmpppStage0CutBox8 : Box := [((mkRat (6383) 15625), (mkRat (344293) 500000)), ((mkRat (84819) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (312053) 1000000), (mkRat (662507) 1000000)), ((mkRat (73617) 250000), (mkRat (115629) 200000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (164217) 250000), (mkRat (223193) 250000)), ((mkRat (206109) 500000), (mkRat (25739) 40000)), ((mkRat (379329) 1000000), (mkRat (163969) 250000)), ((mkRat (27247) 40000), (mkRat (895381) 1000000))]
theorem mmpm_node_rpmpppStage0Cut8_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0CutBox7 mmpm_node_rpmpppStage0CutData8 = some mmpm_node_rpmpppStage0CutBox8 := by
  decide +kernel

def mmpm_node_rpmpppStage0CutData9 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rpmpppStage0CutBox9 : Box := [((mkRat (6383) 15625), (mkRat (344293) 500000)), ((mkRat (84819) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (3677) 10000), (mkRat (662507) 1000000)), ((mkRat (73617) 250000), (mkRat (115629) 200000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (660919) 1000000), (mkRat (223193) 250000)), ((mkRat (206109) 500000), (mkRat (25739) 40000)), ((mkRat (205311) 500000), (mkRat (25739) 40000)), ((mkRat (27247) 40000), (mkRat (223193) 250000))]
theorem mmpm_node_rpmpppStage0Cut9_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0CutBox8 mmpm_node_rpmpppStage0CutData9 = some mmpm_node_rpmpppStage0CutBox9 := by
  decide +kernel

def mmpm_node_rpmpppStage0CutData10 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rpmpppStage0CutBox10 : Box := [((mkRat (6383) 15625), (mkRat (344293) 500000)), ((mkRat (84819) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (3677) 10000), (mkRat (662507) 1000000)), ((mkRat (318779) 1000000), (mkRat (565837) 1000000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (140871) 200000), (mkRat (223193) 250000)), ((mkRat (441267) 1000000), (mkRat (25739) 40000)), ((mkRat (205311) 500000), (mkRat (25739) 40000)), ((mkRat (89603) 125000), (mkRat (223193) 250000))]
theorem mmpm_node_rpmpppStage0Cut10_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0CutBox9 mmpm_node_rpmpppStage0CutData10 = some mmpm_node_rpmpppStage0CutBox10 := by
  decide +kernel

def mmpm_node_rpmpppStage0CutData11 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rpmpppStage0CutBox11 : Box := [((mkRat (84819) 200000), (mkRat (344293) 500000)), ((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (3677) 10000), (mkRat (662507) 1000000)), ((mkRat (318779) 1000000), (mkRat (565837) 1000000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (140871) 200000), (mkRat (223193) 250000)), ((mkRat (441267) 1000000), (mkRat (643243) 1000000)), ((mkRat (205311) 500000), (mkRat (25739) 40000)), ((mkRat (89603) 125000), (mkRat (223193) 250000))]
theorem mmpm_node_rpmpppStage0Cut11_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0CutBox10 mmpm_node_rpmpppStage0CutData11 = some mmpm_node_rpmpppStage0CutBox11 := by
  decide +kernel

def mmpm_node_rpmpppStage0CutData12 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rpmpppStage0CutBox12 : Box := [((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (3677) 10000), (mkRat (662507) 1000000)), ((mkRat (318779) 1000000), (mkRat (565837) 1000000)), ((mkRat (37497) 40000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (140871) 200000), (mkRat (223193) 250000)), ((mkRat (441267) 1000000), (mkRat (643243) 1000000)), ((mkRat (205311) 500000), (mkRat (25739) 40000)), ((mkRat (89603) 125000), (mkRat (223193) 250000))]
theorem mmpm_node_rpmpppStage0Cut12_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0CutBox11 mmpm_node_rpmpppStage0CutData12 = some mmpm_node_rpmpppStage0CutBox12 := by
  decide +kernel

def mmpm_node_rpmpppStage0CutData13 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rpmpppStage0CutBox13 : Box := [((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (3677) 10000), (mkRat (661583) 1000000)), ((mkRat (318779) 1000000), (mkRat (565837) 1000000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (140871) 200000), (mkRat (892479) 1000000)), ((mkRat (441267) 1000000), (mkRat (257) 400)), ((mkRat (205311) 500000), (mkRat (25739) 40000)), ((mkRat (89603) 125000), (mkRat (223193) 250000))]
theorem mmpm_node_rpmpppStage0Cut13_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0CutBox12 mmpm_node_rpmpppStage0CutData13 = some mmpm_node_rpmpppStage0CutBox13 := by
  decide +kernel

def mmpm_node_rpmpppStage0CutData14 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 65).take 5
def mmpm_node_rpmpppStage0CutBox14 : Box := [((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391831) 1000000), (mkRat (661583) 1000000)), ((mkRat (67971) 200000), (mkRat (565837) 1000000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (140871) 200000), (mkRat (892479) 1000000)), ((mkRat (441267) 1000000), (mkRat (257) 400)), ((mkRat (331) 800), (mkRat (257) 400)), ((mkRat (89603) 125000), (mkRat (892479) 1000000))]
theorem mmpm_node_rpmpppStage0Cut14_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0CutBox13 mmpm_node_rpmpppStage0CutData14 = some mmpm_node_rpmpppStage0CutBox14 := by
  decide +kernel

def mmpm_node_rpmpppStage0CutData15 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 70).take 5
def mmpm_node_rpmpppStage0CutBox15 : Box := [((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391831) 1000000), (mkRat (661583) 1000000)), ((mkRat (67971) 200000), (mkRat (4507) 8000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (178539) 250000), (mkRat (892479) 1000000)), ((mkRat (224789) 500000), (mkRat (159951) 250000)), ((mkRat (331) 800), (mkRat (257) 400)), ((mkRat (376853) 500000), (mkRat (892479) 1000000))]
theorem mmpm_node_rpmpppStage0Cut15_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0CutBox14 mmpm_node_rpmpppStage0CutData15 = some mmpm_node_rpmpppStage0CutBox15 := by
  decide +kernel

def mmpm_node_rpmpppStage0CutData16 : List Cut := (mmpm_node_rpmpppStage0.coordinate.updates.drop 75).take 1
def mmpm_node_rpmpppStage0CutBox16 : Box := [((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391831) 1000000), (mkRat (661583) 1000000)), ((mkRat (67971) 200000), (mkRat (4507) 8000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (178539) 250000), (mkRat (892479) 1000000)), ((mkRat (224789) 500000), (mkRat (159951) 250000)), ((mkRat (331) 800), (mkRat (257) 400)), ((mkRat (376853) 500000), (mkRat (892479) 1000000))]
theorem mmpm_node_rpmpppStage0Cut16_checked : fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0CutBox15 mmpm_node_rpmpppStage0CutData16 = some mmpm_node_rpmpppStage0CutBox16 := by
  decide +kernel

theorem mmpm_node_rpmpppStage0Cuts_checked :
    fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0.coordinate.updates = some mmpm_node_rpmpppStage0.coordinate.final := by
  let chunks := mmpm_node_rpmpppStage0CutData1 ++ (mmpm_node_rpmpppStage0CutData2 ++ (mmpm_node_rpmpppStage0CutData3 ++ (mmpm_node_rpmpppStage0CutData4 ++ (mmpm_node_rpmpppStage0CutData5 ++ (mmpm_node_rpmpppStage0CutData6 ++ (mmpm_node_rpmpppStage0CutData7 ++ (mmpm_node_rpmpppStage0CutData8 ++ (mmpm_node_rpmpppStage0CutData9 ++ (mmpm_node_rpmpppStage0CutData10 ++ (mmpm_node_rpmpppStage0CutData11 ++ (mmpm_node_rpmpppStage0CutData12 ++ (mmpm_node_rpmpppStage0CutData13 ++ (mmpm_node_rpmpppStage0CutData14 ++ (mmpm_node_rpmpppStage0CutData15 ++ (mmpm_node_rpmpppStage0CutData16)))))))))))))))
  have hUpdates : chunks = mmpm_node_rpmpppStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rpmpppStage0CutBox16 = mmpm_node_rpmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0Input updates = some mmpm_node_rpmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rpmpppStage0Cut1_checked (fastRefineBox_compose mmpm_node_rpmpppStage0Cut2_checked (fastRefineBox_compose mmpm_node_rpmpppStage0Cut3_checked (fastRefineBox_compose mmpm_node_rpmpppStage0Cut4_checked (fastRefineBox_compose mmpm_node_rpmpppStage0Cut5_checked (fastRefineBox_compose mmpm_node_rpmpppStage0Cut6_checked (fastRefineBox_compose mmpm_node_rpmpppStage0Cut7_checked (fastRefineBox_compose mmpm_node_rpmpppStage0Cut8_checked (fastRefineBox_compose mmpm_node_rpmpppStage0Cut9_checked (fastRefineBox_compose mmpm_node_rpmpppStage0Cut10_checked (fastRefineBox_compose mmpm_node_rpmpppStage0Cut11_checked (fastRefineBox_compose mmpm_node_rpmpppStage0Cut12_checked (fastRefineBox_compose mmpm_node_rpmpppStage0Cut13_checked (fastRefineBox_compose mmpm_node_rpmpppStage0Cut14_checked (fastRefineBox_compose mmpm_node_rpmpppStage0Cut15_checked (mmpm_node_rpmpppStage0Cut16_checked)))))))))))))))))

theorem mmpm_node_rpmpppStage0Coordinate_checked :
    mmpm_node_rpmpppStage0.coordinate.check .mmpm mmpm_node_rpmpppStage0Input mmpm_node_rpmpppStage0Facts4 mmpm_node_rpmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rpmpppStage0Factors_checked mmpm_node_rpmpppStage0Cuts_checked

theorem mmpm_node_rpmpppStage0_checked : mmpm_node_rpmpppStage0.check .mmpm mmpm_node_rpmpppStage0Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rpmpppStage0Signs_checked mmpm_node_rpmpppStage0Area_checked (mmpm_node_rpmpppStage0Records_eq ▸ mmpm_node_rpmpppStage0Coordinate_checked)

def mmpm_node_rpmpppStage1Input : Box := [((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391831) 1000000), (mkRat (661583) 1000000)), ((mkRat (67971) 200000), (mkRat (4507) 8000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (178539) 250000), (mkRat (892479) 1000000)), ((mkRat (224789) 500000), (mkRat (159951) 250000)), ((mkRat (331) 800), (mkRat (257) 400)), ((mkRat (376853) 500000), (mkRat (892479) 1000000))]

def mmpm_node_rpmpppStage1Facts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rpmpppStage1SignData1 : List SignStep := (mmpm_node_rpmpppStage1.signs.drop 0).take 8
def mmpm_node_rpmpppStage1Facts1 : List SFact := mmpm_node_rpmpppStage1SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpppStage1Facts0
theorem mmpm_node_rpmpppStage1Signs1_checked :
    replaySigns .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts0 mmpm_node_rpmpppStage1SignData1 = some mmpm_node_rpmpppStage1Facts1 := by
  decide +kernel

def mmpm_node_rpmpppStage1SignData2 : List SignStep := (mmpm_node_rpmpppStage1.signs.drop 8).take 8
def mmpm_node_rpmpppStage1Facts2 : List SFact := mmpm_node_rpmpppStage1SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpppStage1Facts1
theorem mmpm_node_rpmpppStage1Signs2_checked :
    replaySigns .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts1 mmpm_node_rpmpppStage1SignData2 = some mmpm_node_rpmpppStage1Facts2 := by
  decide +kernel

def mmpm_node_rpmpppStage1SignData3 : List SignStep := (mmpm_node_rpmpppStage1.signs.drop 16).take 8
def mmpm_node_rpmpppStage1Facts3 : List SFact := mmpm_node_rpmpppStage1SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpppStage1Facts2
theorem mmpm_node_rpmpppStage1Signs3_checked :
    replaySigns .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts2 mmpm_node_rpmpppStage1SignData3 = some mmpm_node_rpmpppStage1Facts3 := by
  decide +kernel

def mmpm_node_rpmpppStage1SignData4 : List SignStep := (mmpm_node_rpmpppStage1.signs.drop 24).take 8
def mmpm_node_rpmpppStage1Facts4 : List SFact := mmpm_node_rpmpppStage1SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpppStage1Facts3
theorem mmpm_node_rpmpppStage1Signs4_checked :
    replaySigns .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts3 mmpm_node_rpmpppStage1SignData4 = some mmpm_node_rpmpppStage1Facts4 := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Signs_checked :
    replaySigns .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts0 mmpm_node_rpmpppStage1.signs = some mmpm_node_rpmpppStage1Facts4 := by
  let chunks := mmpm_node_rpmpppStage1SignData1 ++ (mmpm_node_rpmpppStage1SignData2 ++ (mmpm_node_rpmpppStage1SignData3 ++ (mmpm_node_rpmpppStage1SignData4)))
  have hSteps : chunks = mmpm_node_rpmpppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts0 steps = some mmpm_node_rpmpppStage1Facts4)
    hSteps (replaySigns_compose mmpm_node_rpmpppStage1Signs1_checked (replaySigns_compose mmpm_node_rpmpppStage1Signs2_checked (replaySigns_compose mmpm_node_rpmpppStage1Signs3_checked (mmpm_node_rpmpppStage1Signs4_checked))))

theorem mmpm_node_rpmpppStage1Seeds0_checked :
    (listSlice mmpm_node_rpmpppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Seeds1_checked :
    (listSlice mmpm_node_rpmpppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Seeds2_checked :
    (listSlice mmpm_node_rpmpppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Seeds3_checked :
    (listSlice mmpm_node_rpmpppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Seeds4_checked :
    (listSlice mmpm_node_rpmpppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Seeds5_checked :
    (listSlice mmpm_node_rpmpppStage1.area.seeds (40,1)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Seeds_checked : mmpm_node_rpmpppStage1.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmpppStage1Seeds0_checked, mmpm_node_rpmpppStage1Seeds1_checked, mmpm_node_rpmpppStage1Seeds2_checked, mmpm_node_rpmpppStage1Seeds3_checked, mmpm_node_rpmpppStage1Seeds4_checked, mmpm_node_rpmpppStage1Seeds5_checked]

def mmpm_node_rpmpppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (465411) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (17451516267) 40000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (240235200511) 250000000000))⟩,
    ⟨37, true, ((mkRat (739791) 1000000))⟩,
    ⟨47, true, ((mkRat (739791) 1000000))⟩,
    ⟨49, true, ((mkRat (118682902657) 500000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (7449722609) 31250000000))⟩,
    ⟨124, true, ((mkRat (7449722609) 31250000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (7091560321) 10000000000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (2001127537) 20000000000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (981759066519) 1000000000000))⟩,
    ⟨37, false, ((mkRat (34935692677) 40000000000))⟩,
    ⟨47, false, ((mkRat (34935692677) 40000000000))⟩,
    ⟨48, false, ((mkRat (415879722449) 500000000000))⟩,
    ⟨134, false, ((mkRat (18746180849) 31250000000))⟩,
    ⟨137, false, ((mkRat (864941) 1000000))⟩,
    ⟨147, false, ((mkRat (235419630587) 500000000000))⟩,
    ⟨237, false, ((mkRat (235419630587) 500000000000))⟩,
    ⟨347, false, ((mkRat (748122933481) 1000000000000))⟩,
    ⟨379, false, ((mkRat (405657329) 800000000))⟩,
    ⟨478, false, ((mkRat (238041277551) 500000000000))⟩,
    ⟨237, true, ((mkRat (35757) 125000))⟩,
    ⟨38, true, ((mkRat (9021) 31250))⟩,
    ⟨238, true, ((mkRat (117903) 1000000))⟩,
    ⟨348, true, ((mkRat (7217) 50000))⟩,
    ⟨134, true, ((mkRat (5951) 15625))⟩,
    ⟨349, true, ((mkRat (29727) 200000))⟩,
    ⟨149, true, ((mkRat (12847) 125000))⟩,
    ⟨349, true, ((mkRat (40941) 250000))⟩,
    ⟨79, true, ((mkRat (116149) 500000))⟩,
    ⟨789, true, ((mkRat (5693) 50000))⟩,
    ⟨678, true, ((mkRat (105843) 1000000))⟩,
    ⟨79, true, ((mkRat (264383) 1000000))⟩,
    ⟨47, true, ((mkRat (195387) 250000))⟩,
    ⟨37, true, ((mkRat (195387) 250000))⟩,
    ⟨78, true, ((mkRat (291843) 1000000))⟩,
    ⟨147, true, ((mkRat (36097) 125000))⟩,
    ⟨237, true, ((mkRat (303903) 1000000))⟩,
    ⟨379, false, ((mkRat (491359) 1000000))⟩,
    ⟨379, true, ((mkRat (14993) 50000))⟩,
    ⟨178, true, ((mkRat (14171) 50000))⟩,
    ⟨789, true, ((mkRat (128349) 1000000))⟩,
    ⟨38, true, ((mkRat (151071) 500000))⟩,
    ⟨238, true, ((mkRat (6183) 50000))⟩,
    ⟨148, true, ((mkRat (55953) 200000))⟩,
    ⟨39, false, ((mkRat (167199) 200000))⟩,
    ⟨348, true, ((mkRat (162349) 1000000))⟩,
    ⟨149, true, ((mkRat (111061) 1000000))⟩,
    ⟨349, true, ((mkRat (83641) 500000))⟩,
    ⟨147, true, ((mkRat (297061) 1000000))⟩,
    ⟨237, true, ((mkRat (15483) 50000))⟩,
    ⟨379, true, ((mkRat (314349) 1000000))⟩,
    ⟨17, true, ((mkRat (444533) 1000000))⟩,
    ⟨123, true, ((mkRat (120261) 500000))⟩,
    ⟨348, true, ((mkRat (167357) 1000000))⟩,
    ⟨238, true, ((mkRat (62873) 500000))⟩,
    ⟨134, true, ((mkRat (12523) 31250))⟩,
    ⟨149, true, ((mkRat (116239) 1000000))⟩,
    ⟨349, true, ((mkRat (168261) 1000000))⟩,
    ⟨789, true, ((mkRat (133191) 1000000))⟩,
    ⟨678, true, ((mkRat (2731) 25000))⟩,
    ⟨79, true, ((mkRat (269863) 1000000))⟩,
    ⟨78, true, ((mkRat (7381) 25000))⟩,
    ⟨147, true, ((mkRat (302239) 1000000))⟩,
    ⟨237, true, ((mkRat (155873) 500000))⟩,
    ⟨379, true, ((mkRat (319191) 1000000))⟩,
    ⟨178, true, ((mkRat (17941) 62500))⟩,
    ⟨789, true, ((mkRat (68317) 500000))⟩,
    ⟨238, true, ((mkRat (126419) 1000000))⟩,
    ⟨39, false, ((mkRat (835343) 1000000))⟩,
    ⟨149, true, ((mkRat (3681) 31250))⟩,
    ⟨147, true, ((mkRat (18987) 62500))⟩,
    ⟨237, true, ((mkRat (312419) 1000000))⟩,
    ⟨379, true, ((mkRat (161317) 500000))⟩,
    ⟨123, true, ((mkRat (30249) 125000))⟩,
    ⟨348, true, ((mkRat (83921) 500000))⟩,
    ⟨238, true, ((mkRat (63397) 500000))⟩,
    ⟨134, true, ((mkRat (204071) 500000))⟩,
    ⟨149, true, ((mkRat (59531) 500000))⟩,
    ⟨349, true, ((mkRat (33671) 200000))⟩,
    ⟨789, true, ((mkRat (68899) 500000))⟩,
    ⟨678, true, ((mkRat (109607) 1000000))⟩,
    ⟨79, true, ((mkRat (67787) 250000))⟩,
    ⟨78, true, ((mkRat (295607) 1000000))⟩,
    ⟨147, true, ((mkRat (152531) 500000))⟩,
    ⟨237, true, ((mkRat (156397) 500000))⟩,
    ⟨379, true, ((mkRat (161899) 500000))⟩,
    ⟨178, true, ((mkRat (143677) 500000))⟩,
    ⟨789, true, ((mkRat (4327) 31250))⟩,
    ⟨238, true, ((mkRat (25383) 200000))⟩,
    ⟨39, false, ((mkRat (83533) 100000))⟩,
    ⟨149, true, ((mkRat (59693) 500000))⟩,
    ⟨147, true, ((mkRat (152693) 500000))⟩,
    ⟨237, true, ((mkRat (62583) 200000))⟩,
    ⟨379, true, ((mkRat (20279) 62500))⟩,
    ⟨123, true, ((mkRat (242257) 1000000))⟩,
    ⟨348, true, ((mkRat (167879) 1000000))⟩,
    ⟨238, true, ((mkRat (126983) 1000000))⟩,
    ⟨134, true, ((mkRat (81979) 200000))⟩,
    ⟨149, true, ((mkRat (119677) 1000000))⟩,
    ⟨349, true, ((mkRat (168363) 1000000))⟩,
    ⟨789, true, ((mkRat (138689) 1000000))⟩,
    ⟨678, true, ((mkRat (54823) 500000))⟩,
    ⟨79, true, ((mkRat (271431) 1000000))⟩,
    ⟨78, true, ((mkRat (147823) 500000))⟩,
    ⟨147, true, ((mkRat (305677) 1000000))⟩,
    ⟨237, true, ((mkRat (312983) 1000000))⟩,
    ⟨379, true, ((mkRat (324689) 1000000))⟩,
    ⟨178, true, ((mkRat (57477) 200000))⟩,
    ⟨789, true, ((mkRat (13881) 100000))⟩,
    ⟨238, true, ((mkRat (25401) 200000))⟩,
    ⟨39, false, ((mkRat (13052) 15625))⟩,
    ⟨149, true, ((mkRat (59873) 500000))⟩,
    ⟨147, true, ((mkRat (152873) 500000))⟩,
    ⟨237, true, ((mkRat (62601) 200000))⟩,
    ⟨379, true, ((mkRat (32481) 100000))⟩,
    ⟨123, true, ((mkRat (48461) 200000))⟩,
    ⟨348, true, ((mkRat (83941) 500000))⟩,
    ⟨238, true, ((mkRat (127017) 1000000))⟩,
    ⟨134, true, ((mkRat (410291) 1000000))⟩,
    ⟨149, true, ((mkRat (119811) 1000000))⟩,
    ⟨789, true, ((mkRat (138851) 1000000))⟩,
    ⟨678, true, ((mkRat (2193) 20000))⟩,
    ⟨79, true, ((mkRat (54297) 200000))⟩,
    ⟨78, true, ((mkRat (5913) 20000))⟩,
    ⟨147, true, ((mkRat (305811) 1000000))⟩,
    ⟨237, true, ((mkRat (313017) 1000000))⟩,
    ⟨367, true, ((mkRat (5913) 20000))⟩,
    ⟨379, true, ((mkRat (324851) 1000000))⟩,
    ⟨138, false, ((mkRat (86099) 200000))⟩,
    ⟨178, true, ((mkRat (287389) 1000000))⟩,
    ⟨789, true, ((mkRat (17359) 125000))⟩,
    ⟨238, true, ((mkRat (127021) 1000000))⟩,
    ⟨149, true, ((mkRat (4793) 40000))⟩,
    ⟨147, true, ((mkRat (12233) 40000))⟩,
    ⟨237, true, ((mkRat (313021) 1000000))⟩,
    ⟨379, true, ((mkRat (40609) 125000))⟩,
    ⟨123, true, ((mkRat (242313) 1000000))⟩,
    ⟨238, true, ((mkRat (127023) 1000000))⟩,
    ⟨134, true, ((mkRat (205189) 500000))⟩,
    ⟨149, true, ((mkRat (119839) 1000000))⟩,
    ⟨789, true, ((mkRat (138879) 1000000))⟩,
    ⟨79, true, ((mkRat (135747) 500000))⟩,
    ⟨147, true, ((mkRat (305839) 1000000))⟩,
    ⟨237, true, ((mkRat (313023) 1000000))⟩,
    ⟨379, true, ((mkRat (324879) 1000000))⟩,
    ⟨789, true, ((mkRat (138883) 1000000))⟩,
    ⟨238, true, ((mkRat (7939) 62500))⟩,
    ⟨149, true, ((mkRat (59921) 500000))⟩,
    ⟨147, true, ((mkRat (152921) 500000))⟩,
    ⟨237, true, ((mkRat (4891) 15625))⟩,
    ⟨379, true, ((mkRat (324883) 1000000))⟩,
    ⟨134, true, ((mkRat (410397) 1000000))⟩,
    ⟨149, true, ((mkRat (23969) 200000))⟩,
    ⟨789, true, ((mkRat (34721) 250000))⟩,
    ⟨147, true, ((mkRat (61169) 200000))⟩,
    ⟨379, true, ((mkRat (81221) 250000))⟩,
    ⟨478, true, ((mkRat (81221) 250000))⟩,
    ⟨149, true, ((mkRat (59923) 500000))⟩,
    ⟨147, true, ((mkRat (152923) 500000))⟩,
    ⟨134, true, ((mkRat (410401) 1000000))⟩,
    ⟨149, true, ((mkRat (119847) 1000000))⟩,
    ⟨147, true, ((mkRat (305847) 1000000))⟩,
    ⟨467, true, ((mkRat (98453) 250000))⟩]
theorem mmpm_node_rpmpppStage1Records_eq : mmpm_node_rpmpppStage1Records = mmpm_node_rpmpppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmpppStage1Area0_checked :
    mmpm_node_rpmpppStage1.area.checkSlice .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Area1_checked :
    mmpm_node_rpmpppStage1.area.checkSlice .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Area2_checked :
    mmpm_node_rpmpppStage1.area.checkSlice .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Area3_checked :
    mmpm_node_rpmpppStage1.area.checkSlice .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Area4_checked :
    mmpm_node_rpmpppStage1.area.checkSlice .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Area5_checked :
    mmpm_node_rpmpppStage1.area.checkSlice .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Area6_checked :
    mmpm_node_rpmpppStage1.area.checkSlice .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Area7_checked :
    mmpm_node_rpmpppStage1.area.checkSlice .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Area8_checked :
    mmpm_node_rpmpppStage1.area.checkSlice .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Area9_checked :
    mmpm_node_rpmpppStage1.area.checkSlice .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Area10_checked :
    mmpm_node_rpmpppStage1.area.checkSlice .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Area11_checked :
    mmpm_node_rpmpppStage1.area.checkSlice .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records (132,11) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Area_checked :
    mmpm_node_rpmpppStage1.area.check .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmpppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 11)] mmpm_node_rpmpppStage1Records_eq (by decide +kernel) mmpm_node_rpmpppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmpppStage1Area0_checked, mmpm_node_rpmpppStage1Area1_checked, mmpm_node_rpmpppStage1Area2_checked, mmpm_node_rpmpppStage1Area3_checked, mmpm_node_rpmpppStage1Area4_checked, mmpm_node_rpmpppStage1Area5_checked, mmpm_node_rpmpppStage1Area6_checked, mmpm_node_rpmpppStage1Area7_checked, mmpm_node_rpmpppStage1Area8_checked, mmpm_node_rpmpppStage1Area9_checked, mmpm_node_rpmpppStage1Area10_checked, mmpm_node_rpmpppStage1Area11_checked]

theorem mmpm_node_rpmpppStage1Factors0_checked :
    (listSlice mmpm_node_rpmpppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Factors1_checked :
    (listSlice mmpm_node_rpmpppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Factors2_checked :
    (listSlice mmpm_node_rpmpppStage1.coordinate.factors (16,3)).all (CoordinateFactor.check .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Factors_checked : mmpm_node_rpmpppStage1.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmpppStage1Factors0_checked, mmpm_node_rpmpppStage1Factors1_checked, mmpm_node_rpmpppStage1Factors2_checked]

def mmpm_node_rpmpppStage1CutData1 : List Cut := (mmpm_node_rpmpppStage1.coordinate.updates.drop 0).take 5
def mmpm_node_rpmpppStage1CutBox1 : Box := [((mkRat (235283) 500000), (mkRat (343603) 500000)), ((mkRat (235283) 500000), (mkRat (647779) 1000000)), ((mkRat (13533) 100000), (mkRat (98817) 500000)), ((mkRat (13533) 100000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391831) 1000000), (mkRat (661583) 1000000)), ((mkRat (67971) 200000), (mkRat (4507) 8000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (178539) 250000), (mkRat (892479) 1000000)), ((mkRat (224789) 500000), (mkRat (159951) 250000)), ((mkRat (331) 800), (mkRat (257) 400)), ((mkRat (376853) 500000), (mkRat (892479) 1000000))]
theorem mmpm_node_rpmpppStage1Cut1_checked : fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1CutData1 = some mmpm_node_rpmpppStage1CutBox1 := by
  decide +kernel

def mmpm_node_rpmpppStage1CutData2 : List Cut := (mmpm_node_rpmpppStage1.coordinate.updates.drop 5).take 5
def mmpm_node_rpmpppStage1CutBox2 : Box := [((mkRat (235283) 500000), (mkRat (655997) 1000000)), ((mkRat (235283) 500000), (mkRat (647779) 1000000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391831) 1000000), (mkRat (661583) 1000000)), ((mkRat (67971) 200000), (mkRat (4507) 8000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (178539) 250000), (mkRat (892479) 1000000)), ((mkRat (224789) 500000), (mkRat (159951) 250000)), ((mkRat (331) 800), (mkRat (257) 400)), ((mkRat (376853) 500000), (mkRat (892479) 1000000))]
theorem mmpm_node_rpmpppStage1Cut2_checked : fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1CutBox1 mmpm_node_rpmpppStage1CutData2 = some mmpm_node_rpmpppStage1CutBox2 := by
  decide +kernel

def mmpm_node_rpmpppStage1CutData3 : List Cut := (mmpm_node_rpmpppStage1.coordinate.updates.drop 10).take 5
def mmpm_node_rpmpppStage1CutBox3 : Box := [((mkRat (235283) 500000), (mkRat (655997) 1000000)), ((mkRat (235283) 500000), (mkRat (647779) 1000000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391831) 1000000), (mkRat (329039) 500000)), ((mkRat (67971) 200000), (mkRat (544553) 1000000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (178539) 250000), (mkRat (178489) 200000)), ((mkRat (224789) 500000), (mkRat (624269) 1000000)), ((mkRat (331) 800), (mkRat (624269) 1000000)), ((mkRat (376853) 500000), (mkRat (892479) 1000000))]
theorem mmpm_node_rpmpppStage1Cut3_checked : fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1CutBox2 mmpm_node_rpmpppStage1CutData3 = some mmpm_node_rpmpppStage1CutBox3 := by
  decide +kernel

def mmpm_node_rpmpppStage1CutData4 : List Cut := (mmpm_node_rpmpppStage1.coordinate.updates.drop 15).take 5
def mmpm_node_rpmpppStage1CutBox4 : Box := [((mkRat (235283) 500000), (mkRat (655997) 1000000)), ((mkRat (235283) 500000), (mkRat (647779) 1000000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205883) 500000), (mkRat (329039) 500000)), ((mkRat (171477) 500000), (mkRat (10743) 20000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (178539) 250000), (mkRat (178489) 200000)), ((mkRat (224789) 500000), (mkRat (624269) 1000000)), ((mkRat (218799) 500000), (mkRat (624269) 1000000)), ((mkRat (376853) 500000), (mkRat (178489) 200000))]
theorem mmpm_node_rpmpppStage1Cut4_checked : fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1CutBox3 mmpm_node_rpmpppStage1CutData4 = some mmpm_node_rpmpppStage1CutBox4 := by
  decide +kernel

def mmpm_node_rpmpppStage1CutData5 : List Cut := (mmpm_node_rpmpppStage1.coordinate.updates.drop 20).take 5
def mmpm_node_rpmpppStage1CutBox5 : Box := [((mkRat (235283) 500000), (mkRat (655997) 1000000)), ((mkRat (471167) 1000000), (mkRat (647779) 1000000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205883) 500000), (mkRat (329039) 500000)), ((mkRat (171477) 500000), (mkRat (10743) 20000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (193517) 250000), (mkRat (178489) 200000)), ((mkRat (225193) 500000), (mkRat (624269) 1000000)), ((mkRat (218799) 500000), (mkRat (624269) 1000000)), ((mkRat (768091) 1000000), (mkRat (178489) 200000))]
theorem mmpm_node_rpmpppStage1Cut5_checked : fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1CutBox4 mmpm_node_rpmpppStage1CutData5 = some mmpm_node_rpmpppStage1CutBox5 := by
  decide +kernel

def mmpm_node_rpmpppStage1CutData6 : List Cut := (mmpm_node_rpmpppStage1.coordinate.updates.drop 25).take 5
def mmpm_node_rpmpppStage1CutBox6 : Box := [((mkRat (471167) 1000000), (mkRat (655997) 1000000)), ((mkRat (471167) 1000000), (mkRat (128981) 200000)), ((mkRat (143567) 1000000), (mkRat (191361) 1000000)), ((mkRat (17721) 125000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205883) 500000), (mkRat (329039) 500000)), ((mkRat (171477) 500000), (mkRat (10743) 20000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (193517) 250000), (mkRat (178489) 200000)), ((mkRat (225193) 500000), (mkRat (624269) 1000000)), ((mkRat (218799) 500000), (mkRat (624269) 1000000)), ((mkRat (768091) 1000000), (mkRat (178489) 200000))]
theorem mmpm_node_rpmpppStage1Cut6_checked : fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1CutBox5 mmpm_node_rpmpppStage1CutData6 = some mmpm_node_rpmpppStage1CutBox6 := by
  decide +kernel

def mmpm_node_rpmpppStage1CutData7 : List Cut := (mmpm_node_rpmpppStage1.coordinate.updates.drop 30).take 5
def mmpm_node_rpmpppStage1CutBox7 : Box := [((mkRat (471167) 1000000), (mkRat (651527) 1000000)), ((mkRat (471167) 1000000), (mkRat (128981) 200000)), ((mkRat (143567) 1000000), (mkRat (191361) 1000000)), ((mkRat (17721) 125000), (mkRat (189663) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205883) 500000), (mkRat (65479) 100000)), ((mkRat (171477) 500000), (mkRat (10743) 20000)), ((mkRat (190421) 200000), 1), ((mkRat (476103) 500000), 1), ((mkRat (193517) 250000), (mkRat (178489) 200000)), ((mkRat (225193) 500000), (mkRat (624269) 1000000)), ((mkRat (218799) 500000), (mkRat (624269) 1000000)), ((mkRat (768091) 1000000), (mkRat (178489) 200000))]
theorem mmpm_node_rpmpppStage1Cut7_checked : fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1CutBox6 mmpm_node_rpmpppStage1CutData7 = some mmpm_node_rpmpppStage1CutBox7 := by
  decide +kernel

def mmpm_node_rpmpppStage1CutData8 : List Cut := (mmpm_node_rpmpppStage1.coordinate.updates.drop 35).take 5
def mmpm_node_rpmpppStage1CutBox8 : Box := [((mkRat (471167) 1000000), (mkRat (651527) 1000000)), ((mkRat (471167) 1000000), (mkRat (128981) 200000)), ((mkRat (143567) 1000000), (mkRat (191361) 1000000)), ((mkRat (17721) 125000), (mkRat (189663) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205883) 500000), (mkRat (65479) 100000)), ((mkRat (171477) 500000), (mkRat (10743) 20000)), ((mkRat (190421) 200000), 1), ((mkRat (476103) 500000), 1), ((mkRat (193517) 250000), (mkRat (891411) 1000000)), ((mkRat (225193) 500000), (mkRat (12429) 20000)), ((mkRat (446943) 1000000), (mkRat (124131) 200000)), ((mkRat (768091) 1000000), (mkRat (445819) 500000))]
theorem mmpm_node_rpmpppStage1Cut8_checked : fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1CutBox7 mmpm_node_rpmpppStage1CutData8 = some mmpm_node_rpmpppStage1CutBox8 := by
  decide +kernel

def mmpm_node_rpmpppStage1CutData9 : List Cut := (mmpm_node_rpmpppStage1.coordinate.updates.drop 40).take 5
def mmpm_node_rpmpppStage1CutBox9 : Box := [((mkRat (471167) 1000000), (mkRat (651527) 1000000)), ((mkRat (471167) 1000000), (mkRat (128981) 200000)), ((mkRat (143567) 1000000), (mkRat (191361) 1000000)), ((mkRat (17721) 125000), (mkRat (189663) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (52441) 125000), (mkRat (65479) 100000)), ((mkRat (349657) 1000000), (mkRat (533043) 1000000)), ((mkRat (190421) 200000), 1), ((mkRat (476103) 500000), 1), ((mkRat (193517) 250000), (mkRat (891411) 1000000)), ((mkRat (22907) 50000), (mkRat (12429) 20000)), ((mkRat (446943) 1000000), (mkRat (124131) 200000)), ((mkRat (194791) 250000), (mkRat (445819) 500000))]
theorem mmpm_node_rpmpppStage1Cut9_checked : fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1CutBox8 mmpm_node_rpmpppStage1CutData9 = some mmpm_node_rpmpppStage1CutBox9 := by
  decide +kernel

def mmpm_node_rpmpppStage1CutData10 : List Cut := (mmpm_node_rpmpppStage1.coordinate.updates.drop 45).take 5
def mmpm_node_rpmpppStage1CutBox10 : Box := [((mkRat (490343) 1000000), (mkRat (651527) 1000000)), ((mkRat (60749) 125000), (mkRat (128981) 200000)), ((mkRat (144207) 1000000), (mkRat (191361) 1000000)), ((mkRat (142741) 1000000), (mkRat (189663) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (52441) 125000), (mkRat (65479) 100000)), ((mkRat (349657) 1000000), (mkRat (533043) 1000000)), ((mkRat (190421) 200000), 1), ((mkRat (476103) 500000), 1), ((mkRat (784503) 1000000), (mkRat (891411) 1000000)), ((mkRat (22907) 50000), (mkRat (12429) 20000)), ((mkRat (446943) 1000000), (mkRat (124131) 200000)), ((mkRat (194791) 250000), (mkRat (445819) 500000))]
theorem mmpm_node_rpmpppStage1Cut10_checked : fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1CutBox9 mmpm_node_rpmpppStage1CutData10 = some mmpm_node_rpmpppStage1CutBox10 := by
  decide +kernel

def mmpm_node_rpmpppStage1CutData11 : List Cut := (mmpm_node_rpmpppStage1.coordinate.updates.drop 50).take 5
def mmpm_node_rpmpppStage1CutBox11 : Box := [((mkRat (490343) 1000000), (mkRat (651527) 1000000)), ((mkRat (60749) 125000), (mkRat (6423) 10000)), ((mkRat (144207) 1000000), (mkRat (47611) 250000)), ((mkRat (142741) 1000000), (mkRat (189057) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (52441) 125000), (mkRat (65479) 100000)), ((mkRat (349657) 1000000), (mkRat (533043) 1000000)), ((mkRat (238421) 250000), 1), ((mkRat (953763) 1000000), 1), ((mkRat (784503) 1000000), (mkRat (891411) 1000000)), ((mkRat (22907) 50000), (mkRat (12429) 20000)), ((mkRat (446943) 1000000), (mkRat (124131) 200000)), ((mkRat (194791) 250000), (mkRat (445819) 500000))]
theorem mmpm_node_rpmpppStage1Cut11_checked : fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1CutBox10 mmpm_node_rpmpppStage1CutData11 = some mmpm_node_rpmpppStage1CutBox11 := by
  decide +kernel

def mmpm_node_rpmpppStage1CutData12 : List Cut := (mmpm_node_rpmpppStage1.coordinate.updates.drop 55).take 5
def mmpm_node_rpmpppStage1CutBox12 : Box := [((mkRat (490343) 1000000), (mkRat (325463) 500000)), ((mkRat (60749) 125000), (mkRat (6423) 10000)), ((mkRat (144207) 1000000), (mkRat (47611) 250000)), ((mkRat (142741) 1000000), (mkRat (189057) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (52441) 125000), (mkRat (654531) 1000000)), ((mkRat (349657) 1000000), (mkRat (533043) 1000000)), ((mkRat (238421) 250000), 1), ((mkRat (953763) 1000000), 1), ((mkRat (784503) 1000000), (mkRat (891329) 1000000)), ((mkRat (22907) 50000), (mkRat (621021) 1000000)), ((mkRat (446943) 1000000), (mkRat (620371) 1000000)), ((mkRat (194791) 250000), (mkRat (445819) 500000))]
theorem mmpm_node_rpmpppStage1Cut12_checked : fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1CutBox11 mmpm_node_rpmpppStage1CutData12 = some mmpm_node_rpmpppStage1CutBox12 := by
  decide +kernel

def mmpm_node_rpmpppStage1CutData13 : List Cut := (mmpm_node_rpmpppStage1.coordinate.updates.drop 60).take 5
def mmpm_node_rpmpppStage1CutBox13 : Box := [((mkRat (490343) 1000000), (mkRat (325463) 500000)), ((mkRat (60749) 125000), (mkRat (6423) 10000)), ((mkRat (144207) 1000000), (mkRat (47611) 250000)), ((mkRat (142741) 1000000), (mkRat (189057) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (213231) 500000), (mkRat (654531) 1000000)), ((mkRat (178393) 500000), (mkRat (13307) 25000)), ((mkRat (238421) 250000), 1), ((mkRat (953763) 1000000), 1), ((mkRat (784503) 1000000), (mkRat (891329) 1000000)), ((mkRat (22907) 50000), (mkRat (621021) 1000000)), ((mkRat (89629) 200000), (mkRat (620371) 1000000)), ((mkRat (194791) 250000), (mkRat (178303) 200000))]
theorem mmpm_node_rpmpppStage1Cut13_checked : fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1CutBox12 mmpm_node_rpmpppStage1CutData13 = some mmpm_node_rpmpppStage1CutBox13 := by
  decide +kernel

def mmpm_node_rpmpppStage1CutData14 : List Cut := (mmpm_node_rpmpppStage1.coordinate.updates.drop 65).take 3
def mmpm_node_rpmpppStage1CutBox14 : Box := [((mkRat (490343) 1000000), (mkRat (325463) 500000)), ((mkRat (60749) 125000), (mkRat (6423) 10000)), ((mkRat (144207) 1000000), (mkRat (47611) 250000)), ((mkRat (142741) 1000000), (mkRat (189057) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (213231) 500000), (mkRat (654531) 1000000)), ((mkRat (178393) 500000), (mkRat (13307) 25000)), ((mkRat (238421) 250000), 1), ((mkRat (953763) 1000000), 1), ((mkRat (397257) 500000), (mkRat (891329) 1000000)), ((mkRat (460821) 1000000), (mkRat (621021) 1000000)), ((mkRat (89629) 200000), (mkRat (620371) 1000000)), ((mkRat (395511) 500000), (mkRat (178303) 200000))]
theorem mmpm_node_rpmpppStage1Cut14_checked : fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1CutBox13 mmpm_node_rpmpppStage1CutData14 = some mmpm_node_rpmpppStage1CutBox14 := by
  decide +kernel

theorem mmpm_node_rpmpppStage1Cuts_checked :
    fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1.coordinate.updates = some mmpm_node_rpmpppStage1.coordinate.final := by
  let chunks := mmpm_node_rpmpppStage1CutData1 ++ (mmpm_node_rpmpppStage1CutData2 ++ (mmpm_node_rpmpppStage1CutData3 ++ (mmpm_node_rpmpppStage1CutData4 ++ (mmpm_node_rpmpppStage1CutData5 ++ (mmpm_node_rpmpppStage1CutData6 ++ (mmpm_node_rpmpppStage1CutData7 ++ (mmpm_node_rpmpppStage1CutData8 ++ (mmpm_node_rpmpppStage1CutData9 ++ (mmpm_node_rpmpppStage1CutData10 ++ (mmpm_node_rpmpppStage1CutData11 ++ (mmpm_node_rpmpppStage1CutData12 ++ (mmpm_node_rpmpppStage1CutData13 ++ (mmpm_node_rpmpppStage1CutData14)))))))))))))
  have hUpdates : chunks = mmpm_node_rpmpppStage1.coordinate.updates := by rfl
  have hFinal : mmpm_node_rpmpppStage1CutBox14 = mmpm_node_rpmpppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1Input updates = some mmpm_node_rpmpppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmpppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rpmpppStage1Cut1_checked (fastRefineBox_compose mmpm_node_rpmpppStage1Cut2_checked (fastRefineBox_compose mmpm_node_rpmpppStage1Cut3_checked (fastRefineBox_compose mmpm_node_rpmpppStage1Cut4_checked (fastRefineBox_compose mmpm_node_rpmpppStage1Cut5_checked (fastRefineBox_compose mmpm_node_rpmpppStage1Cut6_checked (fastRefineBox_compose mmpm_node_rpmpppStage1Cut7_checked (fastRefineBox_compose mmpm_node_rpmpppStage1Cut8_checked (fastRefineBox_compose mmpm_node_rpmpppStage1Cut9_checked (fastRefineBox_compose mmpm_node_rpmpppStage1Cut10_checked (fastRefineBox_compose mmpm_node_rpmpppStage1Cut11_checked (fastRefineBox_compose mmpm_node_rpmpppStage1Cut12_checked (fastRefineBox_compose mmpm_node_rpmpppStage1Cut13_checked (mmpm_node_rpmpppStage1Cut14_checked)))))))))))))))

theorem mmpm_node_rpmpppStage1Coordinate_checked :
    mmpm_node_rpmpppStage1.coordinate.check .mmpm mmpm_node_rpmpppStage1Input mmpm_node_rpmpppStage1Facts4 mmpm_node_rpmpppStage1Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rpmpppStage1Factors_checked mmpm_node_rpmpppStage1Cuts_checked

theorem mmpm_node_rpmpppStage1_checked : mmpm_node_rpmpppStage1.check .mmpm mmpm_node_rpmpppStage1Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rpmpppStage1Signs_checked mmpm_node_rpmpppStage1Area_checked (mmpm_node_rpmpppStage1Records_eq ▸ mmpm_node_rpmpppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
