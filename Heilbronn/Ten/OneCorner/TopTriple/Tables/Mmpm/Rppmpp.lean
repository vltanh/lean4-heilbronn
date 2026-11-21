module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmpp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmppStage0 : Stage :=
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
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), true)⟩ 4 1 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 3, 8⟩ ((1, 6, 8), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40742689) 244140625))),
    (.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (5577356889) 15625000000))),
    (.floor (0, 1, 9) false, ((mkRat (231249707) 1562500000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (40383) 62500))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (78889992371) 125000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (139071420861) 250000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (272145920151) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (28651098651) 50000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (28651098651) 50000000000)))], #[⟨.relation (.fan (3, 4, 7) 8), [45, 25, 30], ⟨areaIndex (3, 4, 8), false, ((mkRat (217707) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [9, 12, 8, 13, 38], ⟨areaIndex (0, 6, 7), true, ((mkRat (11597) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [20, 1, 14, 7, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (95383) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [22, 10, 27, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (132743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [21, 2, 18, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (361087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [51, 11, 30, 7, 45], ⟨areaIndex (0, 4, 8), true, ((mkRat (86773) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [21, 32, 51, 31, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (67089) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [27, 53, 32, 10, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (7613) 50000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [28, 1, 49, 52, 11, 14, 42], ⟨areaIndex (0, 4, 6), true, ((mkRat (240317) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [12, 17, 33, 1, 55, 14, 43], ⟨areaIndex (0, 6, 9), true, ((mkRat (140393) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 29, 52, 57, 2, 24, 36], ⟨areaIndex (1, 6, 9), true, ((mkRat (49173) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 30, 52, 13, 2, 25, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (39457) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 34, 11, 27, 9, 32, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (65893) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [52, 34, 18, 27, 15, 32, 45], ⟨areaIndex (1, 8, 9), true, ((mkRat (153663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [21, 7, 37], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [21, 7, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [23, 50, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (188383) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [24, 14, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (142173) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [36, 20, 56, 50, 63, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (202439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [36, 20, 56, 50, 60, 27, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (27257) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [37, 66, 49, 50, 2, 52, 18], ⟨areaIndex (1, 4, 6), true, ((mkRat (166047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, false⟩, [37, 25, 13, 64, 40, 45], ⟨areaIndex (4, 7, 8), false, ((mkRat (65499) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [38, 23, 12, 50, 63, 13], ⟨areaIndex (0, 6, 7), true, ((mkRat (679) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [38, 23, 12, 50, 4, 65, 61], ⟨areaIndex (1, 6, 9), true, ((mkRat (169803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [38, 23, 12, 50, 62, 21, 30], ⟨areaIndex (4, 6, 7), true, ((mkRat (40673) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [41, 20, 68, 14, 0, 5, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (147753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [42, 25, 59, 16, 2, 36, 40], ⟨areaIndex (0, 4, 8), false, ((mkRat (426663) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [45, 31, 26, 54, 1, 2, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (34641) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [46, 34, 27, 25, 21, 54], ⟨areaIndex (3, 4, 8), true, ((mkRat (134411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [69, 34, 32, 31, 21, 76], ⟨areaIndex (3, 4, 9), true, ((mkRat (147029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [69, 34, 32, 31, 20, 66, 23], ⟨areaIndex (3, 6, 9), true, ((mkRat (112423) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [78, 14, 71], ⟨areaIndex (1, 3, 9), true, ((mkRat (187613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [63, 2, 62, 1, 36], ⟨areaIndex (0, 1, 7), true, ((mkRat (370319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [77, 64, 27, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (33399) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [77, 62, 31, 7, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (60573) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [81, 82, 32, 7, 74], ⟨areaIndex (3, 4, 9), true, ((mkRat (150753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [83, 18, 31, 52, 45], ⟨areaIndex (1, 4, 9), true, ((mkRat (93683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [21, 32, 81, 31, 69], ⟨areaIndex (3, 4, 9), true, ((mkRat (38203) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [72, 1, 70, 52, 62, 14, 42], ⟨areaIndex (0, 4, 6), true, ((mkRat (315119) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 9), [1, 67, 79, 12, 75, 23, 39], ⟨areaIndex (1, 6, 8), true, ((mkRat (13891) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 34, 62, 27, 63, 32, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (55513) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [23, 14, 87], ⟨areaIndex (1, 3, 8), true, ((mkRat (37141) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 84, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (279683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [36, 20, 86, 50, 88, 27, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (55171) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [38, 23, 12, 50, 75, 79, 61], ⟨areaIndex (1, 6, 9), true, ((mkRat (189191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [42, 25, 59, 89, 44, 45], ⟨areaIndex (4, 7, 8), false, ((mkRat (513193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [45, 31, 26, 85, 1, 2, 80], ⟨areaIndex (0, 1, 9), true, ((mkRat (181827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [45, 31, 26, 85, 52, 90], ⟨areaIndex (1, 4, 9), true, ((mkRat (23631) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [93, 34, 32, 31, 21, 81], ⟨areaIndex (3, 4, 9), true, ((mkRat (39007) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [93, 34, 32, 31, 20, 66, 23], ⟨areaIndex (3, 6, 9), true, ((mkRat (1763) 15625))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [97, 14, 92], ⟨areaIndex (1, 3, 9), true, ((mkRat (395023) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 95, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (70131) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [96, 64, 27, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (170939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [21, 2, 99, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (22667) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [96, 99, 31, 101, 45], ⟨areaIndex (1, 4, 9), true, ((mkRat (95983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [21, 32, 100, 31, 93], ⟨areaIndex (3, 4, 9), true, ((mkRat (78371) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 9), [1, 91, 98, 12, 94, 23, 39], ⟨areaIndex (1, 6, 8), true, ((mkRat (57413) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 30, 101, 13, 2, 25, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (157977) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [101, 34, 99, 27, 15, 32, 45], ⟨areaIndex (1, 8, 9), true, ((mkRat (154021) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [23, 14, 104], ⟨areaIndex (1, 3, 8), true, ((mkRat (150413) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 102, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (281983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [38, 23, 12, 50, 94, 98, 106], ⟨areaIndex (1, 6, 9), true, ((mkRat (193631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [42, 25, 105, 107, 44, 45], ⟨areaIndex (4, 7, 8), false, ((mkRat (509871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [45, 31, 26, 103, 1, 2, 80], ⟨areaIndex (0, 1, 9), true, ((mkRat (183177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [45, 31, 26, 103, 101, 108], ⟨areaIndex (1, 4, 9), true, ((mkRat (48257) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [110, 34, 32, 31, 21, 100], ⟨areaIndex (3, 4, 9), true, ((mkRat (39441) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [110, 34, 32, 31, 20, 66, 23], ⟨areaIndex (3, 6, 9), true, ((mkRat (112961) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [114, 14, 109], ⟨areaIndex (1, 3, 9), true, ((mkRat (49949) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 112, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (141257) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [113, 64, 27, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (1717) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [21, 2, 116, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (364743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [113, 116, 31, 118, 45], ⟨areaIndex (1, 4, 9), true, ((mkRat (97213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [21, 32, 117, 31, 110], ⟨areaIndex (3, 4, 9), true, ((mkRat (78951) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 9), [1, 91, 115, 12, 111, 23, 39], ⟨areaIndex (1, 6, 8), true, ((mkRat (115467) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 30, 118, 13, 2, 25, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (39543) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [118, 34, 116, 27, 15, 32, 45], ⟨areaIndex (1, 8, 9), true, ((mkRat (154489) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [23, 14, 121], ⟨areaIndex (1, 3, 8), true, ((mkRat (301467) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 119, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (283213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [38, 23, 12, 50, 111, 115, 123], ⟨areaIndex (1, 6, 9), true, ((mkRat (97417) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [42, 25, 122, 124, 44, 45], ⟨areaIndex (4, 7, 8), false, ((mkRat (101859) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, true⟩, [45, 30, 25, 117, 36, 37], ⟨areaIndex (0, 3, 8), false, ((mkRat (315529) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [45, 31, 26, 120, 1, 2, 80], ⟨areaIndex (0, 1, 9), true, ((mkRat (7343) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [45, 31, 26, 120, 118, 125], ⟨areaIndex (1, 4, 9), true, ((mkRat (48699) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [127, 34, 32, 31, 21, 117], ⟨areaIndex (3, 4, 9), true, ((mkRat (158081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [127, 34, 32, 31, 20, 66, 23], ⟨areaIndex (3, 6, 9), true, ((mkRat (14123) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [132, 14, 126], ⟨areaIndex (1, 3, 9), true, ((mkRat (200409) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 130, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (141699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [131, 64, 27, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (171839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [21, 2, 134, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (182831) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [131, 134, 31, 136, 45], ⟨areaIndex (1, 4, 9), true, ((mkRat (97603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [21, 32, 135, 31, 127], ⟨areaIndex (3, 4, 9), true, ((mkRat (79053) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 9), [1, 91, 133, 12, 129, 23, 39], ⟨areaIndex (1, 6, 8), true, ((mkRat (57821) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 30, 136, 13, 2, 25, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (79129) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [136, 34, 134, 27, 15, 32, 45], ⟨areaIndex (1, 8, 9), true, ((mkRat (154697) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [23, 14, 139], ⟨areaIndex (1, 3, 8), true, ((mkRat (150821) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 137, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (283603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [128, 23, 12, 50, 129, 133, 141], ⟨areaIndex (1, 6, 9), true, ((mkRat (24403) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [42, 25, 140, 142, 44, 45], ⟨areaIndex (4, 7, 8), false, ((mkRat (509137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, true⟩, [45, 30, 25, 135, 36, 37], ⟨areaIndex (0, 3, 8), false, ((mkRat (126209) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [45, 31, 26, 138, 1, 2, 80], ⟨areaIndex (0, 1, 9), true, ((mkRat (36729) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [45, 31, 26, 138, 136, 143], ⟨areaIndex (1, 4, 9), true, ((mkRat (24413) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [145, 34, 32, 31, 21, 135], ⟨areaIndex (3, 4, 9), true, ((mkRat (31631) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [145, 34, 32, 31, 20, 66, 23], ⟨areaIndex (3, 6, 9), true, ((mkRat (11299) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [150, 14, 144], ⟨areaIndex (1, 3, 9), true, ((mkRat (200607) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 148, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (70913) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [149, 64, 27, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (171871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [21, 2, 152, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (365927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [149, 152, 31, 154, 45], ⟨areaIndex (1, 4, 9), true, ((mkRat (97709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [21, 32, 153, 31, 145], ⟨areaIndex (3, 4, 9), true, ((mkRat (158161) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 9), [1, 91, 151, 12, 147, 23, 39], ⟨areaIndex (1, 6, 8), true, ((mkRat (115693) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 30, 154, 13, 2, 25, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (158283) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [154, 34, 152, 27, 15, 32, 45], ⟨areaIndex (1, 8, 9), true, ((mkRat (38689) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [23, 14, 157], ⟨areaIndex (1, 3, 8), true, ((mkRat (301693) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 155, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (283709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [146, 23, 12, 50, 147, 151, 159], ⟨areaIndex (1, 6, 9), true, ((mkRat (39067) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [42, 25, 158, 160, 44, 45], ⟨areaIndex (4, 7, 8), false, ((mkRat (127273) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, true⟩, [45, 30, 25, 153, 36, 37], ⟨areaIndex (0, 3, 8), false, ((mkRat (315521) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [45, 31, 26, 156, 1, 2, 80], ⟨areaIndex (0, 1, 9), true, ((mkRat (11479) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [45, 31, 26, 156, 154, 161], ⟨areaIndex (1, 4, 9), true, ((mkRat (97723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [163, 34, 32, 31, 21, 153], ⟨areaIndex (3, 4, 9), true, ((mkRat (6327) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [163, 34, 32, 31, 20, 66, 23], ⟨areaIndex (3, 6, 9), true, ((mkRat (3531) 31250))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [168, 14, 162], ⟨areaIndex (1, 3, 9), true, ((mkRat (401327) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 166, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (283723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [63, 12, 50, 13, 164], ⟨areaIndex (0, 6, 7), true, ((mkRat (135817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [167, 64, 27, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (4297) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [21, 2, 170, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (183) 500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [167, 170, 31, 173, 45], ⟨areaIndex (1, 4, 9), true, ((mkRat (97739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [21, 32, 172, 31, 163], ⟨areaIndex (3, 4, 9), true, ((mkRat (158177) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 9), [1, 91, 169, 12, 165, 23, 39], ⟨areaIndex (1, 6, 8), true, ((mkRat (115707) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 30, 173, 13, 2, 25, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (15829) 100000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [173, 34, 170, 27, 15, 32, 45], ⟨areaIndex (1, 8, 9), true, ((mkRat (154773) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [23, 14, 176], ⟨areaIndex (1, 3, 8), true, ((mkRat (301707) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 174, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (283739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [164, 23, 12, 50, 165, 169, 178], ⟨areaIndex (1, 6, 9), true, ((mkRat (97683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [164, 23, 12, 50, 62, 21, 30], ⟨areaIndex (4, 6, 7), true, ((mkRat (203373) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [42, 25, 177, 179, 44, 45], ⟨areaIndex (4, 7, 8), false, ((mkRat (509079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, true⟩, [45, 30, 25, 172, 36, 37], ⟨areaIndex (0, 3, 8), false, ((mkRat (631041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [45, 31, 26, 175, 1, 2, 80], ⟨areaIndex (0, 1, 9), true, ((mkRat (183669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [45, 31, 26, 175, 173, 180], ⟨areaIndex (1, 4, 9), true, ((mkRat (48871) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [183, 34, 32, 31, 21, 172], ⟨areaIndex (3, 4, 9), true, ((mkRat (158181) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [168, 14, 181], ⟨areaIndex (1, 3, 9), true, ((mkRat (200679) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 186, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (141871) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [187, 64, 27, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (85941) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [21, 2, 189, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (18301) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [187, 189, 31, 191, 45], ⟨areaIndex (1, 4, 9), true, ((mkRat (97747) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 9), [1, 91, 188, 12, 185, 23, 39], ⟨areaIndex (1, 6, 8), true, ((mkRat (115711) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 30, 191, 13, 2, 25, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (39573) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [191, 34, 189, 27, 15, 32, 45], ⟨areaIndex (1, 8, 9), true, ((mkRat (154777) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [23, 14, 193], ⟨areaIndex (1, 3, 8), true, ((mkRat (301711) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 192, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (283747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 7, true⟩, [184, 23, 12, 50, 80, 15, 194], ⟨areaIndex (1, 6, 7), true, ((mkRat (268489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 9, true⟩, [184, 23, 12, 50, 185, 188, 195], ⟨areaIndex (1, 6, 9), true, ((mkRat (97687) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 1, true⟩, [42, 66, 198, 14, 1, 80], ⟨areaIndex (0, 1, 6), true, ((mkRat (16039) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [42, 25, 194, 196, 44, 45], ⟨areaIndex (4, 7, 8), false, ((mkRat (20363) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [45, 31, 26, 187, 1, 2, 80], ⟨areaIndex (0, 1, 9), true, ((mkRat (183671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [45, 31, 26, 187, 191, 197], ⟨areaIndex (1, 4, 9), true, ((mkRat (24437) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [201, 34, 32, 31, 21, 190], ⟨areaIndex (3, 4, 9), true, ((mkRat (158183) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [168, 14, 199], ⟨areaIndex (1, 3, 9), true, ((mkRat (200683) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 203, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (70937) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [204, 64, 27, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (171883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [21, 2, 206, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (183013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [204, 206, 31, 208, 45], ⟨areaIndex (1, 4, 9), true, ((mkRat (97749) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 9), [1, 91, 205, 12, 202, 23, 39], ⟨areaIndex (1, 6, 8), true, ((mkRat (1808) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [23, 14, 210], ⟨areaIndex (1, 3, 8), true, ((mkRat (18857) 62500))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 209, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (283749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [37, 66, 171, 50, 2, 208, 212], ⟨areaIndex (1, 4, 6), true, ((mkRat (34723) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [45, 31, 26, 204, 208, 212], ⟨areaIndex (1, 4, 9), true, ((mkRat (391) 4000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 214, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (227) 800))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [21, 2, 215, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (366029) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [182, 1, 171, 216, 62, 14, 42], ⟨areaIndex (0, 4, 6), true, ((mkRat (315881) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [216, 36, 35], ⟨areaIndex (0, 1, 3), false, ((mkRat (416197) 500000))⟩⟩,
    ⟨.relation (.contact 0), [218], ⟨areaIndex (0, 2, 4), false, ((mkRat (416197) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 219 (0, 2, 4) true, [((mkRat (416197) 500000), []), (-1, [1])]⟩,
    ⟨.endpoint 218 (0, 1, 3) false, [((mkRat (416197) 500000), []), (-1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 21 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 216 (1, 3, 4) true, [((mkRat (633971) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 215 (1, 4, 7) false, [((mkRat (-227) 800), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 213 (1, 4, 6) false, [((mkRat (-34723) 200000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 73 (0, 2, 6) true, [((mkRat (-147753) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 66 (3, 6, 7) false, [((mkRat (-202439) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 182 (4, 6, 7) true, [((mkRat (-203373) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 200 (0, 1, 6) false, [((mkRat (-16039) 100000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 30 (4, 7, 8) false, [((mkRat (-279) 1000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 207 (3, 4, 8) false, [((mkRat (-1171883) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 31 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 204 (3, 4, 9) false, [((mkRat (-1158183) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 171 (0, 6, 7) true, [((mkRat (-135817) 1000000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 12 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 14 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 19 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 64 (0, 3, 8) true, [((mkRat (-188383) 500000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 217 (0, 4, 6) false, [((mkRat (-315881) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 25 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 26 (3, 7, 9) true, [((mkRat (-279) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 211 (1, 3, 8) true, [((mkRat (-18857) 62500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩],
    [⟨0, 1, false, ((mkRat (416197) 500000))⟩,
    ⟨1, 0, false, ((mkRat (416197) 500000))⟩,
    ⟨2, 3, true, ((mkRat (4469) 40000))⟩,
    ⟨3, 2, false, ((mkRat (218711) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (88407) 100000))⟩,
    ⟨3, 9, true, ((mkRat (882727) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (39547) 50000))⟩,
    ⟨5, 0, false, ((mkRat (695311) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (6381) 50000))⟩,
    ⟨7, 7, true, ((mkRat (177503) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (193677) 250000))⟩,
    ⟨9, 7, false, ((mkRat (108419) 200000))⟩,
    ⟨10, 6, true, ((mkRat (230673) 1000000))⟩,
    ⟨11, 11, false, ((mkRat (685909) 1000000))⟩,
    ⟨12, 10, true, ((mkRat (306753) 500000))⟩,
    ⟨12, 11, true, ((mkRat (24977) 62500))⟩,
    ⟨13, 13, false, ((mkRat (895303) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (391263) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (74201) 125000))⟩,
    ⟨15, 6, true, ((mkRat (146371) 500000))⟩,
    ⟨16, 6, true, ((mkRat (18397) 62500))⟩,
    ⟨17, 7, true, ((mkRat (263619) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (343527) 500000))⟩,
    ⟨19, 11, true, ((mkRat (219499) 500000))⟩,
    ⟨20, 6, true, ((mkRat (345333) 1000000))⟩,
    ⟨21, 1, false, ((mkRat (695311) 1000000))⟩,
    ⟨22, 1, true, ((mkRat (212609) 500000))⟩,
    ⟨22, 2, true, ((mkRat (133753) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (133753) 1000000))⟩,
    ⟨3, 2, false, ((mkRat (198843) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (198843) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (93491) 100000))⟩,
    ⟨3, 9, true, ((mkRat (93491) 100000))⟩,
    ⟨5, 0, false, ((mkRat (85311) 125000))⟩,
    ⟨8, 6, false, ((mkRat (23947) 31250))⟩,
    ⟨9, 7, false, ((mkRat (530451) 1000000))⟩,
    ⟨23, 10, false, ((mkRat (892641) 1000000))⟩,
    ⟨11, 11, false, ((mkRat (677921) 1000000))⟩,
    ⟨12, 10, true, ((mkRat (327127) 500000))⟩,
    ⟨12, 11, true, ((mkRat (219767) 500000))⟩,
    ⟨24, 12, false, ((mkRat (677921) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (892641) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (423719) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (382277) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (391599) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (290963) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (181139) 250000))⟩,
    ⟨19, 11, true, ((mkRat (232137) 500000))⟩,
    ⟨25, 11, true, ((mkRat (232481) 500000))⟩,
    ⟨21, 0, true, ((mkRat (212609) 500000))⟩,
    ⟨21, 1, false, ((mkRat (85311) 125000))⟩,
    ⟨22, 1, true, ((mkRat (93541) 200000))⟩,
    ⟨22, 2, true, ((mkRat (68133) 500000))⟩,
    ⟨2, 0, true, ((mkRat (93541) 200000))⟩,
    ⟨2, 3, true, ((mkRat (68133) 500000))⟩,
    ⟨3, 2, false, ((mkRat (6141) 31250))⟩,
    ⟨3, 3, false, ((mkRat (6141) 31250))⟩,
    ⟨3, 8, true, ((mkRat (469877) 500000))⟩,
    ⟨3, 9, true, ((mkRat (469877) 500000))⟩,
    ⟨5, 0, false, ((mkRat (68099) 100000))⟩,
    ⟨8, 6, false, ((mkRat (95703) 125000))⟩,
    ⟨9, 7, false, ((mkRat (105817) 200000))⟩,
    ⟨23, 10, false, ((mkRat (111541) 125000))⟩,
    ⟨11, 11, false, ((mkRat (84623) 125000))⟩,
    ⟨12, 10, true, ((mkRat (658281) 1000000))⟩,
    ⟨24, 12, false, ((mkRat (84623) 125000))⟩,
    ⟨13, 13, false, ((mkRat (111541) 125000))⟩,
    ⟨14, 12, true, ((mkRat (106769) 250000))⟩,
    ⟨15, 6, true, ((mkRat (1637) 4000))⟩,
    ⟨16, 6, true, ((mkRat (210149) 500000))⟩,
    ⟨17, 7, true, ((mkRat (306947) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (152461) 200000))⟩,
    ⟨19, 11, true, ((mkRat (466467) 1000000))⟩,
    ⟨25, 11, true, ((mkRat (7401) 15625))⟩,
    ⟨21, 1, false, ((mkRat (68099) 100000))⟩],
    [((mkRat (93541) 200000), (mkRat (68099) 100000)), ((mkRat (93541) 200000), (mkRat (68099) 100000)), ((mkRat (68133) 500000), (mkRat (6141) 31250)), ((mkRat (68133) 500000), (mkRat (6141) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (210149) 500000), (mkRat (95703) 125000)), ((mkRat (306947) 1000000), (mkRat (105817) 200000)), ((mkRat (469877) 500000), 1), ((mkRat (469877) 500000), 1), ((mkRat (658281) 1000000), (mkRat (111541) 125000)), ((mkRat (7401) 15625), (mkRat (84623) 125000)), ((mkRat (106769) 250000), (mkRat (84623) 125000)), ((mkRat (152461) 200000), (mkRat (111541) 125000))]⟩⟩

def mmpm_node_rppmppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-2445198383) 15625000000)),
    .box (0, 3, 8) true ((mkRat (-1165276719) 3906250000)),
    .box (0, 3, 9) true ((mkRat (-9832336253) 15625000000)),
    .box (0, 4, 6) false ((mkRat (-1977040303) 6250000000)),
    .box (0, 4, 8) false ((mkRat (-8206961253) 15625000000)),
    .box (0, 4, 9) false ((mkRat (-122911543) 488281250)),
    .box (0, 6, 9) true ((mkRat (151147251) 4000000000)),
    .box (0, 7, 9) true ((mkRat (-3939517297) 100000000000)),
    .box (0, 8, 9) true ((mkRat (-43503561449) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-6141916909) 20000000000)),
    .box (1, 2, 9) true ((mkRat (-65773183463) 200000000000)),
    .box (1, 3, 8) true ((mkRat (-55798331159) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-36027990791) 125000000000)),
    .box (1, 6, 7) true ((mkRat (-68510625301) 500000000000)),
    .box (1, 6, 8) true ((mkRat (58737586119) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-1028331411) 12500000000)),
    .box (1, 7, 8) false ((mkRat (-101461887769) 1000000000000)),
    .box (1, 8, 9) true ((mkRat (-408211313) 7812500000)),
    .box (2, 4, 8) false ((mkRat (-3230793553) 15625000000)),
    .box (2, 4, 9) false ((mkRat (-11540600179) 100000000000)),
    .box (2, 7, 9) true ((mkRat (-30113262589) 200000000000)),
    .box (2, 8, 9) true ((mkRat (2295797321) 125000000000)),
    .box (3, 6, 8) false ((mkRat (55155722213) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (19581729023) 250000000000)),
    .box (4, 6, 8) true ((mkRat (85429078563) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (1334951539) 50000000000)),
    .box (6, 7, 9) true ((mkRat (-27024063) 100000000000)),
    .box (6, 8, 9) true ((mkRat (57754262057) 1000000000000)),
    .capacity ⟨(4, 6, 7), [9], 8, ((6, 7, 8), false)⟩ true ((mkRat (299306719951) 500000000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (93541) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (43952764457) 100000000000))),
    (.floor (0, 3, 4) true, ((mkRat (938850619) 976562500))),
    (.floor (0, 3, 6) true, ((mkRat (2445198383) 15625000000))),
    (.floor (0, 3, 7) true, ((mkRat (371621) 500000))),
    (.floor (0, 4, 7) false, ((mkRat (371621) 500000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (178513534603) 250000000000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (245357894311) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (217985870359) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (217985870359) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (431867) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (63128912499) 125000000000))),
    (.cap (3, 6, 8) false .box, ((mkRat (73769435351) 250000000000))),
    (.cap (4, 6, 7) true .box, ((mkRat (299306719951) 500000000000)))], #[⟨.relation (.fan (0, 3, 7) 6), [16, 11, 4], ⟨areaIndex (0, 6, 7), false, ((mkRat (436451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [11, 0, 8, 5, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (115551) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [11, 7, 23, 14, 22], ⟨areaIndex (3, 6, 8), true, ((mkRat (108693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [11, 7, 23, 14, 20], ⟨areaIndex (0, 6, 7), true, ((mkRat (160769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 8⟩), [13, 25, 6, 14, 21], ⟨areaIndex (0, 7, 8), true, ((mkRat (119) 625))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [14, 0, 26, 8, 7, 9, 19], ⟨areaIndex (0, 6, 7), true, ((mkRat (126339) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [10, 3, 16], ⟨areaIndex (0, 4, 7), true, ((mkRat (783439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [10, 3, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (783439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [16, 23, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (97041) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [12, 24, 14], ⟨areaIndex (3, 6, 7), true, ((mkRat (294693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [16, 31, 27, 23, 3, 28], ⟨areaIndex (0, 4, 6), true, ((mkRat (3039) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 3, true⟩, [16, 31, 27, 23, 0, 18], ⟨areaIndex (1, 3, 6), false, ((mkRat (81723) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 7, true⟩, [16, 31, 27, 23, 2, 9], ⟨areaIndex (1, 6, 7), true, ((mkRat (355471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [18, 31, 34, 8, 0, 29], ⟨areaIndex (0, 3, 6), true, ((mkRat (30491) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 7, false⟩, [18, 31, 34, 8, 2, 16], ⟨areaIndex (0, 6, 7), false, ((mkRat (165303) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 7, false⟩, [18, 31, 34, 8, 18], ⟨areaIndex (1, 6, 7), false, ((mkRat (476041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 0, 4, true⟩, [30, 14, 12, 24, 3, 32, 28], ⟨areaIndex (0, 4, 8), true, ((mkRat (6833) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [30, 14, 12, 24, 33, 18], ⟨areaIndex (1, 3, 8), false, ((mkRat (489011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 6, true⟩, [30, 14, 12, 24, 8, 37], ⟨areaIndex (1, 6, 8), false, ((mkRat (225651) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [31, 35, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (791299) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [16, 35, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (187669) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [24, 35, 7], ⟨areaIndex (0, 3, 8), true, ((mkRat (445621) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [31, 8, 34], ⟨areaIndex (1, 3, 7), true, ((mkRat (185791) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [42, 12, 14], ⟨areaIndex (3, 6, 8), false, ((mkRat (94669) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [41, 1, 28, 0, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (448333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [43, 1, 38, 0, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (22991) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [31, 0, 8, 41, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (122387) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [31, 7, 48, 14, 36], ⟨areaIndex (3, 6, 8), true, ((mkRat (18969) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [31, 7, 48, 14, 45], ⟨areaIndex (0, 6, 7), true, ((mkRat (132489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 6⟩), [31, 46, 44, 50, 16], ⟨areaIndex (1, 6, 7), true, ((mkRat (377367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 8⟩), [12, 51, 44, 14, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (277641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 7⟩), [52, 7, 47, 14, 40], ⟨areaIndex (0, 7, 8), true, ((mkRat (53207) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [14, 0, 53, 8, 7, 44, 39], ⟨areaIndex (0, 6, 7), true, ((mkRat (280877) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [12, 49, 14], ⟨areaIndex (3, 6, 7), true, ((mkRat (42219) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 3, true⟩, [16, 55, 54, 48, 0, 18], ⟨areaIndex (1, 3, 6), false, ((mkRat (34881) 500000))⟩⟩]⟩, .interval 8 56⟩

def mmpm_node_rppmppStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rppmppStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rppmppStage0SignData1 : List SignStep := (mmpm_node_rppmppStage0.signs.drop 0).take 8
def mmpm_node_rppmppStage0Facts1 : List SFact := mmpm_node_rppmppStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmppStage0Facts0
theorem mmpm_node_rppmppStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts0 mmpm_node_rppmppStage0SignData1 = some mmpm_node_rppmppStage0Facts1 := by
  decide +kernel

def mmpm_node_rppmppStage0SignData2 : List SignStep := (mmpm_node_rppmppStage0.signs.drop 8).take 8
def mmpm_node_rppmppStage0Facts2 : List SFact := mmpm_node_rppmppStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmppStage0Facts1
theorem mmpm_node_rppmppStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts1 mmpm_node_rppmppStage0SignData2 = some mmpm_node_rppmppStage0Facts2 := by
  decide +kernel

def mmpm_node_rppmppStage0SignData3 : List SignStep := (mmpm_node_rppmppStage0.signs.drop 16).take 8
def mmpm_node_rppmppStage0Facts3 : List SFact := mmpm_node_rppmppStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmppStage0Facts2
theorem mmpm_node_rppmppStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts2 mmpm_node_rppmppStage0SignData3 = some mmpm_node_rppmppStage0Facts3 := by
  decide +kernel

def mmpm_node_rppmppStage0SignData4 : List SignStep := (mmpm_node_rppmppStage0.signs.drop 24).take 4
def mmpm_node_rppmppStage0Facts4 : List SFact := mmpm_node_rppmppStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmppStage0Facts3
theorem mmpm_node_rppmppStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts3 mmpm_node_rppmppStage0SignData4 = some mmpm_node_rppmppStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rppmppStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts0 mmpm_node_rppmppStage0.signs = some mmpm_node_rppmppStage0Facts4 := by
  let chunks := mmpm_node_rppmppStage0SignData1 ++ (mmpm_node_rppmppStage0SignData2 ++ (mmpm_node_rppmppStage0SignData3 ++ (mmpm_node_rppmppStage0SignData4)))
  have hSteps : chunks = mmpm_node_rppmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts0 steps = some mmpm_node_rppmppStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rppmppStage0Signs1_checked (replaySigns_compose mmpm_node_rppmppStage0Signs2_checked (replaySigns_compose mmpm_node_rppmppStage0Signs3_checked (mmpm_node_rppmppStage0Signs4_checked))))

theorem mmpm_node_rppmppStage0Seeds0_checked :
    (listSlice mmpm_node_rppmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Seeds1_checked :
    (listSlice mmpm_node_rppmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Seeds2_checked :
    (listSlice mmpm_node_rppmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Seeds3_checked :
    (listSlice mmpm_node_rppmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Seeds4_checked :
    (listSlice mmpm_node_rppmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Seeds5_checked :
    (listSlice mmpm_node_rppmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Seeds_checked : mmpm_node_rppmppStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmppStage0Seeds0_checked, mmpm_node_rppmppStage0Seeds1_checked, mmpm_node_rppmppStage0Seeds2_checked, mmpm_node_rppmppStage0Seeds3_checked, mmpm_node_rppmppStage0Seeds4_checked, mmpm_node_rppmppStage0Seeds5_checked]

def mmpm_node_rppmppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40742689) 244140625))⟩,
    ⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨19, true, ((mkRat (231249707) 1562500000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (40383) 62500))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨38, false, ((mkRat (78889992371) 125000000000))⟩,
    ⟨39, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨134, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨138, false, ((mkRat (139071420861) 250000000000))⟩,
    ⟨147, false, ((mkRat (272145920151) 500000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨478, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨348, false, ((mkRat (217707) 500000))⟩,
    ⟨67, true, ((mkRat (11597) 100000))⟩,
    ⟨36, true, ((mkRat (95383) 500000))⟩,
    ⟨348, true, ((mkRat (132743) 1000000))⟩,
    ⟨134, true, ((mkRat (361087) 1000000))⟩,
    ⟨48, true, ((mkRat (86773) 200000))⟩,
    ⟨349, true, ((mkRat (67089) 500000))⟩,
    ⟨89, true, ((mkRat (7613) 50000))⟩,
    ⟨46, true, ((mkRat (240317) 1000000))⟩,
    ⟨69, true, ((mkRat (140393) 1000000))⟩,
    ⟨169, true, ((mkRat (49173) 500000))⟩,
    ⟨178, true, ((mkRat (39457) 250000))⟩,
    ⟨89, true, ((mkRat (65893) 250000))⟩,
    ⟨189, true, ((mkRat (153663) 1000000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨38, true, ((mkRat (188383) 500000))⟩,
    ⟨139, true, ((mkRat (142173) 500000))⟩,
    ⟨367, true, ((mkRat (202439) 1000000))⟩,
    ⟨689, true, ((mkRat (27257) 250000))⟩,
    ⟨146, true, ((mkRat (166047) 1000000))⟩,
    ⟨478, false, ((mkRat (65499) 125000))⟩,
    ⟨67, true, ((mkRat (679) 5000))⟩,
    ⟨169, true, ((mkRat (169803) 1000000))⟩,
    ⟨467, true, ((mkRat (40673) 100000))⟩,
    ⟨26, true, ((mkRat (147753) 1000000))⟩,
    ⟨48, false, ((mkRat (426663) 500000))⟩,
    ⟨19, true, ((mkRat (34641) 200000))⟩,
    ⟨348, true, ((mkRat (134411) 1000000))⟩,
    ⟨349, true, ((mkRat (147029) 1000000))⟩,
    ⟨369, true, ((mkRat (112423) 1000000))⟩,
    ⟨139, true, ((mkRat (187613) 500000))⟩,
    ⟨17, true, ((mkRat (370319) 1000000))⟩,
    ⟨348, true, ((mkRat (33399) 200000))⟩,
    ⟨49, true, ((mkRat (60573) 250000))⟩,
    ⟨349, true, ((mkRat (150753) 1000000))⟩,
    ⟨149, true, ((mkRat (93683) 1000000))⟩,
    ⟨349, true, ((mkRat (38203) 250000))⟩,
    ⟨46, true, ((mkRat (315119) 1000000))⟩,
    ⟨168, true, ((mkRat (13891) 125000))⟩,
    ⟨89, true, ((mkRat (55513) 200000))⟩,
    ⟨138, true, ((mkRat (37141) 125000))⟩,
    ⟨147, true, ((mkRat (279683) 1000000))⟩,
    ⟨689, true, ((mkRat (55171) 500000))⟩,
    ⟨169, true, ((mkRat (189191) 1000000))⟩,
    ⟨478, false, ((mkRat (513193) 1000000))⟩,
    ⟨19, true, ((mkRat (181827) 1000000))⟩,
    ⟨149, true, ((mkRat (23631) 250000))⟩,
    ⟨349, true, ((mkRat (39007) 250000))⟩,
    ⟨369, true, ((mkRat (1763) 15625))⟩,
    ⟨139, true, ((mkRat (395023) 1000000))⟩,
    ⟨147, true, ((mkRat (70131) 250000))⟩,
    ⟨348, true, ((mkRat (170939) 1000000))⟩,
    ⟨134, true, ((mkRat (22667) 62500))⟩,
    ⟨149, true, ((mkRat (95983) 1000000))⟩,
    ⟨349, true, ((mkRat (78371) 500000))⟩,
    ⟨168, true, ((mkRat (57413) 500000))⟩,
    ⟨178, true, ((mkRat (157977) 1000000))⟩,
    ⟨189, true, ((mkRat (154021) 1000000))⟩,
    ⟨138, true, ((mkRat (150413) 500000))⟩,
    ⟨147, true, ((mkRat (281983) 1000000))⟩,
    ⟨169, true, ((mkRat (193631) 1000000))⟩,
    ⟨478, false, ((mkRat (509871) 1000000))⟩,
    ⟨19, true, ((mkRat (183177) 1000000))⟩,
    ⟨149, true, ((mkRat (48257) 500000))⟩,
    ⟨349, true, ((mkRat (39441) 250000))⟩,
    ⟨369, true, ((mkRat (112961) 1000000))⟩,
    ⟨139, true, ((mkRat (49949) 125000))⟩,
    ⟨147, true, ((mkRat (141257) 500000))⟩,
    ⟨348, true, ((mkRat (1717) 10000))⟩,
    ⟨134, true, ((mkRat (364743) 1000000))⟩,
    ⟨149, true, ((mkRat (97213) 1000000))⟩,
    ⟨349, true, ((mkRat (78951) 500000))⟩,
    ⟨168, true, ((mkRat (115467) 1000000))⟩,
    ⟨178, true, ((mkRat (39543) 250000))⟩,
    ⟨189, true, ((mkRat (154489) 1000000))⟩,
    ⟨138, true, ((mkRat (301467) 1000000))⟩,
    ⟨147, true, ((mkRat (283213) 1000000))⟩,
    ⟨169, true, ((mkRat (97417) 500000))⟩,
    ⟨478, false, ((mkRat (101859) 200000))⟩,
    ⟨38, false, ((mkRat (315529) 500000))⟩,
    ⟨19, true, ((mkRat (7343) 40000))⟩,
    ⟨149, true, ((mkRat (48699) 500000))⟩,
    ⟨349, true, ((mkRat (158081) 1000000))⟩,
    ⟨369, true, ((mkRat (14123) 125000))⟩,
    ⟨139, true, ((mkRat (200409) 500000))⟩,
    ⟨147, true, ((mkRat (141699) 500000))⟩,
    ⟨348, true, ((mkRat (171839) 1000000))⟩,
    ⟨134, true, ((mkRat (182831) 500000))⟩,
    ⟨149, true, ((mkRat (97603) 1000000))⟩,
    ⟨349, true, ((mkRat (79053) 500000))⟩,
    ⟨168, true, ((mkRat (57821) 500000))⟩,
    ⟨178, true, ((mkRat (79129) 500000))⟩,
    ⟨189, true, ((mkRat (154697) 1000000))⟩,
    ⟨138, true, ((mkRat (150821) 500000))⟩,
    ⟨147, true, ((mkRat (283603) 1000000))⟩,
    ⟨169, true, ((mkRat (24403) 125000))⟩,
    ⟨478, false, ((mkRat (509137) 1000000))⟩,
    ⟨38, false, ((mkRat (126209) 200000))⟩,
    ⟨19, true, ((mkRat (36729) 200000))⟩,
    ⟨149, true, ((mkRat (24413) 250000))⟩,
    ⟨349, true, ((mkRat (31631) 200000))⟩,
    ⟨369, true, ((mkRat (11299) 100000))⟩,
    ⟨139, true, ((mkRat (200607) 500000))⟩,
    ⟨147, true, ((mkRat (70913) 250000))⟩,
    ⟨348, true, ((mkRat (171871) 1000000))⟩,
    ⟨134, true, ((mkRat (365927) 1000000))⟩,
    ⟨149, true, ((mkRat (97709) 1000000))⟩,
    ⟨349, true, ((mkRat (158161) 1000000))⟩,
    ⟨168, true, ((mkRat (115693) 1000000))⟩,
    ⟨178, true, ((mkRat (158283) 1000000))⟩,
    ⟨189, true, ((mkRat (38689) 250000))⟩,
    ⟨138, true, ((mkRat (301693) 1000000))⟩,
    ⟨147, true, ((mkRat (283709) 1000000))⟩,
    ⟨169, true, ((mkRat (39067) 200000))⟩,
    ⟨478, false, ((mkRat (127273) 250000))⟩,
    ⟨38, false, ((mkRat (315521) 500000))⟩,
    ⟨19, true, ((mkRat (11479) 62500))⟩,
    ⟨149, true, ((mkRat (97723) 1000000))⟩,
    ⟨349, true, ((mkRat (6327) 40000))⟩,
    ⟨369, true, ((mkRat (3531) 31250))⟩,
    ⟨139, true, ((mkRat (401327) 1000000))⟩,
    ⟨147, true, ((mkRat (283723) 1000000))⟩,
    ⟨67, true, ((mkRat (135817) 1000000))⟩,
    ⟨348, true, ((mkRat (4297) 25000))⟩,
    ⟨134, true, ((mkRat (183) 500))⟩,
    ⟨149, true, ((mkRat (97739) 1000000))⟩,
    ⟨349, true, ((mkRat (158177) 1000000))⟩,
    ⟨168, true, ((mkRat (115707) 1000000))⟩,
    ⟨178, true, ((mkRat (15829) 100000))⟩,
    ⟨189, true, ((mkRat (154773) 1000000))⟩,
    ⟨138, true, ((mkRat (301707) 1000000))⟩,
    ⟨147, true, ((mkRat (283739) 1000000))⟩,
    ⟨169, true, ((mkRat (97683) 500000))⟩,
    ⟨467, true, ((mkRat (203373) 500000))⟩,
    ⟨478, false, ((mkRat (509079) 1000000))⟩,
    ⟨38, false, ((mkRat (631041) 1000000))⟩,
    ⟨19, true, ((mkRat (183669) 1000000))⟩,
    ⟨149, true, ((mkRat (48871) 500000))⟩,
    ⟨349, true, ((mkRat (158181) 1000000))⟩,
    ⟨139, true, ((mkRat (200679) 500000))⟩,
    ⟨147, true, ((mkRat (141871) 500000))⟩,
    ⟨348, true, ((mkRat (85941) 500000))⟩,
    ⟨134, true, ((mkRat (18301) 50000))⟩,
    ⟨149, true, ((mkRat (97747) 1000000))⟩,
    ⟨168, true, ((mkRat (115711) 1000000))⟩,
    ⟨178, true, ((mkRat (39573) 250000))⟩,
    ⟨189, true, ((mkRat (154777) 1000000))⟩,
    ⟨138, true, ((mkRat (301711) 1000000))⟩,
    ⟨147, true, ((mkRat (283747) 1000000))⟩,
    ⟨167, true, ((mkRat (268489) 1000000))⟩,
    ⟨169, true, ((mkRat (97687) 500000))⟩,
    ⟨16, true, ((mkRat (16039) 100000))⟩,
    ⟨478, false, ((mkRat (20363) 40000))⟩,
    ⟨19, true, ((mkRat (183671) 1000000))⟩,
    ⟨149, true, ((mkRat (24437) 250000))⟩,
    ⟨349, true, ((mkRat (158183) 1000000))⟩,
    ⟨139, true, ((mkRat (200683) 500000))⟩,
    ⟨147, true, ((mkRat (70937) 250000))⟩,
    ⟨348, true, ((mkRat (171883) 1000000))⟩,
    ⟨134, true, ((mkRat (183013) 500000))⟩,
    ⟨149, true, ((mkRat (97749) 1000000))⟩,
    ⟨168, true, ((mkRat (1808) 15625))⟩,
    ⟨138, true, ((mkRat (18857) 62500))⟩,
    ⟨147, true, ((mkRat (283749) 1000000))⟩,
    ⟨146, true, ((mkRat (34723) 200000))⟩,
    ⟨149, true, ((mkRat (391) 4000))⟩,
    ⟨147, true, ((mkRat (227) 800))⟩,
    ⟨134, true, ((mkRat (366029) 1000000))⟩,
    ⟨46, true, ((mkRat (315881) 1000000))⟩,
    ⟨13, false, ((mkRat (416197) 500000))⟩,
    ⟨24, false, ((mkRat (416197) 500000))⟩]
theorem mmpm_node_rppmppStage0Records_eq : mmpm_node_rppmppStage0Records = mmpm_node_rppmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmppStage0Area0_checked :
    mmpm_node_rppmppStage0.area.checkSlice .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Area1_checked :
    mmpm_node_rppmppStage0.area.checkSlice .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Area2_checked :
    mmpm_node_rppmppStage0.area.checkSlice .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Area3_checked :
    mmpm_node_rppmppStage0.area.checkSlice .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Area4_checked :
    mmpm_node_rppmppStage0.area.checkSlice .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Area5_checked :
    mmpm_node_rppmppStage0.area.checkSlice .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Area6_checked :
    mmpm_node_rppmppStage0.area.checkSlice .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Area7_checked :
    mmpm_node_rppmppStage0.area.checkSlice .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Area8_checked :
    mmpm_node_rppmppStage0.area.checkSlice .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Area9_checked :
    mmpm_node_rppmppStage0.area.checkSlice .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Area10_checked :
    mmpm_node_rppmppStage0.area.checkSlice .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Area11_checked :
    mmpm_node_rppmppStage0.area.checkSlice .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Area12_checked :
    mmpm_node_rppmppStage0.area.checkSlice .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Area13_checked :
    mmpm_node_rppmppStage0.area.checkSlice .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Area14_checked :
    mmpm_node_rppmppStage0.area.checkSlice .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records (168,4) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Area_checked :
    mmpm_node_rppmppStage0.area.check .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 4)] mmpm_node_rppmppStage0Records_eq (by decide +kernel) mmpm_node_rppmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmppStage0Area0_checked, mmpm_node_rppmppStage0Area1_checked, mmpm_node_rppmppStage0Area2_checked, mmpm_node_rppmppStage0Area3_checked, mmpm_node_rppmppStage0Area4_checked, mmpm_node_rppmppStage0Area5_checked, mmpm_node_rppmppStage0Area6_checked, mmpm_node_rppmppStage0Area7_checked, mmpm_node_rppmppStage0Area8_checked, mmpm_node_rppmppStage0Area9_checked, mmpm_node_rppmppStage0Area10_checked, mmpm_node_rppmppStage0Area11_checked, mmpm_node_rppmppStage0Area12_checked, mmpm_node_rppmppStage0Area13_checked, mmpm_node_rppmppStage0Area14_checked]

theorem mmpm_node_rppmppStage0Factors0_checked :
    (listSlice mmpm_node_rppmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Factors1_checked :
    (listSlice mmpm_node_rppmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Factors2_checked :
    (listSlice mmpm_node_rppmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Factors3_checked :
    (listSlice mmpm_node_rppmppStage0.coordinate.factors (24,2)).all (CoordinateFactor.check .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rppmppStage0Factors_checked : mmpm_node_rppmppStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmppStage0Factors0_checked, mmpm_node_rppmppStage0Factors1_checked, mmpm_node_rppmppStage0Factors2_checked, mmpm_node_rppmppStage0Factors3_checked]

def mmpm_node_rppmppStage0CutData1 : List Cut := (mmpm_node_rppmppStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rppmppStage0CutBox1 : Box := [((mkRat (6383) 15625), (mkRat (416197) 500000)), ((mkRat (6383) 15625), (mkRat (416197) 500000)), ((mkRat (50719) 500000), (mkRat (218711) 1000000)), ((mkRat (4469) 40000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (88407) 100000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rppmppStage0Cut1_checked : fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0CutData1 = some mmpm_node_rppmppStage0CutBox1 := by
  decide +kernel

def mmpm_node_rppmppStage0CutData2 : List Cut := (mmpm_node_rppmppStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rppmppStage0CutBox2 : Box := [((mkRat (6383) 15625), (mkRat (695311) 1000000)), ((mkRat (6383) 15625), (mkRat (416197) 500000)), ((mkRat (50719) 500000), (mkRat (218711) 1000000)), ((mkRat (4469) 40000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (6381) 50000), (mkRat (425501) 500000)), ((mkRat (177503) 1000000), (mkRat (425501) 500000)), ((mkRat (88407) 100000), 1), ((mkRat (882727) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rppmppStage0Cut2_checked : fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0CutBox1 mmpm_node_rppmppStage0CutData2 = some mmpm_node_rppmppStage0CutBox2 := by
  decide +kernel

def mmpm_node_rppmppStage0CutData3 : List Cut := (mmpm_node_rppmppStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rppmppStage0CutBox3 : Box := [((mkRat (6383) 15625), (mkRat (695311) 1000000)), ((mkRat (6383) 15625), (mkRat (416197) 500000)), ((mkRat (50719) 500000), (mkRat (218711) 1000000)), ((mkRat (4469) 40000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (230673) 1000000), (mkRat (193677) 250000)), ((mkRat (177503) 1000000), (mkRat (108419) 200000)), ((mkRat (88407) 100000), 1), ((mkRat (882727) 1000000), 1), ((mkRat (306753) 500000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (685909) 1000000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rppmppStage0Cut3_checked : fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0CutBox2 mmpm_node_rppmppStage0CutData3 = some mmpm_node_rppmppStage0CutBox3 := by
  decide +kernel

def mmpm_node_rppmppStage0CutData4 : List Cut := (mmpm_node_rppmppStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rppmppStage0CutBox4 : Box := [((mkRat (6383) 15625), (mkRat (695311) 1000000)), ((mkRat (6383) 15625), (mkRat (416197) 500000)), ((mkRat (50719) 500000), (mkRat (218711) 1000000)), ((mkRat (4469) 40000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146371) 500000), (mkRat (193677) 250000)), ((mkRat (177503) 1000000), (mkRat (108419) 200000)), ((mkRat (88407) 100000), 1), ((mkRat (882727) 1000000), 1), ((mkRat (306753) 500000), (mkRat (448253) 500000)), ((mkRat (24977) 62500), (mkRat (685909) 1000000)), ((mkRat (391263) 1000000), (mkRat (21547) 31250)), ((mkRat (74201) 125000), (mkRat (895303) 1000000))]
theorem mmpm_node_rppmppStage0Cut4_checked : fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0CutBox3 mmpm_node_rppmppStage0CutData4 = some mmpm_node_rppmppStage0CutBox4 := by
  decide +kernel

def mmpm_node_rppmppStage0CutData5 : List Cut := (mmpm_node_rppmppStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rppmppStage0CutBox5 : Box := [((mkRat (6383) 15625), (mkRat (695311) 1000000)), ((mkRat (6383) 15625), (mkRat (416197) 500000)), ((mkRat (50719) 500000), (mkRat (218711) 1000000)), ((mkRat (4469) 40000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (345333) 1000000), (mkRat (193677) 250000)), ((mkRat (263619) 1000000), (mkRat (108419) 200000)), ((mkRat (88407) 100000), 1), ((mkRat (882727) 1000000), 1), ((mkRat (306753) 500000), (mkRat (448253) 500000)), ((mkRat (219499) 500000), (mkRat (685909) 1000000)), ((mkRat (391263) 1000000), (mkRat (21547) 31250)), ((mkRat (343527) 500000), (mkRat (895303) 1000000))]
theorem mmpm_node_rppmppStage0Cut5_checked : fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0CutBox4 mmpm_node_rppmppStage0CutData5 = some mmpm_node_rppmppStage0CutBox5 := by
  decide +kernel

def mmpm_node_rppmppStage0CutData6 : List Cut := (mmpm_node_rppmppStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rppmppStage0CutBox6 : Box := [((mkRat (6383) 15625), (mkRat (695311) 1000000)), ((mkRat (212609) 500000), (mkRat (695311) 1000000)), ((mkRat (133753) 1000000), (mkRat (198843) 1000000)), ((mkRat (133753) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (345333) 1000000), (mkRat (193677) 250000)), ((mkRat (263619) 1000000), (mkRat (108419) 200000)), ((mkRat (88407) 100000), 1), ((mkRat (882727) 1000000), 1), ((mkRat (306753) 500000), (mkRat (448253) 500000)), ((mkRat (219499) 500000), (mkRat (685909) 1000000)), ((mkRat (391263) 1000000), (mkRat (21547) 31250)), ((mkRat (343527) 500000), (mkRat (895303) 1000000))]
theorem mmpm_node_rppmppStage0Cut6_checked : fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0CutBox5 mmpm_node_rppmppStage0CutData6 = some mmpm_node_rppmppStage0CutBox6 := by
  decide +kernel

def mmpm_node_rppmppStage0CutData7 : List Cut := (mmpm_node_rppmppStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rppmppStage0CutBox7 : Box := [((mkRat (6383) 15625), (mkRat (85311) 125000)), ((mkRat (212609) 500000), (mkRat (695311) 1000000)), ((mkRat (133753) 1000000), (mkRat (198843) 1000000)), ((mkRat (133753) 1000000), (mkRat (198843) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (345333) 1000000), (mkRat (23947) 31250)), ((mkRat (263619) 1000000), (mkRat (108419) 200000)), ((mkRat (93491) 100000), 1), ((mkRat (93491) 100000), 1), ((mkRat (306753) 500000), (mkRat (448253) 500000)), ((mkRat (219499) 500000), (mkRat (685909) 1000000)), ((mkRat (391263) 1000000), (mkRat (21547) 31250)), ((mkRat (343527) 500000), (mkRat (895303) 1000000))]
theorem mmpm_node_rppmppStage0Cut7_checked : fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0CutBox6 mmpm_node_rppmppStage0CutData7 = some mmpm_node_rppmppStage0CutBox7 := by
  decide +kernel

def mmpm_node_rppmppStage0CutData8 : List Cut := (mmpm_node_rppmppStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rppmppStage0CutBox8 : Box := [((mkRat (6383) 15625), (mkRat (85311) 125000)), ((mkRat (212609) 500000), (mkRat (695311) 1000000)), ((mkRat (133753) 1000000), (mkRat (198843) 1000000)), ((mkRat (133753) 1000000), (mkRat (198843) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (345333) 1000000), (mkRat (23947) 31250)), ((mkRat (263619) 1000000), (mkRat (530451) 1000000)), ((mkRat (93491) 100000), 1), ((mkRat (93491) 100000), 1), ((mkRat (327127) 500000), (mkRat (892641) 1000000)), ((mkRat (219767) 500000), (mkRat (677921) 1000000)), ((mkRat (391263) 1000000), (mkRat (21547) 31250)), ((mkRat (343527) 500000), (mkRat (895303) 1000000))]
theorem mmpm_node_rppmppStage0Cut8_checked : fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0CutBox7 mmpm_node_rppmppStage0CutData8 = some mmpm_node_rppmppStage0CutBox8 := by
  decide +kernel

def mmpm_node_rppmppStage0CutData9 : List Cut := (mmpm_node_rppmppStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rppmppStage0CutBox9 : Box := [((mkRat (6383) 15625), (mkRat (85311) 125000)), ((mkRat (212609) 500000), (mkRat (695311) 1000000)), ((mkRat (133753) 1000000), (mkRat (198843) 1000000)), ((mkRat (133753) 1000000), (mkRat (198843) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391599) 1000000), (mkRat (23947) 31250)), ((mkRat (263619) 1000000), (mkRat (530451) 1000000)), ((mkRat (93491) 100000), 1), ((mkRat (93491) 100000), 1), ((mkRat (327127) 500000), (mkRat (892641) 1000000)), ((mkRat (219767) 500000), (mkRat (677921) 1000000)), ((mkRat (423719) 1000000), (mkRat (677921) 1000000)), ((mkRat (343527) 500000), (mkRat (892641) 1000000))]
theorem mmpm_node_rppmppStage0Cut9_checked : fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0CutBox8 mmpm_node_rppmppStage0CutData9 = some mmpm_node_rppmppStage0CutBox9 := by
  decide +kernel

def mmpm_node_rppmppStage0CutData10 : List Cut := (mmpm_node_rppmppStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rppmppStage0CutBox10 : Box := [((mkRat (212609) 500000), (mkRat (85311) 125000)), ((mkRat (212609) 500000), (mkRat (695311) 1000000)), ((mkRat (133753) 1000000), (mkRat (198843) 1000000)), ((mkRat (133753) 1000000), (mkRat (198843) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391599) 1000000), (mkRat (23947) 31250)), ((mkRat (290963) 1000000), (mkRat (530451) 1000000)), ((mkRat (93491) 100000), 1), ((mkRat (93491) 100000), 1), ((mkRat (327127) 500000), (mkRat (892641) 1000000)), ((mkRat (232481) 500000), (mkRat (677921) 1000000)), ((mkRat (423719) 1000000), (mkRat (677921) 1000000)), ((mkRat (181139) 250000), (mkRat (892641) 1000000))]
theorem mmpm_node_rppmppStage0Cut10_checked : fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0CutBox9 mmpm_node_rppmppStage0CutData10 = some mmpm_node_rppmppStage0CutBox10 := by
  decide +kernel

def mmpm_node_rppmppStage0CutData11 : List Cut := (mmpm_node_rppmppStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rppmppStage0CutBox11 : Box := [((mkRat (93541) 200000), (mkRat (85311) 125000)), ((mkRat (93541) 200000), (mkRat (85311) 125000)), ((mkRat (68133) 500000), (mkRat (198843) 1000000)), ((mkRat (68133) 500000), (mkRat (198843) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391599) 1000000), (mkRat (23947) 31250)), ((mkRat (290963) 1000000), (mkRat (530451) 1000000)), ((mkRat (93491) 100000), 1), ((mkRat (93491) 100000), 1), ((mkRat (327127) 500000), (mkRat (892641) 1000000)), ((mkRat (232481) 500000), (mkRat (677921) 1000000)), ((mkRat (423719) 1000000), (mkRat (677921) 1000000)), ((mkRat (181139) 250000), (mkRat (892641) 1000000))]
theorem mmpm_node_rppmppStage0Cut11_checked : fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0CutBox10 mmpm_node_rppmppStage0CutData11 = some mmpm_node_rppmppStage0CutBox11 := by
  decide +kernel

def mmpm_node_rppmppStage0CutData12 : List Cut := (mmpm_node_rppmppStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rppmppStage0CutBox12 : Box := [((mkRat (93541) 200000), (mkRat (68099) 100000)), ((mkRat (93541) 200000), (mkRat (85311) 125000)), ((mkRat (68133) 500000), (mkRat (6141) 31250)), ((mkRat (68133) 500000), (mkRat (6141) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391599) 1000000), (mkRat (23947) 31250)), ((mkRat (290963) 1000000), (mkRat (530451) 1000000)), ((mkRat (469877) 500000), 1), ((mkRat (469877) 500000), 1), ((mkRat (327127) 500000), (mkRat (892641) 1000000)), ((mkRat (232481) 500000), (mkRat (677921) 1000000)), ((mkRat (423719) 1000000), (mkRat (677921) 1000000)), ((mkRat (181139) 250000), (mkRat (892641) 1000000))]
theorem mmpm_node_rppmppStage0Cut12_checked : fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0CutBox11 mmpm_node_rppmppStage0CutData12 = some mmpm_node_rppmppStage0CutBox12 := by
  decide +kernel

def mmpm_node_rppmppStage0CutData13 : List Cut := (mmpm_node_rppmppStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rppmppStage0CutBox13 : Box := [((mkRat (93541) 200000), (mkRat (68099) 100000)), ((mkRat (93541) 200000), (mkRat (85311) 125000)), ((mkRat (68133) 500000), (mkRat (6141) 31250)), ((mkRat (68133) 500000), (mkRat (6141) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (391599) 1000000), (mkRat (95703) 125000)), ((mkRat (290963) 1000000), (mkRat (105817) 200000)), ((mkRat (469877) 500000), 1), ((mkRat (469877) 500000), 1), ((mkRat (658281) 1000000), (mkRat (111541) 125000)), ((mkRat (232481) 500000), (mkRat (84623) 125000)), ((mkRat (423719) 1000000), (mkRat (677921) 1000000)), ((mkRat (181139) 250000), (mkRat (892641) 1000000))]
theorem mmpm_node_rppmppStage0Cut13_checked : fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0CutBox12 mmpm_node_rppmppStage0CutData13 = some mmpm_node_rppmppStage0CutBox13 := by
  decide +kernel

def mmpm_node_rppmppStage0CutData14 : List Cut := (mmpm_node_rppmppStage0.coordinate.updates.drop 65).take 5
def mmpm_node_rppmppStage0CutBox14 : Box := [((mkRat (93541) 200000), (mkRat (68099) 100000)), ((mkRat (93541) 200000), (mkRat (85311) 125000)), ((mkRat (68133) 500000), (mkRat (6141) 31250)), ((mkRat (68133) 500000), (mkRat (6141) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (210149) 500000), (mkRat (95703) 125000)), ((mkRat (290963) 1000000), (mkRat (105817) 200000)), ((mkRat (469877) 500000), 1), ((mkRat (469877) 500000), 1), ((mkRat (658281) 1000000), (mkRat (111541) 125000)), ((mkRat (232481) 500000), (mkRat (84623) 125000)), ((mkRat (106769) 250000), (mkRat (84623) 125000)), ((mkRat (181139) 250000), (mkRat (111541) 125000))]
theorem mmpm_node_rppmppStage0Cut14_checked : fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0CutBox13 mmpm_node_rppmppStage0CutData14 = some mmpm_node_rppmppStage0CutBox14 := by
  decide +kernel

def mmpm_node_rppmppStage0CutData15 : List Cut := (mmpm_node_rppmppStage0.coordinate.updates.drop 70).take 5
def mmpm_node_rppmppStage0CutBox15 : Box := [((mkRat (93541) 200000), (mkRat (68099) 100000)), ((mkRat (93541) 200000), (mkRat (68099) 100000)), ((mkRat (68133) 500000), (mkRat (6141) 31250)), ((mkRat (68133) 500000), (mkRat (6141) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (210149) 500000), (mkRat (95703) 125000)), ((mkRat (306947) 1000000), (mkRat (105817) 200000)), ((mkRat (469877) 500000), 1), ((mkRat (469877) 500000), 1), ((mkRat (658281) 1000000), (mkRat (111541) 125000)), ((mkRat (7401) 15625), (mkRat (84623) 125000)), ((mkRat (106769) 250000), (mkRat (84623) 125000)), ((mkRat (152461) 200000), (mkRat (111541) 125000))]
theorem mmpm_node_rppmppStage0Cut15_checked : fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0CutBox14 mmpm_node_rppmppStage0CutData15 = some mmpm_node_rppmppStage0CutBox15 := by
  decide +kernel

theorem mmpm_node_rppmppStage0Cuts_checked :
    fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0.coordinate.updates = some mmpm_node_rppmppStage0.coordinate.final := by
  let chunks := mmpm_node_rppmppStage0CutData1 ++ (mmpm_node_rppmppStage0CutData2 ++ (mmpm_node_rppmppStage0CutData3 ++ (mmpm_node_rppmppStage0CutData4 ++ (mmpm_node_rppmppStage0CutData5 ++ (mmpm_node_rppmppStage0CutData6 ++ (mmpm_node_rppmppStage0CutData7 ++ (mmpm_node_rppmppStage0CutData8 ++ (mmpm_node_rppmppStage0CutData9 ++ (mmpm_node_rppmppStage0CutData10 ++ (mmpm_node_rppmppStage0CutData11 ++ (mmpm_node_rppmppStage0CutData12 ++ (mmpm_node_rppmppStage0CutData13 ++ (mmpm_node_rppmppStage0CutData14 ++ (mmpm_node_rppmppStage0CutData15))))))))))))))
  have hUpdates : chunks = mmpm_node_rppmppStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rppmppStage0CutBox15 = mmpm_node_rppmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0Input updates = some mmpm_node_rppmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rppmppStage0Cut1_checked (fastRefineBox_compose mmpm_node_rppmppStage0Cut2_checked (fastRefineBox_compose mmpm_node_rppmppStage0Cut3_checked (fastRefineBox_compose mmpm_node_rppmppStage0Cut4_checked (fastRefineBox_compose mmpm_node_rppmppStage0Cut5_checked (fastRefineBox_compose mmpm_node_rppmppStage0Cut6_checked (fastRefineBox_compose mmpm_node_rppmppStage0Cut7_checked (fastRefineBox_compose mmpm_node_rppmppStage0Cut8_checked (fastRefineBox_compose mmpm_node_rppmppStage0Cut9_checked (fastRefineBox_compose mmpm_node_rppmppStage0Cut10_checked (fastRefineBox_compose mmpm_node_rppmppStage0Cut11_checked (fastRefineBox_compose mmpm_node_rppmppStage0Cut12_checked (fastRefineBox_compose mmpm_node_rppmppStage0Cut13_checked (fastRefineBox_compose mmpm_node_rppmppStage0Cut14_checked (mmpm_node_rppmppStage0Cut15_checked))))))))))))))))

theorem mmpm_node_rppmppStage0Coordinate_checked :
    mmpm_node_rppmppStage0.coordinate.check .mmpm mmpm_node_rppmppStage0Input mmpm_node_rppmppStage0Facts4 mmpm_node_rppmppStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rppmppStage0Factors_checked mmpm_node_rppmppStage0Cuts_checked

theorem mmpm_node_rppmppStage0_checked : mmpm_node_rppmppStage0.check .mmpm mmpm_node_rppmppStage0Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rppmppStage0Signs_checked mmpm_node_rppmppStage0Area_checked (mmpm_node_rppmppStage0Records_eq ▸ mmpm_node_rppmppStage0Coordinate_checked)

def mmpm_node_rppmppEndInput : Box := [((mkRat (93541) 200000), (mkRat (68099) 100000)), ((mkRat (93541) 200000), (mkRat (68099) 100000)), ((mkRat (68133) 500000), (mkRat (6141) 31250)), ((mkRat (68133) 500000), (mkRat (6141) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (210149) 500000), (mkRat (95703) 125000)), ((mkRat (306947) 1000000), (mkRat (105817) 200000)), ((mkRat (469877) 500000), 1), ((mkRat (469877) 500000), 1), ((mkRat (658281) 1000000), (mkRat (111541) 125000)), ((mkRat (7401) 15625), (mkRat (84623) 125000)), ((mkRat (106769) 250000), (mkRat (84623) 125000)), ((mkRat (152461) 200000), (mkRat (111541) 125000))]

def mmpm_node_rppmppEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rppmppEndSignData1 : List SignStep := (mmpm_node_rppmppEnd.signs.drop 0).take 8
def mmpm_node_rppmppEndFacts1 : List SFact := mmpm_node_rppmppEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmppEndFacts0
theorem mmpm_node_rppmppEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rppmppEndInput mmpm_node_rppmppEndFacts0 mmpm_node_rppmppEndSignData1 = some mmpm_node_rppmppEndFacts1 := by
  decide +kernel

def mmpm_node_rppmppEndSignData2 : List SignStep := (mmpm_node_rppmppEnd.signs.drop 8).take 8
def mmpm_node_rppmppEndFacts2 : List SFact := mmpm_node_rppmppEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmppEndFacts1
theorem mmpm_node_rppmppEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rppmppEndInput mmpm_node_rppmppEndFacts1 mmpm_node_rppmppEndSignData2 = some mmpm_node_rppmppEndFacts2 := by
  decide +kernel

def mmpm_node_rppmppEndSignData3 : List SignStep := (mmpm_node_rppmppEnd.signs.drop 16).take 8
def mmpm_node_rppmppEndFacts3 : List SFact := mmpm_node_rppmppEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmppEndFacts2
theorem mmpm_node_rppmppEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rppmppEndInput mmpm_node_rppmppEndFacts2 mmpm_node_rppmppEndSignData3 = some mmpm_node_rppmppEndFacts3 := by
  decide +kernel

def mmpm_node_rppmppEndSignData4 : List SignStep := (mmpm_node_rppmppEnd.signs.drop 24).take 5
def mmpm_node_rppmppEndFacts4 : List SFact := mmpm_node_rppmppEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmppEndFacts3
theorem mmpm_node_rppmppEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rppmppEndInput mmpm_node_rppmppEndFacts3 mmpm_node_rppmppEndSignData4 = some mmpm_node_rppmppEndFacts4 := by
  decide +kernel

theorem mmpm_node_rppmppEndSigns_checked :
    replaySigns .mmpm mmpm_node_rppmppEndInput mmpm_node_rppmppEndFacts0 mmpm_node_rppmppEnd.signs = some mmpm_node_rppmppEndFacts4 := by
  let chunks := mmpm_node_rppmppEndSignData1 ++ (mmpm_node_rppmppEndSignData2 ++ (mmpm_node_rppmppEndSignData3 ++ (mmpm_node_rppmppEndSignData4)))
  have hSteps : chunks = mmpm_node_rppmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmppEndInput mmpm_node_rppmppEndFacts0 steps = some mmpm_node_rppmppEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rppmppEndSigns1_checked (replaySigns_compose mmpm_node_rppmppEndSigns2_checked (replaySigns_compose mmpm_node_rppmppEndSigns3_checked (mmpm_node_rppmppEndSigns4_checked))))

theorem mmpm_node_rppmppEndSeeds0_checked :
    (listSlice mmpm_node_rppmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmppEndInput mmpm_node_rppmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmppEndSeeds1_checked :
    (listSlice mmpm_node_rppmppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmppEndInput mmpm_node_rppmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmppEndSeeds2_checked :
    (listSlice mmpm_node_rppmppEnd.area.seeds (16,6)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmppEndInput mmpm_node_rppmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmppEndSeeds_checked : mmpm_node_rppmppEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmppEndInput mmpm_node_rppmppEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmppEndSeeds0_checked, mmpm_node_rppmppEndSeeds1_checked, mmpm_node_rppmppEndSeeds2_checked]

def mmpm_node_rppmppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (93541) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (43952764457) 100000000000))⟩,
    ⟨34, true, ((mkRat (938850619) 976562500))⟩,
    ⟨36, true, ((mkRat (2445198383) 15625000000))⟩,
    ⟨37, true, ((mkRat (371621) 500000))⟩,
    ⟨47, true, ((mkRat (371621) 500000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (178513534603) 250000000000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (245357894311) 250000000000))⟩,
    ⟨37, false, ((mkRat (217985870359) 250000000000))⟩,
    ⟨47, false, ((mkRat (217985870359) 250000000000))⟩,
    ⟨137, false, ((mkRat (431867) 500000))⟩,
    ⟨138, false, ((mkRat (63128912499) 125000000000))⟩,
    ⟨368, false, ((mkRat (73769435351) 250000000000))⟩,
    ⟨467, false, ((mkRat (299306719951) 500000000000))⟩,
    ⟨67, false, ((mkRat (436451) 1000000))⟩,
    ⟨36, true, ((mkRat (115551) 500000))⟩,
    ⟨368, true, ((mkRat (108693) 1000000))⟩,
    ⟨67, true, ((mkRat (160769) 1000000))⟩,
    ⟨78, true, ((mkRat (119) 625))⟩,
    ⟨67, true, ((mkRat (126339) 500000))⟩,
    ⟨47, true, ((mkRat (783439) 1000000))⟩,
    ⟨37, true, ((mkRat (783439) 1000000))⟩,
    ⟨367, false, ((mkRat (97041) 250000))⟩,
    ⟨367, true, ((mkRat (294693) 1000000))⟩,
    ⟨46, true, ((mkRat (3039) 6250))⟩,
    ⟨136, false, ((mkRat (81723) 500000))⟩,
    ⟨167, true, ((mkRat (355471) 1000000))⟩,
    ⟨36, true, ((mkRat (30491) 125000))⟩,
    ⟨67, false, ((mkRat (165303) 500000))⟩,
    ⟨167, false, ((mkRat (476041) 1000000))⟩,
    ⟨48, true, ((mkRat (6833) 10000))⟩,
    ⟨138, false, ((mkRat (489011) 1000000))⟩,
    ⟨168, false, ((mkRat (225651) 1000000))⟩,
    ⟨37, true, ((mkRat (791299) 1000000))⟩,
    ⟨367, false, ((mkRat (187669) 500000))⟩,
    ⟨38, true, ((mkRat (445621) 1000000))⟩,
    ⟨137, true, ((mkRat (185791) 250000))⟩,
    ⟨368, false, ((mkRat (94669) 500000))⟩,
    ⟨17, true, ((mkRat (448333) 1000000))⟩,
    ⟨18, true, ((mkRat (22991) 62500))⟩,
    ⟨36, true, ((mkRat (122387) 500000))⟩,
    ⟨368, true, ((mkRat (18969) 125000))⟩,
    ⟨67, true, ((mkRat (132489) 500000))⟩,
    ⟨167, true, ((mkRat (377367) 1000000))⟩,
    ⟨178, true, ((mkRat (277641) 1000000))⟩,
    ⟨78, true, ((mkRat (53207) 200000))⟩,
    ⟨67, true, ((mkRat (280877) 1000000))⟩,
    ⟨367, true, ((mkRat (42219) 125000))⟩,
    ⟨136, false, ((mkRat (34881) 500000))⟩]
theorem mmpm_node_rppmppEndRecords_eq : mmpm_node_rppmppEndRecords = mmpm_node_rppmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmppEndArea0_checked :
    mmpm_node_rppmppEnd.area.checkSlice .mmpm mmpm_node_rppmppEndInput mmpm_node_rppmppEndFacts4 mmpm_node_rppmppEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppEndArea1_checked :
    mmpm_node_rppmppEnd.area.checkSlice .mmpm mmpm_node_rppmppEndInput mmpm_node_rppmppEndFacts4 mmpm_node_rppmppEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmppEndArea2_checked :
    mmpm_node_rppmppEnd.area.checkSlice .mmpm mmpm_node_rppmppEndInput mmpm_node_rppmppEndFacts4 mmpm_node_rppmppEndRecords (24,11) = true := by
  decide +kernel

theorem mmpm_node_rppmppEndArea_checked :
    mmpm_node_rppmppEnd.area.check .mmpm mmpm_node_rppmppEndInput mmpm_node_rppmppEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmppEndRecords [(0, 12), (12, 12), (24, 11)] mmpm_node_rppmppEndRecords_eq (by decide +kernel) mmpm_node_rppmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmppEndArea0_checked, mmpm_node_rppmppEndArea1_checked, mmpm_node_rppmppEndArea2_checked]

theorem mmpm_node_rppmppEnd_checked : mmpm_node_rppmppEnd.check .mmpm mmpm_node_rppmppEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rppmppEndSigns_checked mmpm_node_rppmppEndArea_checked
  rw [← mmpm_node_rppmppEndRecords_eq]
  decide +kernel

def mmpm_node_rppmpp : Branch :=
  .refine mmpm_node_rppmppStage0 (.area mmpm_node_rppmppEnd)

theorem mmpm_node_rppmpp_checked : mmpm_node_rppmpp.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))] (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  change mmpm_node_rppmppStage0.check .mmpm mmpm_node_rppmppStage0Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) && (mmpm_node_rppmppEnd.check .mmpm mmpm_node_rppmppEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))) = true
  rw [mmpm_node_rppmppStage0_checked, mmpm_node_rppmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
