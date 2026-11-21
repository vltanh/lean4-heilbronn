module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmmmpp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmmmppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (14444840427) 200000000000)),
    .box (0, 3, 8) true ((mkRat (-17946692657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2919381043) 6250000000)),
    .box (0, 4, 6) false ((mkRat (-12153139017) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-93104330639) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-9659480479) 50000000000)),
    .box (0, 8, 9) true ((mkRat (41122437247) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-80044105419) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-9266006637) 100000000000)),
    .box (1, 3, 9) true ((mkRat (1334090339) 62500000000)),
    .box (1, 6, 7) true ((mkRat (1540836123) 100000000000)),
    .box (1, 7, 8) false ((mkRat (-16299801069) 1000000000000)),
    .box (2, 4, 8) false ((mkRat (1995394169) 62500000000)),
    .box (2, 4, 9) false ((mkRat (580818103) 6250000000)),
    .box (2, 7, 9) true ((mkRat (-936967297) 100000000000)),
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨2, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨2, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (98612401) 97656250))⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true),
    .mesh (1, 2, 7, 8, 6, 9) false],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (40742689) 244140625))),
    (.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (5577356889) 15625000000))),
    (.floor (0, 1, 8) false, ((mkRat (3960900437) 15625000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (40383) 62500))),
    (.floor (0, 4, 8) false, ((mkRat (93104330639) 200000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 8, 9], ((mkRat (823) 1000))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (916791) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (916791) 1000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (624271412421) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (308992382459) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (420609314271) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (993076262319) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 7, 8) false .box, ((mkRat (303913683877) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449281) 500000))),
    (.cap (2, 7, 9) true .box, ((mkRat (149080193819) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (272358185729) 500000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (276954330359) 500000000000)))], #[⟨.relation (.fan (1, 2, 7) 6), [59, 18, 25], ⟨areaIndex (2, 6, 7), false, ((mkRat (621077) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 8), [59, 36, 26], ⟨areaIndex (1, 2, 8), false, ((mkRat (621077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 7, 50, 58, 55], ⟨areaIndex (0, 2, 4), true, ((mkRat (513317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [7, 13, 8, 12, 56], ⟨areaIndex (0, 4, 6), true, ((mkRat (42549) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [9, 13, 8, 14, 56], ⟨areaIndex (0, 6, 7), true, ((mkRat (59217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [16, 23, 17, 22, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (221103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 7⟩), [34, 0, 18, 6, 59], ⟨areaIndex (0, 2, 6), true, ((mkRat (27969) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 9⟩), [30, 20, 37, 16, 59], ⟨areaIndex (2, 3, 9), true, ((mkRat (104511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [39, 10, 42, 7, 57], ⟨areaIndex (3, 4, 8), true, ((mkRat (33917) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [30, 72, 38, 16, 60], ⟨areaIndex (2, 3, 4), true, ((mkRat (7449) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [76, 12, 75, 69, 54], ⟨areaIndex (2, 4, 8), true, ((mkRat (182483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [76, 23, 38, 17, 62], ⟨areaIndex (1, 3, 4), true, ((mkRat (48031) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [77, 23, 43, 17, 62], ⟨areaIndex (1, 4, 8), true, ((mkRat (21103) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [38, 45, 75, 44, 66], ⟨areaIndex (3, 4, 9), true, ((mkRat (139299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 6, 8⟩), [36, 71, 6, 46, 67], ⟨areaIndex (0, 7, 8), true, ((mkRat (121653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [38, 27, 41, 23, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (3147) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [30, 43, 36, 38, 62], ⟨areaIndex (3, 7, 8), true, ((mkRat (3147) 31250))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [76, 71, 32, 9, 29, 11, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (10421) 62500))⟩⟩,
    ⟨.relation (.six 0 7 2 3 8 9), [31, 15, 42, 6, 74, 81, 55], ⟨areaIndex (2, 8, 9), true, ((mkRat (94259) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 6), [17, 13, 32, 4, 18, 12, 53], ⟨areaIndex (1, 4, 6), true, ((mkRat (74339) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [46, 0, 81, 18, 13, 19, 68], ⟨areaIndex (0, 6, 7), true, ((mkRat (166441) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 9), [82, 21, 41, 86, 80, 25, 64], ⟨areaIndex (1, 6, 9), true, ((mkRat (111109) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 4 8), [76, 26, 75, 19, 31, 23, 60], ⟨areaIndex (2, 4, 8), true, ((mkRat (207897) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [89, 27, 45, 19, 85, 23, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (172153) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [75, 27, 45, 22, 42, 23, 61], ⟨areaIndex (3, 4, 9), true, ((mkRat (141171) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 3 4 8 9), [45, 30, 42, 33, 91, 36, 63], ⟨areaIndex (3, 4, 8), true, ((mkRat (72377) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [3, 91, 27, 7, 15, 78, 64], ⟨areaIndex (0, 1, 9), true, ((mkRat (39857) 200000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [34, 92, 46, 76, 36, 84, 64], ⟨areaIndex (2, 6, 8), true, ((mkRat (2417) 25000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [17, 41, 23, 74, 19, 91, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (28343) 125000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 3 7), [16, 43, 30, 79, 19, 92, 60], ⟨areaIndex (2, 4, 8), true, ((mkRat (23013) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 7), [1, 46, 22, 13, 3, 40, 55], ⟨areaIndex (1, 6, 8), true, ((mkRat (14893) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [7, 46, 38, 13, 11, 40, 55], ⟨areaIndex (4, 6, 8), true, ((mkRat (233509) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 47, 11, 42, 9, 45, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (65893) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 7), [16, 47, 30, 28, 19, 42, 60], ⟨areaIndex (2, 8, 9), true, ((mkRat (773) 6250))⟩⟩,
    ⟨.relation (.six 8 9 1 2 4 7), [17, 47, 23, 100, 19, 45, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (15857) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [27, 93, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (77057) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [50, 6, 55], ⟨areaIndex (2, 3, 7), false, ((mkRat (213039) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [38, 7, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [38, 7, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [32, 18, 86], ⟨areaIndex (1, 2, 4), true, ((mkRat (167339) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [94, 18, 97], ⟨areaIndex (1, 2, 8), true, ((mkRat (33861) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [35, 18, 88], ⟨areaIndex (1, 2, 9), true, ((mkRat (297109) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [27, 101, 47], ⟨areaIndex (1, 7, 8), true, ((mkRat (39107) 125000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [36, 94, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (7067) 25000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [36, 100, 47], ⟨areaIndex (2, 7, 9), true, ((mkRat (3871) 12500))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [83, 40, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (17919) 62500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [83, 42, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (17919) 62500))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [82, 45, 47], ⟨areaIndex (4, 7, 8), true, ((mkRat (17919) 62500))⟩⟩,
    ⟨.relation (.contact 0), [69], ⟨areaIndex (0, 1, 3), true, ((mkRat (513317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [51, 32, 70, 73, 10, 31, 92], ⟨areaIndex (3, 6, 8), true, ((mkRat (118183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 7, true⟩, [53, 94, 13, 73, 102, 19, 109], ⟨areaIndex (1, 6, 7), true, ((mkRat (40007) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [53, 94, 13, 73, 93, 108, 101], ⟨areaIndex (1, 6, 9), true, ((mkRat (40859) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 7, 9, false⟩, [53, 94, 13, 73, 15, 111, 47], ⟨areaIndex (6, 7, 9), true, ((mkRat (125279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [55, 112, 87, 8, 7, 104], ⟨areaIndex (0, 4, 6), true, ((mkRat (123869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [56, 116, 13, 8, 104, 38, 114], ⟨areaIndex (4, 6, 7), true, ((mkRat (432927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 1, 7, false⟩, [59, 110, 117, 18, 59], ⟨areaIndex (1, 6, 7), false, ((mkRat (617397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 2, 7, true⟩, [59, 110, 117, 18, 59], ⟨areaIndex (2, 6, 7), false, ((mkRat (500007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 8, 0, 4, false⟩, [59, 36, 109, 107, 2, 51, 58], ⟨areaIndex (0, 4, 8), false, ((mkRat (102547) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 8, 2, 6, false⟩, [59, 36, 109, 107, 18, 123], ⟨areaIndex (2, 6, 8), false, ((mkRat (286953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 2, 4, false⟩, [59, 111, 27, 108, 106, 62], ⟨areaIndex (2, 4, 9), false, ((mkRat (429841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [60, 113, 27, 95, 48, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (102567) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [60, 113, 27, 95, 23, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (101501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [122, 119, 27, 118, 16, 29, 30], ⟨areaIndex (2, 3, 9), true, ((mkRat (65371) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 3, 7, false⟩, [62, 114, 36, 96, 30, 38], ⟨areaIndex (3, 7, 8), true, ((mkRat (101501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, false⟩, [62, 128, 111, 90, 51, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (59979) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 6), 8, 1, 4, true⟩, [123, 46, 36, 94, 106, 86, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (148307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [64, 128, 113, 91, 16, 106, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (78777) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [64, 128, 113, 91, 29, 32, 110], ⟨areaIndex (2, 6, 9), true, ((mkRat (31541) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [65, 47, 42, 130, 16, 19, 133], ⟨areaIndex (1, 2, 8), true, ((mkRat (78657) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [65, 47, 42, 130, 29, 110, 134], ⟨areaIndex (2, 6, 8), true, ((mkRat (131563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [66, 47, 45, 128, 106, 19, 135], ⟨areaIndex (1, 2, 9), true, ((mkRat (85481) 200000))⟩⟩,
    ⟨.relation (.mesh (1, 2, 7, 8, 6, 9) false 3), [], ⟨areaIndex (6, 8, 9), false, ((mkRat (93) 625))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 8, 9, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 8) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (37926928039) 40000000000))⟩, ⟨.seed (.cap (0, 3, 9) true .box), ((mkRat (420609314271) 500000000000))⟩, ⟨.seed (.floor (0, 4, 9) false), ((mkRat (9659480479) 50000000000))⟩, ⟨.seed (.cap (3, 4, 9) false .box), ((mkRat (21081612363) 50000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 9), areaIndex (0, 3, 9), (mkRat (1397450572433) 1000000000000)⟩, [7, 131], ⟨areaIndex (0, 3, 9), true, ((mkRat (270607) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 8), [59, 36, 135], ⟨areaIndex (1, 7, 8), false, ((mkRat (63349) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [111, 137, 27], ⟨areaIndex (1, 2, 7), true, ((mkRat (166017) 200000))⟩⟩,
    ⟨.relation (.fan (2, 6, 7) 8), [36, 136, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (317563) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [130, 42, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (287501) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [128, 45, 47], ⟨areaIndex (4, 7, 8), true, ((mkRat (287501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [69, 115, 50, 49, 54], ⟨areaIndex (0, 1, 2), true, ((mkRat (11111) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [105, 2, 104, 115, 54], ⟨areaIndex (0, 1, 7), true, ((mkRat (111927) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [16, 23, 106, 22, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (260013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 7⟩), [142, 145, 18, 6, 59], ⟨areaIndex (0, 2, 6), true, ((mkRat (34013) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 6, 7⟩), [30, 18, 142, 16, 59], ⟨areaIndex (2, 3, 6), true, ((mkRat (97927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [30, 147, 38, 16, 60], ⟨areaIndex (2, 3, 4), true, ((mkRat (48479) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [150, 23, 38, 106, 62], ⟨areaIndex (1, 3, 4), true, ((mkRat (141787) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [38, 27, 143, 23, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (6349) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [30, 144, 36, 38, 62], ⟨areaIndex (3, 7, 8), true, ((mkRat (6349) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 6, 7, 9⟩), [99, 46, 13, 47, 138], ⟨areaIndex (0, 7, 8), true, ((mkRat (222857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 9⟩), [42, 98, 116, 45, 138], ⟨areaIndex (3, 4, 8), true, ((mkRat (219807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [111, 45, 100, 152, 126], ⟨areaIndex (7, 8, 9), true, ((mkRat (96231) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 7), [18, 105, 142, 115, 122, 50, 59], ⟨areaIndex (0, 3, 6), true, ((mkRat (102829) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [106, 87, 32, 146, 18, 104, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (180309) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [150, 87, 32, 105, 149, 104, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (196201) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 8), [150, 154, 155, 6, 31, 104, 55], ⟨areaIndex (2, 4, 8), true, ((mkRat (30123) 100000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [160, 27, 45, 141, 100, 23, 140], ⟨areaIndex (2, 4, 9), true, ((mkRat (2303) 10000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [155, 27, 45, 22, 42, 23, 140], ⟨areaIndex (3, 4, 9), true, ((mkRat (46189) 250000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [142, 155, 46, 150, 36, 159, 64], ⟨areaIndex (2, 6, 8), true, ((mkRat (13697) 100000))⟩⟩,
    ⟨.relation (.six 3 8 1 2 4 7), [106, 153, 23, 31, 141, 155, 62], ⟨areaIndex (1, 3, 8), true, ((mkRat (250517) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 2 4 6 7), [32, 153, 121, 31, 142, 155, 62], ⟨areaIndex (3, 6, 8), true, ((mkRat (133003) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [106, 143, 23, 129, 141, 162, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (29129) 100000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 3 7), [16, 144, 30, 132, 141, 155, 60], ⟨areaIndex (2, 4, 8), true, ((mkRat (307673) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 7), [115, 46, 22, 13, 146, 165, 55], ⟨areaIndex (1, 6, 8), true, ((mkRat (94269) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [7, 46, 38, 13, 104, 165, 55], ⟨areaIndex (4, 6, 8), true, ((mkRat (274227) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 156, 104, 42, 105, 45, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (3517) 12500))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 7), [16, 156, 30, 101, 141, 42, 60], ⟨areaIndex (2, 8, 9), true, ((mkRat (128921) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 4 7), [106, 156, 23, 171, 141, 45, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (67549) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [151, 54, 49], ⟨areaIndex (0, 1, 3), false, ((mkRat (914849) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 7)), [62, 6, 104], ⟨areaIndex (0, 2, 4), true, ((mkRat (263123) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [163, 148, 13], ⟨areaIndex (0, 2, 8), true, ((mkRat (183011) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 8)), [36, 52, 154], ⟨areaIndex (0, 2, 8), false, ((mkRat (300467) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [155, 7, 124], ⟨areaIndex (0, 3, 8), true, ((mkRat (86901) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [162, 7, 127], ⟨areaIndex (0, 4, 9), true, ((mkRat (312393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [170, 13, 138], ⟨areaIndex (0, 6, 9), true, ((mkRat (5639) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [149, 18, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (283927) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [32, 18, 158], ⟨areaIndex (1, 2, 4), true, ((mkRat (366309) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [163, 18, 168], ⟨areaIndex (1, 2, 8), true, ((mkRat (104627) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [27, 172, 156], ⟨areaIndex (1, 7, 8), true, ((mkRat (324329) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [36, 163, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (32297) 100000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [36, 171, 156], ⟨areaIndex (2, 7, 9), true, ((mkRat (39769) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [153, 42, 156], ⟨areaIndex (3, 7, 9), true, ((mkRat (58163) 200000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [45, 169, 138], ⟨areaIndex (4, 6, 9), true, ((mkRat (218427) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [152, 45, 156], ⟨areaIndex (4, 7, 8), true, ((mkRat (58163) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 8, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [150, 126], ⟨areaIndex (2, 3, 9), true, ((mkRat (70273) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 9, 4, 6, 2) true)) ⟨areaIndex (2, 8, 9), areaIndex (2, 6, 8), areaIndex (6, 8, 9), (mkRat (1023) 1000)⟩, [138, 125], ⟨areaIndex (2, 8, 9), false, ((mkRat (206811) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [174], ⟨areaIndex (0, 1, 3), true, ((mkRat (263123) 500000))⟩⟩,
    ⟨.relation (.contact 0), [173], ⟨areaIndex (0, 2, 4), false, ((mkRat (914849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [192, 32, 120, 148, 177, 31, 155], ⟨areaIndex (3, 6, 8), true, ((mkRat (6887) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [192, 32, 120, 148, 139, 189, 162], ⟨areaIndex (3, 6, 9), true, ((mkRat (187851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 0, 3, true⟩, [52, 36, 154, 175, 5, 55], ⟨areaIndex (0, 3, 8), false, ((mkRat (574771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 7, true⟩, [176, 163, 13, 148, 146, 141, 183], ⟨areaIndex (1, 6, 7), true, ((mkRat (1346) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 7, 9, false⟩, [176, 163, 13, 148, 15, 185, 156], ⟨areaIndex (6, 7, 9), true, ((mkRat (5143) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [195, 193, 13, 157, 104, 38, 188], ⟨areaIndex (4, 6, 7), true, ((mkRat (461493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [127, 194, 179, 157, 7, 178], ⟨areaIndex (0, 4, 6), true, ((mkRat (59959) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 0, 2, false⟩, [59, 184, 196, 18, 145, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (68631) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 1, 7, false⟩, [59, 184, 196, 18, 59], ⟨areaIndex (1, 6, 7), false, ((mkRat (577107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 2, 3, false⟩, [59, 184, 196, 18, 180, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (12631) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 2, 7, true⟩, [59, 184, 196, 18, 59], ⟨areaIndex (2, 6, 7), false, ((mkRat (469357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 8, 1, 2, true⟩, [59, 36, 183, 182, 59], ⟨areaIndex (1, 2, 8), false, ((mkRat (143937) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [59, 185, 27, 137, 59], ⟨areaIndex (1, 2, 9), false, ((mkRat (23277) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 2, 4, false⟩, [59, 185, 27, 137, 181, 62], ⟨areaIndex (2, 4, 9), false, ((mkRat (409187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [59, 185, 27, 137, 60, 103], ⟨areaIndex (3, 7, 9), false, ((mkRat (116897) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [60, 186, 27, 166, 23, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (101927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 3, 7, false⟩, [62, 188, 36, 167, 30, 38], ⟨areaIndex (3, 7, 8), true, ((mkRat (101927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 6), 8, 1, 4, true⟩, [203, 46, 36, 163, 181, 158, 23], ⟨areaIndex (1, 4, 8), true, ((mkRat (82227) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 2, false⟩, [64, 188, 209, 155, 180, 181, 141], ⟨areaIndex (1, 2, 8), true, ((mkRat (44301) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 6, false⟩, [64, 188, 209, 155, 21, 158, 196], ⟨areaIndex (1, 6, 8), true, ((mkRat (195961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 6, true⟩, [64, 188, 209, 155, 202, 32, 184], ⟨areaIndex (2, 6, 8), true, ((mkRat (19813) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 4, 7, false⟩, [64, 188, 209, 155, 64], ⟨areaIndex (4, 7, 8), false, ((mkRat (6071) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 4, true⟩, [207, 156, 42, 209, 150, 33, 161], ⟨areaIndex (2, 4, 8), true, ((mkRat (65003) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [214, 156, 45, 208, 181, 141, 211], ⟨areaIndex (1, 2, 9), true, ((mkRat (471211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [214, 156, 45, 208, 151, 22, 164], ⟨areaIndex (1, 3, 9), true, ((mkRat (170993) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [214, 156, 45, 208, 158, 196, 212], ⟨areaIndex (1, 6, 9), true, ((mkRat (231543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 6, true⟩, [214, 156, 45, 208, 32, 184, 213], ⟨areaIndex (2, 6, 9), true, ((mkRat (75391) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [32, 200, 199], ⟨areaIndex (0, 2, 4), true, ((mkRat (530057) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [202, 18, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (35881) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [185, 216, 27], ⟨areaIndex (1, 2, 7), true, ((mkRat (882363) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [219, 18, 218], ⟨areaIndex (1, 2, 9), true, ((mkRat (19013) 40000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [186, 217, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (725801) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 8), [215, 36, 188], ⟨areaIndex (2, 4, 7), true, ((mkRat (70883) 100000))⟩⟩,
    ⟨.relation (.fan (2, 6, 7) 8), [36, 213, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (43063) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [209, 193, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (332667) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [209, 42, 156], ⟨areaIndex (3, 7, 9), true, ((mkRat (145579) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [208, 45, 156], ⟨areaIndex (4, 7, 8), true, ((mkRat (145579) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [220, 191, 50, 49, 54], ⟨areaIndex (0, 1, 2), true, ((mkRat (118913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [105, 2, 104, 191, 54], ⟨areaIndex (0, 1, 7), true, ((mkRat (228627) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [221, 23, 181, 224, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (147301) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 7⟩), [226, 230, 18, 6, 59], ⟨areaIndex (0, 2, 6), true, ((mkRat (29499) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 8, 9⟩), [31, 223, 171, 221, 204], ⟨areaIndex (2, 3, 9), true, ((mkRat (70527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [30, 232, 38, 221, 60], ⟨areaIndex (2, 3, 4), true, ((mkRat (252191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [235, 23, 38, 181, 62], ⟨areaIndex (1, 3, 4), true, ((mkRat (154509) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 7, 8, 9⟩), [13, 197, 179, 46, 138], ⟨areaIndex (0, 6, 7), true, ((mkRat (110667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [226, 21, 227, 18, 201], ⟨areaIndex (2, 3, 6), true, ((mkRat (873) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [38, 27, 228, 23, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (50981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [30, 229, 36, 38, 62], ⟨areaIndex (3, 7, 8), true, ((mkRat (50981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 6, 7, 9⟩), [170, 46, 13, 156, 138], ⟨areaIndex (0, 7, 8), true, ((mkRat (117997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 9⟩), [42, 169, 193, 45, 138], ⟨areaIndex (3, 4, 8), true, ((mkRat (257479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [171, 24, 45, 223, 206], ⟨areaIndex (1, 8, 9), true, ((mkRat (34333) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [185, 45, 171, 239, 206], ⟨areaIndex (7, 8, 9), true, ((mkRat (52217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 6, 8⟩), [42, 187, 194, 45, 138], ⟨areaIndex (3, 4, 9), true, ((mkRat (253923) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [181, 237, 32, 231, 18, 104, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (208953) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [235, 237, 32, 105, 238, 104, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (44401) 200000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 7), [38, 18, 225, 21, 30, 246, 201], ⟨areaIndex (2, 3, 4), true, ((mkRat (32467) 125000))⟩⟩,
    ⟨.relation (.six 2 6 3 4 7 9), [239, 238, 228, 32, 245, 226, 64], ⟨areaIndex (2, 6, 9), true, ((mkRat (155659) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [231, 245, 27, 7, 15, 236, 64], ⟨areaIndex (0, 1, 9), true, ((mkRat (9019) 31250))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [226, 242, 46, 248, 36, 247, 64], ⟨areaIndex (2, 6, 8), true, ((mkRat (41337) 250000))⟩⟩,
    ⟨.relation (.six 3 8 2 4 6 7), [32, 240, 198, 31, 226, 242, 62], ⟨areaIndex (3, 6, 8), true, ((mkRat (19629) 125000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [181, 228, 23, 234, 222, 245, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (191319) 500000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 3 7), [221, 229, 30, 210, 222, 242, 60], ⟨areaIndex (2, 4, 8), true, ((mkRat (362869) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [221, 239, 30, 24, 222, 245, 60], ⟨areaIndex (2, 4, 9), true, ((mkRat (145771) 500000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [30, 45, 36, 245, 31, 239, 206], ⟨areaIndex (3, 7, 8), true, ((mkRat (51011) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 7), [191, 46, 224, 13, 231, 252, 55], ⟨areaIndex (1, 6, 8), true, ((mkRat (206551) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 7), [55, 190, 5, 244, 6, 42, 170], ⟨areaIndex (2, 3, 7), false, ((mkRat (405979) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 7), [221, 244, 30, 243, 222, 42, 60], ⟨areaIndex (2, 8, 9), true, ((mkRat (69449) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 4 7), [181, 244, 23, 259, 222, 45, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (9267) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [27, 250, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (29663) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 8)), [36, 52, 241], ⟨areaIndex (0, 2, 8), false, ((mkRat (587797) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [238, 18, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (2361) 8000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [32, 18, 246], ⟨areaIndex (1, 2, 4), true, ((mkRat (394953) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 9)), [255, 264, 205], ⟨areaIndex (1, 4, 9), true, ((mkRat (10457) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [226, 59, 18], ⟨areaIndex (1, 6, 7), false, ((mkRat (555573) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [251, 18, 257], ⟨areaIndex (1, 2, 8), true, ((mkRat (464899) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [249, 18, 218], ⟨areaIndex (1, 2, 9), true, ((mkRat (240101) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [185, 268, 27], ⟨areaIndex (1, 2, 7), true, ((mkRat (445677) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [228, 253, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (191699) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [198, 246, 266], ⟨areaIndex (1, 4, 7), true, ((mkRat (114873) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [27, 260, 244], ⟨areaIndex (1, 7, 8), true, ((mkRat (172853) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 8)), [254, 36, 229], ⟨areaIndex (2, 4, 7), true, ((mkRat (747027) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 8)), [62, 254, 36], ⟨areaIndex (4, 7, 8), false, ((mkRat (442693) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [36, 251, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (87837) 250000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [36, 259, 244], ⟨areaIndex (2, 7, 9), true, ((mkRat (84083) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [256, 42, 244], ⟨areaIndex (3, 7, 9), true, ((mkRat (4679) 15625))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [239, 45, 244], ⟨areaIndex (4, 7, 8), true, ((mkRat (74849) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 7, true⟩, [262, 251, 13, 233, 261, 269, 272], ⟨areaIndex (1, 6, 7), true, ((mkRat (468297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [262, 251, 13, 233, 250, 268, 260], ⟨areaIndex (1, 6, 9), true, ((mkRat (48053) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 4, 7, true⟩, [262, 251, 13, 233, 104, 273, 278], ⟨areaIndex (4, 6, 7), true, ((mkRat (19663) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 7, 9, false⟩, [262, 251, 13, 233, 15, 276, 244], ⟨areaIndex (6, 7, 9), true, ((mkRat (4199) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 1, 7, false⟩, [59, 275, 279, 18, 59], ⟨areaIndex (1, 6, 7), false, ((mkRat (548729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 2, 3, false⟩, [59, 275, 279, 18, 263, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (113123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 8, 1, 2, true⟩, [59, 36, 272, 267, 59], ⟨areaIndex (1, 2, 8), false, ((mkRat (554371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 8, 1, 3, true⟩, [59, 36, 272, 267, 263, 60], ⟨areaIndex (1, 3, 8), false, ((mkRat (49859) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 8, 2, 4, false⟩, [59, 36, 272, 267, 264, 62], ⟨areaIndex (2, 4, 8), false, ((mkRat (464623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 8, 3, 7, false⟩, [59, 36, 272, 267, 270, 30], ⟨areaIndex (3, 7, 8), true, ((mkRat (13023) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 3, true⟩, [59, 276, 27, 268, 263, 60], ⟨areaIndex (1, 3, 9), false, ((mkRat (482453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 2, 4, false⟩, [59, 276, 27, 268, 264, 62], ⟨areaIndex (2, 4, 9), false, ((mkRat (37633) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [59, 276, 27, 268, 60, 258], ⟨areaIndex (3, 7, 9), false, ((mkRat (417933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 7, true⟩, [283, 282, 27, 280, 271, 281], ⟨areaIndex (4, 7, 9), true, ((mkRat (55721) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 2, false⟩, [64, 278, 288, 242, 263, 264, 269], ⟨areaIndex (1, 2, 8), true, ((mkRat (498139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 6, false⟩, [64, 278, 288, 242, 21, 246, 279], ⟨areaIndex (1, 6, 8), true, ((mkRat (227641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 6, true⟩, [64, 278, 288, 242, 284, 32, 275], ⟨areaIndex (2, 6, 8), true, ((mkRat (182847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [64, 292, 277, 245, 284, 32, 275], ⟨areaIndex (2, 6, 9), true, ((mkRat (7081) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 4, true⟩, [291, 244, 42, 288, 248, 273, 255], ⟨areaIndex (2, 4, 8), true, ((mkRat (188049) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [274, 244, 45, 292, 264, 269, 293], ⟨areaIndex (1, 2, 9), true, ((mkRat (525211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [274, 244, 45, 292, 246, 279, 294], ⟨areaIndex (1, 6, 9), true, ((mkRat (268139) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [284, 18, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (299123) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [276, 298, 27], ⟨areaIndex (1, 2, 7), true, ((mkRat (954543) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [59, 298, 27], ⟨areaIndex (2, 7, 9), false, ((mkRat (187433) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [295, 18, 294], ⟨areaIndex (1, 2, 8), true, ((mkRat (7867) 15625))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [296, 18, 299], ⟨areaIndex (1, 2, 9), true, ((mkRat (134541) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 8, 9⟩), [31, 304, 259, 300, 285], ⟨areaIndex (2, 3, 9), true, ((mkRat (82613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 7, 8, 9⟩), [302, 285, 36, 304, 301], ⟨areaIndex (2, 8, 9), false, ((mkRat (165279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 8, 9⟩), [297, 265, 45, 264, 290], ⟨areaIndex (1, 4, 8), true, ((mkRat (202107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [31, 260, 42, 303, 286], ⟨areaIndex (2, 8, 9), true, ((mkRat (75981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [308, 307, 45, 303, 287], ⟨areaIndex (1, 8, 9), true, ((mkRat (166881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 8⟩), [305, 309, 42, 304, 289], ⟨areaIndex (2, 8, 9), true, ((mkRat (16089) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 8⟩), [306, 289, 42, 304, 305], ⟨areaIndex (1, 8, 9), false, ((mkRat (89847) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [310, 265, 45, 304, 311], ⟨areaIndex (2, 4, 9), true, ((mkRat (46519) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [310, 265, 45, 304, 290], ⟨areaIndex (1, 8, 9), true, ((mkRat (177699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [290, 311, 310, 265, 45], ⟨areaIndex (1, 2, 9), false, ((mkRat (546237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 7, 8⟩), [276, 313, 310, 27, 314], ⟨areaIndex (7, 8, 9), true, ((mkRat (68403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [45, 27, 265, 315, 311], ⟨areaIndex (4, 7, 9), true, ((mkRat (127743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 4, 8⟩), [305, 45, 312, 42, 306], ⟨areaIndex (3, 4, 9), true, ((mkRat (151187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 7, 8⟩), [305, 315, 276, 42, 306], ⟨areaIndex (3, 7, 9), true, ((mkRat (326011) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 7 9), [316, 300, 318, 264, 317, 301, 314], ⟨areaIndex (3, 4, 7), true, ((mkRat (208517) 250000))⟩⟩]⟩, .interval 319 64⟩

def mmpm_node_rppmmmppEndInput : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24387) 100000), (mkRat (834417) 1000000)), ((mkRat (23547) 200000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (620539) 1000000), (mkRat (448253) 500000)), ((mkRat (383561) 1000000), (mkRat (680931) 1000000)), ((mkRat (393791) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))]

def mmpm_node_rppmmmppEndFacts0 : List SFact := (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))

def mmpm_node_rppmmmppEndSignData1 : List SignStep := (mmpm_node_rppmmmppEnd.signs.drop 0).take 8
def mmpm_node_rppmmmppEndFacts1 : List SFact := mmpm_node_rppmmmppEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmppEndFacts0
theorem mmpm_node_rppmmmppEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts0 mmpm_node_rppmmmppEndSignData1 = some mmpm_node_rppmmmppEndFacts1 := by
  decide +kernel

def mmpm_node_rppmmmppEndSignData2 : List SignStep := (mmpm_node_rppmmmppEnd.signs.drop 8).take 8
def mmpm_node_rppmmmppEndFacts2 : List SFact := mmpm_node_rppmmmppEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmppEndFacts1
theorem mmpm_node_rppmmmppEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts1 mmpm_node_rppmmmppEndSignData2 = some mmpm_node_rppmmmppEndFacts2 := by
  decide +kernel

def mmpm_node_rppmmmppEndSignData3 : List SignStep := (mmpm_node_rppmmmppEnd.signs.drop 16).take 8
def mmpm_node_rppmmmppEndFacts3 : List SFact := mmpm_node_rppmmmppEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmppEndFacts2
theorem mmpm_node_rppmmmppEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts2 mmpm_node_rppmmmppEndSignData3 = some mmpm_node_rppmmmppEndFacts3 := by
  decide +kernel

def mmpm_node_rppmmmppEndSignData4 : List SignStep := (mmpm_node_rppmmmppEnd.signs.drop 24).take 8
def mmpm_node_rppmmmppEndFacts4 : List SFact := mmpm_node_rppmmmppEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmppEndFacts3
theorem mmpm_node_rppmmmppEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts3 mmpm_node_rppmmmppEndSignData4 = some mmpm_node_rppmmmppEndFacts4 := by
  decide +kernel

theorem mmpm_node_rppmmmppEndSigns_checked :
    replaySigns .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts0 mmpm_node_rppmmmppEnd.signs = some mmpm_node_rppmmmppEndFacts4 := by
  let chunks := mmpm_node_rppmmmppEndSignData1 ++ (mmpm_node_rppmmmppEndSignData2 ++ (mmpm_node_rppmmmppEndSignData3 ++ (mmpm_node_rppmmmppEndSignData4)))
  have hSteps : chunks = mmpm_node_rppmmmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts0 steps = some mmpm_node_rppmmmppEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rppmmmppEndSigns1_checked (replaySigns_compose mmpm_node_rppmmmppEndSigns2_checked (replaySigns_compose mmpm_node_rppmmmppEndSigns3_checked (mmpm_node_rppmmmppEndSigns4_checked))))

theorem mmpm_node_rppmmmppEndSeeds0_checked :
    (listSlice mmpm_node_rppmmmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndSeeds1_checked :
    (listSlice mmpm_node_rppmmmppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndSeeds2_checked :
    (listSlice mmpm_node_rppmmmppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndSeeds3_checked :
    (listSlice mmpm_node_rppmmmppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndSeeds4_checked :
    (listSlice mmpm_node_rppmmmppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndSeeds5_checked :
    (listSlice mmpm_node_rppmmmppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndSeeds6_checked :
    (listSlice mmpm_node_rppmmmppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndSeeds7_checked :
    (listSlice mmpm_node_rppmmmppEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndSeeds8_checked :
    (listSlice mmpm_node_rppmmmppEnd.area.seeds (64,3)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndSeeds_checked : mmpm_node_rppmmmppEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmppEndSeeds0_checked, mmpm_node_rppmmmppEndSeeds1_checked, mmpm_node_rppmmmppEndSeeds2_checked, mmpm_node_rppmmmppEndSeeds3_checked, mmpm_node_rppmmmppEndSeeds4_checked, mmpm_node_rppmmmppEndSeeds5_checked, mmpm_node_rppmmmppEndSeeds6_checked, mmpm_node_rppmmmppEndSeeds7_checked, mmpm_node_rppmmmppEndSeeds8_checked]

def mmpm_node_rppmmmppEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (40742689) 244140625))⟩,
    ⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨18, true, ((mkRat (3960900437) 15625000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (40383) 62500))⟩,
    ⟨48, true, ((mkRat (93104330639) 200000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (823) 1000))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨267, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (916791) 1000000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨23, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨24, false, ((mkRat (916791) 1000000))⟩,
    ⟨27, false, ((mkRat (916791) 1000000))⟩,
    ⟨28, false, ((mkRat (624271412421) 1000000000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨38, false, ((mkRat (308992382459) 500000000000))⟩,
    ⟨39, false, ((mkRat (420609314271) 500000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨127, false, ((mkRat (993076262319) 1000000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨178, false, ((mkRat (303913683877) 500000000000))⟩,
    ⟨247, false, ((mkRat (449281) 500000))⟩,
    ⟨279, false, ((mkRat (149080193819) 250000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (272358185729) 500000000000))⟩,
    ⟨478, false, ((mkRat (276954330359) 500000000000))⟩,
    ⟨267, false, ((mkRat (621077) 1000000))⟩,
    ⟨128, false, ((mkRat (621077) 1000000))⟩,
    ⟨24, true, ((mkRat (513317) 1000000))⟩,
    ⟨46, true, ((mkRat (42549) 200000))⟩,
    ⟨67, true, ((mkRat (59217) 500000))⟩,
    ⟨134, true, ((mkRat (221103) 1000000))⟩,
    ⟨26, true, ((mkRat (27969) 250000))⟩,
    ⟨239, true, ((mkRat (104511) 1000000))⟩,
    ⟨348, true, ((mkRat (33917) 250000))⟩,
    ⟨234, true, ((mkRat (7449) 31250))⟩,
    ⟨248, true, ((mkRat (182483) 1000000))⟩,
    ⟨134, true, ((mkRat (48031) 200000))⟩,
    ⟨148, true, ((mkRat (21103) 200000))⟩,
    ⟨349, true, ((mkRat (139299) 1000000))⟩,
    ⟨78, true, ((mkRat (121653) 1000000))⟩,
    ⟨479, true, ((mkRat (3147) 31250))⟩,
    ⟨378, true, ((mkRat (3147) 31250))⟩,
    ⟨346, true, ((mkRat (10421) 62500))⟩,
    ⟨289, true, ((mkRat (94259) 1000000))⟩,
    ⟨146, true, ((mkRat (74339) 500000))⟩,
    ⟨67, true, ((mkRat (166441) 1000000))⟩,
    ⟨169, true, ((mkRat (111109) 1000000))⟩,
    ⟨248, true, ((mkRat (207897) 1000000))⟩,
    ⟨249, true, ((mkRat (172153) 1000000))⟩,
    ⟨349, true, ((mkRat (141171) 1000000))⟩,
    ⟨348, true, ((mkRat (72377) 500000))⟩,
    ⟨19, true, ((mkRat (39857) 200000))⟩,
    ⟨268, true, ((mkRat (2417) 25000))⟩,
    ⟨139, true, ((mkRat (28343) 125000))⟩,
    ⟨248, true, ((mkRat (23013) 100000))⟩,
    ⟨168, true, ((mkRat (14893) 100000))⟩,
    ⟨468, true, ((mkRat (233509) 1000000))⟩,
    ⟨89, true, ((mkRat (65893) 250000))⟩,
    ⟨289, true, ((mkRat (773) 6250))⟩,
    ⟨189, true, ((mkRat (15857) 125000))⟩,
    ⟨17, true, ((mkRat (77057) 200000))⟩,
    ⟨237, false, ((mkRat (213039) 500000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨124, true, ((mkRat (167339) 500000))⟩,
    ⟨128, true, ((mkRat (33861) 100000))⟩,
    ⟨129, true, ((mkRat (297109) 1000000))⟩,
    ⟨178, true, ((mkRat (39107) 125000))⟩,
    ⟨267, true, ((mkRat (7067) 25000))⟩,
    ⟨279, true, ((mkRat (3871) 12500))⟩,
    ⟨367, true, ((mkRat (17919) 62500))⟩,
    ⟨379, true, ((mkRat (17919) 62500))⟩,
    ⟨478, true, ((mkRat (17919) 62500))⟩,
    ⟨13, true, ((mkRat (513317) 1000000))⟩,
    ⟨368, true, ((mkRat (118183) 1000000))⟩,
    ⟨167, true, ((mkRat (40007) 100000))⟩,
    ⟨169, true, ((mkRat (40859) 250000))⟩,
    ⟨679, true, ((mkRat (125279) 1000000))⟩,
    ⟨46, true, ((mkRat (123869) 500000))⟩,
    ⟨467, true, ((mkRat (432927) 1000000))⟩,
    ⟨167, false, ((mkRat (617397) 1000000))⟩,
    ⟨267, false, ((mkRat (500007) 1000000))⟩,
    ⟨48, false, ((mkRat (102547) 125000))⟩,
    ⟨268, false, ((mkRat (286953) 1000000))⟩,
    ⟨249, false, ((mkRat (429841) 1000000))⟩,
    ⟨39, false, ((mkRat (102567) 125000))⟩,
    ⟨479, true, ((mkRat (101501) 1000000))⟩,
    ⟨239, true, ((mkRat (65371) 500000))⟩,
    ⟨378, true, ((mkRat (101501) 1000000))⟩,
    ⟨49, false, ((mkRat (59979) 100000))⟩,
    ⟨148, true, ((mkRat (148307) 1000000))⟩,
    ⟨129, true, ((mkRat (78777) 200000))⟩,
    ⟨269, true, ((mkRat (31541) 250000))⟩,
    ⟨128, true, ((mkRat (78657) 200000))⟩,
    ⟨268, true, ((mkRat (131563) 1000000))⟩,
    ⟨129, true, ((mkRat (85481) 200000))⟩,
    ⟨689, false, ((mkRat (93) 625))⟩,
    ⟨39, true, ((mkRat (270607) 500000))⟩,
    ⟨178, false, ((mkRat (63349) 125000))⟩,
    ⟨127, true, ((mkRat (166017) 200000))⟩,
    ⟨267, true, ((mkRat (317563) 1000000))⟩,
    ⟨379, true, ((mkRat (287501) 1000000))⟩,
    ⟨478, true, ((mkRat (287501) 1000000))⟩,
    ⟨12, true, ((mkRat (11111) 50000))⟩,
    ⟨17, true, ((mkRat (111927) 250000))⟩,
    ⟨134, true, ((mkRat (260013) 1000000))⟩,
    ⟨26, true, ((mkRat (34013) 250000))⟩,
    ⟨236, true, ((mkRat (97927) 1000000))⟩,
    ⟨234, true, ((mkRat (48479) 200000))⟩,
    ⟨134, true, ((mkRat (141787) 500000))⟩,
    ⟨479, true, ((mkRat (6349) 62500))⟩,
    ⟨378, true, ((mkRat (6349) 62500))⟩,
    ⟨78, true, ((mkRat (222857) 1000000))⟩,
    ⟨348, true, ((mkRat (219807) 1000000))⟩,
    ⟨789, true, ((mkRat (96231) 1000000))⟩,
    ⟨36, true, ((mkRat (102829) 1000000))⟩,
    ⟨146, true, ((mkRat (180309) 1000000))⟩,
    ⟨346, true, ((mkRat (196201) 1000000))⟩,
    ⟨248, true, ((mkRat (30123) 100000))⟩,
    ⟨249, true, ((mkRat (2303) 10000))⟩,
    ⟨349, true, ((mkRat (46189) 250000))⟩,
    ⟨268, true, ((mkRat (13697) 100000))⟩,
    ⟨138, true, ((mkRat (250517) 1000000))⟩,
    ⟨368, true, ((mkRat (133003) 1000000))⟩,
    ⟨139, true, ((mkRat (29129) 100000))⟩,
    ⟨248, true, ((mkRat (307673) 1000000))⟩,
    ⟨168, true, ((mkRat (94269) 500000))⟩,
    ⟨468, true, ((mkRat (274227) 1000000))⟩,
    ⟨89, true, ((mkRat (3517) 12500))⟩,
    ⟨289, true, ((mkRat (128921) 1000000))⟩,
    ⟨189, true, ((mkRat (67549) 500000))⟩,
    ⟨13, false, ((mkRat (914849) 1000000))⟩,
    ⟨24, true, ((mkRat (263123) 500000))⟩,
    ⟨28, true, ((mkRat (183011) 500000))⟩,
    ⟨28, false, ((mkRat (300467) 500000))⟩,
    ⟨38, true, ((mkRat (86901) 250000))⟩,
    ⟨49, true, ((mkRat (312393) 1000000))⟩,
    ⟨69, true, ((mkRat (5639) 25000))⟩,
    ⟨123, true, ((mkRat (283927) 1000000))⟩,
    ⟨124, true, ((mkRat (366309) 1000000))⟩,
    ⟨128, true, ((mkRat (104627) 250000))⟩,
    ⟨178, true, ((mkRat (324329) 1000000))⟩,
    ⟨267, true, ((mkRat (32297) 100000))⟩,
    ⟨279, true, ((mkRat (39769) 125000))⟩,
    ⟨379, true, ((mkRat (58163) 200000))⟩,
    ⟨469, true, ((mkRat (218427) 1000000))⟩,
    ⟨478, true, ((mkRat (58163) 200000))⟩,
    ⟨239, true, ((mkRat (70273) 500000))⟩,
    ⟨289, false, ((mkRat (206811) 1000000))⟩,
    ⟨13, true, ((mkRat (263123) 500000))⟩,
    ⟨24, false, ((mkRat (914849) 1000000))⟩,
    ⟨368, true, ((mkRat (6887) 50000))⟩,
    ⟨369, true, ((mkRat (187851) 1000000))⟩,
    ⟨38, false, ((mkRat (574771) 1000000))⟩,
    ⟨167, true, ((mkRat (1346) 3125))⟩,
    ⟨679, true, ((mkRat (5143) 40000))⟩,
    ⟨467, true, ((mkRat (461493) 1000000))⟩,
    ⟨46, true, ((mkRat (59959) 200000))⟩,
    ⟨26, true, ((mkRat (68631) 500000))⟩,
    ⟨167, false, ((mkRat (577107) 1000000))⟩,
    ⟨236, true, ((mkRat (12631) 125000))⟩,
    ⟨267, false, ((mkRat (469357) 1000000))⟩,
    ⟨128, false, ((mkRat (143937) 250000))⟩,
    ⟨129, false, ((mkRat (23277) 40000))⟩,
    ⟨249, false, ((mkRat (409187) 1000000))⟩,
    ⟨379, false, ((mkRat (116897) 250000))⟩,
    ⟨479, true, ((mkRat (101927) 1000000))⟩,
    ⟨378, true, ((mkRat (101927) 1000000))⟩,
    ⟨148, true, ((mkRat (82227) 500000))⟩,
    ⟨128, true, ((mkRat (44301) 100000))⟩,
    ⟨168, true, ((mkRat (195961) 1000000))⟩,
    ⟨268, true, ((mkRat (19813) 125000))⟩,
    ⟨478, false, ((mkRat (6071) 12500))⟩,
    ⟨248, true, ((mkRat (65003) 200000))⟩,
    ⟨129, true, ((mkRat (471211) 1000000))⟩,
    ⟨139, true, ((mkRat (170993) 500000))⟩,
    ⟨169, true, ((mkRat (231543) 1000000))⟩,
    ⟨269, true, ((mkRat (75391) 500000))⟩,
    ⟨24, true, ((mkRat (530057) 1000000))⟩,
    ⟨123, true, ((mkRat (35881) 125000))⟩,
    ⟨127, true, ((mkRat (882363) 1000000))⟩,
    ⟨129, true, ((mkRat (19013) 40000))⟩,
    ⟨137, true, ((mkRat (725801) 1000000))⟩,
    ⟨247, true, ((mkRat (70883) 100000))⟩,
    ⟨267, true, ((mkRat (43063) 125000))⟩,
    ⟨367, true, ((mkRat (332667) 1000000))⟩,
    ⟨379, true, ((mkRat (145579) 500000))⟩,
    ⟨478, true, ((mkRat (145579) 500000))⟩,
    ⟨12, true, ((mkRat (118913) 500000))⟩,
    ⟨17, true, ((mkRat (228627) 500000))⟩,
    ⟨134, true, ((mkRat (147301) 500000))⟩,
    ⟨26, true, ((mkRat (29499) 200000))⟩,
    ⟨239, true, ((mkRat (70527) 500000))⟩,
    ⟨234, true, ((mkRat (252191) 1000000))⟩,
    ⟨134, true, ((mkRat (154509) 500000))⟩,
    ⟨67, true, ((mkRat (110667) 500000))⟩,
    ⟨236, true, ((mkRat (873) 8000))⟩,
    ⟨479, true, ((mkRat (50981) 500000))⟩,
    ⟨378, true, ((mkRat (50981) 500000))⟩,
    ⟨78, true, ((mkRat (117997) 500000))⟩,
    ⟨348, true, ((mkRat (257479) 1000000))⟩,
    ⟨189, true, ((mkRat (34333) 250000))⟩,
    ⟨789, true, ((mkRat (52217) 500000))⟩,
    ⟨349, true, ((mkRat (253923) 1000000))⟩,
    ⟨146, true, ((mkRat (208953) 1000000))⟩,
    ⟨346, true, ((mkRat (44401) 200000))⟩,
    ⟨234, true, ((mkRat (32467) 125000))⟩,
    ⟨269, true, ((mkRat (155659) 1000000))⟩,
    ⟨19, true, ((mkRat (9019) 31250))⟩,
    ⟨268, true, ((mkRat (41337) 250000))⟩,
    ⟨368, true, ((mkRat (19629) 125000))⟩,
    ⟨139, true, ((mkRat (191319) 500000))⟩,
    ⟨248, true, ((mkRat (362869) 1000000))⟩,
    ⟨249, true, ((mkRat (145771) 500000))⟩,
    ⟨378, true, ((mkRat (51011) 500000))⟩,
    ⟨168, true, ((mkRat (206551) 1000000))⟩,
    ⟨237, false, ((mkRat (405979) 1000000))⟩,
    ⟨289, true, ((mkRat (69449) 500000))⟩,
    ⟨189, true, ((mkRat (9267) 62500))⟩,
    ⟨17, true, ((mkRat (29663) 62500))⟩,
    ⟨28, false, ((mkRat (587797) 1000000))⟩,
    ⟨123, true, ((mkRat (2361) 8000))⟩,
    ⟨124, true, ((mkRat (394953) 1000000))⟩,
    ⟨149, true, ((mkRat (10457) 100000))⟩,
    ⟨167, false, ((mkRat (555573) 1000000))⟩,
    ⟨128, true, ((mkRat (464899) 1000000))⟩,
    ⟨129, true, ((mkRat (240101) 500000))⟩,
    ⟨127, true, ((mkRat (445677) 500000))⟩,
    ⟨137, true, ((mkRat (191699) 250000))⟩,
    ⟨147, true, ((mkRat (114873) 1000000))⟩,
    ⟨178, true, ((mkRat (172853) 500000))⟩,
    ⟨247, true, ((mkRat (747027) 1000000))⟩,
    ⟨478, false, ((mkRat (442693) 1000000))⟩,
    ⟨267, true, ((mkRat (87837) 250000))⟩,
    ⟨279, true, ((mkRat (84083) 250000))⟩,
    ⟨379, true, ((mkRat (4679) 15625))⟩,
    ⟨478, true, ((mkRat (74849) 250000))⟩,
    ⟨167, true, ((mkRat (468297) 1000000))⟩,
    ⟨169, true, ((mkRat (48053) 200000))⟩,
    ⟨467, true, ((mkRat (19663) 40000))⟩,
    ⟨679, true, ((mkRat (4199) 31250))⟩,
    ⟨167, false, ((mkRat (548729) 1000000))⟩,
    ⟨236, true, ((mkRat (113123) 1000000))⟩,
    ⟨128, false, ((mkRat (554371) 1000000))⟩,
    ⟨138, false, ((mkRat (49859) 125000))⟩,
    ⟨248, false, ((mkRat (464623) 1000000))⟩,
    ⟨378, true, ((mkRat (13023) 125000))⟩,
    ⟨139, false, ((mkRat (482453) 1000000))⟩,
    ⟨249, false, ((mkRat (37633) 100000))⟩,
    ⟨379, false, ((mkRat (417933) 1000000))⟩,
    ⟨479, true, ((mkRat (55721) 500000))⟩,
    ⟨128, true, ((mkRat (498139) 1000000))⟩,
    ⟨168, true, ((mkRat (227641) 1000000))⟩,
    ⟨268, true, ((mkRat (182847) 1000000))⟩,
    ⟨269, true, ((mkRat (7081) 40000))⟩,
    ⟨248, true, ((mkRat (188049) 500000))⟩,
    ⟨129, true, ((mkRat (525211) 1000000))⟩,
    ⟨169, true, ((mkRat (268139) 1000000))⟩,
    ⟨123, true, ((mkRat (299123) 1000000))⟩,
    ⟨127, true, ((mkRat (954543) 1000000))⟩,
    ⟨279, false, ((mkRat (187433) 500000))⟩,
    ⟨128, true, ((mkRat (7867) 15625))⟩,
    ⟨129, true, ((mkRat (134541) 250000))⟩,
    ⟨239, true, ((mkRat (82613) 500000))⟩,
    ⟨289, false, ((mkRat (165279) 1000000))⟩,
    ⟨148, true, ((mkRat (202107) 1000000))⟩,
    ⟨289, true, ((mkRat (75981) 500000))⟩,
    ⟨189, true, ((mkRat (166881) 1000000))⟩,
    ⟨289, true, ((mkRat (16089) 100000))⟩,
    ⟨189, false, ((mkRat (89847) 500000))⟩,
    ⟨249, true, ((mkRat (46519) 125000))⟩,
    ⟨189, true, ((mkRat (177699) 1000000))⟩,
    ⟨129, false, ((mkRat (546237) 1000000))⟩,
    ⟨789, true, ((mkRat (68403) 500000))⟩,
    ⟨479, true, ((mkRat (127743) 1000000))⟩,
    ⟨349, true, ((mkRat (151187) 500000))⟩,
    ⟨379, true, ((mkRat (326011) 1000000))⟩,
    ⟨347, true, ((mkRat (208517) 250000))⟩]
theorem mmpm_node_rppmmmppEndRecords_eq : mmpm_node_rppmmmppEndRecords = mmpm_node_rppmmmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmmppEndArea0_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea1_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea2_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea3_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea4_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea5_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea6_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea7_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea8_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea9_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (108,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea10_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (120,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea11_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (132,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea12_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (144,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea13_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (156,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea14_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (168,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea15_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (180,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea16_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (192,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea17_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (204,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea18_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (216,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea19_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (228,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea20_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (240,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea21_checked :
    mmpm_node_rppmmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 mmpm_node_rppmmmppEndRecords (252,1) = true := by
  decide +kernel

theorem mmpm_node_rppmmmppEndArea_checked :
    mmpm_node_rppmmmppEnd.area.check .mmpm mmpm_node_rppmmmppEndInput mmpm_node_rppmmmppEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmmppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 1)] mmpm_node_rppmmmppEndRecords_eq (by decide +kernel) mmpm_node_rppmmmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmppEndArea0_checked, mmpm_node_rppmmmppEndArea1_checked, mmpm_node_rppmmmppEndArea2_checked, mmpm_node_rppmmmppEndArea3_checked, mmpm_node_rppmmmppEndArea4_checked, mmpm_node_rppmmmppEndArea5_checked, mmpm_node_rppmmmppEndArea6_checked, mmpm_node_rppmmmppEndArea7_checked, mmpm_node_rppmmmppEndArea8_checked, mmpm_node_rppmmmppEndArea9_checked, mmpm_node_rppmmmppEndArea10_checked, mmpm_node_rppmmmppEndArea11_checked, mmpm_node_rppmmmppEndArea12_checked, mmpm_node_rppmmmppEndArea13_checked, mmpm_node_rppmmmppEndArea14_checked, mmpm_node_rppmmmppEndArea15_checked, mmpm_node_rppmmmppEndArea16_checked, mmpm_node_rppmmmppEndArea17_checked, mmpm_node_rppmmmppEndArea18_checked, mmpm_node_rppmmmppEndArea19_checked, mmpm_node_rppmmmppEndArea20_checked, mmpm_node_rppmmmppEndArea21_checked]

theorem mmpm_node_rppmmmppEnd_checked : mmpm_node_rppmmmppEnd.check .mmpm mmpm_node_rppmmmppEndInput (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rppmmmppEndSigns_checked mmpm_node_rppmmmppEndArea_checked
  rw [← mmpm_node_rppmmmppEndRecords_eq]
  decide +kernel

def mmpm_node_rppmmmpp : Branch :=
  .area mmpm_node_rppmmmppEnd

theorem mmpm_node_rppmmmpp_checked : mmpm_node_rppmmmpp.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24387) 100000), (mkRat (834417) 1000000)), ((mkRat (23547) 200000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (620539) 1000000), (mkRat (448253) 500000)), ((mkRat (383561) 1000000), (mkRat (680931) 1000000)), ((mkRat (393791) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))] (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))) = true := by
  change mmpm_node_rppmmmppEnd.check .mmpm mmpm_node_rppmmmppEndInput (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))) = true
  rw [mmpm_node_rppmmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
