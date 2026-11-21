module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmpmmm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmmmpmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-21637402417) 200000000000)),
    .box (0, 3, 8) true ((mkRat (-16159692657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2636931043) 6250000000)),
    .box (0, 4, 6) false ((mkRat (7712386031) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-2836556043) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-16797792657) 100000000000)),
    .box (1, 2, 8) true ((mkRat (-27374462469) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-31316663769) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (1273512347) 15625000000)),
    .box (1, 7, 8) false ((mkRat (-1601950839) 500000000000)),
    .box (2, 4, 8) false ((mkRat (3372635439) 62500000000)),
    .box (2, 6, 7) false ((mkRat (30474751349) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (5828427031) 500000000000)),
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨6, 0, 1, 2, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 2, 7) true, ((mkRat (5577356889) 15625000000))),
    (.floor (0, 2, 8) true, ((mkRat (2334205653) 15625000000))),
    (.floor (0, 2, 9) true, ((mkRat (1847489137) 7812500000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.floor (0, 3, 7) true, ((mkRat (40383) 62500))),
    (.floor (0, 3, 9) true, ((mkRat (2636931043) 6250000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (63494660233) 500000000000))),
    (.cost (1, 2, 8) true [6], ((mkRat (279) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (4784799299) 31250000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (19754095677) 31250000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (429705518171) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (157695943359) 250000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (9926104287) 15625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (2, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449281) 500000))),
    (.cap (2, 4, 9) false .box, ((mkRat (139071420861) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (35264514971) 62500000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (284982981829) 500000000000)))], #[⟨.relation (.fan (0, 4, 9) 6), [49, 37, 13], ⟨areaIndex (0, 4, 6), false, ((mkRat (27799) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [55, 35, 38], ⟨areaIndex (3, 4, 9), false, ((mkRat (217707) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [7, 13, 9, 10, 49], ⟨areaIndex (0, 3, 6), true, ((mkRat (100999) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [11, 13, 10, 14, 49], ⟨areaIndex (0, 6, 7), true, ((mkRat (116031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [17, 60, 18, 7, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (129919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [32, 19, 35, 17, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (33211) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [34, 63, 36, 19, 56], ⟨areaIndex (1, 3, 8), true, ((mkRat (27257) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [31, 36, 32, 34, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (129717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 0, 21, 7, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (6703) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [27, 7, 62, 3, 58], ⟨areaIndex (2, 3, 4), true, ((mkRat (317577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [27, 7, 62, 3, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (213569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [65, 12, 39, 7, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (36179) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [31, 25, 35, 21, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (3147) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [36, 12, 39, 9, 59], ⟨areaIndex (0, 8, 9), true, ((mkRat (149707) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [18, 11, 33, 0, 19, 68, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (241187) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [15, 61, 27, 1, 20, 4, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (123411) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [66, 61, 20, 8, 18, 11, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (4911) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [66, 14, 69, 1, 22, 8, 47], ⟨areaIndex (1, 3, 9), true, ((mkRat (96617) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 6 8), [73, 71, 23, 6, 16, 13, 43], ⟨areaIndex (2, 6, 8), true, ((mkRat (21013) 200000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 4 6), [67, 13, 74, 6, 27, 9, 49], ⟨areaIndex (2, 3, 6), true, ((mkRat (83971) 500000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 9), [27, 75, 30, 66, 29, 18, 50], ⟨areaIndex (4, 6, 9), true, ((mkRat (2927) 31250))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [72, 3, 61, 15, 1, 27, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (49469) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [33, 3, 61, 67, 8, 27, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (234723) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 40, 11, 36, 8, 39, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (65893) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [66, 40, 21, 36, 19, 39, 55], ⟨areaIndex (1, 8, 9), true, ((mkRat (2199) 20000))⟩⟩,
    ⟨.relation (.six 8 9 2 3 4 7), [67, 40, 28, 36, 26, 39, 55], ⟨areaIndex (2, 8, 9), true, ((mkRat (31807) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [31, 7, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [31, 7, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [78, 68, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (400233) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [76, 73, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (80369) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [25, 82, 40], ⟨areaIndex (1, 7, 8), true, ((mkRat (5919) 20000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [77, 27, 74], ⟨areaIndex (2, 3, 4), true, ((mkRat (209047) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [89, 53, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (53383) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [70, 39, 40], ⟨areaIndex (4, 7, 8), true, ((mkRat (17919) 62500))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 8, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [89, 54], ⟨areaIndex (2, 3, 9), true, ((mkRat (190743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 18, 80, 79, 86, 22, 69], ⟨areaIndex (4, 6, 9), true, ((mkRat (4229) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 8, false⟩, [43, 24, 13, 79, 5, 87, 83], ⟨areaIndex (2, 6, 8), true, ((mkRat (79533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, true⟩, [47, 70, 14, 86, 46, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (20021) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [49, 93, 13, 68, 2, 89, 92], ⟨areaIndex (2, 3, 6), true, ((mkRat (174023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [49, 93, 13, 68, 85, 31, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (109279) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [50, 96, 18, 73, 21, 28, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (37217) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [51, 34, 88, 64, 41, 42], ⟨areaIndex (0, 1, 8), false, ((mkRat (164381) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 1, false⟩, [51, 35, 25, 75, 41, 42], ⟨areaIndex (0, 1, 9), false, ((mkRat (632131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [51, 35, 25, 75, 15, 52, 53], ⟨areaIndex (2, 4, 9), false, ((mkRat (277793) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 4, true⟩, [52, 74, 27, 96, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (230389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [55, 91, 34, 65, 2, 3, 4], ⟨areaIndex (0, 2, 8), true, ((mkRat (171747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 70, 35, 69, 2, 3, 4], ⟨areaIndex (0, 2, 9), true, ((mkRat (249333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [95, 40, 36, 34, 19, 75], ⟨areaIndex (1, 3, 8), true, ((mkRat (41213) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [95, 40, 36, 34, 31, 69], ⟨areaIndex (3, 4, 8), true, ((mkRat (155837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [95, 40, 36, 34, 74, 98, 93], ⟨areaIndex (4, 6, 8), true, ((mkRat (169559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [57, 40, 39, 70, 66, 19, 105], ⟨areaIndex (1, 3, 9), true, ((mkRat (62909) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [93, 102, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (458717) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [96, 27, 74], ⟨areaIndex (2, 3, 4), true, ((mkRat (16967) 40000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [27, 94, 107], ⟨areaIndex (2, 4, 8), true, ((mkRat (3373) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 84, 3, 85, 45], ⟨areaIndex (0, 2, 7), true, ((mkRat (370319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [84, 13, 102, 14, 49], ⟨areaIndex (0, 6, 7), true, ((mkRat (70857) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [106, 109, 39, 7, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (23223) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [15, 113, 27, 1, 20, 112, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (64177) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [66, 113, 20, 85, 18, 84, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (17417) 100000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [110, 113, 116, 112, 27, 85, 47], ⟨areaIndex (2, 3, 6), true, ((mkRat (26413) 125000))⟩⟩,
    ⟨.relation (.six 0 9 2 4 6 8), [27, 81, 107, 104, 111, 13, 49], ⟨areaIndex (2, 6, 8), true, ((mkRat (42011) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 79, 84, 18, 85, 20, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (276097) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [119, 3, 113, 15, 1, 27, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (217377) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [97, 3, 113, 110, 85, 27, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (17063) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 40, 84, 36, 85, 39, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (55513) 200000))⟩⟩,
    ⟨.relation (.six 8 9 2 3 4 7), [110, 40, 28, 36, 90, 39, 55], ⟨areaIndex (2, 8, 9), true, ((mkRat (153389) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [117, 27, 116], ⟨areaIndex (2, 3, 4), true, ((mkRat (239237) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [124, 53, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (34239) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [27, 118, 107], ⟨areaIndex (2, 4, 8), true, ((mkRat (430603) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [55, 114, 35], ⟨areaIndex (4, 7, 9), false, ((mkRat (34263) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 18, 121, 120, 109, 22, 114], ⟨areaIndex (4, 6, 9), true, ((mkRat (76049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, true⟩, [47, 70, 14, 109, 46, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (442041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 8, false⟩, [49, 128, 13, 102, 103, 126, 123], ⟨areaIndex (2, 6, 8), true, ((mkRat (99343) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [49, 128, 13, 102, 85, 31, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (56141) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [50, 117, 18, 115, 21, 28, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (75603) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 4, true⟩, [52, 116, 27, 117, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (2409) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 70, 35, 114, 2, 3, 112], ⟨areaIndex (0, 2, 9), true, ((mkRat (132917) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [55, 70, 35, 114, 45, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (157423) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [129, 40, 36, 34, 2, 112, 134], ⟨areaIndex (0, 2, 8), true, ((mkRat (93853) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [129, 40, 36, 34, 19, 108], ⟨areaIndex (1, 3, 8), true, ((mkRat (3979) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [129, 40, 36, 34, 31, 114], ⟨areaIndex (3, 4, 8), true, ((mkRat (37019) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [129, 40, 36, 34, 116, 132, 128], ⟨areaIndex (4, 6, 8), true, ((mkRat (37673) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [129, 40, 36, 34, 55, 127], ⟨areaIndex (4, 7, 8), false, ((mkRat (539759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [140, 40, 39, 70, 66, 19, 137], ⟨areaIndex (1, 3, 9), true, ((mkRat (264131) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [128, 133, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (242999) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [27, 130, 139], ⟨areaIndex (2, 4, 8), true, ((mkRat (480051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [84, 13, 133, 14, 135], ⟨areaIndex (0, 6, 7), true, ((mkRat (17939) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [138, 142, 39, 7, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (51819) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [66, 144, 20, 85, 18, 84, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (174499) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [124, 144, 146, 112, 27, 85, 47], ⟨areaIndex (2, 3, 6), true, ((mkRat (27603) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 120, 84, 18, 85, 20, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (289771) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [148, 3, 144, 15, 1, 27, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (27981) 125000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [131, 3, 144, 124, 85, 27, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (178121) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [2, 70, 124, 14, 3, 35, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (169583) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 2 3 4 7), [124, 40, 28, 36, 125, 39, 55], ⟨areaIndex (2, 8, 9), true, ((mkRat (83299) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [145, 7, 135], ⟨areaIndex (0, 3, 9), true, ((mkRat (525757) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [147, 27, 146], ⟨areaIndex (2, 3, 4), true, ((mkRat (488323) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [154, 53, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (283761) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [55, 145, 35], ⟨areaIndex (4, 7, 9), false, ((mkRat (160569) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [41, 18, 150, 149, 84, 21, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (152221) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [41, 18, 150, 149, 142, 22, 145], ⟨areaIndex (4, 6, 9), true, ((mkRat (2512) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [45, 146, 133, 150, 122, 36, 39], ⟨areaIndex (6, 8, 9), true, ((mkRat (125541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, true⟩, [47, 70, 14, 142, 46, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (10369) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 7, false⟩, [135, 158, 13, 133, 112, 28, 151], ⟨areaIndex (2, 6, 7), true, ((mkRat (59657) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 8, false⟩, [135, 158, 13, 133, 136, 143, 152], ⟨areaIndex (2, 6, 8), true, ((mkRat (218281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [135, 158, 13, 133, 85, 31, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (455643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 4, true⟩, [52, 146, 27, 147, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (15069) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [55, 91, 34, 138, 45, 47], ⟨areaIndex (0, 4, 8), false, ((mkRat (857753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 70, 35, 145, 2, 3, 112], ⟨areaIndex (0, 2, 9), true, ((mkRat (4269) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [55, 70, 35, 145, 45, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (313803) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [55, 70, 35, 145, 18, 20, 148], ⟨areaIndex (1, 6, 9), true, ((mkRat (71757) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [160, 40, 36, 34, 2, 112, 166], ⟨areaIndex (0, 2, 8), true, ((mkRat (195591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [160, 40, 36, 34, 19, 141], ⟨areaIndex (1, 3, 8), true, ((mkRat (214837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [160, 40, 36, 34, 18, 148, 168], ⟨areaIndex (1, 6, 8), true, ((mkRat (148447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [160, 40, 36, 34, 31, 145], ⟨areaIndex (3, 4, 8), true, ((mkRat (202089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [160, 40, 36, 34, 146, 157, 158], ⟨areaIndex (4, 6, 8), true, ((mkRat (98031) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [160, 40, 36, 34, 55, 156], ⟨areaIndex (4, 7, 8), false, ((mkRat (103467) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [174, 40, 39, 70, 66, 19, 170], ⟨areaIndex (1, 3, 9), true, ((mkRat (271409) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [158, 164, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (61859) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [27, 161, 157], ⟨areaIndex (2, 4, 7), true, ((mkRat (695727) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [27, 162, 173], ⟨areaIndex (2, 4, 8), true, ((mkRat (507343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [84, 13, 164, 14, 167], ⟨areaIndex (0, 6, 7), true, ((mkRat (144019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [145, 0, 22, 7, 167], ⟨areaIndex (1, 3, 4), true, ((mkRat (10701) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [172, 176, 39, 7, 165], ⟨areaIndex (3, 4, 9), true, ((mkRat (54849) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [180, 13, 20, 153, 18, 176, 100], ⟨areaIndex (3, 4, 6), true, ((mkRat (35069) 200000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 4 6), [154, 13, 182, 166, 27, 153, 167], ⟨areaIndex (2, 3, 6), true, ((mkRat (226601) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 149, 84, 18, 85, 20, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (294309) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [184, 3, 179, 15, 1, 27, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (112991) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [163, 3, 179, 154, 85, 27, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (361053) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [159, 3, 122, 27, 13, 178, 101], ⟨areaIndex (0, 6, 8), true, ((mkRat (111847) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [2, 70, 154, 14, 3, 35, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (42627) 250000))⟩⟩,
    ⟨.relation (.six 8 9 2 3 4 7), [154, 40, 177, 36, 155, 39, 55], ⟨areaIndex (2, 8, 9), true, ((mkRat (84533) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [181, 7, 167], ⟨areaIndex (0, 3, 9), true, ((mkRat (539963) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [183, 27, 182], ⟨areaIndex (2, 3, 4), true, ((mkRat (247473) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [191, 53, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (18149) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [55, 181, 35], ⟨areaIndex (4, 7, 9), false, ((mkRat (154509) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [41, 18, 186, 185, 84, 21, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (305841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [99, 171, 187, 185, 176, 22, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (165583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [45, 182, 164, 186, 122, 36, 39], ⟨areaIndex (6, 8, 9), true, ((mkRat (125699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, true⟩, [47, 70, 14, 176, 46, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (202943) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 7, false⟩, [167, 195, 13, 164, 112, 177, 188], ⟨areaIndex (2, 6, 7), true, ((mkRat (75263) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 8, false⟩, [167, 195, 13, 164, 169, 178, 189], ⟨areaIndex (2, 6, 8), true, ((mkRat (22619) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [167, 195, 13, 164, 85, 31, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (459697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 4, true⟩, [52, 182, 27, 183, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (120813) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [55, 91, 34, 172, 45, 47], ⟨areaIndex (0, 4, 8), false, ((mkRat (107013) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 70, 35, 181, 2, 3, 112], ⟨areaIndex (0, 2, 9), true, ((mkRat (277379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [55, 70, 35, 181, 45, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (62643) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [55, 70, 35, 181, 18, 20, 184], ⟨areaIndex (1, 6, 9), true, ((mkRat (147701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [197, 40, 36, 34, 2, 112, 203], ⟨areaIndex (0, 2, 8), true, ((mkRat (49697) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [197, 40, 36, 34, 19, 175], ⟨areaIndex (1, 3, 8), true, ((mkRat (110601) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [197, 40, 36, 34, 18, 184, 205], ⟨areaIndex (1, 6, 8), true, ((mkRat (151659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [197, 40, 36, 34, 31, 181], ⟨areaIndex (3, 4, 8), true, ((mkRat (52321) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [197, 40, 36, 34, 182, 194, 195], ⟨areaIndex (4, 6, 8), true, ((mkRat (49989) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [197, 40, 36, 34, 55, 193], ⟨areaIndex (4, 7, 8), false, ((mkRat (63527) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [211, 40, 39, 70, 180, 19, 207], ⟨areaIndex (1, 3, 9), true, ((mkRat (138393) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [195, 201, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (500209) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [27, 198, 194], ⟨areaIndex (2, 4, 7), true, ((mkRat (699893) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [27, 199, 210], ⟨areaIndex (2, 4, 8), true, ((mkRat (259573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [84, 13, 201, 14, 204], ⟨areaIndex (0, 6, 7), true, ((mkRat (144367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [181, 0, 22, 7, 204], ⟨areaIndex (1, 3, 4), true, ((mkRat (173337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [209, 213, 39, 7, 202], ⟨areaIndex (3, 4, 9), true, ((mkRat (225283) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [217, 13, 20, 190, 18, 213, 100], ⟨areaIndex (3, 4, 6), true, ((mkRat (178533) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 4 6), [191, 13, 219, 203, 27, 190, 204], ⟨areaIndex (2, 3, 6), true, ((mkRat (29087) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 185, 84, 18, 85, 20, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (59161) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [221, 3, 216, 15, 1, 27, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (28339) 125000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [200, 3, 216, 191, 85, 27, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (364149) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [196, 3, 122, 27, 13, 215, 101], ⟨areaIndex (0, 6, 8), true, ((mkRat (112893) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [2, 70, 191, 14, 3, 35, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (171131) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 2 3 4 7), [191, 40, 214, 36, 192, 39, 55], ⟨areaIndex (2, 8, 9), true, ((mkRat (171071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [218, 7, 204], ⟨areaIndex (0, 3, 9), true, ((mkRat (273513) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [220, 27, 219], ⟨areaIndex (2, 3, 4), true, ((mkRat (504229) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [228, 53, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (299667) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [55, 218, 35], ⟨areaIndex (4, 7, 9), false, ((mkRat (303131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [41, 18, 223, 222, 84, 21, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (3829) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [99, 208, 224, 222, 213, 22, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (84069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [45, 219, 201, 223, 122, 36, 39], ⟨areaIndex (6, 8, 9), true, ((mkRat (126293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, true⟩, [47, 70, 14, 213, 46, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (400549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 7, false⟩, [204, 232, 13, 201, 112, 214, 225], ⟨areaIndex (2, 6, 7), true, ((mkRat (151547) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 8, false⟩, [204, 232, 13, 201, 206, 215, 226], ⟨areaIndex (2, 6, 8), true, ((mkRat (46037) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [204, 232, 13, 201, 85, 31, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (461879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 4, true⟩, [52, 219, 27, 220, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (48719) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [55, 91, 34, 209, 2, 3, 112], ⟨areaIndex (0, 2, 8), true, ((mkRat (201223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [55, 91, 34, 209, 45, 47], ⟨areaIndex (0, 4, 8), false, ((mkRat (427703) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 70, 35, 218, 2, 3, 112], ⟨areaIndex (0, 2, 9), true, ((mkRat (279401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [55, 70, 35, 218, 45, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (625859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [55, 70, 35, 218, 18, 20, 221], ⟨areaIndex (1, 6, 9), true, ((mkRat (74793) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [234, 40, 36, 34, 19, 212], ⟨areaIndex (1, 3, 8), true, ((mkRat (112699) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [234, 40, 36, 34, 18, 221, 243], ⟨areaIndex (1, 6, 8), true, ((mkRat (6129) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [234, 40, 36, 34, 31, 218], ⟨areaIndex (3, 4, 8), true, ((mkRat (667) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [234, 40, 36, 34, 219, 231, 232], ⟨areaIndex (4, 6, 8), true, ((mkRat (101317) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [234, 40, 36, 34, 55, 230], ⟨areaIndex (4, 7, 8), false, ((mkRat (502863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [248, 40, 39, 70, 217, 19, 244], ⟨areaIndex (1, 3, 9), true, ((mkRat (140027) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [232, 238, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (504733) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [242, 232, 13], ⟨areaIndex (0, 4, 6), false, ((mkRat (364721) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [27, 235, 231], ⟨areaIndex (2, 4, 7), true, ((mkRat (351207) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [27, 236, 247], ⟨areaIndex (2, 4, 8), true, ((mkRat (525819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [84, 13, 238, 14, 242], ⟨areaIndex (0, 6, 7), true, ((mkRat (18099) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [27, 0, 20, 3, 251], ⟨areaIndex (1, 2, 4), true, ((mkRat (3197) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [218, 0, 22, 7, 242], ⟨areaIndex (1, 3, 4), true, ((mkRat (17437) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [246, 250, 39, 7, 240], ⟨areaIndex (3, 4, 9), true, ((mkRat (114513) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [256, 13, 20, 227, 18, 250, 100], ⟨areaIndex (3, 4, 6), true, ((mkRat (180389) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 4 6), [228, 13, 258, 241, 27, 227, 242], ⟨areaIndex (2, 3, 6), true, ((mkRat (118371) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 222, 84, 18, 85, 20, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (296317) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [257, 222, 250, 18, 227, 20, 45], ⟨areaIndex (1, 6, 9), true, ((mkRat (151293) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [260, 3, 254, 255, 1, 27, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (56787) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [237, 3, 254, 228, 85, 27, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (366871) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [233, 3, 122, 27, 13, 253, 101], ⟨areaIndex (0, 6, 8), true, ((mkRat (227339) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [2, 70, 228, 14, 3, 35, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (172003) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 2 3 4 7), [228, 40, 252, 36, 229, 39, 55], ⟨areaIndex (2, 8, 9), true, ((mkRat (347) 2000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [257, 7, 242], ⟨areaIndex (0, 3, 9), true, ((mkRat (27567) 50000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [259, 27, 258], ⟨areaIndex (2, 3, 4), true, ((mkRat (510131) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [268, 53, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (305569) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [55, 257, 35], ⟨areaIndex (4, 7, 9), false, ((mkRat (74847) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [41, 18, 263, 262, 84, 21, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (153303) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [99, 245, 264, 262, 250, 22, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (84879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [45, 258, 238, 263, 122, 36, 39], ⟨areaIndex (6, 8, 9), true, ((mkRat (126639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, true⟩, [47, 70, 14, 250, 46, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (15841) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 7, false⟩, [242, 272, 13, 238, 112, 252, 265], ⟨areaIndex (2, 6, 7), true, ((mkRat (304611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 8, false⟩, [242, 272, 13, 238, 239, 253, 266], ⟨areaIndex (2, 6, 8), true, ((mkRat (58343) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [242, 272, 13, 238, 85, 31, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (92643) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [51, 35, 25, 249, 255, 52, 53], ⟨areaIndex (2, 4, 9), false, ((mkRat (55531) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 4, true⟩, [52, 258, 27, 259, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (122371) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [55, 91, 34, 246, 2, 3, 112], ⟨areaIndex (0, 2, 8), true, ((mkRat (4053) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [55, 91, 34, 246, 45, 47], ⟨areaIndex (0, 4, 8), false, ((mkRat (855003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 70, 35, 257, 2, 3, 112], ⟨areaIndex (0, 2, 9), true, ((mkRat (280687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [55, 70, 35, 257, 45, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (78187) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [274, 40, 36, 34, 19, 249], ⟨areaIndex (1, 3, 8), true, ((mkRat (11437) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [274, 40, 36, 34, 18, 260, 261], ⟨areaIndex (1, 6, 8), true, ((mkRat (77217) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [274, 40, 36, 34, 31, 257], ⟨areaIndex (3, 4, 8), true, ((mkRat (216757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [274, 40, 36, 34, 258, 271, 272], ⟨areaIndex (4, 6, 8), true, ((mkRat (204391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [274, 40, 36, 34, 55, 270], ⟨areaIndex (4, 7, 8), false, ((mkRat (99701) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [288, 40, 39, 70, 256, 19, 284], ⟨areaIndex (1, 3, 9), true, ((mkRat (141147) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [272, 279, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (203) 400))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [283, 272, 13], ⟨areaIndex (0, 4, 6), false, ((mkRat (181369) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [27, 275, 271], ⟨areaIndex (2, 4, 7), true, ((mkRat (704217) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [27, 276, 287], ⟨areaIndex (2, 4, 8), true, ((mkRat (530763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [84, 13, 279, 14, 283], ⟨areaIndex (0, 6, 7), true, ((mkRat (72523) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [27, 0, 20, 3, 291], ⟨areaIndex (1, 2, 4), true, ((mkRat (128579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [257, 0, 22, 7, 283], ⟨areaIndex (1, 3, 4), true, ((mkRat (43757) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [286, 290, 39, 7, 281], ⟨areaIndex (3, 4, 9), true, ((mkRat (231793) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [296, 13, 20, 267, 18, 290, 100], ⟨areaIndex (3, 4, 6), true, ((mkRat (22691) 125000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 4 6), [268, 13, 298, 282, 27, 267, 283], ⟨areaIndex (2, 3, 6), true, ((mkRat (239281) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 262, 84, 18, 85, 20, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (296623) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [297, 262, 290, 18, 267, 20, 45], ⟨areaIndex (1, 6, 9), true, ((mkRat (76347) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [300, 3, 294, 295, 1, 27, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (56859) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [277, 3, 294, 268, 85, 27, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (368573) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [273, 3, 122, 27, 13, 293, 278], ⟨areaIndex (0, 6, 8), true, ((mkRat (45707) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [2, 70, 268, 14, 3, 35, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (86279) 500000))⟩⟩,
    ⟨.relation (.six 8 9 2 3 4 7), [268, 40, 292, 36, 269, 39, 55], ⟨areaIndex (2, 8, 9), true, ((mkRat (175067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [301, 302, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (47313) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [297, 7, 283], ⟨areaIndex (0, 3, 9), true, ((mkRat (55447) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [299, 27, 298], ⟨areaIndex (2, 3, 4), true, ((mkRat (513809) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [309, 53, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (309247) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [55, 297, 35], ⟨areaIndex (4, 7, 9), false, ((mkRat (296621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [41, 18, 303, 302, 84, 21, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (153397) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [99, 285, 304, 302, 290, 22, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (170883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [45, 298, 279, 303, 122, 36, 39], ⟨areaIndex (6, 8, 9), true, ((mkRat (31713) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, true⟩, [47, 70, 14, 290, 46, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (196629) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 7, false⟩, [283, 313, 13, 279, 112, 292, 305], ⟨areaIndex (2, 6, 7), true, ((mkRat (305633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 8, false⟩, [283, 313, 13, 279, 280, 293, 306], ⟨areaIndex (2, 6, 8), true, ((mkRat (7359) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [283, 313, 13, 279, 85, 31, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (92827) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [51, 35, 25, 289, 295, 52, 53], ⟨areaIndex (2, 4, 9), false, ((mkRat (555093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 4, true⟩, [52, 298, 27, 299, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (49089) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [55, 91, 34, 286, 2, 3, 112], ⟨areaIndex (0, 2, 8), true, ((mkRat (20379) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [55, 91, 34, 286, 45, 47], ⟨areaIndex (0, 4, 8), false, ((mkRat (854681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 70, 35, 297, 2, 3, 112], ⟨areaIndex (0, 2, 9), true, ((mkRat (281637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [55, 70, 35, 297, 45, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (625227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [315, 40, 36, 34, 19, 289], ⟨areaIndex (1, 3, 8), true, ((mkRat (230879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [315, 40, 36, 34, 18, 300, 301], ⟨areaIndex (1, 6, 8), true, ((mkRat (15527) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [315, 40, 36, 34, 31, 297], ⟨areaIndex (3, 4, 8), true, ((mkRat (218937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [315, 40, 36, 34, 298, 312, 313], ⟨areaIndex (4, 6, 8), true, ((mkRat (205541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [315, 40, 36, 34, 55, 311], ⟨areaIndex (4, 7, 8), false, ((mkRat (495677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [329, 40, 39, 70, 296, 19, 325], ⟨areaIndex (1, 3, 9), true, ((mkRat (56749) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [313, 320, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (31833) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [324, 313, 13], ⟨areaIndex (0, 4, 6), false, ((mkRat (5646) 15625))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [27, 316, 312], ⟨areaIndex (2, 4, 7), true, ((mkRat (705427) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [27, 317, 328], ⟨areaIndex (2, 4, 8), true, ((mkRat (534029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [84, 13, 320, 14, 324], ⟨areaIndex (0, 6, 7), true, ((mkRat (145213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [27, 0, 20, 3, 332], ⟨areaIndex (1, 2, 4), true, ((mkRat (5163) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [297, 0, 22, 7, 324], ⟨areaIndex (1, 3, 4), true, ((mkRat (35103) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [327, 331, 39, 7, 322], ⟨areaIndex (3, 4, 9), true, ((mkRat (233643) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 6), [336, 13, 27, 307, 20, 323, 324], ⟨areaIndex (1, 2, 6), true, ((mkRat (131467) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [337, 13, 20, 308, 18, 331, 100], ⟨areaIndex (3, 4, 6), true, ((mkRat (182329) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 4 6), [309, 13, 340, 323, 27, 308, 324], ⟨areaIndex (2, 3, 6), true, ((mkRat (241033) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 302, 84, 18, 85, 20, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (11873) 40000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [338, 302, 331, 18, 308, 20, 45], ⟨areaIndex (1, 6, 9), true, ((mkRat (153653) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [342, 3, 335, 336, 1, 27, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (14227) 62500))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [318, 3, 335, 309, 85, 27, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (369681) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [314, 3, 122, 27, 13, 334, 319], ⟨areaIndex (0, 6, 8), true, ((mkRat (14333) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [2, 70, 309, 14, 3, 35, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (172903) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 2 3 4 7), [309, 40, 333, 36, 310, 39, 55], ⟨areaIndex (2, 8, 9), true, ((mkRat (88027) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [343, 344, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (94857) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [338, 7, 324], ⟨areaIndex (0, 3, 9), true, ((mkRat (556589) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [341, 27, 340], ⟨areaIndex (2, 3, 4), true, ((mkRat (258181) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [351, 53, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (1559) 5000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [55, 338, 35], ⟨areaIndex (4, 7, 9), false, ((mkRat (294771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [99, 326, 346, 344, 331, 22, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (3433) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [45, 340, 320, 345, 122, 36, 39], ⟨areaIndex (6, 8, 9), true, ((mkRat (127001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, true⟩, [47, 70, 14, 331, 46, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (39143) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 7, false⟩, [324, 354, 13, 320, 112, 333, 347], ⟨areaIndex (2, 6, 7), true, ((mkRat (38289) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 8, false⟩, [324, 354, 13, 320, 321, 334, 348], ⟨areaIndex (2, 6, 8), true, ((mkRat (47383) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [324, 354, 13, 320, 85, 31, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (464769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [50, 341, 18, 339, 21, 333, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (30703) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [51, 35, 25, 330, 336, 52, 53], ⟨areaIndex (2, 4, 9), false, ((mkRat (554939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 4, true⟩, [52, 340, 27, 341, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (12297) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [55, 91, 34, 327, 2, 3, 112], ⟨areaIndex (0, 2, 8), true, ((mkRat (102269) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [55, 91, 34, 327, 45, 47], ⟨areaIndex (0, 4, 8), false, ((mkRat (854469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 70, 35, 338, 2, 3, 112], ⟨areaIndex (0, 2, 9), true, ((mkRat (8821) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [55, 70, 35, 338, 45, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (78131) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [356, 40, 36, 34, 19, 330], ⟨areaIndex (1, 3, 8), true, ((mkRat (116151) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [356, 40, 36, 34, 18, 342, 343], ⟨areaIndex (1, 6, 8), true, ((mkRat (155837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [356, 40, 36, 34, 31, 338], ⟨areaIndex (3, 4, 8), true, ((mkRat (220399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [356, 40, 36, 34, 340, 360, 354], ⟨areaIndex (4, 6, 8), true, ((mkRat (12897) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [356, 40, 36, 34, 55, 353], ⟨areaIndex (4, 7, 8), false, ((mkRat (493781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [371, 40, 39, 70, 337, 19, 367], ⟨areaIndex (1, 3, 9), true, ((mkRat (284749) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [354, 362, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (51059) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [366, 354, 13], ⟨areaIndex (0, 4, 6), false, ((mkRat (180199) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [27, 357, 360], ⟨areaIndex (2, 4, 7), true, ((mkRat (353171) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [27, 358, 370], ⟨areaIndex (2, 4, 8), true, ((mkRat (536267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [84, 13, 362, 14, 366], ⟨areaIndex (0, 6, 7), true, ((mkRat (9083) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [27, 0, 20, 3, 374], ⟨areaIndex (1, 2, 4), true, ((mkRat (64707) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [338, 0, 22, 7, 366], ⟨areaIndex (1, 3, 4), true, ((mkRat (1099) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [31, 362, 340, 84, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (307089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [369, 373, 39, 7, 364], ⟨areaIndex (3, 4, 9), true, ((mkRat (117449) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 6), [378, 13, 27, 349, 20, 365, 366], ⟨areaIndex (1, 2, 6), true, ((mkRat (65911) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [379, 13, 20, 350, 18, 373, 100], ⟨areaIndex (3, 4, 6), true, ((mkRat (91437) 500000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 4 6), [351, 13, 383, 365, 27, 350, 366], ⟨areaIndex (2, 3, 6), true, ((mkRat (60557) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 344, 84, 18, 85, 20, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (148481) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [381, 344, 373, 18, 350, 20, 45], ⟨areaIndex (1, 6, 9), true, ((mkRat (30861) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [385, 3, 377, 378, 1, 27, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (113883) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [359, 3, 377, 351, 85, 27, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (23153) 62500))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [355, 3, 122, 27, 13, 376, 361], ⟨areaIndex (0, 6, 8), true, ((mkRat (229877) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [2, 70, 351, 14, 3, 35, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (173143) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 2 3 4 7), [351, 40, 375, 36, 352, 39, 55], ⟨areaIndex (2, 8, 9), true, ((mkRat (44187) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [351, 44, 45], ⟨areaIndex (0, 2, 4), false, ((mkRat (682061) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [381, 7, 366], ⟨areaIndex (0, 3, 9), true, ((mkRat (558023) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [384, 27, 383], ⟨areaIndex (2, 3, 4), true, ((mkRat (259051) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [394, 53, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (15677) 50000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [27, 357, 380], ⟨areaIndex (2, 4, 7), true, ((mkRat (706401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [99, 368, 389, 387, 373, 22, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (172177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [45, 383, 362, 388, 122, 36, 39], ⟨areaIndex (6, 8, 9), true, ((mkRat (127103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, true⟩, [47, 70, 14, 373, 46, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (48771) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 7, false⟩, [366, 397, 13, 362, 112, 396, 390], ⟨areaIndex (2, 6, 7), true, ((mkRat (767) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 8, false⟩, [366, 397, 13, 362, 363, 376, 391], ⟨areaIndex (2, 6, 8), true, ((mkRat (47579) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [366, 397, 13, 362, 85, 31, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (465203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [50, 384, 18, 382, 21, 396, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (307509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [51, 35, 25, 372, 378, 52, 53], ⟨areaIndex (2, 4, 9), false, ((mkRat (554833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 2, true⟩, [52, 383, 27, 384, 44, 392], ⟨areaIndex (0, 2, 6), false, ((mkRat (85383) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 4, true⟩, [52, 383, 27, 384, 3, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (61569) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 2, 7, true⟩, [52, 383, 27, 384, 395, 53], ⟨areaIndex (2, 6, 7), false, ((mkRat (119919) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [55, 91, 34, 369, 45, 47], ⟨areaIndex (0, 4, 8), false, ((mkRat (106791) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 70, 35, 381, 2, 3, 112], ⟨areaIndex (0, 2, 9), true, ((mkRat (282703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [55, 70, 35, 381, 45, 47], ⟨areaIndex (0, 4, 9), false, ((mkRat (312463) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [399, 40, 36, 34, 18, 385, 386], ⟨areaIndex (1, 6, 8), true, ((mkRat (39057) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [399, 40, 36, 34, 31, 381], ⟨areaIndex (3, 4, 8), true, ((mkRat (221411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [399, 40, 36, 34, 383, 403, 397], ⟨areaIndex (4, 6, 8), true, ((mkRat (25873) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [397, 406, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (511453) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [410, 397, 13], ⟨areaIndex (0, 4, 6), false, ((mkRat (359749) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [27, 401, 413], ⟨areaIndex (2, 4, 8), true, ((mkRat (537879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [84, 13, 406, 14, 410], ⟨areaIndex (0, 6, 7), true, ((mkRat (145407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [27, 0, 20, 3, 415], ⟨areaIndex (1, 2, 4), true, ((mkRat (129647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [381, 0, 22, 7, 410], ⟨areaIndex (1, 3, 4), true, ((mkRat (176061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [31, 406, 383, 84, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (307727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [412, 414, 39, 7, 408], ⟨areaIndex (3, 4, 9), true, ((mkRat (47153) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [419, 13, 20, 393, 18, 414, 100], ⟨areaIndex (3, 4, 6), true, ((mkRat (36649) 200000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 4 6), [394, 13, 422, 409, 27, 393, 410], ⟨areaIndex (2, 3, 6), true, ((mkRat (121521) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 387, 84, 18, 85, 20, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (9283) 31250))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [421, 387, 414, 18, 393, 20, 45], ⟨areaIndex (1, 6, 9), true, ((mkRat (2418) 15625))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [424, 3, 417, 418, 1, 27, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (227857) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [402, 3, 417, 394, 85, 27, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (92743) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [398, 3, 122, 27, 13, 416, 404], ⟨areaIndex (0, 6, 8), true, ((mkRat (115133) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [2, 70, 394, 14, 3, 35, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (173307) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 427, 426], ⟨areaIndex (0, 1, 3), true, ((mkRat (691829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [411, 426, 428], ⟨areaIndex (0, 1, 8), true, ((mkRat (614351) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [425, 426, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (475609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [394, 44, 45], ⟨areaIndex (0, 2, 4), false, ((mkRat (680321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [407, 405, 417], ⟨areaIndex (0, 2, 7), false, ((mkRat (23787) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [413, 406, 428], ⟨areaIndex (0, 4, 8), true, ((mkRat (341763) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [423, 27, 422], ⟨areaIndex (2, 3, 4), true, ((mkRat (519287) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [436, 53, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (12589) 40000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [27, 400, 420], ⟨areaIndex (2, 4, 7), true, ((mkRat (707527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [99, 411, 428, 426, 414, 22, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (172539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [45, 422, 406, 427, 84, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (308001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, true⟩, [47, 70, 14, 414, 46, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (77861) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 7, false⟩, [410, 439, 13, 406, 112, 438, 429], ⟨areaIndex (2, 6, 7), true, ((mkRat (153601) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [410, 439, 13, 406, 85, 31, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (465501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 2, false⟩, [53, 440, 442, 27, 3, 112], ⟨areaIndex (0, 2, 6), true, ((mkRat (17799) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [441, 40, 36, 34, 31, 421], ⟨areaIndex (3, 4, 8), true, ((mkRat (222109) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 434 (0, 2, 7) true, [((mkRat (23787) 31250), []), (-1, [1, 9])]⟩,
    ⟨.endpoint 433 (0, 2, 4) true, [((mkRat (680321) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 430 (0, 1, 3) false, [((mkRat (-691829) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 7) false, [((mkRat (-347) 500), []), (1, [0, 8])]⟩,
    ⟨.endpoint 437 (2, 3, 7) true, [((mkRat (-12589) 40000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 436 (2, 3, 4) true, [((mkRat (480713) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 423 (2, 3, 6) true, [((mkRat (-121521) 500000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 444 (0, 2, 6) true, [((mkRat (-17799) 100000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 443 (3, 6, 7) false, [((mkRat (-465501) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 440 (4, 6, 7) true, [((mkRat (-308001) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 426 (0, 1, 6) false, [((mkRat (-227857) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 91 (4, 7, 8) false, [((mkRat (-17919) 62500), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 445 (3, 4, 8) false, [((mkRat (-1222109) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 431 (0, 1, 8) false, [((mkRat (-614351) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 70 (4, 7, 9) false, [((mkRat (-3147) 31250), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 421 (3, 4, 9) false, [((mkRat (-247153) 200000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 432 (0, 1, 9) false, [((mkRat (-475609) 1000000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 36 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 417 (0, 6, 7) false, [((mkRat (-145407) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 428 (0, 6, 8) false, [((mkRat (-115133) 500000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 18 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 25 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 27 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 427 (0, 3, 6) true, [((mkRat (-92743) 250000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 435 (0, 4, 8) false, [((mkRat (-341763) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 414 (0, 4, 9) false, [((mkRat (-511453) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 416 (2, 4, 8) false, [((mkRat (-537879) 1000000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 31 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 21 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 34 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 35 (3, 7, 9) true, [((mkRat (-279) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 13 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 39 (4, 8, 9) true, [((mkRat (-93) 1000), []), (1, [3, 11]), (-1, [3, 13]), (-1, [10]), (1, [10, 13]), (-1, [11, 12]), (1, [12])]⟩],
    [⟨0, 1, false, ((mkRat (871137) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (680321) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (691829) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (347) 500))⟩,
    ⟨4, 1, false, ((mkRat (132799) 200000))⟩,
    ⟨5, 1, false, ((mkRat (148127) 250000))⟩,
    ⟨6, 7, true, ((mkRat (5971) 20000))⟩,
    ⟨7, 7, true, ((mkRat (300401) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (481949) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (657229) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (248537) 1000000))⟩,
    ⟨11, 11, false, ((mkRat (680931) 1000000))⟩,
    ⟨12, 10, true, ((mkRat (667689) 1000000))⟩,
    ⟨12, 11, true, ((mkRat (226057) 500000))⟩,
    ⟨13, 10, true, ((mkRat (67011) 100000))⟩,
    ⟨14, 13, false, ((mkRat (110991) 125000))⟩,
    ⟨15, 12, true, ((mkRat (47589) 100000))⟩,
    ⟨15, 13, true, ((mkRat (337157) 500000))⟩,
    ⟨16, 12, true, ((mkRat (20751) 40000))⟩,
    ⟨17, 10, true, ((mkRat (135111) 200000))⟩,
    ⟨18, 7, true, ((mkRat (181287) 500000))⟩,
    ⟨19, 7, true, ((mkRat (382187) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (163129) 250000))⟩,
    ⟨21, 13, false, ((mkRat (220291) 250000))⟩,
    ⟨22, 6, true, ((mkRat (301141) 1000000))⟩,
    ⟨23, 7, true, ((mkRat (401519) 1000000))⟩,
    ⟨24, 10, true, ((mkRat (729387) 1000000))⟩,
    ⟨25, 12, true, ((mkRat (289927) 500000))⟩,
    ⟨26, 10, true, ((mkRat (368647) 500000))⟩,
    ⟨27, 2, true, ((mkRat (156959) 1000000))⟩,
    ⟨28, 3, false, ((mkRat (17679) 100000))⟩,
    ⟨28, 8, true, ((mkRat (115581) 125000))⟩,
    ⟨28, 9, true, ((mkRat (116163) 125000))⟩,
    ⟨29, 0, false, ((mkRat (904483) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (55979) 125000))⟩,
    ⟨30, 10, false, ((mkRat (444843) 500000))⟩,
    ⟨12, 11, true, ((mkRat (507639) 1000000))⟩,
    ⟨31, 12, false, ((mkRat (10454) 15625))⟩,
    ⟨15, 13, true, ((mkRat (364917) 500000))⟩,
    ⟨16, 0, true, ((mkRat (142173) 200000))⟩,
    ⟨17, 10, true, ((mkRat (389029) 500000))⟩,
    ⟨17, 11, true, ((mkRat (21149) 40000))⟩,
    ⟨18, 7, true, ((mkRat (212629) 500000))⟩,
    ⟨19, 7, true, ((mkRat (21889) 50000))⟩,
    ⟨32, 7, true, ((mkRat (233749) 500000))⟩,
    ⟨20, 7, false, ((mkRat (607663) 1000000))⟩,
    ⟨21, 13, false, ((mkRat (87539) 100000))⟩,
    ⟨22, 6, true, ((mkRat (157457) 500000))⟩,
    ⟨25, 12, true, ((mkRat (117097) 200000))⟩,
    ⟨33, 3, true, ((mkRat (102821) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (5921) 10000))⟩,
    ⟨28, 2, false, ((mkRat (45293) 200000))⟩,
    ⟨28, 8, true, ((mkRat (926031) 1000000))⟩,
    ⟨28, 9, true, ((mkRat (465247) 500000))⟩,
    ⟨29, 0, false, ((mkRat (226077) 250000))⟩,
    ⟨11, 11, false, ((mkRat (680439) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (730717) 1000000))⟩,
    ⟨34, 13, true, ((mkRat (742531) 1000000))⟩,
    ⟨17, 10, true, ((mkRat (788257) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (268577) 500000))⟩,
    ⟨32, 6, false, ((mkRat (422287) 1000000))⟩,
    ⟨32, 7, true, ((mkRat (488499) 1000000))⟩,
    ⟨20, 0, true, ((mkRat (744697) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (298923) 500000))⟩,
    ⟨21, 13, false, ((mkRat (218833) 250000))⟩,
    ⟨22, 6, true, ((mkRat (63751) 200000))⟩,
    ⟨25, 12, true, ((mkRat (2939) 5000))⟩],
    [((mkRat (744697) 1000000), (mkRat (226077) 250000)), ((mkRat (6383) 15625), (mkRat (5921) 10000)), ((mkRat (156959) 1000000), (mkRat (45293) 200000)), ((mkRat (102821) 1000000), (mkRat (17679) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63751) 200000), (mkRat (422287) 1000000)), ((mkRat (488499) 1000000), (mkRat (298923) 500000)), ((mkRat (926031) 1000000), 1), ((mkRat (465247) 500000), 1), ((mkRat (788257) 1000000), (mkRat (444843) 500000)), ((mkRat (268577) 500000), (mkRat (680439) 1000000)), ((mkRat (2939) 5000), (mkRat (10454) 15625)), ((mkRat (742531) 1000000), (mkRat (218833) 250000))]⟩⟩

def mmpm_node_rmmmmpmmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-78573154909) 200000000000)),
    .box (0, 3, 8) true ((mkRat (-33567126001) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-1846916353) 3125000000)),
    .box (0, 4, 6) false ((mkRat (-10653090283) 50000000000)),
    .box (0, 4, 8) false ((mkRat (-66796218919) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-10826251393) 25000000000)),
    .box (0, 8, 9) true ((mkRat (-130053462883) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-464126412829) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-4357640807) 10000000000)),
    .box (1, 3, 8) true ((mkRat (-167160489651) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-1183295577) 5000000000)),
    .box (1, 6, 7) true ((mkRat (-48803075279) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-14056808933) 500000000000)),
    .box (1, 6, 9) true ((mkRat (-42702172079) 500000000000)),
    .box (1, 7, 8) false ((mkRat (-205960685827) 1000000000000)),
    .box (1, 8, 9) true ((mkRat (6170266911) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-20962121387) 50000000000)),
    .box (2, 4, 9) false ((mkRat (-30408054961) 100000000000)),
    .box (2, 6, 7) false ((mkRat (-239032513981) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-17613200553) 100000000000)),
    .box (2, 6, 9) false ((mkRat (-18881077603) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-123729900589) 1000000000000)),
    .box (2, 8, 9) true ((mkRat (-93288789683) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-50425873587) 500000000000)),
    .box (3, 6, 9) false ((mkRat (-72527394429) 500000000000)),
    .box (4, 6, 8) true ((mkRat (-31946817227) 250000000000)),
    .box (4, 6, 9) true ((mkRat (-102081448447) 1000000000000)),
    .box (6, 7, 8) false ((mkRat (-5087067693) 100000000000)),
    .box (6, 7, 9) true ((mkRat (26505610147) 500000000000)),
    .box (6, 8, 9) true ((mkRat (-32568977433) 1000000000000))],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (4753400951) 15625000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (47475178447) 200000000000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 2, 7) true, ((mkRat (2969671601) 7812500000))),
    (.floor (0, 2, 9) true, ((mkRat (4739575373) 15625000000))),
    (.floor (0, 3, 4) true, ((mkRat (19199265053) 20000000000))),
    (.floor (0, 3, 6) true, ((mkRat (78573154909) 200000000000))),
    (.floor (0, 3, 7) true, ((mkRat (704029) 1000000))),
    (.floor (0, 3, 9) true, ((mkRat (1846916353) 3125000000))),
    (.floor (0, 4, 7) false, ((mkRat (749241) 1000000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (33018295793) 250000000000))),
    (.floor (1, 2, 7) true, ((mkRat (765512811671) 1000000000000))),
    (.floor (1, 3, 4) true, ((mkRat (165388495103) 1000000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (47308664229) 100000000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (36018723157) 50000000000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (226077) 250000))),
    (.cap (0, 1, 7) false .box, ((mkRat (226077) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (983861318661) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (452162838213) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (592708220049) 1000000000000))),
    (.cap (0, 6, 7) false .box, ((mkRat (30124638503) 100000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (9803140631) 15625000000))),
    (.cap (1, 2, 9) true .box, ((mkRat (1158585253) 1953125000))),
    (.cap (1, 3, 7) true .box, ((mkRat (843041) 1000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (132143262463) 200000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (897179) 1000000))),
    (.cap (2, 4, 9) false .box, ((mkRat (132031278603) 250000000000))),
    (.cap (3, 4, 9) false .box, ((mkRat (365509809063) 1000000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (114863493209) 200000000000))),
    (.cap (3, 6, 9) false .box, ((mkRat (121493389) 320000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (1737507501) 5000000000))),
    (.cap (4, 6, 7) true .box, ((mkRat (458907955679) 1000000000000)))], #[⟨.relation (.fan (3, 7, 9) 8), [47, 27, 29], ⟨areaIndex (7, 8, 9), false, ((mkRat (80751) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [16, 9, 17, 8, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (85287) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [26, 9, 50, 10, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (19959) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [24, 8, 50, 5, 41], ⟨areaIndex (0, 4, 6), true, ((mkRat (30073) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [26, 52, 50, 12, 34], ⟨areaIndex (4, 6, 7), true, ((mkRat (299601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 7⟩), [26, 18, 50, 19, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (17521) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 9⟩), [21, 13, 2, 31, 37], ⟨areaIndex (1, 6, 9), true, ((mkRat (79707) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 9⟩), [51, 13, 9, 31, 46], ⟨areaIndex (0, 6, 7), true, ((mkRat (48503) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 9⟩), [53, 13, 52, 31, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (41691) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [26, 22, 28, 19, 40], ⟨areaIndex (4, 7, 9), true, ((mkRat (13417) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 7⟩), [28, 13, 11, 31, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (213111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [28, 30, 29, 58, 49], ⟨areaIndex (3, 4, 9), true, ((mkRat (222469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [28, 30, 29, 58, 44], ⟨areaIndex (7, 8, 9), true, ((mkRat (49149) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [14, 56, 24, 3, 18, 6, 35], ⟨areaIndex (1, 2, 6), true, ((mkRat (27759) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [54, 56, 18, 10, 17, 12, 33], ⟨areaIndex (3, 4, 6), true, ((mkRat (37409) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [54, 59, 60, 3, 20, 10, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (142209) 500000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 4 6), [23, 13, 63, 7, 24, 11, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (262689) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 9), [31, 0, 59, 62, 13, 15, 39], ⟨areaIndex (0, 6, 7), true, ((mkRat (217573) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [26, 2, 12, 17, 10, 18, 34], ⟨areaIndex (1, 6, 7), true, ((mkRat (76203) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [67, 5, 66, 14, 3, 24, 42], ⟨areaIndex (0, 1, 6), true, ((mkRat (242757) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 9), [31, 5, 59, 24, 13, 25, 43], ⟨areaIndex (0, 6, 7), true, ((mkRat (118159) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 4 7), [5, 31, 25, 13, 6, 57, 35], ⟨areaIndex (2, 6, 9), true, ((mkRat (18619) 100000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 31, 26, 13, 10, 57, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (299919) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 58, 23, 59, 5, 28, 34], ⟨areaIndex (2, 7, 9), true, ((mkRat (14279) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [55, 68, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (495171) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [26, 8, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (749637) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [45, 74, 69], ⟨areaIndex (0, 3, 6), true, ((mkRat (411637) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [35, 52, 69], ⟨areaIndex (4, 6, 7), false, ((mkRat (13357) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [57, 52, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (125087) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [22, 55, 31], ⟨areaIndex (1, 6, 7), true, ((mkRat (172707) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [65, 24, 63], ⟨areaIndex (2, 3, 4), true, ((mkRat (271367) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [79, 42, 26], ⟨areaIndex (2, 3, 7), true, ((mkRat (67911) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [24, 70, 57], ⟨areaIndex (2, 4, 9), true, ((mkRat (222977) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [81, 72, 58], ⟨areaIndex (2, 4, 7), true, ((mkRat (390877) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 29, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (142149) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [58, 57, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (3671) 10000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [76, 57, 31], ⟨areaIndex (4, 7, 9), false, ((mkRat (8383) 50000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [58, 76, 31], ⟨areaIndex (4, 6, 9), false, ((mkRat (14193) 62500))⟩⟩,
    ⟨.support (.relation (.supportPent (9, 4, 1, 6, 3) true)) ⟨areaIndex (3, 4, 9), areaIndex (3, 6, 9), areaIndex (4, 6, 9), (mkRat (1023) 1000)⟩, [86, 46], ⟨areaIndex (3, 4, 9), false, ((mkRat (180553) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 9) false)) ⟨areaIndex (3, 6, 9), areaIndex (3, 4, 9), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [71, 87], ⟨areaIndex (3, 4, 6), true, ((mkRat (194051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [32, 17, 75, 68, 77, 20, 60], ⟨areaIndex (4, 6, 9), true, ((mkRat (169647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 4, false⟩, [33, 78, 69, 68, 5, 14, 42], ⟨areaIndex (2, 4, 6), false, ((mkRat (64741) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [33, 22, 59, 73, 1, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (576293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 7, false⟩, [35, 84, 69, 52, 33, 19], ⟨areaIndex (1, 6, 7), false, ((mkRat (403113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [35, 84, 69, 52, 4, 79, 80], ⟨areaIndex (2, 3, 6), true, ((mkRat (276117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [35, 58, 59, 77, 6, 82], ⟨areaIndex (2, 7, 9), true, ((mkRat (114671) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 7, false⟩, [91, 89, 13, 52, 6, 82, 94], ⟨areaIndex (2, 6, 7), true, ((mkRat (362873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [38, 93, 17, 62, 20, 81, 60], ⟨areaIndex (4, 6, 9), true, ((mkRat (173959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [40, 83, 22, 64, 19, 26], ⟨areaIndex (4, 7, 9), true, ((mkRat (1349) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 4, false⟩, [92, 31, 22, 55, 14, 90, 42], ⟨areaIndex (2, 4, 9), false, ((mkRat (96523) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 4, true⟩, [41, 88, 24, 93, 5, 8], ⟨areaIndex (0, 4, 6), true, ((mkRat (2551) 10000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 7, true⟩, [42, 84, 95, 24, 6, 35], ⟨areaIndex (0, 6, 7), false, ((mkRat (71257) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 7, false⟩, [98, 96, 70, 24, 42, 85], ⟨areaIndex (4, 6, 7), false, ((mkRat (16419) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 6, false⟩, [101, 31, 97, 96, 99, 100], ⟨areaIndex (0, 6, 9), false, ((mkRat (17543) 200000))⟩⟩]⟩, .interval 13 102⟩

def mmpm_node_rmmmmpmmmStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]

def mmpm_node_rmmmmpmmmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmmmpmmmStage0SignData1 : List SignStep := (mmpm_node_rmmmmpmmmStage0.signs.drop 0).take 8
def mmpm_node_rmmmmpmmmStage0Facts1 : List SFact := mmpm_node_rmmmmpmmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmmStage0Facts0
theorem mmpm_node_rmmmmpmmmStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts0 mmpm_node_rmmmmpmmmStage0SignData1 = some mmpm_node_rmmmmpmmmStage0Facts1 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0SignData2 : List SignStep := (mmpm_node_rmmmmpmmmStage0.signs.drop 8).take 8
def mmpm_node_rmmmmpmmmStage0Facts2 : List SFact := mmpm_node_rmmmmpmmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmmStage0Facts1
theorem mmpm_node_rmmmmpmmmStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts1 mmpm_node_rmmmmpmmmStage0SignData2 = some mmpm_node_rmmmmpmmmStage0Facts2 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0SignData3 : List SignStep := (mmpm_node_rmmmmpmmmStage0.signs.drop 16).take 8
def mmpm_node_rmmmmpmmmStage0Facts3 : List SFact := mmpm_node_rmmmmpmmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmmStage0Facts2
theorem mmpm_node_rmmmmpmmmStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts2 mmpm_node_rmmmmpmmmStage0SignData3 = some mmpm_node_rmmmmpmmmStage0Facts3 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0SignData4 : List SignStep := (mmpm_node_rmmmmpmmmStage0.signs.drop 24).take 5
def mmpm_node_rmmmmpmmmStage0Facts4 : List SFact := mmpm_node_rmmmmpmmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmmStage0Facts3
theorem mmpm_node_rmmmmpmmmStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts3 mmpm_node_rmmmmpmmmStage0SignData4 = some mmpm_node_rmmmmpmmmStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts0 mmpm_node_rmmmmpmmmStage0.signs = some mmpm_node_rmmmmpmmmStage0Facts4 := by
  let chunks := mmpm_node_rmmmmpmmmStage0SignData1 ++ (mmpm_node_rmmmmpmmmStage0SignData2 ++ (mmpm_node_rmmmmpmmmStage0SignData3 ++ (mmpm_node_rmmmmpmmmStage0SignData4)))
  have hSteps : chunks = mmpm_node_rmmmmpmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts0 steps = some mmpm_node_rmmmmpmmmStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmpmmmStage0Signs1_checked (replaySigns_compose mmpm_node_rmmmmpmmmStage0Signs2_checked (replaySigns_compose mmpm_node_rmmmmpmmmStage0Signs3_checked (mmpm_node_rmmmmpmmmStage0Signs4_checked))))

theorem mmpm_node_rmmmmpmmmStage0Seeds0_checked :
    (listSlice mmpm_node_rmmmmpmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Seeds1_checked :
    (listSlice mmpm_node_rmmmmpmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Seeds2_checked :
    (listSlice mmpm_node_rmmmmpmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Seeds3_checked :
    (listSlice mmpm_node_rmmmmpmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Seeds4_checked :
    (listSlice mmpm_node_rmmmmpmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Seeds5_checked :
    (listSlice mmpm_node_rmmmmpmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Seeds6_checked :
    (listSlice mmpm_node_rmmmmpmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Seeds7_checked :
    (listSlice mmpm_node_rmmmmpmmmStage0.area.seeds (56,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Seeds_checked : mmpm_node_rmmmmpmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmmStage0Seeds0_checked, mmpm_node_rmmmmpmmmStage0Seeds1_checked, mmpm_node_rmmmmpmmmStage0Seeds2_checked, mmpm_node_rmmmmpmmmStage0Seeds3_checked, mmpm_node_rmmmmpmmmStage0Seeds4_checked, mmpm_node_rmmmmpmmmStage0Seeds5_checked, mmpm_node_rmmmmpmmmStage0Seeds6_checked, mmpm_node_rmmmmpmmmStage0Seeds7_checked]

def mmpm_node_rmmmmpmmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨27, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨28, true, ((mkRat (2334205653) 15625000000))⟩,
    ⟨29, true, ((mkRat (1847489137) 7812500000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (40383) 62500))⟩,
    ⟨39, true, ((mkRat (2636931043) 6250000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (63494660233) 500000000000))⟩,
    ⟨128, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (4784799299) 31250000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (916791) 1000000))⟩,
    ⟨17, false, ((mkRat (916791) 1000000))⟩,
    ⟨19, false, ((mkRat (19754095677) 31250000000))⟩,
    ⟨23, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (429705518171) 500000000000))⟩,
    ⟨49, false, ((mkRat (157695943359) 250000000000))⟩,
    ⟨123, false, ((mkRat (9926104287) 15625000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨234, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨247, false, ((mkRat (449281) 500000))⟩,
    ⟨249, false, ((mkRat (139071420861) 250000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (35264514971) 62500000000))⟩,
    ⟨478, false, ((mkRat (284982981829) 500000000000))⟩,
    ⟨46, false, ((mkRat (27799) 62500))⟩,
    ⟨349, false, ((mkRat (217707) 500000))⟩,
    ⟨36, true, ((mkRat (100999) 500000))⟩,
    ⟨67, true, ((mkRat (116031) 1000000))⟩,
    ⟨346, true, ((mkRat (129919) 1000000))⟩,
    ⟨139, true, ((mkRat (33211) 250000))⟩,
    ⟨138, true, ((mkRat (27257) 200000))⟩,
    ⟨348, true, ((mkRat (129717) 1000000))⟩,
    ⟨134, true, ((mkRat (6703) 40000))⟩,
    ⟨234, true, ((mkRat (317577) 1000000))⟩,
    ⟨46, true, ((mkRat (213569) 1000000))⟩,
    ⟨349, true, ((mkRat (36179) 250000))⟩,
    ⟨479, true, ((mkRat (3147) 31250))⟩,
    ⟨89, true, ((mkRat (149707) 1000000))⟩,
    ⟨167, true, ((mkRat (241187) 1000000))⟩,
    ⟨126, true, ((mkRat (123411) 1000000))⟩,
    ⟨346, true, ((mkRat (4911) 31250))⟩,
    ⟨139, true, ((mkRat (96617) 500000))⟩,
    ⟨268, true, ((mkRat (21013) 200000))⟩,
    ⟨236, true, ((mkRat (83971) 500000))⟩,
    ⟨469, true, ((mkRat (2927) 31250))⟩,
    ⟨16, true, ((mkRat (49469) 250000))⟩,
    ⟨36, true, ((mkRat (234723) 1000000))⟩,
    ⟨89, true, ((mkRat (65893) 250000))⟩,
    ⟨189, true, ((mkRat (2199) 20000))⟩,
    ⟨289, true, ((mkRat (31807) 250000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨49, true, ((mkRat (400233) 1000000))⟩,
    ⟨128, true, ((mkRat (80369) 250000))⟩,
    ⟨178, true, ((mkRat (5919) 20000))⟩,
    ⟨234, true, ((mkRat (209047) 500000))⟩,
    ⟨237, true, ((mkRat (53383) 250000))⟩,
    ⟨478, true, ((mkRat (17919) 62500))⟩,
    ⟨239, true, ((mkRat (190743) 1000000))⟩,
    ⟨469, true, ((mkRat (4229) 31250))⟩,
    ⟨268, true, ((mkRat (79533) 500000))⟩,
    ⟨379, false, ((mkRat (20021) 40000))⟩,
    ⟨236, true, ((mkRat (174023) 1000000))⟩,
    ⟨367, true, ((mkRat (109279) 250000))⟩,
    ⟨467, true, ((mkRat (37217) 125000))⟩,
    ⟨18, false, ((mkRat (164381) 200000))⟩,
    ⟨19, false, ((mkRat (632131) 1000000))⟩,
    ⟨249, false, ((mkRat (277793) 500000))⟩,
    ⟨46, true, ((mkRat (230389) 1000000))⟩,
    ⟨28, true, ((mkRat (171747) 1000000))⟩,
    ⟨29, true, ((mkRat (249333) 1000000))⟩,
    ⟨138, true, ((mkRat (41213) 250000))⟩,
    ⟨348, true, ((mkRat (155837) 1000000))⟩,
    ⟨468, true, ((mkRat (169559) 1000000))⟩,
    ⟨139, true, ((mkRat (62909) 250000))⟩,
    ⟨49, true, ((mkRat (458717) 1000000))⟩,
    ⟨234, true, ((mkRat (16967) 40000))⟩,
    ⟨248, true, ((mkRat (3373) 8000))⟩,
    ⟨27, true, ((mkRat (370319) 1000000))⟩,
    ⟨67, true, ((mkRat (70857) 500000))⟩,
    ⟨349, true, ((mkRat (23223) 125000))⟩,
    ⟨126, true, ((mkRat (64177) 500000))⟩,
    ⟨346, true, ((mkRat (17417) 100000))⟩,
    ⟨236, true, ((mkRat (26413) 125000))⟩,
    ⟨268, true, ((mkRat (42011) 250000))⟩,
    ⟨167, true, ((mkRat (276097) 1000000))⟩,
    ⟨16, true, ((mkRat (217377) 1000000))⟩,
    ⟨36, true, ((mkRat (17063) 50000))⟩,
    ⟨89, true, ((mkRat (55513) 200000))⟩,
    ⟨289, true, ((mkRat (153389) 1000000))⟩,
    ⟨234, true, ((mkRat (239237) 500000))⟩,
    ⟨237, true, ((mkRat (34239) 125000))⟩,
    ⟨248, true, ((mkRat (430603) 1000000))⟩,
    ⟨479, false, ((mkRat (34263) 100000))⟩,
    ⟨469, true, ((mkRat (76049) 500000))⟩,
    ⟨379, false, ((mkRat (442041) 1000000))⟩,
    ⟨268, true, ((mkRat (99343) 500000))⟩,
    ⟨367, true, ((mkRat (56141) 125000))⟩,
    ⟨467, true, ((mkRat (75603) 250000))⟩,
    ⟨46, true, ((mkRat (2409) 10000))⟩,
    ⟨29, true, ((mkRat (132917) 500000))⟩,
    ⟨49, false, ((mkRat (157423) 250000))⟩,
    ⟨28, true, ((mkRat (93853) 500000))⟩,
    ⟨138, true, ((mkRat (3979) 20000))⟩,
    ⟨348, true, ((mkRat (37019) 200000))⟩,
    ⟨468, true, ((mkRat (37673) 200000))⟩,
    ⟨478, false, ((mkRat (539759) 1000000))⟩,
    ⟨139, true, ((mkRat (264131) 1000000))⟩,
    ⟨49, true, ((mkRat (242999) 500000))⟩,
    ⟨248, true, ((mkRat (480051) 1000000))⟩,
    ⟨67, true, ((mkRat (17939) 125000))⟩,
    ⟨349, true, ((mkRat (51819) 250000))⟩,
    ⟨346, true, ((mkRat (174499) 1000000))⟩,
    ⟨236, true, ((mkRat (27603) 125000))⟩,
    ⟨167, true, ((mkRat (289771) 1000000))⟩,
    ⟨16, true, ((mkRat (27981) 125000))⟩,
    ⟨36, true, ((mkRat (178121) 500000))⟩,
    ⟨279, true, ((mkRat (169583) 1000000))⟩,
    ⟨289, true, ((mkRat (83299) 500000))⟩,
    ⟨39, true, ((mkRat (525757) 1000000))⟩,
    ⟨234, true, ((mkRat (488323) 1000000))⟩,
    ⟨237, true, ((mkRat (283761) 1000000))⟩,
    ⟨479, false, ((mkRat (160569) 500000))⟩,
    ⟨467, true, ((mkRat (152221) 500000))⟩,
    ⟨469, true, ((mkRat (2512) 15625))⟩,
    ⟨689, true, ((mkRat (125541) 1000000))⟩,
    ⟨379, false, ((mkRat (10369) 25000))⟩,
    ⟨267, true, ((mkRat (59657) 200000))⟩,
    ⟨268, true, ((mkRat (218281) 1000000))⟩,
    ⟨367, true, ((mkRat (455643) 1000000))⟩,
    ⟨46, true, ((mkRat (15069) 62500))⟩,
    ⟨48, false, ((mkRat (857753) 1000000))⟩,
    ⟨29, true, ((mkRat (4269) 15625))⟩,
    ⟨49, false, ((mkRat (313803) 500000))⟩,
    ⟨169, true, ((mkRat (71757) 500000))⟩,
    ⟨28, true, ((mkRat (195591) 1000000))⟩,
    ⟨138, true, ((mkRat (214837) 1000000))⟩,
    ⟨168, true, ((mkRat (148447) 1000000))⟩,
    ⟨348, true, ((mkRat (202089) 1000000))⟩,
    ⟨468, true, ((mkRat (98031) 500000))⟩,
    ⟨478, false, ((mkRat (103467) 200000))⟩,
    ⟨139, true, ((mkRat (271409) 1000000))⟩,
    ⟨49, true, ((mkRat (61859) 125000))⟩,
    ⟨247, true, ((mkRat (695727) 1000000))⟩,
    ⟨248, true, ((mkRat (507343) 1000000))⟩,
    ⟨67, true, ((mkRat (144019) 1000000))⟩,
    ⟨134, true, ((mkRat (10701) 62500))⟩,
    ⟨349, true, ((mkRat (54849) 250000))⟩,
    ⟨346, true, ((mkRat (35069) 200000))⟩,
    ⟨236, true, ((mkRat (226601) 1000000))⟩,
    ⟨167, true, ((mkRat (294309) 1000000))⟩,
    ⟨16, true, ((mkRat (112991) 500000))⟩,
    ⟨36, true, ((mkRat (361053) 1000000))⟩,
    ⟨68, true, ((mkRat (111847) 500000))⟩,
    ⟨279, true, ((mkRat (42627) 250000))⟩,
    ⟨289, true, ((mkRat (84533) 500000))⟩,
    ⟨39, true, ((mkRat (539963) 1000000))⟩,
    ⟨234, true, ((mkRat (247473) 500000))⟩,
    ⟨237, true, ((mkRat (18149) 62500))⟩,
    ⟨479, false, ((mkRat (154509) 500000))⟩,
    ⟨467, true, ((mkRat (305841) 1000000))⟩,
    ⟨469, true, ((mkRat (165583) 1000000))⟩,
    ⟨689, true, ((mkRat (125699) 1000000))⟩,
    ⟨379, false, ((mkRat (202943) 500000))⟩,
    ⟨267, true, ((mkRat (75263) 250000))⟩,
    ⟨268, true, ((mkRat (22619) 100000))⟩,
    ⟨367, true, ((mkRat (459697) 1000000))⟩,
    ⟨46, true, ((mkRat (120813) 500000))⟩,
    ⟨48, false, ((mkRat (107013) 125000))⟩,
    ⟨29, true, ((mkRat (277379) 1000000))⟩,
    ⟨49, false, ((mkRat (62643) 100000))⟩,
    ⟨169, true, ((mkRat (147701) 1000000))⟩,
    ⟨28, true, ((mkRat (49697) 250000))⟩,
    ⟨138, true, ((mkRat (110601) 500000))⟩,
    ⟨168, true, ((mkRat (151659) 1000000))⟩,
    ⟨348, true, ((mkRat (52321) 250000))⟩,
    ⟨468, true, ((mkRat (49989) 250000))⟩,
    ⟨478, false, ((mkRat (63527) 125000))⟩,
    ⟨139, true, ((mkRat (138393) 500000))⟩,
    ⟨49, true, ((mkRat (500209) 1000000))⟩,
    ⟨247, true, ((mkRat (699893) 1000000))⟩,
    ⟨248, true, ((mkRat (259573) 500000))⟩,
    ⟨67, true, ((mkRat (144367) 1000000))⟩,
    ⟨134, true, ((mkRat (173337) 1000000))⟩,
    ⟨349, true, ((mkRat (225283) 1000000))⟩,
    ⟨346, true, ((mkRat (178533) 1000000))⟩,
    ⟨236, true, ((mkRat (29087) 125000))⟩,
    ⟨167, true, ((mkRat (59161) 200000))⟩,
    ⟨16, true, ((mkRat (28339) 125000))⟩,
    ⟨36, true, ((mkRat (364149) 1000000))⟩,
    ⟨68, true, ((mkRat (112893) 500000))⟩,
    ⟨279, true, ((mkRat (171131) 1000000))⟩,
    ⟨289, true, ((mkRat (171071) 1000000))⟩,
    ⟨39, true, ((mkRat (273513) 500000))⟩,
    ⟨234, true, ((mkRat (504229) 1000000))⟩,
    ⟨237, true, ((mkRat (299667) 1000000))⟩,
    ⟨479, false, ((mkRat (303131) 1000000))⟩,
    ⟨467, true, ((mkRat (3829) 12500))⟩,
    ⟨469, true, ((mkRat (84069) 500000))⟩,
    ⟨689, true, ((mkRat (126293) 1000000))⟩,
    ⟨379, false, ((mkRat (400549) 1000000))⟩,
    ⟨267, true, ((mkRat (151547) 500000))⟩,
    ⟨268, true, ((mkRat (46037) 200000))⟩,
    ⟨367, true, ((mkRat (461879) 1000000))⟩,
    ⟨46, true, ((mkRat (48719) 200000))⟩,
    ⟨28, true, ((mkRat (201223) 1000000))⟩,
    ⟨48, false, ((mkRat (427703) 500000))⟩,
    ⟨29, true, ((mkRat (279401) 1000000))⟩,
    ⟨49, false, ((mkRat (625859) 1000000))⟩,
    ⟨169, true, ((mkRat (74793) 500000))⟩,
    ⟨138, true, ((mkRat (112699) 500000))⟩,
    ⟨168, true, ((mkRat (6129) 40000))⟩,
    ⟨348, true, ((mkRat (667) 3125))⟩,
    ⟨468, true, ((mkRat (101317) 500000))⟩,
    ⟨478, false, ((mkRat (502863) 1000000))⟩,
    ⟨139, true, ((mkRat (140027) 500000))⟩,
    ⟨49, true, ((mkRat (504733) 1000000))⟩,
    ⟨46, false, ((mkRat (364721) 1000000))⟩,
    ⟨247, true, ((mkRat (351207) 500000))⟩,
    ⟨248, true, ((mkRat (525819) 1000000))⟩,
    ⟨67, true, ((mkRat (18099) 125000))⟩,
    ⟨124, true, ((mkRat (3197) 25000))⟩,
    ⟨134, true, ((mkRat (17437) 100000))⟩,
    ⟨349, true, ((mkRat (114513) 500000))⟩,
    ⟨346, true, ((mkRat (180389) 1000000))⟩,
    ⟨236, true, ((mkRat (118371) 500000))⟩,
    ⟨167, true, ((mkRat (296317) 1000000))⟩,
    ⟨169, true, ((mkRat (151293) 1000000))⟩,
    ⟨16, true, ((mkRat (56787) 250000))⟩,
    ⟨36, true, ((mkRat (366871) 1000000))⟩,
    ⟨68, true, ((mkRat (227339) 1000000))⟩,
    ⟨279, true, ((mkRat (172003) 1000000))⟩,
    ⟨289, true, ((mkRat (347) 2000))⟩,
    ⟨39, true, ((mkRat (27567) 50000))⟩,
    ⟨234, true, ((mkRat (510131) 1000000))⟩,
    ⟨237, true, ((mkRat (305569) 1000000))⟩,
    ⟨479, false, ((mkRat (74847) 250000))⟩,
    ⟨467, true, ((mkRat (153303) 500000))⟩,
    ⟨469, true, ((mkRat (84879) 500000))⟩,
    ⟨689, true, ((mkRat (126639) 1000000))⟩,
    ⟨379, false, ((mkRat (15841) 40000))⟩,
    ⟨267, true, ((mkRat (304611) 1000000))⟩,
    ⟨268, true, ((mkRat (58343) 250000))⟩,
    ⟨367, true, ((mkRat (92643) 200000))⟩,
    ⟨249, false, ((mkRat (55531) 100000))⟩,
    ⟨46, true, ((mkRat (122371) 500000))⟩,
    ⟨28, true, ((mkRat (4053) 20000))⟩,
    ⟨48, false, ((mkRat (855003) 1000000))⟩,
    ⟨29, true, ((mkRat (280687) 1000000))⟩,
    ⟨49, false, ((mkRat (78187) 125000))⟩,
    ⟨138, true, ((mkRat (11437) 50000))⟩,
    ⟨168, true, ((mkRat (77217) 500000))⟩,
    ⟨348, true, ((mkRat (216757) 1000000))⟩,
    ⟨468, true, ((mkRat (204391) 1000000))⟩,
    ⟨478, false, ((mkRat (99701) 200000))⟩,
    ⟨139, true, ((mkRat (141147) 500000))⟩,
    ⟨49, true, ((mkRat (203) 400))⟩,
    ⟨46, false, ((mkRat (181369) 500000))⟩,
    ⟨247, true, ((mkRat (704217) 1000000))⟩,
    ⟨248, true, ((mkRat (530763) 1000000))⟩,
    ⟨67, true, ((mkRat (72523) 500000))⟩,
    ⟨124, true, ((mkRat (128579) 1000000))⟩,
    ⟨134, true, ((mkRat (43757) 250000))⟩,
    ⟨349, true, ((mkRat (231793) 1000000))⟩,
    ⟨346, true, ((mkRat (22691) 125000))⟩,
    ⟨236, true, ((mkRat (239281) 1000000))⟩,
    ⟨167, true, ((mkRat (296623) 1000000))⟩,
    ⟨169, true, ((mkRat (76347) 500000))⟩,
    ⟨16, true, ((mkRat (56859) 250000))⟩,
    ⟨36, true, ((mkRat (368573) 1000000))⟩,
    ⟨68, true, ((mkRat (45707) 200000))⟩,
    ⟨279, true, ((mkRat (86279) 500000))⟩,
    ⟨289, true, ((mkRat (175067) 1000000))⟩,
    ⟨19, true, ((mkRat (47313) 100000))⟩,
    ⟨39, true, ((mkRat (55447) 100000))⟩,
    ⟨234, true, ((mkRat (513809) 1000000))⟩,
    ⟨237, true, ((mkRat (309247) 1000000))⟩,
    ⟨479, false, ((mkRat (296621) 1000000))⟩,
    ⟨467, true, ((mkRat (153397) 500000))⟩,
    ⟨469, true, ((mkRat (170883) 1000000))⟩,
    ⟨689, true, ((mkRat (31713) 250000))⟩,
    ⟨379, false, ((mkRat (196629) 500000))⟩,
    ⟨267, true, ((mkRat (305633) 1000000))⟩,
    ⟨268, true, ((mkRat (7359) 31250))⟩,
    ⟨367, true, ((mkRat (92827) 200000))⟩,
    ⟨249, false, ((mkRat (555093) 1000000))⟩,
    ⟨46, true, ((mkRat (49089) 200000))⟩,
    ⟨28, true, ((mkRat (20379) 100000))⟩,
    ⟨48, false, ((mkRat (854681) 1000000))⟩,
    ⟨29, true, ((mkRat (281637) 1000000))⟩,
    ⟨49, false, ((mkRat (625227) 1000000))⟩,
    ⟨138, true, ((mkRat (230879) 1000000))⟩,
    ⟨168, true, ((mkRat (15527) 100000))⟩,
    ⟨348, true, ((mkRat (218937) 1000000))⟩,
    ⟨468, true, ((mkRat (205541) 1000000))⟩,
    ⟨478, false, ((mkRat (495677) 1000000))⟩,
    ⟨139, true, ((mkRat (56749) 200000))⟩,
    ⟨49, true, ((mkRat (31833) 62500))⟩,
    ⟨46, false, ((mkRat (5646) 15625))⟩,
    ⟨247, true, ((mkRat (705427) 1000000))⟩,
    ⟨248, true, ((mkRat (534029) 1000000))⟩,
    ⟨67, true, ((mkRat (145213) 1000000))⟩,
    ⟨124, true, ((mkRat (5163) 40000))⟩,
    ⟨134, true, ((mkRat (35103) 200000))⟩,
    ⟨349, true, ((mkRat (233643) 1000000))⟩,
    ⟨126, true, ((mkRat (131467) 1000000))⟩,
    ⟨346, true, ((mkRat (182329) 1000000))⟩,
    ⟨236, true, ((mkRat (241033) 1000000))⟩,
    ⟨167, true, ((mkRat (11873) 40000))⟩,
    ⟨169, true, ((mkRat (153653) 1000000))⟩,
    ⟨16, true, ((mkRat (14227) 62500))⟩,
    ⟨36, true, ((mkRat (369681) 1000000))⟩,
    ⟨68, true, ((mkRat (14333) 62500))⟩,
    ⟨279, true, ((mkRat (172903) 1000000))⟩,
    ⟨289, true, ((mkRat (88027) 500000))⟩,
    ⟨19, true, ((mkRat (94857) 200000))⟩,
    ⟨39, true, ((mkRat (556589) 1000000))⟩,
    ⟨234, true, ((mkRat (258181) 500000))⟩,
    ⟨237, true, ((mkRat (1559) 5000))⟩,
    ⟨479, false, ((mkRat (294771) 1000000))⟩,
    ⟨469, true, ((mkRat (3433) 20000))⟩,
    ⟨689, true, ((mkRat (127001) 1000000))⟩,
    ⟨379, false, ((mkRat (39143) 100000))⟩,
    ⟨267, true, ((mkRat (38289) 125000))⟩,
    ⟨268, true, ((mkRat (47383) 200000))⟩,
    ⟨367, true, ((mkRat (464769) 1000000))⟩,
    ⟨467, true, ((mkRat (30703) 100000))⟩,
    ⟨249, false, ((mkRat (554939) 1000000))⟩,
    ⟨46, true, ((mkRat (12297) 50000))⟩,
    ⟨28, true, ((mkRat (102269) 500000))⟩,
    ⟨48, false, ((mkRat (854469) 1000000))⟩,
    ⟨29, true, ((mkRat (8821) 31250))⟩,
    ⟨49, false, ((mkRat (78131) 125000))⟩,
    ⟨138, true, ((mkRat (116151) 500000))⟩,
    ⟨168, true, ((mkRat (155837) 1000000))⟩,
    ⟨348, true, ((mkRat (220399) 1000000))⟩,
    ⟨468, true, ((mkRat (12897) 62500))⟩,
    ⟨478, false, ((mkRat (493781) 1000000))⟩,
    ⟨139, true, ((mkRat (284749) 1000000))⟩,
    ⟨49, true, ((mkRat (51059) 100000))⟩,
    ⟨46, false, ((mkRat (180199) 500000))⟩,
    ⟨247, true, ((mkRat (353171) 500000))⟩,
    ⟨248, true, ((mkRat (536267) 1000000))⟩,
    ⟨67, true, ((mkRat (9083) 62500))⟩,
    ⟨124, true, ((mkRat (64707) 500000))⟩,
    ⟨134, true, ((mkRat (1099) 6250))⟩,
    ⟨467, true, ((mkRat (307089) 1000000))⟩,
    ⟨349, true, ((mkRat (117449) 500000))⟩,
    ⟨126, true, ((mkRat (65911) 500000))⟩,
    ⟨346, true, ((mkRat (91437) 500000))⟩,
    ⟨236, true, ((mkRat (60557) 250000))⟩,
    ⟨167, true, ((mkRat (148481) 500000))⟩,
    ⟨169, true, ((mkRat (30861) 200000))⟩,
    ⟨16, true, ((mkRat (113883) 500000))⟩,
    ⟨36, true, ((mkRat (23153) 62500))⟩,
    ⟨68, true, ((mkRat (229877) 1000000))⟩,
    ⟨279, true, ((mkRat (173143) 1000000))⟩,
    ⟨289, true, ((mkRat (44187) 250000))⟩,
    ⟨24, false, ((mkRat (682061) 1000000))⟩,
    ⟨39, true, ((mkRat (558023) 1000000))⟩,
    ⟨234, true, ((mkRat (259051) 500000))⟩,
    ⟨237, true, ((mkRat (15677) 50000))⟩,
    ⟨247, true, ((mkRat (706401) 1000000))⟩,
    ⟨469, true, ((mkRat (172177) 1000000))⟩,
    ⟨689, true, ((mkRat (127103) 1000000))⟩,
    ⟨379, false, ((mkRat (48771) 125000))⟩,
    ⟨267, true, ((mkRat (767) 2500))⟩,
    ⟨268, true, ((mkRat (47579) 200000))⟩,
    ⟨367, true, ((mkRat (465203) 1000000))⟩,
    ⟨467, true, ((mkRat (307509) 1000000))⟩,
    ⟨249, false, ((mkRat (554833) 1000000))⟩,
    ⟨26, false, ((mkRat (85383) 200000))⟩,
    ⟨46, true, ((mkRat (61569) 250000))⟩,
    ⟨267, false, ((mkRat (119919) 250000))⟩,
    ⟨48, false, ((mkRat (106791) 125000))⟩,
    ⟨29, true, ((mkRat (282703) 1000000))⟩,
    ⟨49, false, ((mkRat (312463) 500000))⟩,
    ⟨168, true, ((mkRat (39057) 250000))⟩,
    ⟨348, true, ((mkRat (221411) 1000000))⟩,
    ⟨468, true, ((mkRat (25873) 125000))⟩,
    ⟨49, true, ((mkRat (511453) 1000000))⟩,
    ⟨46, false, ((mkRat (359749) 1000000))⟩,
    ⟨248, true, ((mkRat (537879) 1000000))⟩,
    ⟨67, true, ((mkRat (145407) 1000000))⟩,
    ⟨124, true, ((mkRat (129647) 1000000))⟩,
    ⟨134, true, ((mkRat (176061) 1000000))⟩,
    ⟨467, true, ((mkRat (307727) 1000000))⟩,
    ⟨349, true, ((mkRat (47153) 200000))⟩,
    ⟨346, true, ((mkRat (36649) 200000))⟩,
    ⟨236, true, ((mkRat (121521) 500000))⟩,
    ⟨167, true, ((mkRat (9283) 31250))⟩,
    ⟨169, true, ((mkRat (2418) 15625))⟩,
    ⟨16, true, ((mkRat (227857) 1000000))⟩,
    ⟨36, true, ((mkRat (92743) 250000))⟩,
    ⟨68, true, ((mkRat (115133) 500000))⟩,
    ⟨279, true, ((mkRat (173307) 1000000))⟩,
    ⟨13, true, ((mkRat (691829) 1000000))⟩,
    ⟨18, true, ((mkRat (614351) 1000000))⟩,
    ⟨19, true, ((mkRat (475609) 1000000))⟩,
    ⟨24, false, ((mkRat (680321) 1000000))⟩,
    ⟨27, false, ((mkRat (23787) 31250))⟩,
    ⟨48, true, ((mkRat (341763) 500000))⟩,
    ⟨234, true, ((mkRat (519287) 1000000))⟩,
    ⟨237, true, ((mkRat (12589) 40000))⟩,
    ⟨247, true, ((mkRat (707527) 1000000))⟩,
    ⟨469, true, ((mkRat (172539) 1000000))⟩,
    ⟨467, true, ((mkRat (308001) 1000000))⟩,
    ⟨379, false, ((mkRat (77861) 200000))⟩,
    ⟨267, true, ((mkRat (153601) 500000))⟩,
    ⟨367, true, ((mkRat (465501) 1000000))⟩,
    ⟨26, true, ((mkRat (17799) 100000))⟩,
    ⟨348, true, ((mkRat (222109) 1000000))⟩]
theorem mmpm_node_rmmmmpmmmStage0Records_eq : mmpm_node_rmmmmpmmmStage0Records = mmpm_node_rmmmmpmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmpmmmStage0Area0_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area1_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area2_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area3_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area4_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area5_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area6_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area7_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area8_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area9_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area10_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area11_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area12_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area13_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area14_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area15_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area16_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area17_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area18_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area19_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area20_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area21_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area22_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area23_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area24_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area25_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area26_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area27_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (324,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area28_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (336,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area29_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (348,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area30_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (360,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area31_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (372,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area32_checked :
    mmpm_node_rmmmmpmmmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records (384,4) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Area_checked :
    mmpm_node_rmmmmpmmmStage0.area.check .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmpmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 4)] mmpm_node_rmmmmpmmmStage0Records_eq (by decide +kernel) mmpm_node_rmmmmpmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmmStage0Area0_checked, mmpm_node_rmmmmpmmmStage0Area1_checked, mmpm_node_rmmmmpmmmStage0Area2_checked, mmpm_node_rmmmmpmmmStage0Area3_checked, mmpm_node_rmmmmpmmmStage0Area4_checked, mmpm_node_rmmmmpmmmStage0Area5_checked, mmpm_node_rmmmmpmmmStage0Area6_checked, mmpm_node_rmmmmpmmmStage0Area7_checked, mmpm_node_rmmmmpmmmStage0Area8_checked, mmpm_node_rmmmmpmmmStage0Area9_checked, mmpm_node_rmmmmpmmmStage0Area10_checked, mmpm_node_rmmmmpmmmStage0Area11_checked, mmpm_node_rmmmmpmmmStage0Area12_checked, mmpm_node_rmmmmpmmmStage0Area13_checked, mmpm_node_rmmmmpmmmStage0Area14_checked, mmpm_node_rmmmmpmmmStage0Area15_checked, mmpm_node_rmmmmpmmmStage0Area16_checked, mmpm_node_rmmmmpmmmStage0Area17_checked, mmpm_node_rmmmmpmmmStage0Area18_checked, mmpm_node_rmmmmpmmmStage0Area19_checked, mmpm_node_rmmmmpmmmStage0Area20_checked, mmpm_node_rmmmmpmmmStage0Area21_checked, mmpm_node_rmmmmpmmmStage0Area22_checked, mmpm_node_rmmmmpmmmStage0Area23_checked, mmpm_node_rmmmmpmmmStage0Area24_checked, mmpm_node_rmmmmpmmmStage0Area25_checked, mmpm_node_rmmmmpmmmStage0Area26_checked, mmpm_node_rmmmmpmmmStage0Area27_checked, mmpm_node_rmmmmpmmmStage0Area28_checked, mmpm_node_rmmmmpmmmStage0Area29_checked, mmpm_node_rmmmmpmmmStage0Area30_checked, mmpm_node_rmmmmpmmmStage0Area31_checked, mmpm_node_rmmmmpmmmStage0Area32_checked]

theorem mmpm_node_rmmmmpmmmStage0Factors0_checked :
    (listSlice mmpm_node_rmmmmpmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Factors1_checked :
    (listSlice mmpm_node_rmmmmpmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Factors2_checked :
    (listSlice mmpm_node_rmmmmpmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Factors3_checked :
    (listSlice mmpm_node_rmmmmpmmmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Factors4_checked :
    (listSlice mmpm_node_rmmmmpmmmStage0.coordinate.factors (32,3)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Factors_checked : mmpm_node_rmmmmpmmmStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmmStage0Factors0_checked, mmpm_node_rmmmmpmmmStage0Factors1_checked, mmpm_node_rmmmmpmmmStage0Factors2_checked, mmpm_node_rmmmmpmmmStage0Factors3_checked, mmpm_node_rmmmmpmmmStage0Factors4_checked]

def mmpm_node_rmmmmpmmmStage0CutData1 : List Cut := (mmpm_node_rmmmmpmmmStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rmmmmpmmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (132799) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpmmmStage0Cut1_checked : fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0CutData1 = some mmpm_node_rmmmmpmmmStage0CutBox1 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0CutData2 : List Cut := (mmpm_node_rmmmmpmmmStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rmmmmpmmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (148127) 250000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (481949) 1000000)), ((mkRat (300401) 1000000), (mkRat (657229) 1000000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpmmmStage0Cut2_checked : fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0CutBox1 mmpm_node_rmmmmpmmmStage0CutData2 = some mmpm_node_rmmmmpmmmStage0CutBox2 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0CutData3 : List Cut := (mmpm_node_rmmmmpmmmStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rmmmmpmmmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (148127) 250000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (248537) 1000000), (mkRat (481949) 1000000)), ((mkRat (300401) 1000000), (mkRat (657229) 1000000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (67011) 100000), (mkRat (448253) 500000)), ((mkRat (226057) 500000), (mkRat (680931) 1000000)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpmmmStage0Cut3_checked : fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0CutBox2 mmpm_node_rmmmmpmmmStage0CutData3 = some mmpm_node_rmmmmpmmmStage0CutBox3 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0CutData4 : List Cut := (mmpm_node_rmmmmpmmmStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rmmmmpmmmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (148127) 250000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (248537) 1000000), (mkRat (481949) 1000000)), ((mkRat (300401) 1000000), (mkRat (657229) 1000000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (135111) 200000), (mkRat (448253) 500000)), ((mkRat (226057) 500000), (mkRat (680931) 1000000)), ((mkRat (20751) 40000), (mkRat (21547) 31250)), ((mkRat (337157) 500000), (mkRat (110991) 125000))]
theorem mmpm_node_rmmmmpmmmStage0Cut4_checked : fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0CutBox3 mmpm_node_rmmmmpmmmStage0CutData4 = some mmpm_node_rmmmmpmmmStage0CutBox4 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0CutData5 : List Cut := (mmpm_node_rmmmmpmmmStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rmmmmpmmmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (148127) 250000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (301141) 1000000), (mkRat (481949) 1000000)), ((mkRat (382187) 1000000), (mkRat (163129) 250000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (135111) 200000), (mkRat (448253) 500000)), ((mkRat (226057) 500000), (mkRat (680931) 1000000)), ((mkRat (20751) 40000), (mkRat (21547) 31250)), ((mkRat (337157) 500000), (mkRat (220291) 250000))]
theorem mmpm_node_rmmmmpmmmStage0Cut5_checked : fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0CutBox4 mmpm_node_rmmmmpmmmStage0CutData5 = some mmpm_node_rmmmmpmmmStage0CutBox5 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0CutData6 : List Cut := (mmpm_node_rmmmmpmmmStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rmmmmpmmmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (148127) 250000)), ((mkRat (156959) 1000000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (301141) 1000000), (mkRat (481949) 1000000)), ((mkRat (401519) 1000000), (mkRat (163129) 250000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (368647) 500000), (mkRat (448253) 500000)), ((mkRat (226057) 500000), (mkRat (680931) 1000000)), ((mkRat (289927) 500000), (mkRat (21547) 31250)), ((mkRat (337157) 500000), (mkRat (220291) 250000))]
theorem mmpm_node_rmmmmpmmmStage0Cut6_checked : fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0CutBox5 mmpm_node_rmmmmpmmmStage0CutData6 = some mmpm_node_rmmmmpmmmStage0CutBox6 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0CutData7 : List Cut := (mmpm_node_rmmmmpmmmStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rmmmmpmmmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (904483) 1000000)), ((mkRat (6383) 15625), (mkRat (148127) 250000)), ((mkRat (156959) 1000000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (17679) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (301141) 1000000), (mkRat (55979) 125000)), ((mkRat (401519) 1000000), (mkRat (163129) 250000)), ((mkRat (115581) 125000), 1), ((mkRat (116163) 125000), 1), ((mkRat (368647) 500000), (mkRat (448253) 500000)), ((mkRat (226057) 500000), (mkRat (680931) 1000000)), ((mkRat (289927) 500000), (mkRat (21547) 31250)), ((mkRat (337157) 500000), (mkRat (220291) 250000))]
theorem mmpm_node_rmmmmpmmmStage0Cut7_checked : fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0CutBox6 mmpm_node_rmmmmpmmmStage0CutData7 = some mmpm_node_rmmmmpmmmStage0CutBox7 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0CutData8 : List Cut := (mmpm_node_rmmmmpmmmStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rmmmmpmmmStage0CutBox8 : Box := [((mkRat (142173) 200000), (mkRat (904483) 1000000)), ((mkRat (6383) 15625), (mkRat (148127) 250000)), ((mkRat (156959) 1000000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (17679) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (301141) 1000000), (mkRat (55979) 125000)), ((mkRat (401519) 1000000), (mkRat (163129) 250000)), ((mkRat (115581) 125000), 1), ((mkRat (116163) 125000), 1), ((mkRat (368647) 500000), (mkRat (444843) 500000)), ((mkRat (507639) 1000000), (mkRat (680931) 1000000)), ((mkRat (289927) 500000), (mkRat (10454) 15625)), ((mkRat (364917) 500000), (mkRat (220291) 250000))]
theorem mmpm_node_rmmmmpmmmStage0Cut8_checked : fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0CutBox7 mmpm_node_rmmmmpmmmStage0CutData8 = some mmpm_node_rmmmmpmmmStage0CutBox8 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0CutData9 : List Cut := (mmpm_node_rmmmmpmmmStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rmmmmpmmmStage0CutBox9 : Box := [((mkRat (142173) 200000), (mkRat (904483) 1000000)), ((mkRat (6383) 15625), (mkRat (148127) 250000)), ((mkRat (156959) 1000000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (17679) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (301141) 1000000), (mkRat (55979) 125000)), ((mkRat (233749) 500000), (mkRat (163129) 250000)), ((mkRat (115581) 125000), 1), ((mkRat (116163) 125000), 1), ((mkRat (389029) 500000), (mkRat (444843) 500000)), ((mkRat (21149) 40000), (mkRat (680931) 1000000)), ((mkRat (289927) 500000), (mkRat (10454) 15625)), ((mkRat (364917) 500000), (mkRat (220291) 250000))]
theorem mmpm_node_rmmmmpmmmStage0Cut9_checked : fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0CutBox8 mmpm_node_rmmmmpmmmStage0CutData9 = some mmpm_node_rmmmmpmmmStage0CutBox9 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0CutData10 : List Cut := (mmpm_node_rmmmmpmmmStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rmmmmpmmmStage0CutBox10 : Box := [((mkRat (142173) 200000), (mkRat (904483) 1000000)), ((mkRat (6383) 15625), (mkRat (148127) 250000)), ((mkRat (156959) 1000000), (mkRat (45531) 200000)), ((mkRat (102821) 1000000), (mkRat (17679) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (157457) 500000), (mkRat (55979) 125000)), ((mkRat (233749) 500000), (mkRat (607663) 1000000)), ((mkRat (115581) 125000), 1), ((mkRat (116163) 125000), 1), ((mkRat (389029) 500000), (mkRat (444843) 500000)), ((mkRat (21149) 40000), (mkRat (680931) 1000000)), ((mkRat (117097) 200000), (mkRat (10454) 15625)), ((mkRat (364917) 500000), (mkRat (87539) 100000))]
theorem mmpm_node_rmmmmpmmmStage0Cut10_checked : fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0CutBox9 mmpm_node_rmmmmpmmmStage0CutData10 = some mmpm_node_rmmmmpmmmStage0CutBox10 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0CutData11 : List Cut := (mmpm_node_rmmmmpmmmStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rmmmmpmmmStage0CutBox11 : Box := [((mkRat (142173) 200000), (mkRat (226077) 250000)), ((mkRat (6383) 15625), (mkRat (5921) 10000)), ((mkRat (156959) 1000000), (mkRat (45293) 200000)), ((mkRat (102821) 1000000), (mkRat (17679) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (157457) 500000), (mkRat (55979) 125000)), ((mkRat (233749) 500000), (mkRat (607663) 1000000)), ((mkRat (926031) 1000000), 1), ((mkRat (465247) 500000), 1), ((mkRat (389029) 500000), (mkRat (444843) 500000)), ((mkRat (21149) 40000), (mkRat (680931) 1000000)), ((mkRat (117097) 200000), (mkRat (10454) 15625)), ((mkRat (364917) 500000), (mkRat (87539) 100000))]
theorem mmpm_node_rmmmmpmmmStage0Cut11_checked : fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0CutBox10 mmpm_node_rmmmmpmmmStage0CutData11 = some mmpm_node_rmmmmpmmmStage0CutBox11 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0CutData12 : List Cut := (mmpm_node_rmmmmpmmmStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rmmmmpmmmStage0CutBox12 : Box := [((mkRat (142173) 200000), (mkRat (226077) 250000)), ((mkRat (6383) 15625), (mkRat (5921) 10000)), ((mkRat (156959) 1000000), (mkRat (45293) 200000)), ((mkRat (102821) 1000000), (mkRat (17679) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (157457) 500000), (mkRat (55979) 125000)), ((mkRat (233749) 500000), (mkRat (607663) 1000000)), ((mkRat (926031) 1000000), 1), ((mkRat (465247) 500000), 1), ((mkRat (788257) 1000000), (mkRat (444843) 500000)), ((mkRat (268577) 500000), (mkRat (680439) 1000000)), ((mkRat (117097) 200000), (mkRat (10454) 15625)), ((mkRat (742531) 1000000), (mkRat (87539) 100000))]
theorem mmpm_node_rmmmmpmmmStage0Cut12_checked : fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0CutBox11 mmpm_node_rmmmmpmmmStage0CutData12 = some mmpm_node_rmmmmpmmmStage0CutBox12 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0CutData13 : List Cut := (mmpm_node_rmmmmpmmmStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rmmmmpmmmStage0CutBox13 : Box := [((mkRat (744697) 1000000), (mkRat (226077) 250000)), ((mkRat (6383) 15625), (mkRat (5921) 10000)), ((mkRat (156959) 1000000), (mkRat (45293) 200000)), ((mkRat (102821) 1000000), (mkRat (17679) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (157457) 500000), (mkRat (422287) 1000000)), ((mkRat (488499) 1000000), (mkRat (298923) 500000)), ((mkRat (926031) 1000000), 1), ((mkRat (465247) 500000), 1), ((mkRat (788257) 1000000), (mkRat (444843) 500000)), ((mkRat (268577) 500000), (mkRat (680439) 1000000)), ((mkRat (117097) 200000), (mkRat (10454) 15625)), ((mkRat (742531) 1000000), (mkRat (218833) 250000))]
theorem mmpm_node_rmmmmpmmmStage0Cut13_checked : fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0CutBox12 mmpm_node_rmmmmpmmmStage0CutData13 = some mmpm_node_rmmmmpmmmStage0CutBox13 := by
  decide +kernel

def mmpm_node_rmmmmpmmmStage0CutData14 : List Cut := (mmpm_node_rmmmmpmmmStage0.coordinate.updates.drop 65).take 2
def mmpm_node_rmmmmpmmmStage0CutBox14 : Box := [((mkRat (744697) 1000000), (mkRat (226077) 250000)), ((mkRat (6383) 15625), (mkRat (5921) 10000)), ((mkRat (156959) 1000000), (mkRat (45293) 200000)), ((mkRat (102821) 1000000), (mkRat (17679) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63751) 200000), (mkRat (422287) 1000000)), ((mkRat (488499) 1000000), (mkRat (298923) 500000)), ((mkRat (926031) 1000000), 1), ((mkRat (465247) 500000), 1), ((mkRat (788257) 1000000), (mkRat (444843) 500000)), ((mkRat (268577) 500000), (mkRat (680439) 1000000)), ((mkRat (2939) 5000), (mkRat (10454) 15625)), ((mkRat (742531) 1000000), (mkRat (218833) 250000))]
theorem mmpm_node_rmmmmpmmmStage0Cut14_checked : fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0CutBox13 mmpm_node_rmmmmpmmmStage0CutData14 = some mmpm_node_rmmmmpmmmStage0CutBox14 := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmStage0Cuts_checked :
    fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0.coordinate.updates = some mmpm_node_rmmmmpmmmStage0.coordinate.final := by
  let chunks := mmpm_node_rmmmmpmmmStage0CutData1 ++ (mmpm_node_rmmmmpmmmStage0CutData2 ++ (mmpm_node_rmmmmpmmmStage0CutData3 ++ (mmpm_node_rmmmmpmmmStage0CutData4 ++ (mmpm_node_rmmmmpmmmStage0CutData5 ++ (mmpm_node_rmmmmpmmmStage0CutData6 ++ (mmpm_node_rmmmmpmmmStage0CutData7 ++ (mmpm_node_rmmmmpmmmStage0CutData8 ++ (mmpm_node_rmmmmpmmmStage0CutData9 ++ (mmpm_node_rmmmmpmmmStage0CutData10 ++ (mmpm_node_rmmmmpmmmStage0CutData11 ++ (mmpm_node_rmmmmpmmmStage0CutData12 ++ (mmpm_node_rmmmmpmmmStage0CutData13 ++ (mmpm_node_rmmmmpmmmStage0CutData14)))))))))))))
  have hUpdates : chunks = mmpm_node_rmmmmpmmmStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmmmpmmmStage0CutBox14 = mmpm_node_rmmmmpmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0Input updates = some mmpm_node_rmmmmpmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmmmpmmmStage0Cut1_checked (fastRefineBox_compose mmpm_node_rmmmmpmmmStage0Cut2_checked (fastRefineBox_compose mmpm_node_rmmmmpmmmStage0Cut3_checked (fastRefineBox_compose mmpm_node_rmmmmpmmmStage0Cut4_checked (fastRefineBox_compose mmpm_node_rmmmmpmmmStage0Cut5_checked (fastRefineBox_compose mmpm_node_rmmmmpmmmStage0Cut6_checked (fastRefineBox_compose mmpm_node_rmmmmpmmmStage0Cut7_checked (fastRefineBox_compose mmpm_node_rmmmmpmmmStage0Cut8_checked (fastRefineBox_compose mmpm_node_rmmmmpmmmStage0Cut9_checked (fastRefineBox_compose mmpm_node_rmmmmpmmmStage0Cut10_checked (fastRefineBox_compose mmpm_node_rmmmmpmmmStage0Cut11_checked (fastRefineBox_compose mmpm_node_rmmmmpmmmStage0Cut12_checked (fastRefineBox_compose mmpm_node_rmmmmpmmmStage0Cut13_checked (mmpm_node_rmmmmpmmmStage0Cut14_checked)))))))))))))))

theorem mmpm_node_rmmmmpmmmStage0Coordinate_checked :
    mmpm_node_rmmmmpmmmStage0.coordinate.check .mmpm mmpm_node_rmmmmpmmmStage0Input mmpm_node_rmmmmpmmmStage0Facts4 mmpm_node_rmmmmpmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmmmpmmmStage0Factors_checked mmpm_node_rmmmmpmmmStage0Cuts_checked

theorem mmpm_node_rmmmmpmmmStage0_checked : mmpm_node_rmmmmpmmmStage0.check .mmpm mmpm_node_rmmmmpmmmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmmmpmmmStage0Signs_checked mmpm_node_rmmmmpmmmStage0Area_checked (mmpm_node_rmmmmpmmmStage0Records_eq ▸ mmpm_node_rmmmmpmmmStage0Coordinate_checked)

def mmpm_node_rmmmmpmmmEndInput : Box := [((mkRat (744697) 1000000), (mkRat (226077) 250000)), ((mkRat (6383) 15625), (mkRat (5921) 10000)), ((mkRat (156959) 1000000), (mkRat (45293) 200000)), ((mkRat (102821) 1000000), (mkRat (17679) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63751) 200000), (mkRat (422287) 1000000)), ((mkRat (488499) 1000000), (mkRat (298923) 500000)), ((mkRat (926031) 1000000), 1), ((mkRat (465247) 500000), 1), ((mkRat (788257) 1000000), (mkRat (444843) 500000)), ((mkRat (268577) 500000), (mkRat (680439) 1000000)), ((mkRat (2939) 5000), (mkRat (10454) 15625)), ((mkRat (742531) 1000000), (mkRat (218833) 250000))]

def mmpm_node_rmmmmpmmmEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmmmpmmmEndSignData1 : List SignStep := (mmpm_node_rmmmmpmmmEnd.signs.drop 0).take 8
def mmpm_node_rmmmmpmmmEndFacts1 : List SFact := mmpm_node_rmmmmpmmmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmmEndFacts0
theorem mmpm_node_rmmmmpmmmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts0 mmpm_node_rmmmmpmmmEndSignData1 = some mmpm_node_rmmmmpmmmEndFacts1 := by
  decide +kernel

def mmpm_node_rmmmmpmmmEndSignData2 : List SignStep := (mmpm_node_rmmmmpmmmEnd.signs.drop 8).take 8
def mmpm_node_rmmmmpmmmEndFacts2 : List SFact := mmpm_node_rmmmmpmmmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmmEndFacts1
theorem mmpm_node_rmmmmpmmmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts1 mmpm_node_rmmmmpmmmEndSignData2 = some mmpm_node_rmmmmpmmmEndFacts2 := by
  decide +kernel

def mmpm_node_rmmmmpmmmEndSignData3 : List SignStep := (mmpm_node_rmmmmpmmmEnd.signs.drop 16).take 8
def mmpm_node_rmmmmpmmmEndFacts3 : List SFact := mmpm_node_rmmmmpmmmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmmEndFacts2
theorem mmpm_node_rmmmmpmmmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts2 mmpm_node_rmmmmpmmmEndSignData3 = some mmpm_node_rmmmmpmmmEndFacts3 := by
  decide +kernel

def mmpm_node_rmmmmpmmmEndSignData4 : List SignStep := (mmpm_node_rmmmmpmmmEnd.signs.drop 24).take 6
def mmpm_node_rmmmmpmmmEndFacts4 : List SFact := mmpm_node_rmmmmpmmmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmmEndFacts3
theorem mmpm_node_rmmmmpmmmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts3 mmpm_node_rmmmmpmmmEndSignData4 = some mmpm_node_rmmmmpmmmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts0 mmpm_node_rmmmmpmmmEnd.signs = some mmpm_node_rmmmmpmmmEndFacts4 := by
  let chunks := mmpm_node_rmmmmpmmmEndSignData1 ++ (mmpm_node_rmmmmpmmmEndSignData2 ++ (mmpm_node_rmmmmpmmmEndSignData3 ++ (mmpm_node_rmmmmpmmmEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmmmpmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts0 steps = some mmpm_node_rmmmmpmmmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmpmmmEndSigns1_checked (replaySigns_compose mmpm_node_rmmmmpmmmEndSigns2_checked (replaySigns_compose mmpm_node_rmmmmpmmmEndSigns3_checked (mmpm_node_rmmmmpmmmEndSigns4_checked))))

theorem mmpm_node_rmmmmpmmmEndSeeds0_checked :
    (listSlice mmpm_node_rmmmmpmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmEndSeeds1_checked :
    (listSlice mmpm_node_rmmmmpmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmEndSeeds2_checked :
    (listSlice mmpm_node_rmmmmpmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmEndSeeds3_checked :
    (listSlice mmpm_node_rmmmmpmmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmEndSeeds4_checked :
    (listSlice mmpm_node_rmmmmpmmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmEndSeeds5_checked :
    (listSlice mmpm_node_rmmmmpmmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmEndSeeds6_checked :
    (listSlice mmpm_node_rmmmmpmmmEnd.area.seeds (48,1)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmEndSeeds_checked : mmpm_node_rmmmmpmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmmEndSeeds0_checked, mmpm_node_rmmmmpmmmEndSeeds1_checked, mmpm_node_rmmmmpmmmEndSeeds2_checked, mmpm_node_rmmmmpmmmEndSeeds3_checked, mmpm_node_rmmmmpmmmEndSeeds4_checked, mmpm_node_rmmmmpmmmEndSeeds5_checked, mmpm_node_rmmmmpmmmEndSeeds6_checked]

def mmpm_node_rmmmmpmmmEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (4753400951) 15625000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (47475178447) 200000000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨27, true, ((mkRat (2969671601) 7812500000))⟩,
    ⟨29, true, ((mkRat (4739575373) 15625000000))⟩,
    ⟨34, true, ((mkRat (19199265053) 20000000000))⟩,
    ⟨36, true, ((mkRat (78573154909) 200000000000))⟩,
    ⟨37, true, ((mkRat (704029) 1000000))⟩,
    ⟨39, true, ((mkRat (1846916353) 3125000000))⟩,
    ⟨47, true, ((mkRat (749241) 1000000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (33018295793) 250000000000))⟩,
    ⟨127, true, ((mkRat (765512811671) 1000000000000))⟩,
    ⟨134, true, ((mkRat (165388495103) 1000000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (47308664229) 100000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (36018723157) 50000000000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (226077) 250000))⟩,
    ⟨17, false, ((mkRat (226077) 250000))⟩,
    ⟨34, false, ((mkRat (983861318661) 1000000000000))⟩,
    ⟨47, false, ((mkRat (452162838213) 500000000000))⟩,
    ⟨49, false, ((mkRat (592708220049) 1000000000000))⟩,
    ⟨67, false, ((mkRat (30124638503) 100000000000))⟩,
    ⟨123, false, ((mkRat (9803140631) 15625000000))⟩,
    ⟨129, false, ((mkRat (1158585253) 1953125000))⟩,
    ⟨137, false, ((mkRat (843041) 1000000))⟩,
    ⟨234, false, ((mkRat (132143262463) 200000000000))⟩,
    ⟨247, false, ((mkRat (897179) 1000000))⟩,
    ⟨249, false, ((mkRat (132031278603) 250000000000))⟩,
    ⟨349, false, ((mkRat (365509809063) 1000000000000))⟩,
    ⟨367, false, ((mkRat (114863493209) 200000000000))⟩,
    ⟨369, false, ((mkRat (121493389) 320000000))⟩,
    ⟨379, false, ((mkRat (1737507501) 5000000000))⟩,
    ⟨467, false, ((mkRat (458907955679) 1000000000000))⟩,
    ⟨789, false, ((mkRat (80751) 500000))⟩,
    ⟨346, true, ((mkRat (85287) 500000))⟩,
    ⟨367, true, ((mkRat (19959) 50000))⟩,
    ⟨46, true, ((mkRat (30073) 125000))⟩,
    ⟨467, true, ((mkRat (299601) 1000000))⟩,
    ⟨134, true, ((mkRat (17521) 100000))⟩,
    ⟨169, true, ((mkRat (79707) 500000))⟩,
    ⟨67, true, ((mkRat (48503) 250000))⟩,
    ⟨469, true, ((mkRat (41691) 250000))⟩,
    ⟨479, true, ((mkRat (13417) 125000))⟩,
    ⟨79, true, ((mkRat (213111) 1000000))⟩,
    ⟨349, true, ((mkRat (222469) 1000000))⟩,
    ⟨789, true, ((mkRat (49149) 500000))⟩,
    ⟨126, true, ((mkRat (27759) 200000))⟩,
    ⟨346, true, ((mkRat (37409) 200000))⟩,
    ⟨139, true, ((mkRat (142209) 500000))⟩,
    ⟨236, true, ((mkRat (262689) 1000000))⟩,
    ⟨67, true, ((mkRat (217573) 1000000))⟩,
    ⟨167, true, ((mkRat (76203) 250000))⟩,
    ⟨16, true, ((mkRat (242757) 1000000))⟩,
    ⟨67, true, ((mkRat (118159) 500000))⟩,
    ⟨269, true, ((mkRat (18619) 100000))⟩,
    ⟨369, true, ((mkRat (299919) 1000000))⟩,
    ⟨279, true, ((mkRat (14279) 62500))⟩,
    ⟨19, true, ((mkRat (495171) 1000000))⟩,
    ⟨37, true, ((mkRat (749637) 1000000))⟩,
    ⟨36, true, ((mkRat (411637) 1000000))⟩,
    ⟨467, false, ((mkRat (13357) 31250))⟩,
    ⟨49, true, ((mkRat (125087) 250000))⟩,
    ⟨167, true, ((mkRat (172707) 500000))⟩,
    ⟨234, true, ((mkRat (271367) 500000))⟩,
    ⟨237, true, ((mkRat (67911) 200000))⟩,
    ⟨249, true, ((mkRat (222977) 500000))⟩,
    ⟨247, true, ((mkRat (390877) 500000))⟩,
    ⟨379, true, ((mkRat (142149) 500000))⟩,
    ⟨467, true, ((mkRat (3671) 10000))⟩,
    ⟨479, false, ((mkRat (8383) 50000))⟩,
    ⟨469, false, ((mkRat (14193) 62500))⟩,
    ⟨349, false, ((mkRat (180553) 500000))⟩,
    ⟨346, true, ((mkRat (194051) 1000000))⟩,
    ⟨469, true, ((mkRat (169647) 1000000))⟩,
    ⟨246, false, ((mkRat (64741) 500000))⟩,
    ⟨49, false, ((mkRat (576293) 1000000))⟩,
    ⟨167, false, ((mkRat (403113) 1000000))⟩,
    ⟨236, true, ((mkRat (276117) 1000000))⟩,
    ⟨279, true, ((mkRat (114671) 500000))⟩,
    ⟨267, true, ((mkRat (362873) 1000000))⟩,
    ⟨469, true, ((mkRat (173959) 1000000))⟩,
    ⟨479, true, ((mkRat (1349) 12500))⟩,
    ⟨249, false, ((mkRat (96523) 200000))⟩,
    ⟨46, true, ((mkRat (2551) 10000))⟩,
    ⟨67, false, ((mkRat (71257) 250000))⟩,
    ⟨467, false, ((mkRat (16419) 40000))⟩,
    ⟨69, false, ((mkRat (17543) 200000))⟩]
theorem mmpm_node_rmmmmpmmmEndRecords_eq : mmpm_node_rmmmmpmmmEndRecords = mmpm_node_rmmmmpmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmpmmmEndArea0_checked :
    mmpm_node_rmmmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts4 mmpm_node_rmmmmpmmmEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmEndArea1_checked :
    mmpm_node_rmmmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts4 mmpm_node_rmmmmpmmmEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmEndArea2_checked :
    mmpm_node_rmmmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts4 mmpm_node_rmmmmpmmmEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmEndArea3_checked :
    mmpm_node_rmmmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts4 mmpm_node_rmmmmpmmmEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmEndArea4_checked :
    mmpm_node_rmmmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts4 mmpm_node_rmmmmpmmmEndRecords (48,6) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmmEndArea_checked :
    mmpm_node_rmmmmpmmmEnd.area.check .mmpm mmpm_node_rmmmmpmmmEndInput mmpm_node_rmmmmpmmmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmpmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 6)] mmpm_node_rmmmmpmmmEndRecords_eq (by decide +kernel) mmpm_node_rmmmmpmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmmEndArea0_checked, mmpm_node_rmmmmpmmmEndArea1_checked, mmpm_node_rmmmmpmmmEndArea2_checked, mmpm_node_rmmmmpmmmEndArea3_checked, mmpm_node_rmmmmpmmmEndArea4_checked]

theorem mmpm_node_rmmmmpmmmEnd_checked : mmpm_node_rmmmmpmmmEnd.check .mmpm mmpm_node_rmmmmpmmmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmmmpmmmEndSigns_checked mmpm_node_rmmmmpmmmEndArea_checked
  rw [← mmpm_node_rmmmmpmmmEndRecords_eq]
  decide +kernel

def mmpm_node_rmmmmpmmm : Branch :=
  .refine mmpm_node_rmmmmpmmmStage0 (.area mmpm_node_rmmmmpmmmEnd)

theorem mmpm_node_rmmmmpmmm_checked : mmpm_node_rmmmmpmmm.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  change mmpm_node_rmmmmpmmmStage0.check .mmpm mmpm_node_rmmmmpmmmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) && (mmpm_node_rmmmmpmmmEnd.check .mmpm mmpm_node_rmmmmpmmmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true
  rw [mmpm_node_rmmmmpmmmStage0_checked, mmpm_node_rmmmmpmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
