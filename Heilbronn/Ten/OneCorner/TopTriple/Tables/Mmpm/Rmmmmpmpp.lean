module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmpmpp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmmmpmppStage0 : Stage :=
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
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), true)⟩ 4 1 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨2, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨2, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 2, 7) true, ((mkRat (5577356889) 15625000000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.floor (0, 3, 7) true, ((mkRat (40383) 62500))),
    (.floor (0, 3, 9) true, ((mkRat (2636931043) 6250000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (34946707593) 62500000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (53672735029) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (429705518171) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (157695943359) 250000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (9926104287) 15625000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 3, 9) true .box, ((mkRat (10933167989) 15625000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (272145920151) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (272145920151) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449281) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (35264514971) 62500000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (284982981829) 500000000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [40, 31, 12], ⟨areaIndex (0, 7, 9), false, ((mkRat (269683) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [47, 31, 22], ⟨areaIndex (1, 4, 9), false, ((mkRat (89573) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [7, 13, 9, 10, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (100999) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 29, 26, 27, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (129717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [25, 1, 21, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (361087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [57, 12, 32, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (36179) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [31, 3, 22, 12, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (24053) 250000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [19, 13, 28, 2, 22, 56, 46], ⟨areaIndex (0, 6, 7), true, ((mkRat (27649) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [15, 61, 18, 6, 17, 8, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (8989) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 2, 11, 18, 8, 20, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (9557) 50000))⟩⟩,
    ⟨.relation (.six 1 7 0 4 6 9), [10, 22, 13, 21, 12, 63, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (2997) 31250))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 31, 7, 22, 1, 28, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (57499) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [58, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (104667) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [21, 40, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (420539) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [25, 7, 38], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [25, 7, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [64, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (17619) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 70], ⟨areaIndex (0, 7, 9), false, ((mkRat (268231) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 65], ⟨areaIndex (0, 4, 9), false, ((mkRat (58837) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [62, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (10307) 31250))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 60, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (70553) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [66, 18, 56, 2, 70, 60, 59], ⟨areaIndex (4, 6, 9), true, ((mkRat (122223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, false⟩, [40, 31, 65, 70, 7, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (232669) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [40, 31, 65, 70, 1, 74], ⟨areaIndex (1, 4, 9), true, ((mkRat (6049) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [72, 75, 13, 10, 7, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (3491) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [72, 75, 13, 10, 34, 55], ⟨areaIndex (1, 4, 6), false, ((mkRat (270587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [43, 62, 18, 17, 16, 58], ⟨areaIndex (1, 4, 6), true, ((mkRat (18741) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [47, 31, 22, 77, 0, 7, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (55803) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 4, false⟩, [47, 31, 22, 77, 1, 40], ⟨areaIndex (0, 4, 9), false, ((mkRat (146009) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [51, 31, 28, 59, 18, 80, 63], ⟨areaIndex (1, 6, 9), true, ((mkRat (110833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [52, 33, 29, 27, 18, 63, 83], ⟨areaIndex (1, 6, 8), true, ((mkRat (22423) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [52, 33, 29, 27, 25, 59], ⟨areaIndex (3, 4, 8), true, ((mkRat (138241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [53, 33, 32, 31, 80, 63, 84], ⟨areaIndex (1, 6, 9), true, ((mkRat (112607) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 4, 0, 2, 3), true, ((mkRat (833) 1000), (mkRat (639) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 7) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (6383) 15625))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [8, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (449281) 500000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (66139493147) 100000000000))⟩⟩) ⟨areaIndex (3, 4, 7), areaIndex (2, 3, 7), areaIndex (2, 4, 7), (mkRat (49284) 15625)⟩, [25, 49], ⟨areaIndex (2, 4, 7), true, ((mkRat (574241) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [18, 78, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (25589) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [86, 2, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (298607) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [75, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (308223) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 17, 80], ⟨areaIndex (1, 2, 4), true, ((mkRat (55941) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 77, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (8837) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 68, 5, 69, 37], ⟨areaIndex (0, 2, 7), true, ((mkRat (370319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [7, 13, 81, 10, 82], ⟨areaIndex (0, 3, 6), true, ((mkRat (119921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [68, 13, 10, 65, 82], ⟨areaIndex (0, 6, 7), true, ((mkRat (30599) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 6⟩), [91, 18, 17, 58, 43], ⟨areaIndex (1, 4, 6), true, ((mkRat (5863) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [85, 69, 27, 7, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (117169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [59, 97, 29, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (35543) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [23, 58, 25, 73, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (29211) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [25, 1, 92, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (11407) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [98, 90, 32, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (76797) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [31, 89, 22, 90, 71], ⟨areaIndex (1, 4, 9), true, ((mkRat (52599) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [73, 95, 18, 93, 17, 69, 67], ⟨areaIndex (2, 3, 6), true, ((mkRat (727) 4000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [7, 17, 5, 18, 36, 79, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (52689) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 104, 68, 18, 69, 96, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (26479) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [88, 31, 7, 22, 1, 28, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (1841) 8000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [73, 31, 99, 22, 91, 28, 44], ⟨areaIndex (2, 7, 9), true, ((mkRat (642) 3125))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [100, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (833399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 94, 104], ⟨areaIndex (0, 1, 3), true, ((mkRat (21911) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [92, 40, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (418647) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 90], ⟨areaIndex (0, 7, 9), false, ((mkRat (510143) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [103, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (1471) 4000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 96], ⟨areaIndex (1, 2, 4), true, ((mkRat (4372) 15625))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 102, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (145599) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [51, 101, 31], ⟨areaIndex (3, 7, 9), false, ((mkRat (28041) 50000))⟩⟩,
    ⟨.relation (.anchorQuad false), [100], ⟨areaIndex (1, 2, 3), false, ((mkRat (19843) 31250))⟩⟩,
    ⟨.relation (.anchorQuad false), [112], ⟨areaIndex (1, 3, 4), false, ((mkRat (2529) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [108, 18, 94, 104, 90, 102, 101], ⟨areaIndex (4, 6, 9), true, ((mkRat (133973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [40, 31, 106, 90, 1, 114], ⟨areaIndex (1, 4, 9), true, ((mkRat (107973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [82, 118, 13, 10, 34, 55], ⟨areaIndex (1, 4, 6), false, ((mkRat (266927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [116, 103, 18, 17, 113, 100], ⟨areaIndex (1, 4, 6), true, ((mkRat (94443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [116, 103, 18, 17, 22, 107, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (13671) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [47, 31, 22, 119, 34, 110], ⟨areaIndex (0, 1, 9), false, ((mkRat (586829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [47, 31, 22, 119, 109, 7, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (291697) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [51, 30, 27, 98, 7, 69], ⟨areaIndex (0, 3, 8), true, ((mkRat (29737) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [51, 31, 28, 101, 18, 121, 105], ⟨areaIndex (1, 6, 9), true, ((mkRat (116103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [115, 33, 29, 27, 18, 105, 126], ⟨areaIndex (1, 6, 8), true, ((mkRat (14567) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [53, 33, 32, 31, 121, 105, 127], ⟨areaIndex (1, 6, 9), true, ((mkRat (117201) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [128, 104, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (315579) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [118, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (319973) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 17, 121], ⟨areaIndex (1, 2, 4), true, ((mkRat (280443) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [31, 119, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (293973) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [4, 130, 5, 124, 37], ⟨areaIndex (0, 2, 9), true, ((mkRat (67717) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [7, 13, 124, 10, 82], ⟨areaIndex (0, 3, 6), true, ((mkRat (243881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 6⟩), [131, 18, 17, 100, 116], ⟨areaIndex (1, 4, 6), true, ((mkRat (11817) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [112, 69, 45, 36, 108], ⟨areaIndex (2, 3, 7), true, ((mkRat (97449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [101, 125, 29, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (145231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [136, 100, 25, 112, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (10113) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [25, 1, 132, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (47083) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [117, 40, 25, 1, 7], ⟨areaIndex (1, 4, 7), false, ((mkRat (539637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [137, 130, 32, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (156677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [31, 129, 22, 130, 111], ⟨areaIndex (1, 4, 9), true, ((mkRat (57931) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [112, 13, 18, 133, 17, 124, 123], ⟨areaIndex (2, 3, 6), true, ((mkRat (193663) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [7, 17, 5, 18, 36, 120, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (106533) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 22, 25, 129, 69, 142, 40], ⟨areaIndex (1, 3, 9), true, ((mkRat (17199) 40000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 4 7), [5, 122, 87, 13, 93, 118, 40], ⟨areaIndex (2, 6, 9), true, ((mkRat (34863) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [109, 31, 7, 22, 1, 28, 117], ⟨areaIndex (0, 7, 9), true, ((mkRat (30621) 125000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [112, 31, 138, 22, 131, 28, 117], ⟨areaIndex (2, 7, 9), true, ((mkRat (225449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [139, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (821759) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 134, 144], ⟨areaIndex (0, 1, 3), true, ((mkRat (221707) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [132, 40, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (165221) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 130], ⟨areaIndex (0, 7, 9), false, ((mkRat (498393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 147], ⟨areaIndex (0, 4, 9), false, ((mkRat (286699) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [143, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (379663) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 135], ⟨areaIndex (1, 2, 4), true, ((mkRat (35067) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [146, 17, 128], ⟨areaIndex (1, 2, 9), true, ((mkRat (96129) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 142, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (150931) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 140, 22], ⟨areaIndex (1, 4, 9), false, ((mkRat (353637) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [138, 50, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (59527) 500000))⟩⟩,
    ⟨.relation (.anchorQuad false), [139], ⟨areaIndex (1, 2, 3), false, ((mkRat (77917) 125000))⟩⟩,
    ⟨.relation (.anchorQuad false), [154], ⟨areaIndex (1, 3, 4), false, ((mkRat (620337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [149, 18, 134, 144, 130, 142, 141], ⟨areaIndex (4, 6, 9), true, ((mkRat (36063) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 1, false⟩, [40, 31, 147, 130, 34, 151], ⟨areaIndex (0, 1, 9), false, ((mkRat (115171) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [153, 162, 13, 10, 7, 124], ⟨areaIndex (0, 3, 6), true, ((mkRat (124203) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [153, 162, 13, 10, 34, 158], ⟨areaIndex (1, 4, 6), false, ((mkRat (259821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 7, false⟩, [153, 162, 13, 10, 93, 87, 148], ⟨areaIndex (2, 6, 7), true, ((mkRat (63693) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [160, 143, 18, 17, 155, 139], ⟨areaIndex (1, 4, 6), true, ((mkRat (24513) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 9, true⟩, [160, 143, 18, 17, 156, 145], ⟨areaIndex (1, 6, 9), true, ((mkRat (121519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [160, 143, 18, 17, 22, 148, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (140511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [140, 31, 22, 142, 150, 7, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (592107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [51, 30, 27, 137, 7, 69], ⟨areaIndex (0, 3, 8), true, ((mkRat (30083) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [18, 164, 144], ⟨areaIndex (0, 1, 3), true, ((mkRat (447939) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [168, 144, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (80263) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [162, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (82563) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 17, 167], ⟨areaIndex (1, 2, 4), true, ((mkRat (71013) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [146, 17, 168], ⟨areaIndex (1, 2, 9), true, ((mkRat (194417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [4, 174, 5, 170, 37], ⟨areaIndex (0, 2, 9), true, ((mkRat (27543) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [7, 13, 170, 10, 153], ⟨areaIndex (0, 3, 6), true, ((mkRat (249819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 6⟩), [175, 18, 17, 139, 160], ⟨areaIndex (1, 4, 6), true, ((mkRat (6161) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 9⟩), [176, 18, 17, 145, 160], ⟨areaIndex (1, 6, 9), true, ((mkRat (30541) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [141, 171, 29, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (14659) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [159, 139, 25, 154, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (10723) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [25, 1, 157, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (48109) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [161, 40, 25, 1, 7], ⟨areaIndex (1, 4, 7), false, ((mkRat (264093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [181, 174, 32, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (19867) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [31, 173, 22, 174, 152], ⟨areaIndex (1, 4, 9), true, ((mkRat (121533) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [154, 13, 18, 177, 17, 170, 163], ⟨areaIndex (2, 3, 6), true, ((mkRat (201421) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [7, 17, 5, 18, 36, 165, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (13597) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 188, 68, 18, 69, 179, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (27217) 125000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 22, 25, 173, 69, 186, 40], ⟨areaIndex (1, 3, 9), true, ((mkRat (43869) 100000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 4 7), [5, 169, 87, 13, 93, 162, 40], ⟨areaIndex (2, 6, 9), true, ((mkRat (36039) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [7, 169, 25, 13, 69, 162, 40], ⟨areaIndex (3, 6, 9), true, ((mkRat (166339) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [172, 31, 7, 22, 1, 28, 161], ⟨areaIndex (0, 7, 9), true, ((mkRat (25113) 100000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [154, 31, 182, 22, 175, 28, 161], ⟨areaIndex (2, 7, 9), true, ((mkRat (118057) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [183, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (813551) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 178, 188], ⟨areaIndex (0, 1, 3), true, ((mkRat (90319) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [157, 40, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (102277) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 174], ⟨areaIndex (0, 7, 9), false, ((mkRat (244057) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 193], ⟨areaIndex (0, 4, 9), false, ((mkRat (141809) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [187, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (387421) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 179], ⟨areaIndex (1, 2, 4), true, ((mkRat (8893) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [166, 17, 189], ⟨areaIndex (1, 2, 7), true, ((mkRat (629201) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [191, 17, 180], ⟨areaIndex (1, 2, 9), true, ((mkRat (395359) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 186, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (307533) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 184, 22], ⟨areaIndex (1, 4, 9), false, ((mkRat (171093) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [182, 50, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (69287) 500000))⟩⟩,
    ⟨.relation (.anchorQuad false), [183], ⟨areaIndex (1, 2, 3), false, ((mkRat (76891) 125000))⟩⟩,
    ⟨.relation (.anchorQuad false), [200], ⟨areaIndex (1, 3, 4), false, ((mkRat (612579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [195, 18, 178, 188, 174, 186, 185], ⟨areaIndex (4, 6, 9), true, ((mkRat (150393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 7, false⟩, [163, 180, 13, 188, 93, 202, 194], ⟨areaIndex (2, 6, 7), true, ((mkRat (328067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 1, false⟩, [40, 31, 193, 174, 34, 197], ⟨areaIndex (0, 1, 9), false, ((mkRat (566771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 3, true⟩, [40, 31, 193, 174, 196, 208, 45], ⟨areaIndex (1, 3, 9), false, ((mkRat (340991) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [199, 209, 13, 10, 7, 170], ⟨areaIndex (0, 3, 6), true, ((mkRat (252533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, false⟩, [199, 209, 13, 10, 68, 193], ⟨areaIndex (0, 6, 7), true, ((mkRat (160991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [199, 209, 13, 10, 34, 205], ⟨areaIndex (1, 4, 6), false, ((mkRat (31337) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [207, 187, 18, 17, 201, 183], ⟨areaIndex (1, 4, 6), true, ((mkRat (25303) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 9, true⟩, [207, 187, 18, 17, 203, 190], ⟨areaIndex (1, 6, 9), true, ((mkRat (63049) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [207, 187, 18, 17, 22, 194, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (71379) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [184, 31, 22, 186, 196, 7, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (24131) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [51, 30, 27, 181, 7, 69], ⟨areaIndex (0, 3, 8), true, ((mkRat (120947) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [18, 213, 188], ⟨areaIndex (0, 1, 3), true, ((mkRat (454309) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [189, 188, 214], ⟨areaIndex (0, 1, 7), true, ((mkRat (487503) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [217, 188, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (163937) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [209, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (336393) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 17, 216], ⟨areaIndex (1, 2, 4), true, ((mkRat (71803) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [191, 17, 217], ⟨areaIndex (1, 2, 9), true, ((mkRat (399293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [4, 224, 5, 219, 37], ⟨areaIndex (0, 2, 9), true, ((mkRat (280617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [7, 13, 219, 10, 199], ⟨areaIndex (0, 3, 6), true, ((mkRat (63591) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 6⟩), [225, 18, 17, 183, 207], ⟨areaIndex (1, 4, 6), true, ((mkRat (101611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 9⟩), [226, 18, 17, 190, 207], ⟨areaIndex (1, 6, 9), true, ((mkRat (126693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [185, 220, 29, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (147451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [206, 183, 25, 200, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (22411) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [25, 1, 204, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (97693) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [208, 40, 25, 1, 7], ⟨areaIndex (1, 4, 7), false, ((mkRat (520729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [231, 224, 32, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (501) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [25, 222, 204, 69, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (154459) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [31, 223, 22, 224, 198], ⟨areaIndex (1, 4, 9), true, ((mkRat (63281) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [236, 13, 28, 188, 22, 228, 212], ⟨areaIndex (0, 6, 7), true, ((mkRat (163439) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [200, 13, 18, 227, 17, 219, 211], ⟨areaIndex (2, 3, 6), true, ((mkRat (104303) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [7, 17, 5, 18, 36, 215, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (22331) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 240, 68, 18, 69, 229, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (55499) 250000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 22, 25, 223, 69, 237, 40], ⟨areaIndex (1, 3, 9), true, ((mkRat (223959) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 209, 232, 13, 5, 192, 37], ⟨areaIndex (2, 6, 9), true, ((mkRat (92571) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [7, 218, 25, 13, 69, 209, 40], ⟨areaIndex (3, 6, 9), true, ((mkRat (16997) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [221, 31, 7, 22, 1, 28, 208], ⟨areaIndex (0, 7, 9), true, ((mkRat (255277) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [200, 31, 232, 22, 225, 28, 208], ⟨areaIndex (2, 7, 9), true, ((mkRat (122033) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [233, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (807651) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 228, 240], ⟨areaIndex (0, 1, 3), true, ((mkRat (459019) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [204, 40, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (162509) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [241, 240, 238], ⟨areaIndex (0, 1, 7), true, ((mkRat (49709) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 224], ⟨areaIndex (0, 7, 9), false, ((mkRat (481973) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 245], ⟨areaIndex (0, 4, 9), false, ((mkRat (563089) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [239, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (197303) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 229], ⟨areaIndex (1, 2, 4), true, ((mkRat (287611) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [210, 17, 241], ⟨areaIndex (1, 2, 7), true, ((mkRat (643063) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [243, 17, 230], ⟨areaIndex (1, 2, 9), true, ((mkRat (80967) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 237, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (156281) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 234, 22], ⟨areaIndex (1, 4, 9), false, ((mkRat (334729) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [232, 50, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (77007) 500000))⟩⟩,
    ⟨.relation (.anchorQuad false), [233], ⟨areaIndex (1, 2, 3), false, ((mkRat (152307) 250000))⟩⟩,
    ⟨.relation (.anchorQuad false), [253], ⟨areaIndex (1, 3, 4), false, ((mkRat (302697) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [247, 18, 228, 240, 224, 237, 235], ⟨areaIndex (4, 6, 9), true, ((mkRat (15539) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 7, false⟩, [211, 230, 13, 240, 93, 255, 246], ⟨areaIndex (2, 6, 7), true, ((mkRat (168879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 3, true⟩, [40, 31, 245, 224, 248, 261, 45], ⟨areaIndex (1, 3, 9), false, ((mkRat (677911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [252, 262, 13, 10, 7, 219], ⟨areaIndex (0, 3, 6), true, ((mkRat (256237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [252, 262, 13, 10, 34, 258], ⟨areaIndex (1, 4, 6), false, ((mkRat (24467) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [260, 239, 18, 17, 254, 233], ⟨areaIndex (1, 4, 6), true, ((mkRat (25889) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 9, true⟩, [260, 239, 18, 17, 256, 242], ⟨areaIndex (1, 6, 9), true, ((mkRat (65087) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [260, 239, 18, 17, 22, 246, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (144453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [234, 31, 22, 237, 34, 249], ⟨areaIndex (0, 1, 9), false, ((mkRat (279793) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [234, 31, 22, 237, 248, 7, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (612437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [51, 30, 27, 231, 7, 69], ⟨areaIndex (0, 3, 8), true, ((mkRat (121337) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [18, 265, 240], ⟨areaIndex (0, 1, 3), true, ((mkRat (115223) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [268, 240, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (334829) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [262, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (34139) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 17, 267], ⟨areaIndex (1, 2, 4), true, ((mkRat (72389) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [243, 17, 268], ⟨areaIndex (1, 2, 9), true, ((mkRat (102079) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [4, 275, 5, 271, 37], ⟨areaIndex (0, 2, 9), true, ((mkRat (71217) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [7, 13, 271, 10, 252], ⟨areaIndex (0, 3, 6), true, ((mkRat (1031) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 6⟩), [276, 18, 17, 233, 260], ⟨areaIndex (1, 4, 6), true, ((mkRat (103853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 9⟩), [277, 18, 17, 242, 260], ⟨areaIndex (1, 6, 9), true, ((mkRat (65353) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [235, 272, 29, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (73993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [259, 233, 25, 253, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (1487) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [25, 1, 257, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (99001) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [261, 40, 25, 1, 7], ⟨areaIndex (1, 4, 7), false, ((mkRat (513823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [282, 275, 32, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (16139) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [25, 250, 257, 69, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (629169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [31, 274, 22, 275, 251], ⟨areaIndex (1, 4, 9), true, ((mkRat (130481) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [287, 13, 28, 240, 22, 279, 264], ⟨areaIndex (0, 6, 7), true, ((mkRat (1341) 8000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [253, 13, 18, 278, 17, 271, 270], ⟨areaIndex (2, 3, 6), true, ((mkRat (53677) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [7, 17, 5, 18, 36, 266, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (113557) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 291, 68, 18, 69, 280, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (44997) 200000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 22, 25, 274, 69, 288, 40], ⟨areaIndex (1, 3, 9), true, ((mkRat (456357) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 262, 283, 13, 5, 244, 37], ⟨areaIndex (2, 6, 9), true, ((mkRat (189847) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [7, 269, 25, 13, 69, 262, 40], ⟨areaIndex (3, 6, 9), true, ((mkRat (34571) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [273, 31, 7, 22, 1, 28, 261], ⟨areaIndex (0, 7, 9), true, ((mkRat (129659) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [253, 31, 283, 22, 276, 28, 261], ⟨areaIndex (2, 7, 9), true, ((mkRat (25117) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [284, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (802419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 279, 291], ⟨areaIndex (0, 1, 3), true, ((mkRat (464307) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [257, 40, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (201879) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [292, 291, 289], ⟨areaIndex (0, 1, 7), true, ((mkRat (506167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 275], ⟨areaIndex (0, 7, 9), false, ((mkRat (29811) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 296], ⟨areaIndex (0, 4, 9), false, ((mkRat (69881) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [290, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (100177) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 280], ⟨areaIndex (1, 2, 4), true, ((mkRat (289853) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [263, 17, 292], ⟨areaIndex (1, 2, 7), true, ((mkRat (655743) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [294, 17, 281], ⟨areaIndex (1, 2, 9), true, ((mkRat (413553) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 288, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (316481) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 285, 22], ⟨areaIndex (1, 4, 9), false, ((mkRat (327823) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [283, 50, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (41797) 250000))⟩⟩,
    ⟨.relation (.anchorQuad false), [284], ⟨areaIndex (1, 2, 3), false, ((mkRat (150999) 250000))⟩⟩,
    ⟨.relation (.anchorQuad false), [304], ⟨areaIndex (1, 3, 4), false, ((mkRat (149823) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [298, 18, 279, 291, 275, 288, 286], ⟨areaIndex (4, 6, 9), true, ((mkRat (159299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 7, false⟩, [270, 281, 13, 291, 93, 306, 297], ⟨areaIndex (2, 6, 7), true, ((mkRat (173119) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 3, true⟩, [40, 31, 296, 275, 299, 312, 45], ⟨areaIndex (1, 3, 9), false, ((mkRat (134867) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [303, 313, 13, 10, 7, 271], ⟨areaIndex (0, 3, 6), true, ((mkRat (129807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [303, 313, 13, 10, 34, 309], ⟨areaIndex (1, 4, 6), false, ((mkRat (59837) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [311, 290, 18, 17, 305, 284], ⟨areaIndex (1, 4, 6), true, ((mkRat (26401) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 9, true⟩, [311, 290, 18, 17, 307, 293], ⟨areaIndex (1, 6, 9), true, ((mkRat (133943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [311, 290, 18, 17, 22, 297, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (145993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [285, 31, 22, 288, 34, 300], ⟨areaIndex (0, 1, 9), false, ((mkRat (276489) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [285, 31, 22, 288, 299, 7, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (15489) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [51, 30, 27, 282, 7, 69], ⟨areaIndex (0, 3, 8), true, ((mkRat (121579) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [18, 316, 291], ⟨areaIndex (0, 1, 3), true, ((mkRat (466171) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [319, 291, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (681) 2000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [313, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (345299) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 17, 318], ⟨areaIndex (1, 2, 4), true, ((mkRat (72901) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [294, 17, 319], ⟨areaIndex (1, 2, 9), true, ((mkRat (41679) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [4, 326, 5, 322, 37], ⟨areaIndex (0, 2, 9), true, ((mkRat (11527) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [7, 13, 322, 10, 303], ⟨areaIndex (0, 3, 6), true, ((mkRat (260799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 6⟩), [327, 18, 17, 284, 311], ⟨areaIndex (1, 4, 6), true, ((mkRat (52937) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 9⟩), [328, 18, 17, 293, 311], ⟨areaIndex (1, 6, 9), true, ((mkRat (67221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [286, 323, 29, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (7419) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [310, 284, 25, 304, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (191583) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [25, 1, 308, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (400081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [312, 40, 25, 1, 7], ⟨areaIndex (1, 4, 7), false, ((mkRat (253979) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [333, 326, 32, 7, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (81111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [25, 301, 308, 69, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (79903) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [30, 301, 308, 14, 40], ⟨areaIndex (1, 7, 8), true, ((mkRat (749) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [31, 325, 22, 326, 302], ⟨areaIndex (1, 4, 9), true, ((mkRat (26743) 200000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [338, 13, 28, 291, 22, 330, 315], ⟨areaIndex (0, 6, 7), true, ((mkRat (42777) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [304, 13, 18, 329, 17, 322, 321], ⟨areaIndex (2, 3, 6), true, ((mkRat (110027) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [7, 17, 5, 18, 36, 317, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (28809) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 343, 68, 18, 69, 331, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (113827) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 22, 25, 325, 69, 340, 40], ⟨areaIndex (1, 3, 9), true, ((mkRat (115817) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [301, 29, 22, 323, 325, 27, 302], ⟨areaIndex (1, 3, 8), true, ((mkRat (53123) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 313, 334, 13, 5, 295, 37], ⟨areaIndex (2, 6, 9), true, ((mkRat (48417) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [7, 320, 25, 13, 69, 313, 40], ⟨areaIndex (3, 6, 9), true, ((mkRat (350447) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [324, 31, 7, 22, 1, 28, 312], ⟨areaIndex (0, 7, 9), true, ((mkRat (131389) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [304, 31, 334, 22, 327, 28, 312], ⟨areaIndex (2, 7, 9), true, ((mkRat (1287) 5000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [335, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (399171) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 330, 343], ⟨areaIndex (0, 1, 3), true, ((mkRat (93807) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [308, 40, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (803597) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [344, 343, 341], ⟨areaIndex (0, 1, 7), true, ((mkRat (256999) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 326], ⟨areaIndex (0, 7, 9), false, ((mkRat (473067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 349], ⟨areaIndex (0, 4, 9), false, ((mkRat (138897) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [342, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (203027) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 331], ⟨areaIndex (1, 2, 4), true, ((mkRat (145937) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [314, 17, 344], ⟨areaIndex (1, 2, 7), true, ((mkRat (166723) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [347, 17, 332], ⟨areaIndex (1, 2, 9), true, ((mkRat (42111) 100000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 340, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (63943) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 336, 22], ⟨areaIndex (1, 4, 9), false, ((mkRat (160979) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [334, 50, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (44651) 250000))⟩⟩,
    ⟨.relation (.anchorQuad false), [335], ⟨areaIndex (1, 2, 3), false, ((mkRat (599919) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [357], ⟨areaIndex (1, 3, 4), false, ((mkRat (296973) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [351, 18, 330, 343, 326, 340, 337], ⟨areaIndex (4, 6, 9), true, ((mkRat (162477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 7, false⟩, [321, 332, 13, 343, 93, 359, 350], ⟨areaIndex (2, 6, 7), true, ((mkRat (353721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 3, true⟩, [40, 31, 349, 326, 352, 365, 45], ⟨areaIndex (1, 3, 9), false, ((mkRat (26847) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, true⟩, [40, 31, 349, 326, 38, 51], ⟨areaIndex (3, 7, 9), false, ((mkRat (268047) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [356, 366, 13, 10, 7, 322], ⟨areaIndex (0, 3, 6), true, ((mkRat (262423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [356, 366, 13, 10, 34, 362], ⟨areaIndex (1, 4, 6), false, ((mkRat (58737) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [364, 342, 18, 17, 358, 335], ⟨areaIndex (1, 4, 6), true, ((mkRat (107267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 9, true⟩, [364, 342, 18, 17, 360, 345], ⟨areaIndex (1, 6, 9), true, ((mkRat (137097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [364, 342, 18, 17, 22, 350, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (147319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [45, 27, 339, 346, 1, 37, 40], ⟨areaIndex (0, 4, 8), false, ((mkRat (6873) 8000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [336, 31, 22, 340, 34, 353], ⟨areaIndex (0, 1, 9), false, ((mkRat (109511) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [336, 31, 22, 340, 352, 7, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (625667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [369, 33, 29, 27, 25, 337], ⟨areaIndex (3, 4, 8), true, ((mkRat (74267) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [18, 370, 343], ⟨areaIndex (0, 1, 3), true, ((mkRat (470659) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [373, 343, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (345333) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [366, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (348477) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 17, 372], ⟨areaIndex (1, 2, 4), true, ((mkRat (293267) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [347, 17, 373], ⟨areaIndex (1, 2, 9), true, ((mkRat (84753) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [4, 381, 5, 377, 37], ⟨areaIndex (0, 2, 9), true, ((mkRat (58199) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [7, 13, 377, 10, 356], ⟨areaIndex (0, 3, 6), true, ((mkRat (52689) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 6⟩), [382, 18, 17, 335, 364], ⟨areaIndex (1, 4, 6), true, ((mkRat (107483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 9⟩), [383, 18, 17, 345, 364], ⟨areaIndex (1, 6, 9), true, ((mkRat (34377) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [378, 69, 27, 7, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (121827) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [337, 388, 29, 7, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (148709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [363, 335, 25, 357, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (24571) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [25, 1, 361, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (201723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [365, 40, 25, 1, 7], ⟨areaIndex (1, 4, 7), false, ((mkRat (25141) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [389, 381, 32, 7, 375], ⟨areaIndex (3, 4, 9), true, ((mkRat (81479) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [25, 354, 361, 69, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (32389) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [30, 354, 361, 14, 40], ⟨areaIndex (1, 7, 8), true, ((mkRat (189977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [31, 380, 22, 381, 355], ⟨areaIndex (1, 4, 9), true, ((mkRat (27279) 200000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [394, 13, 28, 343, 22, 385, 368], ⟨areaIndex (0, 6, 7), true, ((mkRat (43541) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [357, 13, 18, 384, 17, 377, 376], ⟨areaIndex (2, 3, 6), true, ((mkRat (224657) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [7, 17, 5, 18, 36, 371, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (933) 8000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 399, 68, 18, 69, 386, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (229817) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 22, 25, 380, 69, 396, 40], ⟨areaIndex (1, 3, 9), true, ((mkRat (234549) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [354, 29, 22, 388, 380, 27, 355], ⟨areaIndex (1, 3, 8), true, ((mkRat (43367) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 366, 390, 13, 5, 348, 37], ⟨areaIndex (2, 6, 9), true, ((mkRat (196859) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [7, 374, 25, 13, 69, 366, 40], ⟨areaIndex (3, 6, 9), true, ((mkRat (567) 1600))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [379, 31, 7, 22, 1, 28, 365], ⟨areaIndex (0, 7, 9), true, ((mkRat (132923) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [357, 31, 390, 22, 382, 28, 365], ⟨areaIndex (2, 7, 9), true, ((mkRat (16431) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [391, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (794977) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 385, 399], ⟨areaIndex (0, 1, 3), true, ((mkRat (47307) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [361, 40, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (800363) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [400, 399, 397], ⟨areaIndex (0, 1, 7), true, ((mkRat (260303) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 381], ⟨areaIndex (0, 7, 9), false, ((mkRat (469889) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 405], ⟨areaIndex (0, 4, 9), false, ((mkRat (13813) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [398, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (410657) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 386], ⟨areaIndex (1, 2, 4), true, ((mkRat (293483) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [367, 17, 400], ⟨areaIndex (1, 2, 7), true, ((mkRat (338269) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [403, 17, 387], ⟨areaIndex (1, 2, 9), true, ((mkRat (427367) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 396, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (64479) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 392, 22], ⟨areaIndex (1, 4, 9), false, ((mkRat (15841) 50000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [390, 50, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (94287) 500000))⟩⟩,
    ⟨.relation (.anchorQuad false), [391], ⟨areaIndex (1, 2, 3), false, ((mkRat (298277) 500000))⟩⟩,
    ⟨.relation (.anchorQuad false), [413], ⟨areaIndex (1, 3, 4), false, ((mkRat (589343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [407, 18, 385, 399, 381, 396, 393], ⟨areaIndex (4, 6, 9), true, ((mkRat (82551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 7, false⟩, [376, 387, 13, 399, 93, 415, 406], ⟨areaIndex (2, 6, 7), true, ((mkRat (5627) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 3, true⟩, [40, 31, 405, 381, 408, 421, 45], ⟨areaIndex (1, 3, 9), false, ((mkRat (133679) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, true⟩, [40, 31, 405, 381, 38, 51], ⟨areaIndex (3, 7, 9), false, ((mkRat (266283) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [412, 422, 13, 10, 7, 377], ⟨areaIndex (0, 3, 6), true, ((mkRat (66227) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [412, 422, 13, 10, 34, 418], ⟨areaIndex (1, 4, 6), false, ((mkRat (231189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [420, 398, 18, 17, 414, 391], ⟨areaIndex (1, 4, 6), true, ((mkRat (108647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 9, true⟩, [420, 398, 18, 17, 416, 401], ⟨areaIndex (1, 6, 9), true, ((mkRat (69877) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [420, 398, 18, 17, 22, 406, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (74241) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [45, 27, 395, 402, 1, 37, 40], ⟨areaIndex (0, 4, 8), false, ((mkRat (429373) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [392, 31, 22, 396, 34, 409], ⟨areaIndex (0, 1, 9), false, ((mkRat (542901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [392, 31, 22, 396, 408, 7, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (630857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [425, 33, 29, 27, 25, 393], ⟨areaIndex (3, 4, 8), true, ((mkRat (149647) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [18, 426, 399], ⟨areaIndex (0, 1, 3), true, ((mkRat (474533) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [429, 399, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (349379) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [422, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (175551) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 17, 428], ⟨areaIndex (1, 2, 4), true, ((mkRat (294647) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [403, 17, 429], ⟨areaIndex (1, 2, 9), true, ((mkRat (429613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [4, 437, 5, 433, 37], ⟨areaIndex (0, 2, 9), true, ((mkRat (293383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [7, 13, 433, 10, 412], ⟨areaIndex (0, 3, 6), true, ((mkRat (265781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 6⟩), [438, 18, 17, 391, 420], ⟨areaIndex (1, 4, 6), true, ((mkRat (108829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 9⟩), [439, 18, 17, 401, 420], ⟨areaIndex (1, 6, 9), true, ((mkRat (17513) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [434, 69, 27, 7, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (244661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [419, 391, 25, 413, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (100459) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [25, 1, 417, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (203117) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [421, 40, 25, 1, 7], ⟨areaIndex (1, 4, 7), false, ((mkRat (99679) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [434, 437, 32, 7, 431], ⟨areaIndex (3, 4, 9), true, ((mkRat (40967) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [25, 410, 417, 69, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (654961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [30, 410, 417, 14, 40], ⟨areaIndex (1, 7, 8), true, ((mkRat (192273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [31, 436, 22, 437, 411], ⟨areaIndex (1, 4, 9), true, ((mkRat (69319) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [449, 13, 28, 399, 22, 441, 424], ⟨areaIndex (0, 6, 7), true, ((mkRat (22099) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [413, 13, 18, 440, 17, 433, 432], ⟨areaIndex (2, 3, 6), true, ((mkRat (22867) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [7, 17, 5, 18, 36, 427, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (117811) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 454, 68, 18, 69, 442, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (115821) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 22, 25, 436, 69, 451, 40], ⟨areaIndex (1, 3, 9), true, ((mkRat (473977) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [410, 29, 22, 444, 436, 27, 411], ⟨areaIndex (1, 3, 8), true, ((mkRat (220609) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 422, 445, 13, 5, 404, 37], ⟨areaIndex (2, 6, 9), true, ((mkRat (24943) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [7, 430, 25, 13, 69, 422, 40], ⟨areaIndex (3, 6, 9), true, ((mkRat (35769) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [435, 31, 7, 22, 1, 28, 421], ⟨areaIndex (0, 7, 9), true, ((mkRat (134267) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [413, 31, 445, 22, 438, 28, 421], ⟨areaIndex (2, 7, 9), true, ((mkRat (133851) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [446, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (792189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 441, 454], ⟨areaIndex (0, 1, 3), true, ((mkRat (29787) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [417, 40, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (797683) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [455, 454, 452], ⟨areaIndex (0, 1, 7), true, ((mkRat (105249) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 437], ⟨areaIndex (0, 7, 9), false, ((mkRat (7301) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 460], ⟨areaIndex (0, 4, 9), false, ((mkRat (68729) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [453, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (41467) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 442], ⟨areaIndex (1, 2, 4), true, ((mkRat (294829) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [423, 17, 455], ⟨areaIndex (1, 2, 7), true, ((mkRat (68477) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [458, 17, 443], ⟨areaIndex (1, 2, 9), true, ((mkRat (54081) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 451, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (162319) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 447, 22], ⟨areaIndex (1, 4, 9), false, ((mkRat (62479) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [445, 50, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (98637) 500000))⟩⟩,
    ⟨.relation (.anchorQuad false), [446], ⟨areaIndex (1, 2, 3), false, ((mkRat (296883) 500000))⟩⟩,
    ⟨.relation (.anchorQuad false), [468], ⟨areaIndex (1, 3, 4), false, ((mkRat (58533) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [462, 18, 441, 454, 437, 451, 448], ⟨areaIndex (4, 6, 9), true, ((mkRat (41833) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 7, false⟩, [432, 443, 13, 454, 93, 470, 461], ⟨areaIndex (2, 6, 7), true, ((mkRat (91407) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 3, true⟩, [40, 31, 460, 437, 463, 476, 45], ⟨areaIndex (1, 3, 9), false, ((mkRat (665941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [40, 31, 460, 437, 69, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (139531) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, true⟩, [40, 31, 460, 437, 38, 51], ⟨areaIndex (3, 7, 9), false, ((mkRat (264817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [467, 477, 13, 10, 7, 433], ⟨areaIndex (0, 3, 6), true, ((mkRat (267081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [467, 477, 13, 10, 34, 473], ⟨areaIndex (1, 4, 6), false, ((mkRat (114001) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [467, 477, 13, 10, 69, 25, 480], ⟨areaIndex (3, 6, 7), true, ((mkRat (243363) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 4, true⟩, [475, 453, 18, 17, 469, 446], ⟨areaIndex (1, 4, 6), true, ((mkRat (21961) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 9, true⟩, [475, 453, 18, 17, 471, 456], ⟨areaIndex (1, 6, 9), true, ((mkRat (71001) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [45, 27, 450, 457, 1, 37, 40], ⟨areaIndex (0, 4, 8), false, ((mkRat (858417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [447, 31, 22, 451, 34, 464], ⟨areaIndex (0, 1, 9), false, ((mkRat (107787) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [447, 31, 22, 451, 463, 7, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (635303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [481, 33, 29, 27, 25, 448], ⟨areaIndex (3, 4, 8), true, ((mkRat (30127) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [18, 482, 454], ⟨areaIndex (0, 1, 3), true, ((mkRat (119473) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [486, 454, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (352813) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [477, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (88333) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 17, 485], ⟨areaIndex (1, 2, 4), true, ((mkRat (59161) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [458, 17, 486], ⟨areaIndex (1, 2, 9), true, ((mkRat (217273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [4, 493, 5, 489, 37], ⟨areaIndex (0, 2, 9), true, ((mkRat (73857) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [7, 13, 489, 10, 467], ⟨areaIndex (0, 3, 6), true, ((mkRat (267833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 6⟩), [494, 18, 17, 446, 475], ⟨areaIndex (1, 4, 6), true, ((mkRat (54979) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 9⟩), [495, 18, 17, 456, 475], ⟨areaIndex (1, 6, 9), true, ((mkRat (142299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [474, 446, 25, 468, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (204727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [25, 18, 484, 446, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (291873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [25, 1, 472, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (51071) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [490, 493, 32, 7, 487], ⟨areaIndex (3, 4, 9), true, ((mkRat (82363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [25, 465, 472, 69, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (330527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [31, 492, 22, 493, 466], ⟨areaIndex (1, 4, 9), true, ((mkRat (2196) 15625))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [504, 13, 480, 454, 22, 497, 479], ⟨areaIndex (0, 6, 7), true, ((mkRat (179089) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [468, 13, 18, 496, 17, 489, 488], ⟨areaIndex (2, 3, 6), true, ((mkRat (46433) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [7, 17, 5, 18, 36, 483, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (3713) 31250))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 508, 68, 18, 69, 498, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (11659) 50000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [4, 477, 500, 13, 5, 459, 37], ⟨areaIndex (2, 6, 9), true, ((mkRat (100919) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [491, 31, 7, 22, 1, 480, 476], ⟨areaIndex (0, 7, 9), true, ((mkRat (135459) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 4), [468, 31, 500, 22, 494, 480, 476], ⟨areaIndex (2, 7, 9), true, ((mkRat (8499) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [502, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (157971) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 497, 508], ⟨areaIndex (0, 1, 3), true, ((mkRat (479649) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [472, 40, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (9943) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [509, 508, 506], ⟨areaIndex (0, 1, 7), true, ((mkRat (106217) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [499, 508, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (70823) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [500, 36, 37], ⟨areaIndex (0, 2, 4), false, ((mkRat (788969) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 40, 511], ⟨areaIndex (0, 4, 9), false, ((mkRat (68431) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [507, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (83633) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [478, 17, 509], ⟨areaIndex (1, 2, 7), true, ((mkRat (21619) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [510, 17, 499], ⟨areaIndex (1, 2, 9), true, ((mkRat (437137) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 505, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (20409) 62500))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [500, 50, 25], ⟨areaIndex (2, 3, 7), true, ((mkRat (51223) 250000))⟩⟩,
    ⟨.relation (.anchorQuad false), [502], ⟨areaIndex (1, 2, 3), false, ((mkRat (73929) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [513, 18, 497, 508, 68, 523, 25], ⟨areaIndex (4, 6, 7), true, ((mkRat (214709) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [513, 18, 497, 508, 493, 505, 503], ⟨areaIndex (4, 6, 9), true, ((mkRat (33847) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, true⟩, [40, 526, 506, 10, 37, 38], ⟨areaIndex (0, 3, 6), false, ((mkRat (515383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [40, 31, 511, 493, 69, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (280877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, true⟩, [40, 31, 511, 493, 38, 51], ⟨areaIndex (3, 7, 9), false, ((mkRat (131783) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [519, 527, 13, 10, 7, 489], ⟨areaIndex (0, 3, 6), true, ((mkRat (268999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [519, 527, 13, 10, 69, 25, 529], ⟨areaIndex (3, 6, 7), true, ((mkRat (490147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 7, true⟩, [525, 507, 18, 17, 515, 93, 69], ⟨areaIndex (0, 6, 7), false, ((mkRat (74427) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 7, true⟩, [525, 507, 18, 17, 45, 49], ⟨areaIndex (3, 6, 7), false, ((mkRat (17539) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [525, 507, 18, 17, 22, 512, 529], ⟨areaIndex (6, 7, 9), true, ((mkRat (37671) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 1, true⟩, [530, 33, 29, 27, 514, 516, 517], ⟨areaIndex (0, 1, 8), true, ((mkRat (101871) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [530, 33, 29, 27, 520, 521, 522], ⟨areaIndex (1, 2, 8), true, ((mkRat (46979) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [530, 33, 29, 27, 25, 503], ⟨areaIndex (3, 4, 8), true, ((mkRat (151501) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 518 (0, 2, 4) true, [((mkRat (788969) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 514 (0, 1, 3) false, [((mkRat (-479649) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 513 (0, 1, 3) false, [((mkRat (157971) 200000), []), (-1, [0])]⟩,
    ⟨.endpoint 516 (0, 1, 7) false, [((mkRat (-106217) 200000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 524 (2, 3, 7) true, [((mkRat (-51223) 250000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 500 (2, 3, 4) true, [((mkRat (295273) 500000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 520 (1, 2, 3) true, [((mkRat (-83633) 200000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 25 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 502 (1, 3, 4) true, [((mkRat (73929) 125000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 523 (1, 4, 7) false, [((mkRat (-20409) 62500), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 507 (2, 3, 6) true, [((mkRat (-46433) 200000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 501 (3, 4, 6) true, [((mkRat (708127) 1000000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 532 (3, 6, 7) false, [((mkRat (-490147) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 526 (4, 6, 7) true, [((mkRat (-214709) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 508 (0, 1, 6) false, [((mkRat (-3713) 31250), []), (1, [0, 6])]⟩,
    ⟨.endpoint 30 (4, 7, 8) false, [((mkRat (-279) 1000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 538 (3, 4, 8) false, [((mkRat (-1151501) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 536 (0, 1, 8) false, [((mkRat (-101871) 250000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 529 (3, 7, 9) true, [((mkRat (-280877) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 503 (3, 4, 9) false, [((mkRat (-582363) 500000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 517 (0, 1, 9) false, [((mkRat (-70823) 200000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 29 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 506 (0, 6, 7) false, [((mkRat (-179089) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 511 (0, 7, 9) true, [((mkRat (-135459) 500000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 18 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 22 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 537 (1, 2, 8) true, [((mkRat (-46979) 100000), []), (-1, [0, 1]), (1, [0, 10]), (1, [1, 11])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 9, 6, 0), true, ((mkRat (5299) 10000), (mkRat (3881) 10000), (mkRat (3049) 10000)), ⟨.record 529, (mkRat (280877) 1000000)⟩, ⟨.record 535, (mkRat (37671) 250000)⟩, ⟨.record 13, (mkRat (93) 1000)⟩, ⟨.record 69, (mkRat (91351) 125000)⟩, ⟨.record 534, (mkRat (17539) 25000)⟩, ⟨.record 531, (mkRat (268999) 1000000)⟩, ⟨.record 533, (mkRat (74427) 200000)⟩⟩, true, ⟨.record 38, (mkRat (455682600023) 500000000000)⟩⟩, [((mkRat (306683604977) 500000000000), [2, 6]), ((mkRat (-152473241) 100000000), [6, 9]), ((mkRat (-306683604977) 500000000000), [7]), ((mkRat (152473241) 100000000), [7, 8])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 9, 6, 0), true, ((mkRat (5299) 10000), (mkRat (3881) 10000), (mkRat (3049) 10000)), ⟨.record 529, (mkRat (280877) 1000000)⟩, ⟨.record 535, (mkRat (37671) 250000)⟩, ⟨.record 13, (mkRat (93) 1000)⟩, ⟨.record 69, (mkRat (91351) 125000)⟩, ⟨.record 534, (mkRat (17539) 25000)⟩, ⟨.record 531, (mkRat (268999) 1000000)⟩, ⟨.record 533, (mkRat (74427) 200000)⟩⟩, false, ⟨.record 528, (mkRat (515383) 1000000)⟩⟩, [((mkRat (152473241) 100000000), [2, 6]), ((mkRat (-515383) 1000000), [2, 8]), ((mkRat (-152473241) 100000000), [6, 9]), ((mkRat (-152473241) 100000000), [7]), ((mkRat (152473241) 100000000), [7, 8]), ((mkRat (515383) 1000000), [9])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 17 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 27 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 13 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩],
    [⟨0, 1, false, ((mkRat (788969) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (479649) 1000000))⟩,
    ⟨2, 0, false, ((mkRat (157971) 200000))⟩,
    ⟨3, 0, true, ((mkRat (106217) 200000))⟩,
    ⟨4, 3, true, ((mkRat (117743) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (786227) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (729909) 1000000))⟩,
    ⟨7, 0, true, ((mkRat (27487) 50000))⟩,
    ⟨7, 1, false, ((mkRat (132227) 200000))⟩,
    ⟨8, 2, false, ((mkRat (106691) 500000))⟩,
    ⟨8, 8, true, ((mkRat (111261) 125000))⟩,
    ⟨8, 9, true, ((mkRat (111007) 125000))⟩,
    ⟨9, 0, false, ((mkRat (367931) 500000))⟩,
    ⟨10, 0, false, ((mkRat (644817) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (57441) 200000))⟩,
    ⟨12, 7, false, ((mkRat (375643) 500000))⟩,
    ⟨13, 6, false, ((mkRat (454521) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (513417) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (184263) 1000000))⟩,
    ⟨16, 11, false, ((mkRat (341883) 500000))⟩,
    ⟨17, 11, true, ((mkRat (94641) 250000))⟩,
    ⟨18, 10, true, ((mkRat (631937) 1000000))⟩,
    ⟨19, 12, false, ((mkRat (85927) 125000))⟩,
    ⟨20, 13, false, ((mkRat (894589) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (404563) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (151627) 250000))⟩,
    ⟨22, 12, true, ((mkRat (549171) 1000000))⟩,
    ⟨23, 10, true, ((mkRat (332171) 500000))⟩,
    ⟨23, 11, true, ((mkRat (42367) 100000))⟩,
    ⟨24, 6, false, ((mkRat (47059) 125000))⟩,
    ⟨24, 7, true, ((mkRat (85681) 250000))⟩,
    ⟨25, 13, true, ((mkRat (189653) 250000))⟩,
    ⟨26, 7, false, ((mkRat (1476) 3125))⟩,
    ⟨27, 13, true, ((mkRat (828533) 1000000))⟩,
    ⟨28, 10, true, ((mkRat (172157) 250000))⟩,
    ⟨29, 1, false, ((mkRat (644817) 1000000))⟩,
    ⟨30, 6, false, ((mkRat (4399) 12500))⟩,
    ⟨31, 6, false, ((mkRat (10563) 31250))⟩,
    ⟨32, 1, true, ((mkRat (217919) 500000))⟩,
    ⟨32, 2, true, ((mkRat (72113) 500000))⟩,
    ⟨4, 3, true, ((mkRat (72113) 500000))⟩,
    ⟨7, 0, true, ((mkRat (36023) 62500))⟩,
    ⟨7, 1, false, ((mkRat (105069) 200000))⟩,
    ⟨8, 2, false, ((mkRat (189039) 1000000))⟩,
    ⟨8, 3, false, ((mkRat (189039) 1000000))⟩,
    ⟨8, 8, true, ((mkRat (955187) 1000000))⟩,
    ⟨8, 9, true, ((mkRat (955187) 1000000))⟩,
    ⟨10, 0, false, ((mkRat (78247) 125000))⟩,
    ⟨33, 6, true, ((mkRat (120017) 500000))⟩,
    ⟨33, 7, true, ((mkRat (68549) 200000))⟩,
    ⟨11, 7, true, ((mkRat (43239) 125000))⟩,
    ⟨34, 10, false, ((mkRat (891327) 1000000))⟩,
    ⟨16, 11, false, ((mkRat (33699) 50000))⟩,
    ⟨17, 11, true, ((mkRat (107483) 250000))⟩,
    ⟨19, 12, false, ((mkRat (671787) 1000000))⟩,
    ⟨20, 13, false, ((mkRat (891327) 1000000))⟩,
    ⟨22, 12, true, ((mkRat (5657) 10000))⟩,
    ⟨23, 10, true, ((mkRat (199923) 250000))⟩,
    ⟨23, 11, true, ((mkRat (264797) 500000))⟩,
    ⟨24, 6, false, ((mkRat (306989) 1000000))⟩,
    ⟨24, 7, true, ((mkRat (204183) 500000))⟩,
    ⟨35, 6, false, ((mkRat (135359) 500000))⟩,
    ⟨35, 7, true, ((mkRat (434477) 1000000))⟩,
    ⟨35, 12, true, ((mkRat (308981) 500000))⟩,
    ⟨25, 8, true, ((mkRat (193237) 200000))⟩,
    ⟨25, 12, false, ((mkRat (162379) 250000))⟩,
    ⟨25, 13, true, ((mkRat (861187) 1000000))⟩],
    [((mkRat (36023) 62500), (mkRat (78247) 125000)), ((mkRat (217919) 500000), (mkRat (105069) 200000)), ((mkRat (72113) 500000), (mkRat (189039) 1000000)), ((mkRat (72113) 500000), (mkRat (189039) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (120017) 500000), (mkRat (135359) 500000)), ((mkRat (434477) 1000000), (mkRat (1476) 3125)), ((mkRat (193237) 200000), 1), ((mkRat (955187) 1000000), 1), ((mkRat (199923) 250000), (mkRat (891327) 1000000)), ((mkRat (264797) 500000), (mkRat (33699) 50000)), ((mkRat (308981) 500000), (mkRat (162379) 250000)), ((mkRat (861187) 1000000), (mkRat (891327) 1000000))]⟩⟩

def mmpm_node_rmmmmpmppEnd : CoordinateLeaf := ⟨mmpm_node_rmmmmpmppStage0, 26⟩

def mmpm_node_rmmmmpmppStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]

def mmpm_node_rmmmmpmppStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmmmpmppStage0SignData1 : List SignStep := (mmpm_node_rmmmmpmppStage0.signs.drop 0).take 8
def mmpm_node_rmmmmpmppStage0Facts1 : List SFact := mmpm_node_rmmmmpmppStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmppStage0Facts0
theorem mmpm_node_rmmmmpmppStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts0 mmpm_node_rmmmmpmppStage0SignData1 = some mmpm_node_rmmmmpmppStage0Facts1 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0SignData2 : List SignStep := (mmpm_node_rmmmmpmppStage0.signs.drop 8).take 8
def mmpm_node_rmmmmpmppStage0Facts2 : List SFact := mmpm_node_rmmmmpmppStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmppStage0Facts1
theorem mmpm_node_rmmmmpmppStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts1 mmpm_node_rmmmmpmppStage0SignData2 = some mmpm_node_rmmmmpmppStage0Facts2 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0SignData3 : List SignStep := (mmpm_node_rmmmmpmppStage0.signs.drop 16).take 8
def mmpm_node_rmmmmpmppStage0Facts3 : List SFact := mmpm_node_rmmmmpmppStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmppStage0Facts2
theorem mmpm_node_rmmmmpmppStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts2 mmpm_node_rmmmmpmppStage0SignData3 = some mmpm_node_rmmmmpmppStage0Facts3 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0SignData4 : List SignStep := (mmpm_node_rmmmmpmppStage0.signs.drop 24).take 6
def mmpm_node_rmmmmpmppStage0Facts4 : List SFact := mmpm_node_rmmmmpmppStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmppStage0Facts3
theorem mmpm_node_rmmmmpmppStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts3 mmpm_node_rmmmmpmppStage0SignData4 = some mmpm_node_rmmmmpmppStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts0 mmpm_node_rmmmmpmppStage0.signs = some mmpm_node_rmmmmpmppStage0Facts4 := by
  let chunks := mmpm_node_rmmmmpmppStage0SignData1 ++ (mmpm_node_rmmmmpmppStage0SignData2 ++ (mmpm_node_rmmmmpmppStage0SignData3 ++ (mmpm_node_rmmmmpmppStage0SignData4)))
  have hSteps : chunks = mmpm_node_rmmmmpmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts0 steps = some mmpm_node_rmmmmpmppStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmpmppStage0Signs1_checked (replaySigns_compose mmpm_node_rmmmmpmppStage0Signs2_checked (replaySigns_compose mmpm_node_rmmmmpmppStage0Signs3_checked (mmpm_node_rmmmmpmppStage0Signs4_checked))))

theorem mmpm_node_rmmmmpmppStage0Seeds0_checked :
    (listSlice mmpm_node_rmmmmpmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Seeds1_checked :
    (listSlice mmpm_node_rmmmmpmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Seeds2_checked :
    (listSlice mmpm_node_rmmmmpmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Seeds3_checked :
    (listSlice mmpm_node_rmmmmpmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Seeds4_checked :
    (listSlice mmpm_node_rmmmmpmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Seeds5_checked :
    (listSlice mmpm_node_rmmmmpmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Seeds6_checked :
    (listSlice mmpm_node_rmmmmpmppStage0.area.seeds (48,6)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Seeds_checked : mmpm_node_rmmmmpmppStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmppStage0Seeds0_checked, mmpm_node_rmmmmpmppStage0Seeds1_checked, mmpm_node_rmmmmpmppStage0Seeds2_checked, mmpm_node_rmmmmpmppStage0Seeds3_checked, mmpm_node_rmmmmpmppStage0Seeds4_checked, mmpm_node_rmmmmpmppStage0Seeds5_checked, mmpm_node_rmmmmpmppStage0Seeds6_checked]

def mmpm_node_rmmmmpmppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨19, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨27, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (40383) 62500))⟩,
    ⟨39, true, ((mkRat (2636931043) 6250000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (34946707593) 62500000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨17, false, ((mkRat (916791) 1000000))⟩,
    ⟨23, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨39, false, ((mkRat (53672735029) 62500000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (429705518171) 500000000000))⟩,
    ⟨49, false, ((mkRat (157695943359) 250000000000))⟩,
    ⟨123, false, ((mkRat (9926104287) 15625000000))⟩,
    ⟨134, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨139, false, ((mkRat (10933167989) 15625000000))⟩,
    ⟨147, false, ((mkRat (272145920151) 500000000000))⟩,
    ⟨234, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨237, false, ((mkRat (272145920151) 500000000000))⟩,
    ⟨247, false, ((mkRat (449281) 500000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (35264514971) 62500000000))⟩,
    ⟨478, false, ((mkRat (284982981829) 500000000000))⟩,
    ⟨79, false, ((mkRat (269683) 500000))⟩,
    ⟨149, false, ((mkRat (89573) 250000))⟩,
    ⟨36, true, ((mkRat (100999) 500000))⟩,
    ⟨348, true, ((mkRat (129717) 1000000))⟩,
    ⟨134, true, ((mkRat (361087) 1000000))⟩,
    ⟨349, true, ((mkRat (36179) 250000))⟩,
    ⟨149, true, ((mkRat (24053) 250000))⟩,
    ⟨67, true, ((mkRat (27649) 200000))⟩,
    ⟨236, true, ((mkRat (8989) 62500))⟩,
    ⟨167, true, ((mkRat (9557) 50000))⟩,
    ⟨469, true, ((mkRat (2997) 31250))⟩,
    ⟨79, true, ((mkRat (57499) 250000))⟩,
    ⟨13, false, ((mkRat (104667) 125000))⟩,
    ⟨17, false, ((mkRat (420539) 500000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨49, true, ((mkRat (17619) 62500))⟩,
    ⟨79, false, ((mkRat (268231) 500000))⟩,
    ⟨49, false, ((mkRat (58837) 100000))⟩,
    ⟨123, true, ((mkRat (10307) 31250))⟩,
    ⟨147, true, ((mkRat (70553) 250000))⟩,
    ⟨469, true, ((mkRat (122223) 1000000))⟩,
    ⟨39, true, ((mkRat (232669) 500000))⟩,
    ⟨149, true, ((mkRat (6049) 62500))⟩,
    ⟨36, true, ((mkRat (3491) 15625))⟩,
    ⟨146, false, ((mkRat (270587) 1000000))⟩,
    ⟨146, true, ((mkRat (18741) 200000))⟩,
    ⟨39, true, ((mkRat (55803) 100000))⟩,
    ⟨49, false, ((mkRat (146009) 250000))⟩,
    ⟨169, true, ((mkRat (110833) 1000000))⟩,
    ⟨168, true, ((mkRat (22423) 200000))⟩,
    ⟨348, true, ((mkRat (138241) 1000000))⟩,
    ⟨169, true, ((mkRat (112607) 1000000))⟩,
    ⟨247, true, ((mkRat (574241) 1000000))⟩,
    ⟨13, true, ((mkRat (25589) 62500))⟩,
    ⟨19, true, ((mkRat (298607) 1000000))⟩,
    ⟨49, true, ((mkRat (308223) 1000000))⟩,
    ⟨124, true, ((mkRat (55941) 200000))⟩,
    ⟨147, true, ((mkRat (8837) 31250))⟩,
    ⟨27, true, ((mkRat (370319) 1000000))⟩,
    ⟨36, true, ((mkRat (119921) 500000))⟩,
    ⟨67, true, ((mkRat (30599) 200000))⟩,
    ⟨146, true, ((mkRat (5863) 62500))⟩,
    ⟨38, true, ((mkRat (117169) 500000))⟩,
    ⟨348, true, ((mkRat (35543) 250000))⟩,
    ⟨234, true, ((mkRat (29211) 100000))⟩,
    ⟨134, true, ((mkRat (11407) 31250))⟩,
    ⟨349, true, ((mkRat (76797) 500000))⟩,
    ⟨149, true, ((mkRat (52599) 500000))⟩,
    ⟨236, true, ((mkRat (727) 4000))⟩,
    ⟨16, true, ((mkRat (52689) 500000))⟩,
    ⟨167, true, ((mkRat (26479) 125000))⟩,
    ⟨79, true, ((mkRat (1841) 8000))⟩,
    ⟨279, true, ((mkRat (642) 3125))⟩,
    ⟨13, false, ((mkRat (833399) 1000000))⟩,
    ⟨13, true, ((mkRat (21911) 50000))⟩,
    ⟨17, false, ((mkRat (418647) 500000))⟩,
    ⟨79, false, ((mkRat (510143) 1000000))⟩,
    ⟨123, true, ((mkRat (1471) 4000))⟩,
    ⟨124, true, ((mkRat (4372) 15625))⟩,
    ⟨147, true, ((mkRat (145599) 500000))⟩,
    ⟨379, false, ((mkRat (28041) 50000))⟩,
    ⟨123, false, ((mkRat (19843) 31250))⟩,
    ⟨134, false, ((mkRat (2529) 4000))⟩,
    ⟨469, true, ((mkRat (133973) 1000000))⟩,
    ⟨149, true, ((mkRat (107973) 1000000))⟩,
    ⟨146, false, ((mkRat (266927) 1000000))⟩,
    ⟨146, true, ((mkRat (94443) 1000000))⟩,
    ⟨679, true, ((mkRat (13671) 100000))⟩,
    ⟨19, false, ((mkRat (586829) 1000000))⟩,
    ⟨39, true, ((mkRat (291697) 500000))⟩,
    ⟨38, true, ((mkRat (29737) 125000))⟩,
    ⟨169, true, ((mkRat (116103) 1000000))⟩,
    ⟨168, true, ((mkRat (14567) 125000))⟩,
    ⟨169, true, ((mkRat (117201) 1000000))⟩,
    ⟨19, true, ((mkRat (315579) 1000000))⟩,
    ⟨49, true, ((mkRat (319973) 1000000))⟩,
    ⟨124, true, ((mkRat (280443) 1000000))⟩,
    ⟨147, true, ((mkRat (293973) 1000000))⟩,
    ⟨29, true, ((mkRat (67717) 250000))⟩,
    ⟨36, true, ((mkRat (243881) 1000000))⟩,
    ⟨146, true, ((mkRat (11817) 125000))⟩,
    ⟨237, true, ((mkRat (97449) 1000000))⟩,
    ⟨348, true, ((mkRat (145231) 1000000))⟩,
    ⟨234, true, ((mkRat (10113) 31250))⟩,
    ⟨134, true, ((mkRat (47083) 125000))⟩,
    ⟨147, false, ((mkRat (539637) 1000000))⟩,
    ⟨349, true, ((mkRat (156677) 1000000))⟩,
    ⟨149, true, ((mkRat (57931) 500000))⟩,
    ⟨236, true, ((mkRat (193663) 1000000))⟩,
    ⟨16, true, ((mkRat (106533) 1000000))⟩,
    ⟨139, true, ((mkRat (17199) 40000))⟩,
    ⟨269, true, ((mkRat (34863) 200000))⟩,
    ⟨79, true, ((mkRat (30621) 125000))⟩,
    ⟨279, true, ((mkRat (225449) 1000000))⟩,
    ⟨13, false, ((mkRat (821759) 1000000))⟩,
    ⟨13, true, ((mkRat (221707) 500000))⟩,
    ⟨17, false, ((mkRat (165221) 200000))⟩,
    ⟨79, false, ((mkRat (498393) 1000000))⟩,
    ⟨49, false, ((mkRat (286699) 500000))⟩,
    ⟨123, true, ((mkRat (379663) 1000000))⟩,
    ⟨124, true, ((mkRat (35067) 125000))⟩,
    ⟨129, true, ((mkRat (96129) 250000))⟩,
    ⟨147, true, ((mkRat (150931) 500000))⟩,
    ⟨149, false, ((mkRat (353637) 1000000))⟩,
    ⟨237, true, ((mkRat (59527) 500000))⟩,
    ⟨123, false, ((mkRat (77917) 125000))⟩,
    ⟨134, false, ((mkRat (620337) 1000000))⟩,
    ⟨469, true, ((mkRat (36063) 250000))⟩,
    ⟨19, false, ((mkRat (115171) 200000))⟩,
    ⟨36, true, ((mkRat (124203) 500000))⟩,
    ⟨146, false, ((mkRat (259821) 1000000))⟩,
    ⟨267, true, ((mkRat (63693) 200000))⟩,
    ⟨146, true, ((mkRat (24513) 250000))⟩,
    ⟨169, true, ((mkRat (121519) 1000000))⟩,
    ⟨679, true, ((mkRat (140511) 1000000))⟩,
    ⟨39, true, ((mkRat (592107) 1000000))⟩,
    ⟨38, true, ((mkRat (30083) 125000))⟩,
    ⟨13, true, ((mkRat (447939) 1000000))⟩,
    ⟨19, true, ((mkRat (80263) 250000))⟩,
    ⟨49, true, ((mkRat (82563) 250000))⟩,
    ⟨124, true, ((mkRat (71013) 250000))⟩,
    ⟨129, true, ((mkRat (194417) 500000))⟩,
    ⟨29, true, ((mkRat (27543) 100000))⟩,
    ⟨36, true, ((mkRat (249819) 1000000))⟩,
    ⟨146, true, ((mkRat (6161) 62500))⟩,
    ⟨169, true, ((mkRat (30541) 250000))⟩,
    ⟨348, true, ((mkRat (14659) 100000))⟩,
    ⟨234, true, ((mkRat (10723) 31250))⟩,
    ⟨134, true, ((mkRat (48109) 125000))⟩,
    ⟨147, false, ((mkRat (264093) 500000))⟩,
    ⟨349, true, ((mkRat (19867) 125000))⟩,
    ⟨149, true, ((mkRat (121533) 1000000))⟩,
    ⟨236, true, ((mkRat (201421) 1000000))⟩,
    ⟨16, true, ((mkRat (13597) 125000))⟩,
    ⟨167, true, ((mkRat (27217) 125000))⟩,
    ⟨139, true, ((mkRat (43869) 100000))⟩,
    ⟨269, true, ((mkRat (36039) 200000))⟩,
    ⟨369, true, ((mkRat (166339) 500000))⟩,
    ⟨79, true, ((mkRat (25113) 100000))⟩,
    ⟨279, true, ((mkRat (118057) 500000))⟩,
    ⟨13, false, ((mkRat (813551) 1000000))⟩,
    ⟨13, true, ((mkRat (90319) 200000))⟩,
    ⟨17, false, ((mkRat (102277) 125000))⟩,
    ⟨79, false, ((mkRat (244057) 500000))⟩,
    ⟨49, false, ((mkRat (141809) 250000))⟩,
    ⟨123, true, ((mkRat (387421) 1000000))⟩,
    ⟨124, true, ((mkRat (8893) 31250))⟩,
    ⟨127, true, ((mkRat (629201) 1000000))⟩,
    ⟨129, true, ((mkRat (395359) 1000000))⟩,
    ⟨147, true, ((mkRat (307533) 1000000))⟩,
    ⟨149, false, ((mkRat (171093) 500000))⟩,
    ⟨237, true, ((mkRat (69287) 500000))⟩,
    ⟨123, false, ((mkRat (76891) 125000))⟩,
    ⟨134, false, ((mkRat (612579) 1000000))⟩,
    ⟨469, true, ((mkRat (150393) 1000000))⟩,
    ⟨267, true, ((mkRat (328067) 1000000))⟩,
    ⟨19, false, ((mkRat (566771) 1000000))⟩,
    ⟨139, false, ((mkRat (340991) 500000))⟩,
    ⟨36, true, ((mkRat (252533) 1000000))⟩,
    ⟨67, true, ((mkRat (160991) 1000000))⟩,
    ⟨146, false, ((mkRat (31337) 125000))⟩,
    ⟨146, true, ((mkRat (25303) 250000))⟩,
    ⟨169, true, ((mkRat (63049) 500000))⟩,
    ⟨679, true, ((mkRat (71379) 500000))⟩,
    ⟨39, true, ((mkRat (24131) 40000))⟩,
    ⟨38, true, ((mkRat (120947) 500000))⟩,
    ⟨13, true, ((mkRat (454309) 1000000))⟩,
    ⟨17, true, ((mkRat (487503) 1000000))⟩,
    ⟨19, true, ((mkRat (163937) 500000))⟩,
    ⟨49, true, ((mkRat (336393) 1000000))⟩,
    ⟨124, true, ((mkRat (71803) 250000))⟩,
    ⟨129, true, ((mkRat (399293) 1000000))⟩,
    ⟨29, true, ((mkRat (280617) 1000000))⟩,
    ⟨36, true, ((mkRat (63591) 250000))⟩,
    ⟨146, true, ((mkRat (101611) 1000000))⟩,
    ⟨169, true, ((mkRat (126693) 1000000))⟩,
    ⟨348, true, ((mkRat (147451) 1000000))⟩,
    ⟨234, true, ((mkRat (22411) 62500))⟩,
    ⟨134, true, ((mkRat (97693) 250000))⟩,
    ⟨147, false, ((mkRat (520729) 1000000))⟩,
    ⟨349, true, ((mkRat (501) 3125))⟩,
    ⟨137, true, ((mkRat (154459) 250000))⟩,
    ⟨149, true, ((mkRat (63281) 500000))⟩,
    ⟨67, true, ((mkRat (163439) 1000000))⟩,
    ⟨236, true, ((mkRat (104303) 500000))⟩,
    ⟨16, true, ((mkRat (22331) 200000))⟩,
    ⟨167, true, ((mkRat (55499) 250000))⟩,
    ⟨139, true, ((mkRat (223959) 500000))⟩,
    ⟨269, true, ((mkRat (92571) 500000))⟩,
    ⟨369, true, ((mkRat (16997) 50000))⟩,
    ⟨79, true, ((mkRat (255277) 1000000))⟩,
    ⟨279, true, ((mkRat (122033) 500000))⟩,
    ⟨13, false, ((mkRat (807651) 1000000))⟩,
    ⟨13, true, ((mkRat (459019) 1000000))⟩,
    ⟨17, false, ((mkRat (162509) 200000))⟩,
    ⟨17, true, ((mkRat (49709) 100000))⟩,
    ⟨79, false, ((mkRat (481973) 1000000))⟩,
    ⟨49, false, ((mkRat (563089) 1000000))⟩,
    ⟨123, true, ((mkRat (197303) 500000))⟩,
    ⟨124, true, ((mkRat (287611) 1000000))⟩,
    ⟨127, true, ((mkRat (643063) 1000000))⟩,
    ⟨129, true, ((mkRat (80967) 200000))⟩,
    ⟨147, true, ((mkRat (156281) 500000))⟩,
    ⟨149, false, ((mkRat (334729) 1000000))⟩,
    ⟨237, true, ((mkRat (77007) 500000))⟩,
    ⟨123, false, ((mkRat (152307) 250000))⟩,
    ⟨134, false, ((mkRat (302697) 500000))⟩,
    ⟨469, true, ((mkRat (15539) 100000))⟩,
    ⟨267, true, ((mkRat (168879) 500000))⟩,
    ⟨139, false, ((mkRat (677911) 1000000))⟩,
    ⟨36, true, ((mkRat (256237) 1000000))⟩,
    ⟨146, false, ((mkRat (24467) 100000))⟩,
    ⟨146, true, ((mkRat (25889) 250000))⟩,
    ⟨169, true, ((mkRat (65087) 500000))⟩,
    ⟨679, true, ((mkRat (144453) 1000000))⟩,
    ⟨19, false, ((mkRat (279793) 500000))⟩,
    ⟨39, true, ((mkRat (612437) 1000000))⟩,
    ⟨38, true, ((mkRat (121337) 500000))⟩,
    ⟨13, true, ((mkRat (115223) 250000))⟩,
    ⟨19, true, ((mkRat (334829) 1000000))⟩,
    ⟨49, true, ((mkRat (34139) 100000))⟩,
    ⟨124, true, ((mkRat (72389) 250000))⟩,
    ⟨129, true, ((mkRat (102079) 250000))⟩,
    ⟨29, true, ((mkRat (71217) 250000))⟩,
    ⟨36, true, ((mkRat (1031) 4000))⟩,
    ⟨146, true, ((mkRat (103853) 1000000))⟩,
    ⟨169, true, ((mkRat (65353) 500000))⟩,
    ⟨348, true, ((mkRat (73993) 500000))⟩,
    ⟨234, true, ((mkRat (1487) 4000))⟩,
    ⟨134, true, ((mkRat (99001) 250000))⟩,
    ⟨147, false, ((mkRat (513823) 1000000))⟩,
    ⟨349, true, ((mkRat (16139) 100000))⟩,
    ⟨137, true, ((mkRat (629169) 1000000))⟩,
    ⟨149, true, ((mkRat (130481) 1000000))⟩,
    ⟨67, true, ((mkRat (1341) 8000))⟩,
    ⟨236, true, ((mkRat (53677) 250000))⟩,
    ⟨16, true, ((mkRat (113557) 1000000))⟩,
    ⟨167, true, ((mkRat (44997) 200000))⟩,
    ⟨139, true, ((mkRat (456357) 1000000))⟩,
    ⟨269, true, ((mkRat (189847) 1000000))⟩,
    ⟨369, true, ((mkRat (34571) 100000))⟩,
    ⟨79, true, ((mkRat (129659) 500000))⟩,
    ⟨279, true, ((mkRat (25117) 100000))⟩,
    ⟨13, false, ((mkRat (802419) 1000000))⟩,
    ⟨13, true, ((mkRat (464307) 1000000))⟩,
    ⟨17, false, ((mkRat (201879) 250000))⟩,
    ⟨17, true, ((mkRat (506167) 1000000))⟩,
    ⟨79, false, ((mkRat (29811) 62500))⟩,
    ⟨49, false, ((mkRat (69881) 125000))⟩,
    ⟨123, true, ((mkRat (100177) 250000))⟩,
    ⟨124, true, ((mkRat (289853) 1000000))⟩,
    ⟨127, true, ((mkRat (655743) 1000000))⟩,
    ⟨129, true, ((mkRat (413553) 1000000))⟩,
    ⟨147, true, ((mkRat (316481) 1000000))⟩,
    ⟨149, false, ((mkRat (327823) 1000000))⟩,
    ⟨237, true, ((mkRat (41797) 250000))⟩,
    ⟨123, false, ((mkRat (150999) 250000))⟩,
    ⟨134, false, ((mkRat (149823) 250000))⟩,
    ⟨469, true, ((mkRat (159299) 1000000))⟩,
    ⟨267, true, ((mkRat (173119) 500000))⟩,
    ⟨139, false, ((mkRat (134867) 200000))⟩,
    ⟨36, true, ((mkRat (129807) 500000))⟩,
    ⟨146, false, ((mkRat (59837) 250000))⟩,
    ⟨146, true, ((mkRat (26401) 250000))⟩,
    ⟨169, true, ((mkRat (133943) 1000000))⟩,
    ⟨679, true, ((mkRat (145993) 1000000))⟩,
    ⟨19, false, ((mkRat (276489) 500000))⟩,
    ⟨39, true, ((mkRat (15489) 25000))⟩,
    ⟨38, true, ((mkRat (121579) 500000))⟩,
    ⟨13, true, ((mkRat (466171) 1000000))⟩,
    ⟨19, true, ((mkRat (681) 2000))⟩,
    ⟨49, true, ((mkRat (345299) 1000000))⟩,
    ⟨124, true, ((mkRat (72901) 250000))⟩,
    ⟨129, true, ((mkRat (41679) 100000))⟩,
    ⟨29, true, ((mkRat (11527) 40000))⟩,
    ⟨36, true, ((mkRat (260799) 1000000))⟩,
    ⟨146, true, ((mkRat (52937) 500000))⟩,
    ⟨169, true, ((mkRat (67221) 500000))⟩,
    ⟨348, true, ((mkRat (7419) 50000))⟩,
    ⟨234, true, ((mkRat (191583) 500000))⟩,
    ⟨134, true, ((mkRat (400081) 1000000))⟩,
    ⟨147, false, ((mkRat (253979) 500000))⟩,
    ⟨349, true, ((mkRat (81111) 500000))⟩,
    ⟨137, true, ((mkRat (79903) 125000))⟩,
    ⟨178, true, ((mkRat (749) 4000))⟩,
    ⟨149, true, ((mkRat (26743) 200000))⟩,
    ⟨67, true, ((mkRat (42777) 250000))⟩,
    ⟨236, true, ((mkRat (110027) 500000))⟩,
    ⟨16, true, ((mkRat (28809) 250000))⟩,
    ⟨167, true, ((mkRat (113827) 500000))⟩,
    ⟨139, true, ((mkRat (115817) 250000))⟩,
    ⟨138, true, ((mkRat (53123) 250000))⟩,
    ⟨269, true, ((mkRat (48417) 250000))⟩,
    ⟨369, true, ((mkRat (350447) 1000000))⟩,
    ⟨79, true, ((mkRat (131389) 500000))⟩,
    ⟨279, true, ((mkRat (1287) 5000))⟩,
    ⟨13, false, ((mkRat (399171) 500000))⟩,
    ⟨13, true, ((mkRat (93807) 200000))⟩,
    ⟨17, false, ((mkRat (803597) 1000000))⟩,
    ⟨17, true, ((mkRat (256999) 500000))⟩,
    ⟨79, false, ((mkRat (473067) 1000000))⟩,
    ⟨49, false, ((mkRat (138897) 250000))⟩,
    ⟨123, true, ((mkRat (203027) 500000))⟩,
    ⟨124, true, ((mkRat (145937) 500000))⟩,
    ⟨127, true, ((mkRat (166723) 250000))⟩,
    ⟨129, true, ((mkRat (42111) 100000))⟩,
    ⟨147, true, ((mkRat (63943) 200000))⟩,
    ⟨149, false, ((mkRat (160979) 500000))⟩,
    ⟨237, true, ((mkRat (44651) 250000))⟩,
    ⟨123, false, ((mkRat (599919) 1000000))⟩,
    ⟨134, false, ((mkRat (296973) 500000))⟩,
    ⟨469, true, ((mkRat (162477) 1000000))⟩,
    ⟨267, true, ((mkRat (353721) 1000000))⟩,
    ⟨139, false, ((mkRat (26847) 40000))⟩,
    ⟨379, false, ((mkRat (268047) 500000))⟩,
    ⟨36, true, ((mkRat (262423) 1000000))⟩,
    ⟨146, false, ((mkRat (58737) 250000))⟩,
    ⟨146, true, ((mkRat (107267) 1000000))⟩,
    ⟨169, true, ((mkRat (137097) 1000000))⟩,
    ⟨679, true, ((mkRat (147319) 1000000))⟩,
    ⟨48, false, ((mkRat (6873) 8000))⟩,
    ⟨19, false, ((mkRat (109511) 200000))⟩,
    ⟨39, true, ((mkRat (625667) 1000000))⟩,
    ⟨348, true, ((mkRat (74267) 500000))⟩,
    ⟨13, true, ((mkRat (470659) 1000000))⟩,
    ⟨19, true, ((mkRat (345333) 1000000))⟩,
    ⟨49, true, ((mkRat (348477) 1000000))⟩,
    ⟨124, true, ((mkRat (293267) 1000000))⟩,
    ⟨129, true, ((mkRat (84753) 200000))⟩,
    ⟨29, true, ((mkRat (58199) 200000))⟩,
    ⟨36, true, ((mkRat (52689) 200000))⟩,
    ⟨146, true, ((mkRat (107483) 1000000))⟩,
    ⟨169, true, ((mkRat (34377) 250000))⟩,
    ⟨38, true, ((mkRat (121827) 500000))⟩,
    ⟨348, true, ((mkRat (148709) 1000000))⟩,
    ⟨234, true, ((mkRat (24571) 62500))⟩,
    ⟨134, true, ((mkRat (201723) 500000))⟩,
    ⟨147, false, ((mkRat (25141) 50000))⟩,
    ⟨349, true, ((mkRat (81479) 500000))⟩,
    ⟨137, true, ((mkRat (32389) 50000))⟩,
    ⟨178, true, ((mkRat (189977) 1000000))⟩,
    ⟨149, true, ((mkRat (27279) 200000))⟩,
    ⟨67, true, ((mkRat (43541) 250000))⟩,
    ⟨236, true, ((mkRat (224657) 1000000))⟩,
    ⟨16, true, ((mkRat (933) 8000))⟩,
    ⟨167, true, ((mkRat (229817) 1000000))⟩,
    ⟨139, true, ((mkRat (234549) 500000))⟩,
    ⟨138, true, ((mkRat (43367) 200000))⟩,
    ⟨269, true, ((mkRat (196859) 1000000))⟩,
    ⟨369, true, ((mkRat (567) 1600))⟩,
    ⟨79, true, ((mkRat (132923) 500000))⟩,
    ⟨279, true, ((mkRat (16431) 62500))⟩,
    ⟨13, false, ((mkRat (794977) 1000000))⟩,
    ⟨13, true, ((mkRat (47307) 100000))⟩,
    ⟨17, false, ((mkRat (800363) 1000000))⟩,
    ⟨17, true, ((mkRat (260303) 500000))⟩,
    ⟨79, false, ((mkRat (469889) 1000000))⟩,
    ⟨49, false, ((mkRat (13813) 25000))⟩,
    ⟨123, true, ((mkRat (410657) 1000000))⟩,
    ⟨124, true, ((mkRat (293483) 1000000))⟩,
    ⟨127, true, ((mkRat (338269) 500000))⟩,
    ⟨129, true, ((mkRat (427367) 1000000))⟩,
    ⟨147, true, ((mkRat (64479) 200000))⟩,
    ⟨149, false, ((mkRat (15841) 50000))⟩,
    ⟨237, true, ((mkRat (94287) 500000))⟩,
    ⟨123, false, ((mkRat (298277) 500000))⟩,
    ⟨134, false, ((mkRat (589343) 1000000))⟩,
    ⟨469, true, ((mkRat (82551) 500000))⟩,
    ⟨267, true, ((mkRat (5627) 15625))⟩,
    ⟨139, false, ((mkRat (133679) 200000))⟩,
    ⟨379, false, ((mkRat (266283) 500000))⟩,
    ⟨36, true, ((mkRat (66227) 250000))⟩,
    ⟨146, false, ((mkRat (231189) 1000000))⟩,
    ⟨146, true, ((mkRat (108647) 1000000))⟩,
    ⟨169, true, ((mkRat (69877) 500000))⟩,
    ⟨679, true, ((mkRat (74241) 500000))⟩,
    ⟨48, false, ((mkRat (429373) 500000))⟩,
    ⟨19, false, ((mkRat (542901) 1000000))⟩,
    ⟨39, true, ((mkRat (630857) 1000000))⟩,
    ⟨348, true, ((mkRat (149647) 1000000))⟩,
    ⟨13, true, ((mkRat (474533) 1000000))⟩,
    ⟨19, true, ((mkRat (349379) 1000000))⟩,
    ⟨49, true, ((mkRat (175551) 500000))⟩,
    ⟨124, true, ((mkRat (294647) 1000000))⟩,
    ⟨129, true, ((mkRat (429613) 1000000))⟩,
    ⟨29, true, ((mkRat (293383) 1000000))⟩,
    ⟨36, true, ((mkRat (265781) 1000000))⟩,
    ⟨146, true, ((mkRat (108829) 1000000))⟩,
    ⟨169, true, ((mkRat (17513) 125000))⟩,
    ⟨38, true, ((mkRat (244661) 1000000))⟩,
    ⟨234, true, ((mkRat (100459) 250000))⟩,
    ⟨134, true, ((mkRat (203117) 500000))⟩,
    ⟨147, false, ((mkRat (99679) 200000))⟩,
    ⟨349, true, ((mkRat (40967) 250000))⟩,
    ⟨137, true, ((mkRat (654961) 1000000))⟩,
    ⟨178, true, ((mkRat (192273) 1000000))⟩,
    ⟨149, true, ((mkRat (69319) 500000))⟩,
    ⟨67, true, ((mkRat (22099) 125000))⟩,
    ⟨236, true, ((mkRat (22867) 100000))⟩,
    ⟨16, true, ((mkRat (117811) 1000000))⟩,
    ⟨167, true, ((mkRat (115821) 500000))⟩,
    ⟨139, true, ((mkRat (473977) 1000000))⟩,
    ⟨138, true, ((mkRat (220609) 1000000))⟩,
    ⟨269, true, ((mkRat (24943) 125000))⟩,
    ⟨369, true, ((mkRat (35769) 100000))⟩,
    ⟨79, true, ((mkRat (134267) 500000))⟩,
    ⟨279, true, ((mkRat (133851) 500000))⟩,
    ⟨13, false, ((mkRat (792189) 1000000))⟩,
    ⟨13, true, ((mkRat (29787) 62500))⟩,
    ⟨17, false, ((mkRat (797683) 1000000))⟩,
    ⟨17, true, ((mkRat (105249) 200000))⟩,
    ⟨79, false, ((mkRat (7301) 15625))⟩,
    ⟨49, false, ((mkRat (68729) 125000))⟩,
    ⟨123, true, ((mkRat (41467) 100000))⟩,
    ⟨124, true, ((mkRat (294829) 1000000))⟩,
    ⟨127, true, ((mkRat (68477) 100000))⟩,
    ⟨129, true, ((mkRat (54081) 125000))⟩,
    ⟨147, true, ((mkRat (162319) 500000))⟩,
    ⟨149, false, ((mkRat (62479) 200000))⟩,
    ⟨237, true, ((mkRat (98637) 500000))⟩,
    ⟨123, false, ((mkRat (296883) 500000))⟩,
    ⟨134, false, ((mkRat (58533) 100000))⟩,
    ⟨469, true, ((mkRat (41833) 250000))⟩,
    ⟨267, true, ((mkRat (91407) 250000))⟩,
    ⟨139, false, ((mkRat (665941) 1000000))⟩,
    ⟨379, true, ((mkRat (139531) 500000))⟩,
    ⟨379, false, ((mkRat (264817) 500000))⟩,
    ⟨36, true, ((mkRat (267081) 1000000))⟩,
    ⟨146, false, ((mkRat (114001) 500000))⟩,
    ⟨367, true, ((mkRat (243363) 500000))⟩,
    ⟨146, true, ((mkRat (21961) 200000))⟩,
    ⟨169, true, ((mkRat (71001) 500000))⟩,
    ⟨48, false, ((mkRat (858417) 1000000))⟩,
    ⟨19, false, ((mkRat (107787) 200000))⟩,
    ⟨39, true, ((mkRat (635303) 1000000))⟩,
    ⟨348, true, ((mkRat (30127) 200000))⟩,
    ⟨13, true, ((mkRat (119473) 250000))⟩,
    ⟨19, true, ((mkRat (352813) 1000000))⟩,
    ⟨49, true, ((mkRat (88333) 250000))⟩,
    ⟨124, true, ((mkRat (59161) 200000))⟩,
    ⟨129, true, ((mkRat (217273) 500000))⟩,
    ⟨29, true, ((mkRat (73857) 250000))⟩,
    ⟨36, true, ((mkRat (267833) 1000000))⟩,
    ⟨146, true, ((mkRat (54979) 500000))⟩,
    ⟨169, true, ((mkRat (142299) 1000000))⟩,
    ⟨234, true, ((mkRat (204727) 500000))⟩,
    ⟨346, true, ((mkRat (291873) 1000000))⟩,
    ⟨134, true, ((mkRat (51071) 125000))⟩,
    ⟨349, true, ((mkRat (82363) 500000))⟩,
    ⟨137, true, ((mkRat (330527) 500000))⟩,
    ⟨149, true, ((mkRat (2196) 15625))⟩,
    ⟨67, true, ((mkRat (179089) 1000000))⟩,
    ⟨236, true, ((mkRat (46433) 200000))⟩,
    ⟨16, true, ((mkRat (3713) 31250))⟩,
    ⟨167, true, ((mkRat (11659) 50000))⟩,
    ⟨269, true, ((mkRat (100919) 500000))⟩,
    ⟨79, true, ((mkRat (135459) 500000))⟩,
    ⟨279, true, ((mkRat (8499) 31250))⟩,
    ⟨13, false, ((mkRat (157971) 200000))⟩,
    ⟨13, true, ((mkRat (479649) 1000000))⟩,
    ⟨17, false, ((mkRat (9943) 12500))⟩,
    ⟨17, true, ((mkRat (106217) 200000))⟩,
    ⟨19, true, ((mkRat (70823) 200000))⟩,
    ⟨24, false, ((mkRat (788969) 1000000))⟩,
    ⟨49, false, ((mkRat (68431) 125000))⟩,
    ⟨123, true, ((mkRat (83633) 200000))⟩,
    ⟨127, true, ((mkRat (21619) 31250))⟩,
    ⟨129, true, ((mkRat (437137) 1000000))⟩,
    ⟨147, true, ((mkRat (20409) 62500))⟩,
    ⟨237, true, ((mkRat (51223) 250000))⟩,
    ⟨123, false, ((mkRat (73929) 125000))⟩,
    ⟨467, true, ((mkRat (214709) 500000))⟩,
    ⟨469, true, ((mkRat (33847) 200000))⟩,
    ⟨36, false, ((mkRat (515383) 1000000))⟩,
    ⟨379, true, ((mkRat (280877) 1000000))⟩,
    ⟨379, false, ((mkRat (131783) 250000))⟩,
    ⟨36, true, ((mkRat (268999) 1000000))⟩,
    ⟨367, true, ((mkRat (490147) 1000000))⟩,
    ⟨67, false, ((mkRat (74427) 200000))⟩,
    ⟨367, false, ((mkRat (17539) 25000))⟩,
    ⟨679, true, ((mkRat (37671) 250000))⟩,
    ⟨18, true, ((mkRat (101871) 250000))⟩,
    ⟨128, true, ((mkRat (46979) 100000))⟩,
    ⟨348, true, ((mkRat (151501) 1000000))⟩]
theorem mmpm_node_rmmmmpmppStage0Records_eq : mmpm_node_rmmmmpmppStage0Records = mmpm_node_rmmmmpmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmpmppStage0Area0_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area1_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area2_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area3_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area4_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area5_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area6_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area7_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area8_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area9_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area10_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area11_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area12_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area13_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area14_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area15_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area16_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area17_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area18_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area19_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area20_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area21_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area22_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area23_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area24_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area25_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area26_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area27_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (324,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area28_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (336,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area29_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (348,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area30_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (360,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area31_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (372,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area32_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (384,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area33_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (396,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area34_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (408,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area35_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (420,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area36_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (432,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area37_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (444,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area38_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (456,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area39_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (468,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area40_checked :
    mmpm_node_rmmmmpmppStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records (480,5) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Area_checked :
    mmpm_node_rmmmmpmppStage0.area.check .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmpmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 5)] mmpm_node_rmmmmpmppStage0Records_eq (by decide +kernel) mmpm_node_rmmmmpmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmppStage0Area0_checked, mmpm_node_rmmmmpmppStage0Area1_checked, mmpm_node_rmmmmpmppStage0Area2_checked, mmpm_node_rmmmmpmppStage0Area3_checked, mmpm_node_rmmmmpmppStage0Area4_checked, mmpm_node_rmmmmpmppStage0Area5_checked, mmpm_node_rmmmmpmppStage0Area6_checked, mmpm_node_rmmmmpmppStage0Area7_checked, mmpm_node_rmmmmpmppStage0Area8_checked, mmpm_node_rmmmmpmppStage0Area9_checked, mmpm_node_rmmmmpmppStage0Area10_checked, mmpm_node_rmmmmpmppStage0Area11_checked, mmpm_node_rmmmmpmppStage0Area12_checked, mmpm_node_rmmmmpmppStage0Area13_checked, mmpm_node_rmmmmpmppStage0Area14_checked, mmpm_node_rmmmmpmppStage0Area15_checked, mmpm_node_rmmmmpmppStage0Area16_checked, mmpm_node_rmmmmpmppStage0Area17_checked, mmpm_node_rmmmmpmppStage0Area18_checked, mmpm_node_rmmmmpmppStage0Area19_checked, mmpm_node_rmmmmpmppStage0Area20_checked, mmpm_node_rmmmmpmppStage0Area21_checked, mmpm_node_rmmmmpmppStage0Area22_checked, mmpm_node_rmmmmpmppStage0Area23_checked, mmpm_node_rmmmmpmppStage0Area24_checked, mmpm_node_rmmmmpmppStage0Area25_checked, mmpm_node_rmmmmpmppStage0Area26_checked, mmpm_node_rmmmmpmppStage0Area27_checked, mmpm_node_rmmmmpmppStage0Area28_checked, mmpm_node_rmmmmpmppStage0Area29_checked, mmpm_node_rmmmmpmppStage0Area30_checked, mmpm_node_rmmmmpmppStage0Area31_checked, mmpm_node_rmmmmpmppStage0Area32_checked, mmpm_node_rmmmmpmppStage0Area33_checked, mmpm_node_rmmmmpmppStage0Area34_checked, mmpm_node_rmmmmpmppStage0Area35_checked, mmpm_node_rmmmmpmppStage0Area36_checked, mmpm_node_rmmmmpmppStage0Area37_checked, mmpm_node_rmmmmpmppStage0Area38_checked, mmpm_node_rmmmmpmppStage0Area39_checked, mmpm_node_rmmmmpmppStage0Area40_checked]

theorem mmpm_node_rmmmmpmppStage0Factors0_checked :
    (listSlice mmpm_node_rmmmmpmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Factors1_checked :
    (listSlice mmpm_node_rmmmmpmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Factors2_checked :
    (listSlice mmpm_node_rmmmmpmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Factors3_checked :
    (listSlice mmpm_node_rmmmmpmppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Factors4_checked :
    (listSlice mmpm_node_rmmmmpmppStage0.coordinate.factors (32,4)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Factors_checked : mmpm_node_rmmmmpmppStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmppStage0Factors0_checked, mmpm_node_rmmmmpmppStage0Factors1_checked, mmpm_node_rmmmmpmppStage0Factors2_checked, mmpm_node_rmmmmpmppStage0Factors3_checked, mmpm_node_rmmmmpmppStage0Factors4_checked]

def mmpm_node_rmmmmpmppStage0CutData1 : List Cut := (mmpm_node_rmmmmpmppStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rmmmmpmppStage0CutBox1 : Box := [((mkRat (106217) 200000), (mkRat (157971) 200000)), ((mkRat (6383) 15625), (mkRat (788969) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (117743) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpmppStage0Cut1_checked : fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0CutData1 = some mmpm_node_rmmmmpmppStage0CutBox1 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0CutData2 : List Cut := (mmpm_node_rmmmmpmppStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rmmmmpmppStage0CutBox2 : Box := [((mkRat (27487) 50000), (mkRat (157971) 200000)), ((mkRat (6383) 15625), (mkRat (132227) 200000)), ((mkRat (50719) 500000), (mkRat (106691) 500000)), ((mkRat (117743) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpmppStage0Cut2_checked : fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0CutBox1 mmpm_node_rmmmmpmppStage0CutData2 = some mmpm_node_rmmmmpmppStage0CutBox2 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0CutData3 : List Cut := (mmpm_node_rmmmmpmppStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rmmmmpmppStage0CutBox3 : Box := [((mkRat (27487) 50000), (mkRat (644817) 1000000)), ((mkRat (6383) 15625), (mkRat (132227) 200000)), ((mkRat (50719) 500000), (mkRat (106691) 500000)), ((mkRat (117743) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (57441) 200000), (mkRat (425501) 500000)), ((mkRat (111261) 125000), 1), ((mkRat (111007) 125000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpmppStage0Cut3_checked : fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0CutBox2 mmpm_node_rmmmmpmppStage0CutData3 = some mmpm_node_rmmmmpmppStage0CutBox3 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0CutData4 : List Cut := (mmpm_node_rmmmmpmppStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rmmmmpmppStage0CutBox4 : Box := [((mkRat (27487) 50000), (mkRat (644817) 1000000)), ((mkRat (6383) 15625), (mkRat (132227) 200000)), ((mkRat (50719) 500000), (mkRat (106691) 500000)), ((mkRat (117743) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (184263) 1000000), (mkRat (454521) 1000000)), ((mkRat (57441) 200000), (mkRat (513417) 1000000)), ((mkRat (111261) 125000), 1), ((mkRat (111007) 125000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (341883) 500000)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpmppStage0Cut4_checked : fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0CutBox3 mmpm_node_rmmmmpmppStage0CutData4 = some mmpm_node_rmmmmpmppStage0CutBox4 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0CutData5 : List Cut := (mmpm_node_rmmmmpmppStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rmmmmpmppStage0CutBox5 : Box := [((mkRat (27487) 50000), (mkRat (644817) 1000000)), ((mkRat (6383) 15625), (mkRat (132227) 200000)), ((mkRat (50719) 500000), (mkRat (106691) 500000)), ((mkRat (117743) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (184263) 1000000), (mkRat (454521) 1000000)), ((mkRat (57441) 200000), (mkRat (513417) 1000000)), ((mkRat (111261) 125000), 1), ((mkRat (111007) 125000), 1), ((mkRat (631937) 1000000), (mkRat (448253) 500000)), ((mkRat (94641) 250000), (mkRat (341883) 500000)), ((mkRat (404563) 1000000), (mkRat (85927) 125000)), ((mkRat (289439) 500000), (mkRat (894589) 1000000))]
theorem mmpm_node_rmmmmpmppStage0Cut5_checked : fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0CutBox4 mmpm_node_rmmmmpmppStage0CutData5 = some mmpm_node_rmmmmpmppStage0CutBox5 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0CutData6 : List Cut := (mmpm_node_rmmmmpmppStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rmmmmpmppStage0CutBox6 : Box := [((mkRat (27487) 50000), (mkRat (644817) 1000000)), ((mkRat (6383) 15625), (mkRat (132227) 200000)), ((mkRat (50719) 500000), (mkRat (106691) 500000)), ((mkRat (117743) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (184263) 1000000), (mkRat (47059) 125000)), ((mkRat (57441) 200000), (mkRat (513417) 1000000)), ((mkRat (111261) 125000), 1), ((mkRat (111007) 125000), 1), ((mkRat (332171) 500000), (mkRat (448253) 500000)), ((mkRat (42367) 100000), (mkRat (341883) 500000)), ((mkRat (549171) 1000000), (mkRat (85927) 125000)), ((mkRat (151627) 250000), (mkRat (894589) 1000000))]
theorem mmpm_node_rmmmmpmppStage0Cut6_checked : fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0CutBox5 mmpm_node_rmmmmpmppStage0CutData6 = some mmpm_node_rmmmmpmppStage0CutBox6 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0CutData7 : List Cut := (mmpm_node_rmmmmpmppStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rmmmmpmppStage0CutBox7 : Box := [((mkRat (27487) 50000), (mkRat (644817) 1000000)), ((mkRat (6383) 15625), (mkRat (132227) 200000)), ((mkRat (50719) 500000), (mkRat (106691) 500000)), ((mkRat (117743) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (184263) 1000000), (mkRat (47059) 125000)), ((mkRat (85681) 250000), (mkRat (1476) 3125)), ((mkRat (111261) 125000), 1), ((mkRat (111007) 125000), 1), ((mkRat (172157) 250000), (mkRat (448253) 500000)), ((mkRat (42367) 100000), (mkRat (341883) 500000)), ((mkRat (549171) 1000000), (mkRat (85927) 125000)), ((mkRat (828533) 1000000), (mkRat (894589) 1000000))]
theorem mmpm_node_rmmmmpmppStage0Cut7_checked : fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0CutBox6 mmpm_node_rmmmmpmppStage0CutData7 = some mmpm_node_rmmmmpmppStage0CutBox7 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0CutData8 : List Cut := (mmpm_node_rmmmmpmppStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rmmmmpmppStage0CutBox8 : Box := [((mkRat (27487) 50000), (mkRat (644817) 1000000)), ((mkRat (217919) 500000), (mkRat (644817) 1000000)), ((mkRat (72113) 500000), (mkRat (106691) 500000)), ((mkRat (117743) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (184263) 1000000), (mkRat (10563) 31250)), ((mkRat (85681) 250000), (mkRat (1476) 3125)), ((mkRat (111261) 125000), 1), ((mkRat (111007) 125000), 1), ((mkRat (172157) 250000), (mkRat (448253) 500000)), ((mkRat (42367) 100000), (mkRat (341883) 500000)), ((mkRat (549171) 1000000), (mkRat (85927) 125000)), ((mkRat (828533) 1000000), (mkRat (894589) 1000000))]
theorem mmpm_node_rmmmmpmppStage0Cut8_checked : fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0CutBox7 mmpm_node_rmmmmpmppStage0CutData8 = some mmpm_node_rmmmmpmppStage0CutBox8 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0CutData9 : List Cut := (mmpm_node_rmmmmpmppStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rmmmmpmppStage0CutBox9 : Box := [((mkRat (36023) 62500), (mkRat (644817) 1000000)), ((mkRat (217919) 500000), (mkRat (105069) 200000)), ((mkRat (72113) 500000), (mkRat (189039) 1000000)), ((mkRat (72113) 500000), (mkRat (189039) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (184263) 1000000), (mkRat (10563) 31250)), ((mkRat (85681) 250000), (mkRat (1476) 3125)), ((mkRat (111261) 125000), 1), ((mkRat (111007) 125000), 1), ((mkRat (172157) 250000), (mkRat (448253) 500000)), ((mkRat (42367) 100000), (mkRat (341883) 500000)), ((mkRat (549171) 1000000), (mkRat (85927) 125000)), ((mkRat (828533) 1000000), (mkRat (894589) 1000000))]
theorem mmpm_node_rmmmmpmppStage0Cut9_checked : fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0CutBox8 mmpm_node_rmmmmpmppStage0CutData9 = some mmpm_node_rmmmmpmppStage0CutBox9 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0CutData10 : List Cut := (mmpm_node_rmmmmpmppStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rmmmmpmppStage0CutBox10 : Box := [((mkRat (36023) 62500), (mkRat (78247) 125000)), ((mkRat (217919) 500000), (mkRat (105069) 200000)), ((mkRat (72113) 500000), (mkRat (189039) 1000000)), ((mkRat (72113) 500000), (mkRat (189039) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (120017) 500000), (mkRat (10563) 31250)), ((mkRat (68549) 200000), (mkRat (1476) 3125)), ((mkRat (955187) 1000000), 1), ((mkRat (955187) 1000000), 1), ((mkRat (172157) 250000), (mkRat (448253) 500000)), ((mkRat (42367) 100000), (mkRat (341883) 500000)), ((mkRat (549171) 1000000), (mkRat (85927) 125000)), ((mkRat (828533) 1000000), (mkRat (894589) 1000000))]
theorem mmpm_node_rmmmmpmppStage0Cut10_checked : fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0CutBox9 mmpm_node_rmmmmpmppStage0CutData10 = some mmpm_node_rmmmmpmppStage0CutBox10 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0CutData11 : List Cut := (mmpm_node_rmmmmpmppStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rmmmmpmppStage0CutBox11 : Box := [((mkRat (36023) 62500), (mkRat (78247) 125000)), ((mkRat (217919) 500000), (mkRat (105069) 200000)), ((mkRat (72113) 500000), (mkRat (189039) 1000000)), ((mkRat (72113) 500000), (mkRat (189039) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (120017) 500000), (mkRat (10563) 31250)), ((mkRat (43239) 125000), (mkRat (1476) 3125)), ((mkRat (955187) 1000000), 1), ((mkRat (955187) 1000000), 1), ((mkRat (172157) 250000), (mkRat (891327) 1000000)), ((mkRat (107483) 250000), (mkRat (33699) 50000)), ((mkRat (549171) 1000000), (mkRat (671787) 1000000)), ((mkRat (828533) 1000000), (mkRat (894589) 1000000))]
theorem mmpm_node_rmmmmpmppStage0Cut11_checked : fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0CutBox10 mmpm_node_rmmmmpmppStage0CutData11 = some mmpm_node_rmmmmpmppStage0CutBox11 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0CutData12 : List Cut := (mmpm_node_rmmmmpmppStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rmmmmpmppStage0CutBox12 : Box := [((mkRat (36023) 62500), (mkRat (78247) 125000)), ((mkRat (217919) 500000), (mkRat (105069) 200000)), ((mkRat (72113) 500000), (mkRat (189039) 1000000)), ((mkRat (72113) 500000), (mkRat (189039) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (120017) 500000), (mkRat (306989) 1000000)), ((mkRat (43239) 125000), (mkRat (1476) 3125)), ((mkRat (955187) 1000000), 1), ((mkRat (955187) 1000000), 1), ((mkRat (199923) 250000), (mkRat (891327) 1000000)), ((mkRat (264797) 500000), (mkRat (33699) 50000)), ((mkRat (5657) 10000), (mkRat (671787) 1000000)), ((mkRat (828533) 1000000), (mkRat (891327) 1000000))]
theorem mmpm_node_rmmmmpmppStage0Cut12_checked : fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0CutBox11 mmpm_node_rmmmmpmppStage0CutData12 = some mmpm_node_rmmmmpmppStage0CutBox12 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0CutData13 : List Cut := (mmpm_node_rmmmmpmppStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rmmmmpmppStage0CutBox13 : Box := [((mkRat (36023) 62500), (mkRat (78247) 125000)), ((mkRat (217919) 500000), (mkRat (105069) 200000)), ((mkRat (72113) 500000), (mkRat (189039) 1000000)), ((mkRat (72113) 500000), (mkRat (189039) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (120017) 500000), (mkRat (135359) 500000)), ((mkRat (434477) 1000000), (mkRat (1476) 3125)), ((mkRat (193237) 200000), 1), ((mkRat (955187) 1000000), 1), ((mkRat (199923) 250000), (mkRat (891327) 1000000)), ((mkRat (264797) 500000), (mkRat (33699) 50000)), ((mkRat (308981) 500000), (mkRat (671787) 1000000)), ((mkRat (828533) 1000000), (mkRat (891327) 1000000))]
theorem mmpm_node_rmmmmpmppStage0Cut13_checked : fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0CutBox12 mmpm_node_rmmmmpmppStage0CutData13 = some mmpm_node_rmmmmpmppStage0CutBox13 := by
  decide +kernel

def mmpm_node_rmmmmpmppStage0CutData14 : List Cut := (mmpm_node_rmmmmpmppStage0.coordinate.updates.drop 65).take 2
def mmpm_node_rmmmmpmppStage0CutBox14 : Box := [((mkRat (36023) 62500), (mkRat (78247) 125000)), ((mkRat (217919) 500000), (mkRat (105069) 200000)), ((mkRat (72113) 500000), (mkRat (189039) 1000000)), ((mkRat (72113) 500000), (mkRat (189039) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (120017) 500000), (mkRat (135359) 500000)), ((mkRat (434477) 1000000), (mkRat (1476) 3125)), ((mkRat (193237) 200000), 1), ((mkRat (955187) 1000000), 1), ((mkRat (199923) 250000), (mkRat (891327) 1000000)), ((mkRat (264797) 500000), (mkRat (33699) 50000)), ((mkRat (308981) 500000), (mkRat (162379) 250000)), ((mkRat (861187) 1000000), (mkRat (891327) 1000000))]
theorem mmpm_node_rmmmmpmppStage0Cut14_checked : fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0CutBox13 mmpm_node_rmmmmpmppStage0CutData14 = some mmpm_node_rmmmmpmppStage0CutBox14 := by
  decide +kernel

theorem mmpm_node_rmmmmpmppStage0Cuts_checked :
    fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0.coordinate.updates = some mmpm_node_rmmmmpmppStage0.coordinate.final := by
  let chunks := mmpm_node_rmmmmpmppStage0CutData1 ++ (mmpm_node_rmmmmpmppStage0CutData2 ++ (mmpm_node_rmmmmpmppStage0CutData3 ++ (mmpm_node_rmmmmpmppStage0CutData4 ++ (mmpm_node_rmmmmpmppStage0CutData5 ++ (mmpm_node_rmmmmpmppStage0CutData6 ++ (mmpm_node_rmmmmpmppStage0CutData7 ++ (mmpm_node_rmmmmpmppStage0CutData8 ++ (mmpm_node_rmmmmpmppStage0CutData9 ++ (mmpm_node_rmmmmpmppStage0CutData10 ++ (mmpm_node_rmmmmpmppStage0CutData11 ++ (mmpm_node_rmmmmpmppStage0CutData12 ++ (mmpm_node_rmmmmpmppStage0CutData13 ++ (mmpm_node_rmmmmpmppStage0CutData14)))))))))))))
  have hUpdates : chunks = mmpm_node_rmmmmpmppStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmmmpmppStage0CutBox14 = mmpm_node_rmmmmpmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0Input updates = some mmpm_node_rmmmmpmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmmmpmppStage0Cut1_checked (fastRefineBox_compose mmpm_node_rmmmmpmppStage0Cut2_checked (fastRefineBox_compose mmpm_node_rmmmmpmppStage0Cut3_checked (fastRefineBox_compose mmpm_node_rmmmmpmppStage0Cut4_checked (fastRefineBox_compose mmpm_node_rmmmmpmppStage0Cut5_checked (fastRefineBox_compose mmpm_node_rmmmmpmppStage0Cut6_checked (fastRefineBox_compose mmpm_node_rmmmmpmppStage0Cut7_checked (fastRefineBox_compose mmpm_node_rmmmmpmppStage0Cut8_checked (fastRefineBox_compose mmpm_node_rmmmmpmppStage0Cut9_checked (fastRefineBox_compose mmpm_node_rmmmmpmppStage0Cut10_checked (fastRefineBox_compose mmpm_node_rmmmmpmppStage0Cut11_checked (fastRefineBox_compose mmpm_node_rmmmmpmppStage0Cut12_checked (fastRefineBox_compose mmpm_node_rmmmmpmppStage0Cut13_checked (mmpm_node_rmmmmpmppStage0Cut14_checked)))))))))))))))

theorem mmpm_node_rmmmmpmppStage0Coordinate_checked :
    mmpm_node_rmmmmpmppStage0.coordinate.check .mmpm mmpm_node_rmmmmpmppStage0Input mmpm_node_rmmmmpmppStage0Facts4 mmpm_node_rmmmmpmppStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmmmpmppStage0Factors_checked mmpm_node_rmmmmpmppStage0Cuts_checked

theorem mmpm_node_rmmmmpmppStage0_checked : mmpm_node_rmmmmpmppStage0.check .mmpm mmpm_node_rmmmmpmppStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmmmpmppStage0Signs_checked mmpm_node_rmmmmpmppStage0Area_checked (mmpm_node_rmmmmpmppStage0Records_eq ▸ mmpm_node_rmmmmpmppStage0Coordinate_checked)

theorem mmpm_node_rmmmmpmppEnd_checked : mmpm_node_rmmmmpmppEnd.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  apply CoordinateLeaf.check_of_parts mmpm_node_rmmmmpmppStage0_checked
  decide +kernel

def mmpm_node_rmmmmpmpp : Branch :=
  .coordinateEnd mmpm_node_rmmmmpmppEnd

theorem mmpm_node_rmmmmpmpp_checked : mmpm_node_rmmmmpmpp.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  change mmpm_node_rmmmmpmppEnd.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true
  rw [mmpm_node_rmmmmpmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
