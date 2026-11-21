module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmppm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmmmppmEnd : AreaLeaf :=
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
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), false)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(1, 4, 7), [6], 9, ((1, 7, 9), false)⟩ false ((mkRat (272145920151) 500000000000)),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), false),
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), false),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 4, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (5577356889) 15625000000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.floor (0, 3, 7) true, ((mkRat (40383) 62500))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (429705518171) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (157695943359) 250000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 4, 7) false .box, ((mkRat (272145920151) 500000000000))),
    (.cap (1, 4, 9) false .box, ((mkRat (97637938911) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (35264514971) 62500000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (284982981829) 500000000000))),
    (.cap (6, 7, 8) false .box, ((mkRat (544921194189) 1000000000000)))], #[⟨.relation (.fan (1, 3, 4) 6), [26, 10, 5], ⟨areaIndex (1, 3, 6), false, ((mkRat (95079) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [27, 15, 9], ⟨areaIndex (1, 3, 9), false, ((mkRat (263281) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [30, 15, 19], ⟨areaIndex (3, 4, 9), false, ((mkRat (217707) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [11, 16, 12, 14, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (129717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [12, 0, 6, 2, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (86619) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [12, 0, 6, 2, 26], ⟨areaIndex (0, 4, 9), true, ((mkRat (8261) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [37, 39, 20, 2, 24], ⟨areaIndex (3, 4, 9), true, ((mkRat (164949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 7⟩), [10, 7, 13, 5, 34], ⟨areaIndex (4, 6, 7), true, ((mkRat (76979) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [15, 7, 13, 9, 27], ⟨areaIndex (6, 7, 9), true, ((mkRat (3147) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [40, 9, 15, 6, 35], ⟨areaIndex (4, 7, 9), true, ((mkRat (176961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [15, 20, 16, 43, 36], ⟨areaIndex (7, 8, 9), true, ((mkRat (24347) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [38, 4, 40, 1, 6, 3, 23], ⟨areaIndex (1, 3, 9), true, ((mkRat (306601) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [1, 40, 9, 2, 4, 38, 30], ⟨areaIndex (0, 1, 9), true, ((mkRat (11601) 50000))⟩⟩,
    ⟨.relation (.six 4 8 3 6 7 9), [13, 20, 42, 37, 15, 17, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (181681) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 3 4 8 9), [37, 42, 20, 13, 16, 41, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (16869) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [9, 46, 4], ⟨areaIndex (0, 1, 7), true, ((mkRat (20901) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [11, 2, 22], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [11, 2, 23], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [41, 5, 7], ⟨areaIndex (1, 4, 7), true, ((mkRat (169979) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [14, 16, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (70847) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [27, 53, 9, 45, 0, 21, 23], ⟨areaIndex (0, 4, 9), false, ((mkRat (310757) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [27, 53, 9, 45, 27], ⟨areaIndex (1, 3, 9), false, ((mkRat (261087) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [27, 53, 9, 45, 38, 30], ⟨areaIndex (3, 4, 9), false, ((mkRat (332617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [27, 53, 9, 45, 52, 11], ⟨areaIndex (4, 7, 9), true, ((mkRat (179043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 6, 7, true⟩, [27, 53, 9, 45, 7, 13], ⟨areaIndex (6, 7, 9), true, ((mkRat (50579) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 7, true⟩, [28, 41, 7, 5, 27, 30], ⟨areaIndex (3, 6, 7), false, ((mkRat (45591) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 1, 3, true⟩, [29, 18, 8, 5, 26, 55], ⟨areaIndex (1, 3, 6), false, ((mkRat (470749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 7, false⟩, [30, 57, 53, 48, 30], ⟨areaIndex (4, 7, 9), false, ((mkRat (44417) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 7, true⟩, [59, 58, 53, 47, 59], ⟨areaIndex (3, 7, 9), false, ((mkRat (446617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [62, 44, 16, 14, 11, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (179639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 6, true⟩, [62, 44, 16, 14, 13, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (22793) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [62, 44, 16, 14, 30, 61], ⟨areaIndex (4, 7, 8), false, ((mkRat (136287) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [65, 44, 20, 57, 11, 63], ⟨areaIndex (3, 4, 9), true, ((mkRat (11087) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [65, 44, 20, 57, 10, 13, 64], ⟨areaIndex (3, 6, 9), true, ((mkRat (224871) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [59, 14, 64], ⟨areaIndex (6, 7, 8), false, ((mkRat (14191) 31250))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [59, 67, 58], ⟨areaIndex (3, 7, 9), false, ((mkRat (403427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [11, 16, 66, 14, 69], ⟨areaIndex (3, 4, 8), true, ((mkRat (200877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [66, 0, 6, 2, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (226091) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [66, 0, 6, 2, 26], ⟨areaIndex (0, 4, 9), true, ((mkRat (106229) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [70, 72, 20, 2, 24], ⟨areaIndex (3, 4, 9), true, ((mkRat (50481) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 7⟩), [10, 7, 13, 5, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (155477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [73, 9, 53, 6, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (93689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [53, 20, 16, 75, 56], ⟨areaIndex (7, 8, 9), true, ((mkRat (65813) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [71, 4, 73, 49, 6, 51, 23], ⟨areaIndex (1, 3, 9), true, ((mkRat (72497) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [49, 73, 9, 2, 4, 71, 30], ⟨areaIndex (0, 1, 9), true, ((mkRat (132919) 500000))⟩⟩,
    ⟨.relation (.six 6 7 3 4 8 9), [70, 58, 20, 13, 16, 74, 68], ⟨areaIndex (3, 4, 9), true, ((mkRat (54679) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [2, 76, 50, 16, 51, 20, 30], ⟨areaIndex (0, 8, 9), true, ((mkRat (12917) 40000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [74, 5, 7], ⟨areaIndex (1, 4, 7), true, ((mkRat (341477) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [14, 16, 76], ⟨areaIndex (3, 7, 9), true, ((mkRat (158813) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [27, 82, 9, 77, 0, 21, 23], ⟨areaIndex (0, 4, 9), false, ((mkRat (575387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [27, 82, 9, 77, 27], ⟨areaIndex (1, 3, 9), false, ((mkRat (7624) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [27, 82, 9, 77, 71, 30], ⟨areaIndex (3, 4, 9), false, ((mkRat (278603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [27, 82, 9, 77, 81, 11], ⟨areaIndex (4, 7, 9), true, ((mkRat (96267) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 6, 7, true⟩, [27, 82, 9, 77, 7, 13], ⟨areaIndex (6, 7, 9), true, ((mkRat (104701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [30, 86, 82, 79, 2, 51], ⟨areaIndex (0, 3, 9), true, ((mkRat (570963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [30, 86, 82, 79, 30], ⟨areaIndex (3, 7, 9), false, ((mkRat (99041) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 7, false⟩, [30, 86, 82, 79, 30], ⟨areaIndex (4, 7, 9), false, ((mkRat (8471) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [89, 76, 16, 14, 84, 9], ⟨areaIndex (1, 8, 9), false, ((mkRat (237017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 6, true⟩, [89, 76, 16, 14, 13, 67], ⟨areaIndex (3, 6, 8), true, ((mkRat (107853) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [89, 76, 16, 14, 30, 90], ⟨areaIndex (4, 7, 8), false, ((mkRat (245983) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [93, 76, 20, 86, 10, 13, 92], ⟨areaIndex (3, 6, 9), true, ((mkRat (254633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 4, 7, false⟩, [93, 76, 20, 86, 93], ⟨areaIndex (4, 7, 9), false, ((mkRat (13367) 50000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [59, 94, 87], ⟨areaIndex (3, 7, 9), false, ((mkRat (185061) 500000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [96, 14, 16], ⟨areaIndex (7, 8, 9), false, ((mkRat (92061) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [20, 78, 6, 80, 91], ⟨areaIndex (0, 4, 9), true, ((mkRat (484433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [91, 83, 20, 78, 6], ⟨areaIndex (0, 8, 9), false, ((mkRat (6253) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [16, 98, 20, 88, 99], ⟨areaIndex (3, 4, 9), true, ((mkRat (245261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [100, 9, 82, 6, 95], ⟨areaIndex (1, 3, 9), true, ((mkRat (208399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [16, 6, 20, 101, 85], ⟨areaIndex (1, 8, 9), true, ((mkRat (232263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [85, 91, 16, 6, 20], ⟨areaIndex (1, 3, 9), false, ((mkRat (1347) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [82, 102, 16, 9, 97], ⟨areaIndex (1, 3, 9), true, ((mkRat (447647) 1000000))⟩⟩]⟩, .interval 104 103⟩

def mmpm_node_rmmmmppmEndInput : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]

def mmpm_node_rmmmmppmEndFacts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))

def mmpm_node_rmmmmppmEndSignData1 : List SignStep := (mmpm_node_rmmmmppmEnd.signs.drop 0).take 8
def mmpm_node_rmmmmppmEndFacts1 : List SFact := mmpm_node_rmmmmppmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppmEndFacts0
theorem mmpm_node_rmmmmppmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts0 mmpm_node_rmmmmppmEndSignData1 = some mmpm_node_rmmmmppmEndFacts1 := by
  decide +kernel

def mmpm_node_rmmmmppmEndSignData2 : List SignStep := (mmpm_node_rmmmmppmEnd.signs.drop 8).take 8
def mmpm_node_rmmmmppmEndFacts2 : List SFact := mmpm_node_rmmmmppmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppmEndFacts1
theorem mmpm_node_rmmmmppmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts1 mmpm_node_rmmmmppmEndSignData2 = some mmpm_node_rmmmmppmEndFacts2 := by
  decide +kernel

def mmpm_node_rmmmmppmEndSignData3 : List SignStep := (mmpm_node_rmmmmppmEnd.signs.drop 16).take 8
def mmpm_node_rmmmmppmEndFacts3 : List SFact := mmpm_node_rmmmmppmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppmEndFacts2
theorem mmpm_node_rmmmmppmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts2 mmpm_node_rmmmmppmEndSignData3 = some mmpm_node_rmmmmppmEndFacts3 := by
  decide +kernel

def mmpm_node_rmmmmppmEndSignData4 : List SignStep := (mmpm_node_rmmmmppmEnd.signs.drop 24).take 6
def mmpm_node_rmmmmppmEndFacts4 : List SFact := mmpm_node_rmmmmppmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppmEndFacts3
theorem mmpm_node_rmmmmppmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts3 mmpm_node_rmmmmppmEndSignData4 = some mmpm_node_rmmmmppmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmmmppmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts0 mmpm_node_rmmmmppmEnd.signs = some mmpm_node_rmmmmppmEndFacts4 := by
  let chunks := mmpm_node_rmmmmppmEndSignData1 ++ (mmpm_node_rmmmmppmEndSignData2 ++ (mmpm_node_rmmmmppmEndSignData3 ++ (mmpm_node_rmmmmppmEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmmmppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts0 steps = some mmpm_node_rmmmmppmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmppmEndSigns1_checked (replaySigns_compose mmpm_node_rmmmmppmEndSigns2_checked (replaySigns_compose mmpm_node_rmmmmppmEndSigns3_checked (mmpm_node_rmmmmppmEndSigns4_checked))))

theorem mmpm_node_rmmmmppmEndSeeds0_checked :
    (listSlice mmpm_node_rmmmmppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppmEndSeeds1_checked :
    (listSlice mmpm_node_rmmmmppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppmEndSeeds2_checked :
    (listSlice mmpm_node_rmmmmppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppmEndSeeds3_checked :
    (listSlice mmpm_node_rmmmmppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppmEndSeeds4_checked :
    (listSlice mmpm_node_rmmmmppmEnd.area.seeds (32,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppmEndSeeds_checked : mmpm_node_rmmmmppmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmppmEndSeeds0_checked, mmpm_node_rmmmmppmEndSeeds1_checked, mmpm_node_rmmmmppmEndSeeds2_checked, mmpm_node_rmmmmppmEndSeeds3_checked, mmpm_node_rmmmmppmEndSeeds4_checked]

def mmpm_node_rmmmmppmEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (40383) 62500))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (347) 500))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (429705518171) 500000000000))⟩,
    ⟨49, false, ((mkRat (157695943359) 250000000000))⟩,
    ⟨134, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨147, false, ((mkRat (272145920151) 500000000000))⟩,
    ⟨149, false, ((mkRat (97637938911) 250000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (35264514971) 62500000000))⟩,
    ⟨478, false, ((mkRat (284982981829) 500000000000))⟩,
    ⟨678, false, ((mkRat (544921194189) 1000000000000))⟩,
    ⟨136, false, ((mkRat (95079) 200000))⟩,
    ⟨139, false, ((mkRat (263281) 500000))⟩,
    ⟨349, false, ((mkRat (217707) 500000))⟩,
    ⟨348, true, ((mkRat (129717) 1000000))⟩,
    ⟨134, true, ((mkRat (86619) 200000))⟩,
    ⟨49, true, ((mkRat (8261) 20000))⟩,
    ⟨349, true, ((mkRat (164949) 1000000))⟩,
    ⟨467, true, ((mkRat (76979) 500000))⟩,
    ⟨679, true, ((mkRat (3147) 31250))⟩,
    ⟨479, true, ((mkRat (176961) 1000000))⟩,
    ⟨789, true, ((mkRat (24347) 250000))⟩,
    ⟨139, true, ((mkRat (306601) 1000000))⟩,
    ⟨19, true, ((mkRat (11601) 50000))⟩,
    ⟨369, true, ((mkRat (181681) 1000000))⟩,
    ⟨349, true, ((mkRat (16869) 100000))⟩,
    ⟨17, true, ((mkRat (20901) 50000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨147, true, ((mkRat (169979) 500000))⟩,
    ⟨379, true, ((mkRat (70847) 250000))⟩,
    ⟨49, false, ((mkRat (310757) 500000))⟩,
    ⟨139, false, ((mkRat (261087) 500000))⟩,
    ⟨349, false, ((mkRat (332617) 1000000))⟩,
    ⟨479, true, ((mkRat (179043) 1000000))⟩,
    ⟨679, true, ((mkRat (50579) 500000))⟩,
    ⟨367, false, ((mkRat (45591) 62500))⟩,
    ⟨136, false, ((mkRat (470749) 1000000))⟩,
    ⟨479, false, ((mkRat (44417) 125000))⟩,
    ⟨379, false, ((mkRat (446617) 1000000))⟩,
    ⟨348, true, ((mkRat (179639) 1000000))⟩,
    ⟨368, true, ((mkRat (22793) 125000))⟩,
    ⟨478, false, ((mkRat (136287) 250000))⟩,
    ⟨349, true, ((mkRat (11087) 62500))⟩,
    ⟨369, true, ((mkRat (224871) 1000000))⟩,
    ⟨678, false, ((mkRat (14191) 31250))⟩,
    ⟨379, false, ((mkRat (403427) 1000000))⟩,
    ⟨348, true, ((mkRat (200877) 1000000))⟩,
    ⟨134, true, ((mkRat (226091) 500000))⟩,
    ⟨49, true, ((mkRat (106229) 250000))⟩,
    ⟨349, true, ((mkRat (50481) 250000))⟩,
    ⟨467, true, ((mkRat (155477) 1000000))⟩,
    ⟨479, true, ((mkRat (93689) 500000))⟩,
    ⟨789, true, ((mkRat (65813) 500000))⟩,
    ⟨139, true, ((mkRat (72497) 200000))⟩,
    ⟨19, true, ((mkRat (132919) 500000))⟩,
    ⟨349, true, ((mkRat (54679) 250000))⟩,
    ⟨89, true, ((mkRat (12917) 40000))⟩,
    ⟨147, true, ((mkRat (341477) 1000000))⟩,
    ⟨379, true, ((mkRat (158813) 500000))⟩,
    ⟨49, false, ((mkRat (575387) 1000000))⟩,
    ⟨139, false, ((mkRat (7624) 15625))⟩,
    ⟨349, false, ((mkRat (278603) 1000000))⟩,
    ⟨479, true, ((mkRat (96267) 500000))⟩,
    ⟨679, true, ((mkRat (104701) 1000000))⟩,
    ⟨39, true, ((mkRat (570963) 1000000))⟩,
    ⟨379, false, ((mkRat (99041) 250000))⟩,
    ⟨479, false, ((mkRat (8471) 31250))⟩,
    ⟨189, false, ((mkRat (237017) 1000000))⟩,
    ⟨368, true, ((mkRat (107853) 500000))⟩,
    ⟨478, false, ((mkRat (245983) 500000))⟩,
    ⟨369, true, ((mkRat (254633) 1000000))⟩,
    ⟨479, false, ((mkRat (13367) 50000))⟩,
    ⟨379, false, ((mkRat (185061) 500000))⟩,
    ⟨789, false, ((mkRat (92061) 500000))⟩,
    ⟨49, true, ((mkRat (484433) 1000000))⟩,
    ⟨89, false, ((mkRat (6253) 15625))⟩,
    ⟨349, true, ((mkRat (245261) 1000000))⟩,
    ⟨139, true, ((mkRat (208399) 500000))⟩,
    ⟨189, true, ((mkRat (232263) 1000000))⟩,
    ⟨139, false, ((mkRat (1347) 3125))⟩,
    ⟨139, true, ((mkRat (447647) 1000000))⟩]
theorem mmpm_node_rmmmmppmEndRecords_eq : mmpm_node_rmmmmppmEndRecords = mmpm_node_rmmmmppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmppmEndArea0_checked :
    mmpm_node_rmmmmppmEnd.area.checkSlice .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts4 mmpm_node_rmmmmppmEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppmEndArea1_checked :
    mmpm_node_rmmmmppmEnd.area.checkSlice .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts4 mmpm_node_rmmmmppmEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppmEndArea2_checked :
    mmpm_node_rmmmmppmEnd.area.checkSlice .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts4 mmpm_node_rmmmmppmEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppmEndArea3_checked :
    mmpm_node_rmmmmppmEnd.area.checkSlice .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts4 mmpm_node_rmmmmppmEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppmEndArea4_checked :
    mmpm_node_rmmmmppmEnd.area.checkSlice .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts4 mmpm_node_rmmmmppmEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppmEndArea5_checked :
    mmpm_node_rmmmmppmEnd.area.checkSlice .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts4 mmpm_node_rmmmmppmEndRecords (60,11) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppmEndArea_checked :
    mmpm_node_rmmmmppmEnd.area.check .mmpm mmpm_node_rmmmmppmEndInput mmpm_node_rmmmmppmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 11)] mmpm_node_rmmmmppmEndRecords_eq (by decide +kernel) mmpm_node_rmmmmppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmppmEndArea0_checked, mmpm_node_rmmmmppmEndArea1_checked, mmpm_node_rmmmmppmEndArea2_checked, mmpm_node_rmmmmppmEndArea3_checked, mmpm_node_rmmmmppmEndArea4_checked, mmpm_node_rmmmmppmEndArea5_checked]

theorem mmpm_node_rmmmmppmEnd_checked : mmpm_node_rmmmmppmEnd.check .mmpm mmpm_node_rmmmmppmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmmmppmEndSigns_checked mmpm_node_rmmmmppmEndArea_checked
  rw [← mmpm_node_rmmmmppmEndRecords_eq]
  decide +kernel

def mmpm_node_rmmmmppm : Branch :=
  .area mmpm_node_rmmmmppmEnd

theorem mmpm_node_rmmmmppm_checked : mmpm_node_rmmmmppm.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))] (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))) = true := by
  change mmpm_node_rmmmmppmEnd.check .mmpm mmpm_node_rmmmmppmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))) = true
  rw [mmpm_node_rmmmmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
