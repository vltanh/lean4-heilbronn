module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmmmpmmp in the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmmmpmmpStage0 : Stage :=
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
    .line ⟨2, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨2, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40742689) 244140625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 2, 9) true, ((mkRat (1847489137) 7812500000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.floor (0, 3, 7) true, ((mkRat (40383) 62500))),
    (.floor (0, 3, 9) true, ((mkRat (2636931043) 6250000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (19754095677) 31250000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (429705518171) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (157695943359) 250000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (9926104287) 15625000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (993076262319) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (2, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (272145920151) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449281) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (35264514971) 62500000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (284982981829) 500000000000)))], #[⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [6, 2, 38, 33, 39], ⟨areaIndex (0, 1, 3), true, ((mkRat (513317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [6, 12, 8, 9, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (100999) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [10, 12, 9, 13, 41], ⟨areaIndex (0, 6, 7), true, ((mkRat (116031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [16, 51, 18, 0, 42], ⟨areaIndex (0, 1, 6), true, ((mkRat (99577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [14, 21, 15, 19, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (221103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 7⟩), [17, 18, 16, 19, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (40639) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [26, 51, 55, 8, 37], ⟨areaIndex (1, 3, 9), true, ((mkRat (142489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 55, 25, 14, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (7449) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 9⟩), [24, 57, 28, 14, 44], ⟨areaIndex (2, 3, 9), true, ((mkRat (811) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [26, 19, 28, 55, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (78169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [27, 60, 29, 19, 49], ⟨areaIndex (1, 3, 8), true, ((mkRat (140157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 29, 26, 27, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (129717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [62, 11, 30, 6, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (36179) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [58, 21, 25, 15, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (48031) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [25, 23, 28, 21, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (3147) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [64, 53, 20, 7, 18, 10, 34], ⟨areaIndex (3, 4, 6), true, ((mkRat (83169) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [14, 12, 18, 5, 16, 8, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (137909) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [15, 28, 21, 59, 17, 63, 47], ⟨areaIndex (1, 3, 9), true, ((mkRat (208891) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 31, 10, 29, 7, 30, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (65893) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [64, 31, 21, 29, 19, 30, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (11831) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [39, 33, 2], ⟨areaIndex (1, 4, 7), false, ((mkRat (213039) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [25, 6, 38], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [25, 6, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 6, 41], ⟨areaIndex (0, 3, 9), true, ((mkRat (92421) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [67, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (323909) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [23, 70, 31], ⟨areaIndex (1, 7, 8), true, ((mkRat (30431) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [48, 63, 65], ⟨areaIndex (3, 7, 9), false, ((mkRat (280997) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [65, 30, 31], ⟨areaIndex (4, 7, 8), true, ((mkRat (17919) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [32, 18, 52, 54, 11, 22, 63], ⟨areaIndex (4, 6, 9), true, ((mkRat (23497) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [37, 66, 9, 52, 69, 29, 30], ⟨areaIndex (6, 8, 9), true, ((mkRat (121667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, false⟩, [39, 65, 13, 11, 33, 71], ⟨areaIndex (1, 4, 9), false, ((mkRat (358581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [41, 79, 12, 9, 6, 74], ⟨areaIndex (0, 3, 6), true, ((mkRat (8317) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, false⟩, [41, 79, 12, 9, 72, 13], ⟨areaIndex (0, 6, 7), true, ((mkRat (60729) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [41, 79, 12, 9, 33, 81], ⟨areaIndex (1, 4, 6), false, ((mkRat (1389) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [41, 79, 12, 9, 73, 25, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (26521) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [44, 27, 76, 61, 32, 34], ⟨areaIndex (0, 1, 8), false, ((mkRat (164381) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 1, false⟩, [44, 28, 23, 68, 32, 34], ⟨areaIndex (0, 1, 9), false, ((mkRat (632131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [44, 28, 23, 68, 32, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (820643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 2, true⟩, [44, 28, 23, 68, 42, 43], ⟨areaIndex (1, 2, 9), false, ((mkRat (323849) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [48, 65, 28, 63, 75, 15, 17], ⟨areaIndex (1, 2, 9), true, ((mkRat (358983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [48, 65, 28, 63, 18, 20, 56], ⟨areaIndex (1, 6, 9), true, ((mkRat (451) 4000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [77, 31, 29, 27, 75, 17, 90], ⟨areaIndex (1, 2, 8), true, ((mkRat (97739) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [77, 31, 29, 27, 19, 68], ⟨areaIndex (1, 3, 8), true, ((mkRat (37353) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [77, 31, 29, 27, 18, 56, 91], ⟨areaIndex (1, 6, 8), true, ((mkRat (114503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [77, 31, 29, 27, 25, 63], ⟨areaIndex (3, 4, 8), true, ((mkRat (17349) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [50, 31, 30, 65, 15, 17, 92], ⟨areaIndex (1, 2, 9), true, ((mkRat (73299) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [50, 31, 30, 65, 64, 19, 93], ⟨areaIndex (1, 3, 9), true, ((mkRat (253077) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 4, 0, 2, 3), true, ((mkRat (833) 1000), (mkRat (639) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 7) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (6383) 15625))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [8, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (449281) 500000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (66139493147) 100000000000))⟩⟩) ⟨areaIndex (3, 4, 7), areaIndex (2, 3, 7), areaIndex (2, 4, 7), (mkRat (49284) 15625)⟩, [25, 46], ⟨areaIndex (2, 4, 7), true, ((mkRat (574241) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (243) 500), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (1847489137) 7812500000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (309658183877) 500000000000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (67321036141) 125000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (299209) 250000)⟩, [28, 46], ⟨areaIndex (2, 7, 9), true, ((mkRat (152117) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [79, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (60697) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 51, 36, 33, 37], ⟨areaIndex (0, 1, 2), true, ((mkRat (83931) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 72, 4, 73, 37], ⟨areaIndex (0, 2, 7), true, ((mkRat (370319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [95, 73, 27, 6, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (58709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [63, 103, 29, 6, 88], ⟨areaIndex (3, 4, 8), true, ((mkRat (2326) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 64, 25, 75, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (11001) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [104, 100, 30, 6, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (155173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [105, 21, 25, 15, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (243949) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [75, 83, 18, 102, 16, 73, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (154611) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [80, 101, 69, 16, 12, 92, 89], ⟨areaIndex (0, 6, 8), true, ((mkRat (15689) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [6, 16, 4, 18, 36, 84, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (51551) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 110, 72, 18, 73, 20, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (5241) 25000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [15, 85, 98, 18, 21, 108, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (18747) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 31, 72, 29, 73, 30, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (55513) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 7)), [44, 73, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (263123) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [106, 6, 41], ⟨areaIndex (0, 3, 9), true, ((mkRat (236281) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [108, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (340611) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [48, 104, 27], ⟨areaIndex (4, 7, 8), false, ((mkRat (11311) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [86, 94, 109, 110, 100, 22, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (122323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [37, 112, 9, 82, 113, 29, 30], ⟨areaIndex (6, 8, 9), true, ((mkRat (3199) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [41, 118, 12, 9, 6, 115], ⟨areaIndex (0, 3, 6), true, ((mkRat (104733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [41, 118, 12, 9, 33, 81], ⟨areaIndex (1, 4, 6), false, ((mkRat (276651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [41, 118, 12, 9, 73, 25, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (427801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [42, 108, 18, 16, 21, 98, 25], ⟨areaIndex (4, 6, 7), true, ((mkRat (251433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 3, true⟩, [43, 99, 23, 96, 32, 3, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (12816) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [43, 99, 23, 96, 44, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (533771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [48, 78, 27, 104, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (243953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [48, 65, 28, 106, 3, 4, 102], ⟨areaIndex (0, 2, 9), true, ((mkRat (255321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [48, 65, 28, 106, 18, 20, 111], ⟨areaIndex (1, 6, 9), true, ((mkRat (14427) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [125, 31, 29, 27, 116, 17, 96], ⟨areaIndex (1, 2, 8), true, ((mkRat (101673) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [125, 31, 29, 27, 19, 97], ⟨areaIndex (1, 3, 8), true, ((mkRat (165011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [125, 31, 29, 27, 18, 111, 128], ⟨areaIndex (1, 6, 8), true, ((mkRat (29307) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [117, 31, 30, 65, 15, 17, 129], ⟨areaIndex (1, 2, 9), true, ((mkRat (18499) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [117, 31, 30, 65, 107, 19, 130], ⟨areaIndex (1, 3, 9), true, ((mkRat (264979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [117, 31, 30, 65, 20, 111, 131], ⟨areaIndex (1, 6, 9), true, ((mkRat (58247) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [118, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (308323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [4, 114, 36, 33, 37], ⟨areaIndex (0, 1, 2), true, ((mkRat (173199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [106, 126, 29, 6, 124], ⟨areaIndex (3, 4, 8), true, ((mkRat (153659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 107, 25, 116, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (288317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [137, 135, 30, 6, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (39433) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [138, 21, 25, 15, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (61331) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [116, 12, 18, 127, 16, 115, 87], ⟨areaIndex (2, 3, 6), true, ((mkRat (78599) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [119, 136, 113, 16, 12, 129, 89], ⟨areaIndex (0, 6, 8), true, ((mkRat (66233) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [6, 16, 4, 18, 36, 121, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (20693) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 143, 72, 18, 73, 20, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (104947) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [15, 122, 98, 18, 21, 141, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (94343) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [139, 6, 41], ⟨areaIndex (0, 3, 9), true, ((mkRat (475121) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [141, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (171599) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [48, 137, 27], ⟨areaIndex (4, 7, 8), false, ((mkRat (112151) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [86, 131, 142, 143, 135, 22, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (123711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [37, 145, 9, 120, 113, 29, 30], ⟨areaIndex (6, 8, 9), true, ((mkRat (64093) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [41, 149, 12, 9, 33, 81], ⟨areaIndex (1, 4, 6), false, ((mkRat (276321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [41, 149, 12, 9, 73, 25, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (85759) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 3, true⟩, [43, 99, 23, 132, 32, 3, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (164041) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [43, 99, 23, 132, 44, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (265309) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [44, 28, 23, 133, 1, 37, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (63043) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [48, 78, 27, 137, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (248293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [48, 65, 28, 139, 3, 4, 102], ⟨areaIndex (0, 2, 9), true, ((mkRat (1281) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [154, 31, 29, 27, 147, 17, 132], ⟨areaIndex (1, 2, 8), true, ((mkRat (12793) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [154, 31, 29, 27, 19, 133], ⟨areaIndex (1, 3, 8), true, ((mkRat (168077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [154, 31, 29, 27, 18, 144, 134], ⟨areaIndex (1, 6, 8), true, ((mkRat (23521) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [148, 31, 30, 65, 15, 17, 158], ⟨areaIndex (1, 2, 9), true, ((mkRat (9281) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [148, 31, 30, 65, 140, 19, 159], ⟨areaIndex (1, 3, 9), true, ((mkRat (268111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [148, 31, 30, 65, 20, 144, 160], ⟨areaIndex (1, 6, 9), true, ((mkRat (23361) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [149, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (309711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [6, 12, 146, 9, 155], ⟨areaIndex (0, 3, 6), true, ((mkRat (104981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [139, 156, 29, 6, 153], ⟨areaIndex (3, 4, 8), true, ((mkRat (77629) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 140, 25, 147, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (145229) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [166, 164, 30, 6, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (39639) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [167, 21, 25, 15, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (122773) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [147, 12, 18, 157, 16, 146, 87], ⟨areaIndex (2, 3, 6), true, ((mkRat (39521) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [150, 136, 113, 16, 12, 158, 89], ⟨areaIndex (0, 6, 8), true, ((mkRat (8307) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [6, 16, 4, 18, 36, 151, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (103569) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 172, 72, 18, 73, 20, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (209967) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [15, 152, 98, 18, 21, 170, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (23631) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [168, 6, 155], ⟨areaIndex (0, 3, 9), true, ((mkRat (476299) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [170, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (86021) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [48, 166, 27], ⟨areaIndex (4, 7, 8), false, ((mkRat (139789) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [86, 160, 171, 172, 164, 22, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (15501) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [37, 174, 9, 165, 113, 29, 30], ⟨areaIndex (6, 8, 9), true, ((mkRat (64127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [155, 178, 12, 9, 33, 81], ⟨areaIndex (1, 4, 6), false, ((mkRat (69051) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [155, 178, 12, 9, 73, 25, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (107273) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 3, true⟩, [43, 99, 23, 161, 32, 3, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (410099) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [43, 99, 23, 161, 44, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (264739) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [44, 28, 23, 162, 1, 37, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (630157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [48, 78, 27, 166, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (12487) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [48, 65, 28, 168, 3, 4, 102], ⟨areaIndex (0, 2, 9), true, ((mkRat (256483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [183, 31, 29, 27, 176, 17, 161], ⟨areaIndex (1, 2, 8), true, ((mkRat (205157) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [183, 31, 29, 27, 19, 162], ⟨areaIndex (1, 3, 8), true, ((mkRat (168989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [183, 31, 29, 27, 18, 173, 163], ⟨areaIndex (1, 6, 8), true, ((mkRat (4709) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [177, 31, 30, 65, 15, 17, 187], ⟨areaIndex (1, 2, 9), true, ((mkRat (371673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [177, 31, 30, 65, 169, 19, 188], ⟨areaIndex (1, 3, 9), true, ((mkRat (269043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [177, 31, 30, 65, 20, 173, 189], ⟨areaIndex (1, 6, 9), true, ((mkRat (116907) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [178, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (38751) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [6, 12, 175, 9, 184], ⟨areaIndex (0, 3, 6), true, ((mkRat (105113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [168, 185, 29, 6, 182], ⟨areaIndex (3, 4, 8), true, ((mkRat (155789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 169, 25, 176, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (58233) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [195, 193, 30, 6, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (158801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [196, 21, 25, 15, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (245619) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [176, 12, 18, 186, 16, 175, 87], ⟨areaIndex (2, 3, 6), true, ((mkRat (15843) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [179, 136, 113, 16, 12, 187, 89], ⟨areaIndex (0, 6, 8), true, ((mkRat (26613) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [6, 16, 4, 18, 36, 180, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (51803) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 201, 72, 18, 73, 20, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (209993) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [15, 181, 98, 18, 21, 199, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (47291) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [197, 6, 184], ⟨areaIndex (0, 3, 9), true, ((mkRat (476817) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [199, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (34443) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [48, 195, 27], ⟨areaIndex (4, 7, 8), false, ((mkRat (4469) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [86, 189, 200, 201, 193, 22, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (62041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [37, 203, 9, 194, 113, 29, 30], ⟨areaIndex (6, 8, 9), true, ((mkRat (32069) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [184, 207, 12, 9, 33, 81], ⟨areaIndex (1, 4, 6), false, ((mkRat (276151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [184, 207, 12, 9, 73, 25, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (42921) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 3, true⟩, [43, 99, 23, 190, 32, 3, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (205049) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [43, 99, 23, 190, 44, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (264543) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [44, 28, 23, 191, 1, 37, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (157519) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [48, 78, 27, 195, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (250221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [48, 65, 28, 197, 3, 4, 102], ⟨areaIndex (0, 2, 9), true, ((mkRat (256567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [212, 31, 29, 27, 205, 17, 190], ⟨areaIndex (1, 2, 8), true, ((mkRat (51333) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [212, 31, 29, 27, 19, 191], ⟨areaIndex (1, 3, 8), true, ((mkRat (84639) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [212, 31, 29, 27, 18, 202, 192], ⟨areaIndex (1, 6, 8), true, ((mkRat (58883) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [206, 31, 30, 65, 15, 17, 216], ⟨areaIndex (1, 2, 9), true, ((mkRat (23239) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [206, 31, 30, 65, 198, 19, 217], ⟨areaIndex (1, 3, 9), true, ((mkRat (269343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [206, 31, 30, 65, 20, 202, 218], ⟨areaIndex (1, 6, 9), true, ((mkRat (116941) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [207, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (155041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [6, 12, 204, 9, 213], ⟨areaIndex (0, 3, 6), true, ((mkRat (21033) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [197, 214, 29, 6, 211], ⟨areaIndex (3, 4, 8), true, ((mkRat (155957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 198, 25, 205, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (3643) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [224, 222, 30, 6, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (1271) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [225, 21, 25, 15, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (245647) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [205, 12, 18, 215, 16, 204, 87], ⟨areaIndex (2, 3, 6), true, ((mkRat (158569) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [208, 136, 113, 16, 12, 216, 89], ⟨areaIndex (0, 6, 8), true, ((mkRat (133121) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [6, 16, 4, 18, 36, 209, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (51811) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 230, 72, 18, 73, 20, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (52501) 250000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [15, 210, 98, 18, 21, 228, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (18921) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [226, 6, 213], ⟨areaIndex (0, 3, 9), true, ((mkRat (119243) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [228, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (344569) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [48, 224, 27], ⟨areaIndex (4, 7, 8), false, ((mkRat (558457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [86, 218, 229, 230, 222, 22, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (15513) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [37, 232, 9, 223, 113, 29, 30], ⟨areaIndex (6, 8, 9), true, ((mkRat (32071) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [213, 236, 12, 9, 33, 81], ⟨areaIndex (1, 4, 6), false, ((mkRat (55227) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [213, 236, 12, 9, 73, 25, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (85849) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 3, true⟩, [43, 99, 23, 219, 32, 3, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (164039) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [43, 99, 23, 219, 44, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (528949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [44, 28, 23, 220, 1, 37, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (12601) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [48, 78, 27, 224, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (250373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [48, 65, 28, 226, 3, 4, 102], ⟨areaIndex (0, 2, 9), true, ((mkRat (16037) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [241, 31, 29, 27, 234, 17, 219], ⟨areaIndex (1, 2, 8), true, ((mkRat (205399) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [241, 31, 29, 27, 19, 220], ⟨areaIndex (1, 3, 8), true, ((mkRat (271) 1600))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [241, 31, 29, 27, 18, 231, 221], ⟨areaIndex (1, 6, 8), true, ((mkRat (5889) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [235, 31, 30, 65, 15, 17, 245], ⟨areaIndex (1, 2, 9), true, ((mkRat (92969) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [235, 31, 30, 65, 227, 19, 246], ⟨areaIndex (1, 3, 9), true, ((mkRat (134721) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [235, 31, 30, 65, 20, 231, 247], ⟨areaIndex (1, 6, 9), true, ((mkRat (116953) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [236, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (38763) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [6, 12, 233, 9, 242], ⟨areaIndex (0, 3, 6), true, ((mkRat (210361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [226, 243, 29, 6, 240], ⟨areaIndex (3, 4, 8), true, ((mkRat (156009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 227, 25, 234, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (5831) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [27, 249, 29, 19, 241], ⟨areaIndex (1, 3, 8), true, ((mkRat (10587) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [253, 251, 30, 6, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (79449) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [254, 21, 25, 15, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (245659) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [234, 12, 18, 244, 16, 233, 87], ⟨areaIndex (2, 3, 6), true, ((mkRat (19827) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [237, 136, 113, 16, 12, 245, 89], ⟨areaIndex (0, 6, 8), true, ((mkRat (66571) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [6, 16, 4, 18, 36, 238, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (103627) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 260, 72, 18, 73, 20, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (26251) 125000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [15, 239, 98, 18, 21, 258, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (7569) 40000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [257, 31, 21, 29, 19, 30, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (3717) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [256, 6, 242], ⟨areaIndex (0, 3, 9), true, ((mkRat (477021) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [258, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (43077) 125000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [23, 263, 31], ⟨areaIndex (1, 7, 8), true, ((mkRat (19059) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [48, 253, 27], ⟨areaIndex (4, 7, 8), false, ((mkRat (111681) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [86, 247, 259, 260, 251, 22, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (124111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [37, 262, 9, 252, 113, 29, 30], ⟨areaIndex (6, 8, 9), true, ((mkRat (128287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [242, 268, 12, 9, 33, 81], ⟨areaIndex (1, 4, 6), false, ((mkRat (27613) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [242, 268, 12, 9, 73, 25, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (53657) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 3, true⟩, [43, 99, 23, 248, 32, 3, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (410097) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [43, 99, 23, 248, 44, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (264451) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [44, 27, 266, 255, 257, 48], ⟨areaIndex (3, 4, 8), false, ((mkRat (424411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [44, 28, 23, 249, 1, 37, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (630041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [48, 78, 27, 253, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (12521) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [48, 65, 28, 256, 3, 4, 102], ⟨areaIndex (0, 2, 9), true, ((mkRat (1283) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [273, 31, 29, 27, 265, 17, 248], ⟨areaIndex (1, 2, 8), true, ((mkRat (410843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [273, 31, 29, 27, 19, 249], ⟨areaIndex (1, 3, 8), true, ((mkRat (169407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [273, 31, 29, 27, 18, 261, 250], ⟨areaIndex (1, 6, 8), true, ((mkRat (58893) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [267, 31, 30, 65, 15, 17, 278], ⟨areaIndex (1, 2, 9), true, ((mkRat (371893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [267, 31, 30, 65, 257, 19, 279], ⟨areaIndex (1, 3, 9), true, ((mkRat (10779) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [267, 31, 30, 65, 20, 261, 280], ⟨areaIndex (1, 6, 9), true, ((mkRat (116957) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [268, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (310111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [6, 12, 264, 9, 275], ⟨areaIndex (0, 3, 6), true, ((mkRat (52593) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [256, 276, 29, 6, 272], ⟨areaIndex (3, 4, 8), true, ((mkRat (6241) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 257, 25, 265, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (291587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [286, 284, 30, 6, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (31781) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [287, 21, 25, 15, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (245663) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [265, 12, 18, 277, 16, 264, 87], ⟨areaIndex (2, 3, 6), true, ((mkRat (158631) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [269, 136, 113, 16, 12, 278, 89], ⟨areaIndex (0, 6, 8), true, ((mkRat (2663) 20000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [6, 16, 4, 18, 36, 270, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (103629) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 292, 72, 18, 73, 20, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (210009) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [15, 271, 98, 18, 21, 290, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (189229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [288, 6, 275], ⟨areaIndex (0, 3, 9), true, ((mkRat (477037) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [290, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (344631) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [48, 286, 27], ⟨areaIndex (4, 7, 8), false, ((mkRat (558389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [86, 280, 291, 292, 284, 22, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (124113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [37, 294, 9, 285, 113, 29, 30], ⟨areaIndex (6, 8, 9), true, ((mkRat (4009) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [43, 99, 23, 281, 44, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (528887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [44, 28, 23, 282, 1, 37, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (315019) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [48, 78, 27, 286, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (125217) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [48, 65, 28, 288, 3, 4, 102], ⟨areaIndex (0, 2, 9), true, ((mkRat (128301) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [300, 31, 29, 27, 296, 17, 281], ⟨areaIndex (1, 2, 8), true, ((mkRat (205429) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [300, 31, 29, 27, 19, 282], ⟨areaIndex (1, 3, 8), true, ((mkRat (84709) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [300, 31, 29, 27, 18, 293, 283], ⟨areaIndex (1, 6, 8), true, ((mkRat (117787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [297, 31, 30, 65, 289, 19, 305], ⟨areaIndex (1, 3, 9), true, ((mkRat (134743) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [298, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (310113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [288, 302, 29, 6, 272], ⟨areaIndex (3, 4, 8), true, ((mkRat (15603) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 289, 25, 296, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (291599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [309, 308, 30, 6, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (158907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [310, 21, 25, 15, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (7677) 31250))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [296, 12, 18, 303, 16, 295, 87], ⟨areaIndex (2, 3, 6), true, ((mkRat (39659) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [299, 136, 113, 16, 12, 304, 89], ⟨areaIndex (0, 6, 8), true, ((mkRat (4161) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [311, 6, 301], ⟨areaIndex (0, 3, 9), true, ((mkRat (238521) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [313, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (86159) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [86, 306, 314, 292, 308, 22, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (62057) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [44, 28, 23, 307, 1, 37, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (630037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [44, 28, 23, 307, 312, 48], ⟨areaIndex (3, 4, 9), false, ((mkRat (396871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [48, 78, 27, 309, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (250439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [48, 65, 28, 311, 3, 4, 102], ⟨areaIndex (0, 2, 9), true, ((mkRat (256603) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [317, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (155057) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [311, 320, 29, 6, 272], ⟨areaIndex (3, 4, 8), true, ((mkRat (2438) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 312, 25, 316, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (291603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [323, 322, 30, 6, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (39727) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [316, 12, 18, 321, 16, 315, 87], ⟨areaIndex (2, 3, 6), true, ((mkRat (79319) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [324, 36, 37], ⟨areaIndex (0, 2, 4), false, ((mkRat (45341) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [326, 16, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (172319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [318, 317, 12, 9, 73, 25, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (214631) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [48, 78, 27, 323, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (250441) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 327 (0, 2, 4) true, [((mkRat (45341) 50000), []), (-1, [1])]⟩,
    ⟨.endpoint 114 (0, 1, 3) false, [((mkRat (-263123) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 7) false, [((mkRat (-347) 500), []), (1, [0, 8])]⟩,
    ⟨.endpoint 324 (2, 3, 4) true, [((mkRat (708397) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 328 (1, 2, 3) true, [((mkRat (-172319) 500000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 15 (1, 2, 4) true, [((mkRat (-279) 1000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 329 (3, 6, 7) false, [((mkRat (-214631) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 123 (4, 6, 7) true, [((mkRat (-251433) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 78 (4, 7, 8) false, [((mkRat (-17919) 62500), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 323 (3, 4, 8) false, [((mkRat (-18063) 15625), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 65 (4, 7, 9) false, [((mkRat (-3147) 31250), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 325 (3, 4, 9) false, [((mkRat (-289727) 250000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 12 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 23 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 9 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (1251) 2500), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 330, (mkRat (250441) 1000000)⟩, ⟨.record 29, (mkRat (93) 1000)⟩, ⟨.record 30, (mkRat (93) 1000)⟩, ⟨.record 6, (mkRat (37926928039) 40000000000)⟩, ⟨.record 272, (mkRat (410097) 500000)⟩, ⟨.record 322, (mkRat (155057) 500000)⟩, ⟨.record 319, (mkRat (396871) 1000000)⟩⟩, true, ⟨.record 37, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-54420929639) 40000000000), []), ((mkRat (54420929639) 40000000000), [2, 3]), ((mkRat (-54420929639) 40000000000), [2, 12]), ((mkRat (-247427583039) 250000000000), [3, 13]), ((mkRat (247427583039) 250000000000), [12]), ((mkRat (54420929639) 40000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (348) 625)), ⟨.record 29, (mkRat (93) 1000)⟩, ⟨.record 30, (mkRat (93) 1000)⟩, ⟨.record 322, (mkRat (155057) 500000)⟩, ⟨.record 330, (mkRat (250441) 1000000)⟩, ⟨.record 274, (mkRat (424411) 1000000)⟩, ⟨.record 6, (mkRat (37926928039) 40000000000)⟩, ⟨.record 40, (mkRat (429705518171) 500000000000)⟩⟩, false, ⟨.record 37, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-1449717724633) 1000000000000), []), ((mkRat (1449717724633) 1000000000000), [2, 3]), ((mkRat (-247427583039) 250000000000), [2, 10]), ((mkRat (-1449717724633) 1000000000000), [3, 11]), ((mkRat (1449717724633) 1000000000000), [10]), ((mkRat (247427583039) 250000000000), [11])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 25 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 21 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 27 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 28 (3, 7, 9) true, [((mkRat (-279) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩],
    [⟨0, 1, false, ((mkRat (45341) 50000))⟩,
    ⟨1, 0, true, ((mkRat (263123) 500000))⟩,
    ⟨2, 0, true, ((mkRat (347) 500))⟩,
    ⟨3, 1, false, ((mkRat (110913) 125000))⟩,
    ⟨4, 1, false, ((mkRat (830247) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (457397) 500000))⟩,
    ⟨6, 6, false, ((mkRat (522279) 1000000))⟩,
    ⟨7, 7, false, ((mkRat (720183) 1000000))⟩,
    ⟨8, 11, false, ((mkRat (680931) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (189289) 500000))⟩,
    ⟨10, 13, false, ((mkRat (110991) 125000))⟩,
    ⟨11, 12, true, ((mkRat (390357) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (588781) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (46891) 200000))⟩,
    ⟨13, 13, false, ((mkRat (27517) 31250))⟩,
    ⟨14, 6, true, ((mkRat (58391) 500000))⟩,
    ⟨15, 13, true, ((mkRat (120507) 200000))⟩,
    ⟨16, 10, true, ((mkRat (319053) 500000))⟩,
    ⟨17, 2, true, ((mkRat (56007) 500000))⟩,
    ⟨18, 3, true, ((mkRat (50831) 500000))⟩,
    ⟨4, 1, false, ((mkRat (414877) 500000))⟩,
    ⟨5, 0, false, ((mkRat (228681) 250000))⟩,
    ⟨19, 2, false, ((mkRat (227463) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (218457) 1000000))⟩,
    ⟨19, 8, true, ((mkRat (176641) 200000))⟩,
    ⟨19, 9, true, ((mkRat (884551) 1000000))⟩,
    ⟨20, 0, false, ((mkRat (36531) 40000))⟩,
    ⟨6, 6, false, ((mkRat (51659) 100000))⟩,
    ⟨7, 7, false, ((mkRat (360057) 500000))⟩,
    ⟨21, 10, false, ((mkRat (895269) 1000000))⟩,
    ⟨8, 11, false, ((mkRat (680851) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (389227) 1000000))⟩,
    ⟨22, 12, false, ((mkRat (342903) 500000))⟩,
    ⟨11, 12, true, ((mkRat (401463) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (238209) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (109969) 125000))⟩,
    ⟨14, 6, true, ((mkRat (3663) 31250))⟩,
    ⟨15, 13, true, ((mkRat (611787) 1000000))⟩,
    ⟨16, 10, true, ((mkRat (642121) 1000000))⟩,
    ⟨17, 1, true, ((mkRat (408857) 1000000))⟩,
    ⟨17, 2, true, ((mkRat (112081) 1000000))⟩,
    ⟨18, 3, true, ((mkRat (101831) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (165829) 200000))⟩,
    ⟨5, 0, false, ((mkRat (900861) 1000000))⟩,
    ⟨5, 1, true, ((mkRat (416309) 1000000))⟩,
    ⟨19, 2, false, ((mkRat (227317) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (109199) 500000))⟩,
    ⟨19, 8, true, ((mkRat (883433) 1000000))⟩,
    ⟨19, 9, true, ((mkRat (221191) 250000))⟩,
    ⟨6, 6, false, ((mkRat (516553) 1000000))⟩,
    ⟨7, 7, false, ((mkRat (720061) 1000000))⟩,
    ⟨8, 11, false, ((mkRat (680791) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (389339) 1000000))⟩,
    ⟨22, 12, false, ((mkRat (685783) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (402433) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (240179) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (875849) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (117457) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (305953) 500000))⟩,
    ⟨16, 10, true, ((mkRat (642287) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (900861) 1000000)), ((mkRat (416309) 1000000), (mkRat (165829) 200000)), ((mkRat (112081) 1000000), (mkRat (227317) 1000000)), ((mkRat (101831) 1000000), (mkRat (109199) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (117457) 1000000), (mkRat (516553) 1000000)), ((mkRat (240179) 1000000), (mkRat (720061) 1000000)), ((mkRat (883433) 1000000), 1), ((mkRat (221191) 250000), 1), ((mkRat (642287) 1000000), (mkRat (895269) 1000000)), ((mkRat (389339) 1000000), (mkRat (680791) 1000000)), ((mkRat (402433) 1000000), (mkRat (685783) 1000000)), ((mkRat (305953) 500000), (mkRat (875849) 1000000))]⟩⟩

def mmpm_node_rmmmmpmmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-122757721699) 1000000000000)),
    .box (0, 3, 8) true ((mkRat (-185829136727) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-456015865789) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (19901441139) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-246801803591) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-105574665049) 500000000000)),
    .box (0, 8, 9) true ((mkRat (73855625331) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-154485400417) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-61475300669) 500000000000)),
    .box (1, 3, 8) true ((mkRat (9864180609) 125000000000)),
    .box (1, 3, 9) true ((mkRat (2237333431) 125000000000)),
    .box (1, 6, 7) true ((mkRat (913608213) 250000000000)),
    .box (1, 6, 9) true ((mkRat (15300137143) 200000000000)),
    .box (1, 7, 8) false ((mkRat (-26838900753) 200000000000)),
    .box (2, 4, 8) false ((mkRat (-50929626233) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (26496123109) 500000000000)),
    .box (2, 6, 7) false ((mkRat (-2987343799) 250000000000)),
    .box (2, 6, 8) false ((mkRat (6985021471) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-2045247293) 125000000000)),
    .box (4, 6, 9) true ((mkRat (7680089659) 100000000000)),
    .box (6, 8, 9) true ((mkRat (3935101181) 50000000000)),
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(2, 6, 8), [], 4, ((4, 6, 8), true)⟩ 7 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 9), [], 2, ((2, 6, 9), false)⟩ 0 2 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .capacity ⟨(1, 4, 9), [], 8, ((1, 8, 9), true)⟩ false ((mkRat (56944690853) 250000000000)),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (144459223) 500000000))),
    (.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (416309) 1000000))),
    (.floor (0, 2, 9) true, ((mkRat (127370987477) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (475177210917) 500000000000))),
    (.floor (0, 3, 7) true, ((mkRat (657447) 1000000))),
    (.floor (0, 3, 9) true, ((mkRat (456015865789) 1000000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 7) true, ((mkRat (22465621437) 200000000000))),
    (.floor (2, 3, 9) true, ((mkRat (7538459747) 62500000000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (148663739677) 250000000000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (900861) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (98373120339) 500000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (900861) 1000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (617795159163) 1000000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (37695750793) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988586679689) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (900983945927) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (227475899279) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (855622220291) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (311736000057) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (77557321363) 125000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (202643291) 500000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (196612321231) 200000000000))),
    (.cap (1, 2, 9) true .box, ((mkRat (125342518221) 200000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (887919) 1000000))),
    (.cap (1, 4, 9) false .box, ((mkRat (56944690853) 250000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (132833818739) 250000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898169) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (797501320311) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (530591093073) 1000000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (548476779709) 1000000000000)))], #[⟨.relation (.fan (1, 2, 4) 6), [48, 28, 17], ⟨areaIndex (1, 4, 6), false, ((mkRat (219287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [17, 1, 19, 0, 47], ⟨areaIndex (0, 1, 6), true, ((mkRat (2302) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 7⟩), [15, 22, 16, 20, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (55839) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [31, 1, 60, 9, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (42079) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [26, 60, 30, 15, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (246323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [32, 61, 34, 20, 56], ⟨areaIndex (1, 3, 8), true, ((mkRat (151143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [30, 34, 31, 32, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (68971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [64, 12, 35, 7, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (37069) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [62, 22, 30, 16, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (241083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [30, 25, 33, 22, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (101911) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [28, 1, 17, 7, 58, 41, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (55069) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [15, 13, 19, 6, 17, 9, 40], ⟨areaIndex (2, 3, 6), true, ((mkRat (148993) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [30, 59, 11, 19, 8, 21, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (230561) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [16, 33, 22, 27, 18, 65, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (8549) 40000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [66, 36, 22, 34, 20, 35, 55], ⟨areaIndex (1, 8, 9), true, ((mkRat (119889) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [30, 7, 43], ⟨areaIndex (0, 4, 7), true, ((mkRat (74337) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [30, 7, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (14689) 20000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [69, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (334993) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [25, 72, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (305889) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [67, 35, 36], ⟨areaIndex (4, 7, 8), true, ((mkRat (287911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 19, 68, 59, 73, 22, 30], ⟨areaIndex (4, 6, 7), true, ((mkRat (258429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [37, 19, 68, 59, 12, 23, 65], ⟨areaIndex (4, 6, 9), true, ((mkRat (121241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 7, false⟩, [40, 24, 13, 59, 3, 14], ⟨areaIndex (0, 6, 7), true, ((mkRat (126649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [46, 79, 13, 10, 38, 52], ⟨areaIndex (1, 4, 6), false, ((mkRat (23471) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [46, 79, 13, 10, 74, 30, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (42947) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [51, 32, 76, 63, 37, 39], ⟨areaIndex (0, 1, 8), false, ((mkRat (403253) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 1, false⟩, [51, 33, 25, 71, 37, 39], ⟨areaIndex (0, 1, 9), false, ((mkRat (123559) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [51, 33, 25, 71, 37, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (806577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [55, 67, 33, 65, 75, 16, 18], ⟨areaIndex (1, 2, 9), true, ((mkRat (181657) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [55, 67, 33, 65, 19, 21, 70], ⟨areaIndex (1, 6, 9), true, ((mkRat (7411) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [56, 36, 34, 32, 75, 18, 86], ⟨areaIndex (1, 2, 8), true, ((mkRat (201441) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [56, 36, 34, 32, 19, 70, 87], ⟨areaIndex (1, 6, 8), true, ((mkRat (60797) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [56, 36, 34, 32, 30, 65], ⟨areaIndex (3, 4, 8), true, ((mkRat (14763) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [57, 36, 35, 67, 16, 18, 88], ⟨areaIndex (1, 2, 9), true, ((mkRat (74477) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [57, 36, 35, 67, 21, 70, 89], ⟨areaIndex (1, 6, 9), true, ((mkRat (121637) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (63) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (127370987477) 500000000000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (115271036179) 200000000000))⟩, ⟨.seed (.floor (2, 3, 7) true), ((mkRat (22465621437) 200000000000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (514379429351) 1000000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (19321) 15625)⟩, [33, 53], ⟨areaIndex (2, 7, 9), true, ((mkRat (31823) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [79, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (307241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 73, 5, 74, 42], ⟨areaIndex (0, 2, 7), true, ((mkRat (379219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [90, 74, 32, 7, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (246783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [65, 96, 34, 7, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (2421) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [26, 66, 30, 75, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (29233) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [97, 94, 35, 7, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (79467) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [98, 22, 30, 16, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (245847) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [28, 1, 17, 7, 81, 41, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (290003) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [75, 80, 19, 95, 17, 74, 39], ⟨areaIndex (2, 3, 6), true, ((mkRat (10129) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [30, 59, 73, 19, 74, 21, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (4849) 20000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [16, 82, 29, 19, 22, 102, 49], ⟨areaIndex (3, 4, 6), true, ((mkRat (96737) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 36, 73, 34, 74, 35, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (283159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [99, 7, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (60727) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [102, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (10877) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [37, 19, 101, 59, 94, 23, 99], ⟨areaIndex (4, 6, 9), true, ((mkRat (1259) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 4, false⟩, [84, 92, 13, 59, 38, 52], ⟨areaIndex (1, 4, 6), false, ((mkRat (187381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [42, 104, 10, 101, 105, 34, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (26043) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [46, 108, 13, 10, 74, 30, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (216437) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [49, 93, 25, 91, 51, 53], ⟨areaIndex (3, 7, 9), false, ((mkRat (517841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [55, 77, 32, 97, 7, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (126759) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 67, 33, 99, 4, 5, 95], ⟨areaIndex (0, 2, 9), true, ((mkRat (263147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [55, 67, 33, 99, 19, 21, 103], ⟨areaIndex (1, 6, 9), true, ((mkRat (122783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [112, 36, 34, 32, 107, 18, 91], ⟨areaIndex (1, 2, 8), true, ((mkRat (414559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [112, 36, 34, 32, 19, 103, 115], ⟨areaIndex (1, 6, 8), true, ((mkRat (31297) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [57, 36, 35, 67, 16, 18, 116], ⟨areaIndex (1, 2, 9), true, ((mkRat (74911) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [57, 36, 35, 67, 21, 103, 117], ⟨areaIndex (1, 6, 9), true, ((mkRat (124321) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [108, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (3119) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [99, 113, 34, 7, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (39883) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [26, 100, 30, 107, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (303149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [121, 120, 35, 7, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (3229) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [122, 22, 30, 16, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (246967) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [28, 1, 17, 7, 109, 41, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (290183) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [107, 13, 19, 114, 17, 106, 84], ⟨areaIndex (2, 3, 6), true, ((mkRat (165141) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [110, 0, 105, 17, 13, 116, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (81783) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [16, 111, 29, 19, 22, 126, 49], ⟨areaIndex (3, 4, 6), true, ((mkRat (194731) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [123, 7, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (122083) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [126, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (351141) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [55, 121, 32], ⟨areaIndex (4, 7, 8), false, ((mkRat (54497) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [83, 117, 127, 59, 120, 23, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (63489) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 4, false⟩, [84, 119, 13, 59, 38, 52], ⟨areaIndex (1, 4, 6), false, ((mkRat (93623) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [42, 128, 10, 125, 105, 34, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (130457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [46, 132, 13, 10, 74, 30, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (433661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [49, 93, 25, 118, 51, 53], ⟨areaIndex (3, 7, 9), false, ((mkRat (515881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [55, 77, 32, 121, 7, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (16109) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 67, 33, 123, 4, 5, 95], ⟨areaIndex (0, 2, 9), true, ((mkRat (5281) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [136, 36, 34, 32, 130, 18, 118], ⟨areaIndex (1, 2, 8), true, ((mkRat (41717) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [136, 36, 34, 32, 19, 103, 119], ⟨areaIndex (1, 6, 8), true, ((mkRat (31397) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [131, 36, 35, 67, 16, 18, 139], ⟨areaIndex (1, 2, 9), true, ((mkRat (187829) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [131, 36, 35, 67, 21, 103, 140], ⟨areaIndex (1, 6, 9), true, ((mkRat (124597) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [132, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (156489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [123, 137, 34, 7, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (161169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [26, 124, 30, 130, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (61139) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [144, 143, 35, 7, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (649) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [145, 22, 30, 16, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (247231) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [28, 1, 17, 7, 133, 41, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (145123) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [130, 13, 19, 138, 17, 129, 84], ⟨areaIndex (2, 3, 6), true, ((mkRat (166119) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [134, 0, 105, 17, 13, 139, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (32813) 200000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [16, 135, 29, 19, 22, 149, 49], ⟨areaIndex (3, 4, 6), true, ((mkRat (195047) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [146, 7, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (122283) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [149, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (352119) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [55, 144, 32], ⟨areaIndex (4, 7, 8), false, ((mkRat (543333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [83, 140, 150, 59, 143, 23, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (63627) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 4, false⟩, [84, 142, 13, 59, 38, 52], ⟨areaIndex (1, 4, 6), false, ((mkRat (5851) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [42, 151, 10, 148, 105, 34, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (65259) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [46, 155, 13, 10, 74, 30, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (433863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [49, 93, 25, 141, 51, 53], ⟨areaIndex (3, 7, 9), false, ((mkRat (102977) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [55, 77, 32, 144, 7, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (259251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 67, 33, 146, 4, 5, 95], ⟨areaIndex (0, 2, 9), true, ((mkRat (264337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [159, 36, 34, 32, 153, 18, 141], ⟨areaIndex (1, 2, 8), true, ((mkRat (209061) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [159, 36, 34, 32, 19, 103, 142], ⟨areaIndex (1, 6, 8), true, ((mkRat (125701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [154, 36, 35, 67, 16, 18, 162], ⟨areaIndex (1, 2, 9), true, ((mkRat (5877) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [154, 36, 35, 67, 21, 103, 163], ⟨areaIndex (1, 6, 9), true, ((mkRat (62357) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [155, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (156627) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [146, 160, 34, 7, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (2527) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [26, 147, 30, 153, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (306493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [167, 166, 35, 7, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (162507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [168, 22, 30, 16, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (123657) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [28, 1, 17, 7, 156, 41, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (290253) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [153, 13, 19, 161, 17, 152, 84], ⟨areaIndex (2, 3, 6), true, ((mkRat (16643) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [157, 0, 105, 17, 13, 162, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (32847) 200000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [16, 158, 29, 19, 22, 172, 49], ⟨areaIndex (3, 4, 6), true, ((mkRat (195133) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [169, 7, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (489389) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [172, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (35243) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [55, 167, 32], ⟨areaIndex (4, 7, 8), false, ((mkRat (271387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [83, 163, 173, 59, 166, 23, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (3979) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 4, false⟩, [84, 165, 13, 59, 38, 52], ⟨areaIndex (1, 4, 6), false, ((mkRat (93613) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [42, 174, 10, 171, 105, 34, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (65267) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [46, 178, 13, 10, 74, 30, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (433917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [49, 93, 25, 164, 51, 53], ⟨areaIndex (3, 7, 9), false, ((mkRat (25723) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [55, 77, 32, 167, 7, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (129883) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 67, 33, 169, 4, 5, 95], ⟨areaIndex (0, 2, 9), true, ((mkRat (26443) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [182, 36, 34, 32, 176, 18, 164], ⟨areaIndex (1, 2, 8), true, ((mkRat (20923) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [182, 36, 34, 32, 19, 103, 165], ⟨areaIndex (1, 6, 8), true, ((mkRat (125749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [177, 36, 35, 67, 16, 18, 185], ⟨areaIndex (1, 2, 9), true, ((mkRat (376291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [177, 36, 35, 67, 21, 103, 186], ⟨areaIndex (1, 6, 9), true, ((mkRat (31189) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [178, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (19583) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [169, 183, 34, 7, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (80957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [26, 170, 30, 176, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (306747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [190, 189, 35, 7, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (162589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [191, 22, 30, 16, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (12367) 50000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [28, 1, 17, 7, 179, 41, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (58051) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [176, 13, 19, 184, 17, 175, 84], ⟨areaIndex (2, 3, 6), true, ((mkRat (166529) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [180, 0, 105, 17, 13, 185, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (41073) 250000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [16, 181, 29, 19, 22, 195, 49], ⟨areaIndex (3, 4, 6), true, ((mkRat (97579) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [192, 7, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (489471) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [195, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (352529) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [55, 190, 32], ⟨areaIndex (4, 7, 8), false, ((mkRat (135647) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [83, 186, 196, 59, 189, 23, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (127353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 4, false⟩, [84, 188, 13, 59, 38, 52], ⟨areaIndex (1, 4, 6), false, ((mkRat (23403) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [42, 197, 10, 194, 105, 34, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (130539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [46, 201, 13, 10, 74, 30, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (86787) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [49, 93, 25, 187, 51, 53], ⟨areaIndex (3, 7, 9), false, ((mkRat (514313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [55, 77, 32, 190, 7, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (259937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 67, 33, 192, 4, 5, 95], ⟨areaIndex (0, 2, 9), true, ((mkRat (264459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [205, 36, 34, 32, 199, 18, 187], ⟨areaIndex (1, 2, 8), true, ((mkRat (418571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [205, 36, 34, 32, 19, 103, 188], ⟨areaIndex (1, 6, 8), true, ((mkRat (62883) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [200, 36, 35, 67, 16, 18, 208], ⟨areaIndex (1, 2, 9), true, ((mkRat (188173) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [200, 36, 35, 67, 21, 103, 209], ⟨areaIndex (1, 6, 9), true, ((mkRat (12477) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [201, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (313353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [190, 1, 193, 206, 42], ⟨areaIndex (1, 3, 8), true, ((mkRat (1787) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [192, 206, 34, 7, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (6479) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [26, 193, 30, 199, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (306827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [214, 212, 35, 7, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (20327) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [215, 22, 30, 16, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (61837) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [28, 1, 17, 7, 202, 41, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (18141) 62500))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [199, 13, 19, 207, 17, 198, 84], ⟨areaIndex (2, 3, 6), true, ((mkRat (166561) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [203, 0, 105, 17, 13, 208, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (164311) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [16, 204, 29, 19, 22, 219, 49], ⟨areaIndex (3, 4, 6), true, ((mkRat (97583) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [216, 7, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (244749) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [219, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (352561) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [55, 214, 32], ⟨areaIndex (4, 7, 8), false, ((mkRat (542527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [83, 209, 220, 59, 212, 23, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (127361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 4, false⟩, [84, 211, 13, 59, 38, 52], ⟨areaIndex (1, 4, 6), false, ((mkRat (187223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [42, 221, 10, 218, 105, 34, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (130541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [49, 93, 25, 210, 51, 53], ⟨areaIndex (3, 7, 9), false, ((mkRat (514263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [55, 77, 32, 214, 7, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (259993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 67, 33, 216, 4, 5, 95], ⟨areaIndex (0, 2, 9), true, ((mkRat (264469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [228, 36, 34, 32, 223, 18, 210], ⟨areaIndex (1, 2, 8), true, ((mkRat (26163) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [228, 36, 34, 32, 19, 103, 211], ⟨areaIndex (1, 6, 8), true, ((mkRat (31443) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [224, 36, 35, 67, 16, 18, 231], ⟨areaIndex (1, 2, 9), true, ((mkRat (376363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [224, 36, 35, 67, 217, 20, 213], ⟨areaIndex (1, 3, 9), true, ((mkRat (697) 2500))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [224, 36, 35, 67, 21, 103, 232], ⟨areaIndex (1, 6, 9), true, ((mkRat (62387) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [225, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (313361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [214, 1, 217, 229, 42], ⟨areaIndex (1, 3, 8), true, ((mkRat (178759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [216, 229, 34, 7, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (32399) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [26, 217, 30, 223, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (306853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [238, 236, 35, 7, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (1301) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 7⟩), [239, 22, 30, 16, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (247351) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [28, 1, 17, 7, 226, 41, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (290257) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [223, 13, 19, 230, 17, 222, 84], ⟨areaIndex (2, 3, 6), true, ((mkRat (166571) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [227, 0, 105, 17, 13, 231, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (164317) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [241, 36, 22, 34, 20, 35, 55], ⟨areaIndex (1, 8, 9), true, ((mkRat (6031) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [240, 7, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (489507) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [243, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (352571) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [25, 245, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (15331) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [83, 232, 244, 59, 236, 23, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (31841) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 3, 7, true⟩, [49, 93, 25, 233, 51, 53], ⟨areaIndex (3, 7, 9), false, ((mkRat (64281) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [51, 32, 248, 237, 241, 55], ⟨areaIndex (3, 4, 8), false, ((mkRat (103167) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [51, 33, 25, 234, 241, 55], ⟨areaIndex (3, 4, 9), false, ((mkRat (385661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [55, 77, 32, 238, 7, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (65003) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 67, 33, 240, 4, 5, 95], ⟨areaIndex (0, 2, 9), true, ((mkRat (33059) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [250, 36, 34, 32, 247, 18, 233], ⟨areaIndex (1, 2, 8), true, ((mkRat (418619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [250, 36, 34, 32, 19, 103, 235], ⟨areaIndex (1, 6, 8), true, ((mkRat (125773) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [249, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (78341) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [240, 253, 34, 7, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (81001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [258, 257, 35, 7, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (40657) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [247, 13, 19, 254, 17, 246, 84], ⟨areaIndex (2, 3, 6), true, ((mkRat (83287) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [227, 0, 105, 17, 13, 255, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (164319) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [259, 7, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (48951) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [260, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (176287) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [83, 256, 261, 59, 257, 23, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (25473) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [46, 264, 13, 10, 74, 30, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (54243) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [55, 77, 32, 258, 7, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (130009) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 67, 33, 259, 4, 5, 95], ⟨areaIndex (0, 2, 9), true, ((mkRat (264473) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [264, 10, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (62673) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [259, 266, 34, 7, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (40501) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [269, 268, 35, 7, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (162629) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [263, 13, 19, 267, 17, 262, 84], ⟨areaIndex (2, 3, 6), true, ((mkRat (6663) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [271, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (14103) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [55, 77, 32, 269, 7, 74], ⟨areaIndex (0, 3, 8), true, ((mkRat (13001) 50000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 272 (1, 2, 3) true, [((mkRat (-14103) 40000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 16 (1, 2, 4) true, [((mkRat (-279) 1000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 30 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 265 (3, 6, 7) false, [((mkRat (-54243) 125000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 78 (4, 6, 7) true, [((mkRat (-258429) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 59 (0, 1, 6) false, [((mkRat (-2302) 15625), []), (1, [0, 6])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 77 (4, 7, 8) false, [((mkRat (-287911) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 269 (3, 4, 8) false, [((mkRat (-290501) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 33 (3, 7, 9) true, [((mkRat (-279) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 270 (3, 4, 9) false, [((mkRat (-1162629) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 80 (0, 6, 7) false, [((mkRat (-126649) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 13 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 19 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 25 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 242 (0, 3, 6) true, [((mkRat (-290257) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (5099) 10000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 273, (mkRat (13001) 50000)⟩, ⟨.record 34, (mkRat (93) 1000)⟩, ⟨.record 35, (mkRat (93) 1000)⟩, ⟨.record 7, (mkRat (475177210917) 500000000000)⟩, ⟨.record 85, (mkRat (806577) 1000000)⟩, ⟨.record 268, (mkRat (62673) 200000)⟩, ⟨.record 252, (mkRat (385661) 1000000)⟩⟩, true, ⟨.record 42, (mkRat (988586679689) 1000000000000)⟩⟩, [((mkRat (-698752755917) 500000000000), []), ((mkRat (698752755917) 500000000000), [2, 3]), ((mkRat (-698752755917) 500000000000), [2, 12]), ((mkRat (-988586679689) 1000000000000), [3, 13]), ((mkRat (988586679689) 1000000000000), [12]), ((mkRat (698752755917) 500000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (5597) 10000)), ⟨.record 34, (mkRat (93) 1000)⟩, ⟨.record 35, (mkRat (93) 1000)⟩, ⟨.record 268, (mkRat (62673) 200000)⟩, ⟨.record 273, (mkRat (13001) 50000)⟩, ⟨.record 251, (mkRat (103167) 250000)⟩, ⟨.record 7, (mkRat (475177210917) 500000000000)⟩, ⟨.record 45, (mkRat (855622220291) 1000000000000)⟩⟩, false, ⟨.record 42, (mkRat (988586679689) 1000000000000)⟩⟩, [((mkRat (-1462462451543) 1000000000000), []), ((mkRat (1462462451543) 1000000000000), [2, 3]), ((mkRat (-988586679689) 1000000000000), [2, 10]), ((mkRat (-1462462451543) 1000000000000), [3, 11]), ((mkRat (1462462451543) 1000000000000), [10]), ((mkRat (988586679689) 1000000000000), [11])]⟩],
    [⟨0, 2, true, ((mkRat (112163) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (51617) 500000))⟩,
    ⟨2, 1, false, ((mkRat (50877) 62500))⟩,
    ⟨3, 0, false, ((mkRat (898257) 1000000))⟩,
    ⟨3, 1, true, ((mkRat (416443) 1000000))⟩,
    ⟨4, 2, false, ((mkRat (226109) 1000000))⟩,
    ⟨4, 3, false, ((mkRat (8733) 40000))⟩,
    ⟨4, 8, true, ((mkRat (884909) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (443027) 500000))⟩,
    ⟨5, 6, false, ((mkRat (102247) 200000))⟩,
    ⟨6, 7, false, ((mkRat (355911) 500000))⟩,
    ⟨7, 6, true, ((mkRat (32803) 200000))⟩,
    ⟨8, 10, false, ((mkRat (223813) 250000))⟩,
    ⟨9, 11, false, ((mkRat (339473) 500000))⟩,
    ⟨10, 11, true, ((mkRat (396521) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (342877) 500000))⟩,
    ⟨12, 12, true, ((mkRat (411807) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (10879) 40000))⟩,
    ⟨14, 7, true, ((mkRat (281969) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (139003) 200000))⟩,
    ⟨16, 13, false, ((mkRat (218757) 250000))⟩,
    ⟨17, 7, true, ((mkRat (308653) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (12519) 20000))⟩,
    ⟨19, 10, true, ((mkRat (648749) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (57123) 500000))⟩,
    ⟨1, 3, true, ((mkRat (103533) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (101481) 125000))⟩,
    ⟨3, 0, false, ((mkRat (224443) 250000))⟩,
    ⟨3, 1, true, ((mkRat (416609) 1000000))⟩,
    ⟨4, 2, false, ((mkRat (4517) 20000))⟩,
    ⟨4, 3, false, ((mkRat (216487) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (443523) 500000))⟩,
    ⟨4, 9, true, ((mkRat (222099) 250000))⟩,
    ⟨5, 6, false, ((mkRat (255043) 500000))⟩,
    ⟨7, 6, true, ((mkRat (20513) 125000))⟩,
    ⟨8, 10, false, ((mkRat (179001) 200000))⟩,
    ⟨9, 11, false, ((mkRat (678839) 1000000))⟩,
    ⟨10, 11, true, ((mkRat (3987) 10000))⟩,
    ⟨11, 12, false, ((mkRat (137003) 200000))⟩,
    ⟨12, 12, true, ((mkRat (413621) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (694507) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (2187) 2500))⟩,
    ⟨17, 7, true, ((mkRat (61801) 200000))⟩,
    ⟨18, 13, true, ((mkRat (313919) 500000))⟩,
    ⟨19, 10, true, ((mkRat (129951) 200000))⟩,
    ⟨0, 2, true, ((mkRat (114553) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (103589) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (4057) 5000))⟩,
    ⟨3, 0, false, ((mkRat (894921) 1000000))⟩,
    ⟨3, 1, true, ((mkRat (420777) 1000000))⟩,
    ⟨4, 2, false, ((mkRat (112901) 500000))⟩,
    ⟨4, 3, false, ((mkRat (27027) 125000))⟩,
    ⟨4, 8, true, ((mkRat (887373) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (888751) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (127479) 250000))⟩,
    ⟨7, 6, true, ((mkRat (82313) 500000))⟩,
    ⟨8, 10, false, ((mkRat (894969) 1000000))⟩,
    ⟨9, 11, false, ((mkRat (678819) 1000000))⟩,
    ⟨10, 11, true, ((mkRat (24939) 62500))⟩,
    ⟨11, 12, false, ((mkRat (136981) 200000))⟩,
    ⟨12, 12, true, ((mkRat (51751) 125000))⟩,
    ⟨15, 7, false, ((mkRat (691767) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (873891) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (61823) 200000))⟩,
    ⟨18, 13, true, ((mkRat (628121) 1000000))⟩,
    ⟨19, 10, true, ((mkRat (649913) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (894921) 1000000)), ((mkRat (420777) 1000000), (mkRat (4057) 5000)), ((mkRat (114553) 1000000), (mkRat (112901) 500000)), ((mkRat (103589) 1000000), (mkRat (27027) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (82313) 500000), (mkRat (127479) 250000)), ((mkRat (61823) 200000), (mkRat (691767) 1000000)), ((mkRat (887373) 1000000), 1), ((mkRat (888751) 1000000), 1), ((mkRat (649913) 1000000), (mkRat (894969) 1000000)), ((mkRat (24939) 62500), (mkRat (678819) 1000000)), ((mkRat (51751) 125000), (mkRat (136981) 200000)), ((mkRat (628121) 1000000), (mkRat (873891) 1000000))]⟩⟩

def mmpm_node_rmmmmpmmpStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]

def mmpm_node_rmmmmpmmpStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmmmpmmpStage0SignData1 : List SignStep := (mmpm_node_rmmmmpmmpStage0.signs.drop 0).take 8
def mmpm_node_rmmmmpmmpStage0Facts1 : List SFact := mmpm_node_rmmmmpmmpStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpStage0Facts0
theorem mmpm_node_rmmmmpmmpStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts0 mmpm_node_rmmmmpmmpStage0SignData1 = some mmpm_node_rmmmmpmmpStage0Facts1 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage0SignData2 : List SignStep := (mmpm_node_rmmmmpmmpStage0.signs.drop 8).take 8
def mmpm_node_rmmmmpmmpStage0Facts2 : List SFact := mmpm_node_rmmmmpmmpStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpStage0Facts1
theorem mmpm_node_rmmmmpmmpStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts1 mmpm_node_rmmmmpmmpStage0SignData2 = some mmpm_node_rmmmmpmmpStage0Facts2 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage0SignData3 : List SignStep := (mmpm_node_rmmmmpmmpStage0.signs.drop 16).take 8
def mmpm_node_rmmmmpmmpStage0Facts3 : List SFact := mmpm_node_rmmmmpmmpStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpStage0Facts2
theorem mmpm_node_rmmmmpmmpStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts2 mmpm_node_rmmmmpmmpStage0SignData3 = some mmpm_node_rmmmmpmmpStage0Facts3 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage0SignData4 : List SignStep := (mmpm_node_rmmmmpmmpStage0.signs.drop 24).take 5
def mmpm_node_rmmmmpmmpStage0Facts4 : List SFact := mmpm_node_rmmmmpmmpStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpStage0Facts3
theorem mmpm_node_rmmmmpmmpStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts3 mmpm_node_rmmmmpmmpStage0SignData4 = some mmpm_node_rmmmmpmmpStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts0 mmpm_node_rmmmmpmmpStage0.signs = some mmpm_node_rmmmmpmmpStage0Facts4 := by
  let chunks := mmpm_node_rmmmmpmmpStage0SignData1 ++ (mmpm_node_rmmmmpmmpStage0SignData2 ++ (mmpm_node_rmmmmpmmpStage0SignData3 ++ (mmpm_node_rmmmmpmmpStage0SignData4)))
  have hSteps : chunks = mmpm_node_rmmmmpmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts0 steps = some mmpm_node_rmmmmpmmpStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmpmmpStage0Signs1_checked (replaySigns_compose mmpm_node_rmmmmpmmpStage0Signs2_checked (replaySigns_compose mmpm_node_rmmmmpmmpStage0Signs3_checked (mmpm_node_rmmmmpmmpStage0Signs4_checked))))

theorem mmpm_node_rmmmmpmmpStage0Seeds0_checked :
    (listSlice mmpm_node_rmmmmpmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Seeds1_checked :
    (listSlice mmpm_node_rmmmmpmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Seeds2_checked :
    (listSlice mmpm_node_rmmmmpmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Seeds3_checked :
    (listSlice mmpm_node_rmmmmpmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Seeds4_checked :
    (listSlice mmpm_node_rmmmmpmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Seeds5_checked :
    (listSlice mmpm_node_rmmmmpmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Seeds6_checked :
    (listSlice mmpm_node_rmmmmpmmpStage0.area.seeds (48,3)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Seeds_checked : mmpm_node_rmmmmpmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmpStage0Seeds0_checked, mmpm_node_rmmmmpmmpStage0Seeds1_checked, mmpm_node_rmmmmpmmpStage0Seeds2_checked, mmpm_node_rmmmmpmmpStage0Seeds3_checked, mmpm_node_rmmmmpmmpStage0Seeds4_checked, mmpm_node_rmmmmpmmpStage0Seeds5_checked, mmpm_node_rmmmmpmmpStage0Seeds6_checked]

def mmpm_node_rmmmmpmmpStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40742689) 244140625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨29, true, ((mkRat (1847489137) 7812500000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (40383) 62500))⟩,
    ⟨39, true, ((mkRat (2636931043) 6250000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (916791) 1000000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨17, false, ((mkRat (916791) 1000000))⟩,
    ⟨19, false, ((mkRat (19754095677) 31250000000))⟩,
    ⟨23, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (429705518171) 500000000000))⟩,
    ⟨49, false, ((mkRat (157695943359) 250000000000))⟩,
    ⟨123, false, ((mkRat (9926104287) 15625000000))⟩,
    ⟨127, false, ((mkRat (993076262319) 1000000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨234, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨237, false, ((mkRat (272145920151) 500000000000))⟩,
    ⟨247, false, ((mkRat (449281) 500000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (35264514971) 62500000000))⟩,
    ⟨478, false, ((mkRat (284982981829) 500000000000))⟩,
    ⟨13, true, ((mkRat (513317) 1000000))⟩,
    ⟨36, true, ((mkRat (100999) 500000))⟩,
    ⟨67, true, ((mkRat (116031) 1000000))⟩,
    ⟨16, true, ((mkRat (99577) 1000000))⟩,
    ⟨134, true, ((mkRat (221103) 1000000))⟩,
    ⟨167, true, ((mkRat (40639) 200000))⟩,
    ⟨139, true, ((mkRat (142489) 1000000))⟩,
    ⟨234, true, ((mkRat (7449) 31250))⟩,
    ⟨239, true, ((mkRat (811) 8000))⟩,
    ⟨139, true, ((mkRat (78169) 500000))⟩,
    ⟨138, true, ((mkRat (140157) 1000000))⟩,
    ⟨348, true, ((mkRat (129717) 1000000))⟩,
    ⟨349, true, ((mkRat (36179) 250000))⟩,
    ⟨134, true, ((mkRat (48031) 200000))⟩,
    ⟨479, true, ((mkRat (3147) 31250))⟩,
    ⟨346, true, ((mkRat (83169) 500000))⟩,
    ⟨236, true, ((mkRat (137909) 1000000))⟩,
    ⟨139, true, ((mkRat (208891) 1000000))⟩,
    ⟨89, true, ((mkRat (65893) 250000))⟩,
    ⟨189, true, ((mkRat (11831) 100000))⟩,
    ⟨147, false, ((mkRat (213039) 500000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨39, true, ((mkRat (92421) 200000))⟩,
    ⟨123, true, ((mkRat (323909) 1000000))⟩,
    ⟨178, true, ((mkRat (30431) 100000))⟩,
    ⟨379, false, ((mkRat (280997) 500000))⟩,
    ⟨478, true, ((mkRat (17919) 62500))⟩,
    ⟨469, true, ((mkRat (23497) 200000))⟩,
    ⟨689, true, ((mkRat (121667) 1000000))⟩,
    ⟨149, false, ((mkRat (358581) 1000000))⟩,
    ⟨36, true, ((mkRat (8317) 40000))⟩,
    ⟨67, true, ((mkRat (60729) 500000))⟩,
    ⟨146, false, ((mkRat (1389) 5000))⟩,
    ⟨367, true, ((mkRat (26521) 62500))⟩,
    ⟨18, false, ((mkRat (164381) 200000))⟩,
    ⟨19, false, ((mkRat (632131) 1000000))⟩,
    ⟨39, false, ((mkRat (820643) 1000000))⟩,
    ⟨129, false, ((mkRat (323849) 500000))⟩,
    ⟨129, true, ((mkRat (358983) 1000000))⟩,
    ⟨169, true, ((mkRat (451) 4000))⟩,
    ⟨128, true, ((mkRat (97739) 250000))⟩,
    ⟨138, true, ((mkRat (37353) 250000))⟩,
    ⟨168, true, ((mkRat (114503) 1000000))⟩,
    ⟨348, true, ((mkRat (17349) 125000))⟩,
    ⟨129, true, ((mkRat (73299) 200000))⟩,
    ⟨139, true, ((mkRat (253077) 1000000))⟩,
    ⟨247, true, ((mkRat (574241) 1000000))⟩,
    ⟨279, true, ((mkRat (152117) 1000000))⟩,
    ⟨49, true, ((mkRat (60697) 200000))⟩,
    ⟨12, true, ((mkRat (83931) 500000))⟩,
    ⟨27, true, ((mkRat (370319) 1000000))⟩,
    ⟨38, true, ((mkRat (58709) 250000))⟩,
    ⟨348, true, ((mkRat (2326) 15625))⟩,
    ⟨234, true, ((mkRat (11001) 40000))⟩,
    ⟨349, true, ((mkRat (155173) 1000000))⟩,
    ⟨134, true, ((mkRat (243949) 1000000))⟩,
    ⟨236, true, ((mkRat (154611) 1000000))⟩,
    ⟨68, true, ((mkRat (15689) 125000))⟩,
    ⟨16, true, ((mkRat (51551) 500000))⟩,
    ⟨167, true, ((mkRat (5241) 25000))⟩,
    ⟨346, true, ((mkRat (18747) 100000))⟩,
    ⟨89, true, ((mkRat (55513) 200000))⟩,
    ⟨13, true, ((mkRat (263123) 500000))⟩,
    ⟨39, true, ((mkRat (236281) 500000))⟩,
    ⟨123, true, ((mkRat (340611) 1000000))⟩,
    ⟨478, false, ((mkRat (11311) 20000))⟩,
    ⟨469, true, ((mkRat (122323) 1000000))⟩,
    ⟨689, true, ((mkRat (3199) 25000))⟩,
    ⟨36, true, ((mkRat (104733) 500000))⟩,
    ⟨146, false, ((mkRat (276651) 1000000))⟩,
    ⟨367, true, ((mkRat (427801) 1000000))⟩,
    ⟨467, true, ((mkRat (251433) 1000000))⟩,
    ⟨39, false, ((mkRat (12816) 15625))⟩,
    ⟨379, false, ((mkRat (533771) 1000000))⟩,
    ⟨38, true, ((mkRat (243953) 1000000))⟩,
    ⟨29, true, ((mkRat (255321) 1000000))⟩,
    ⟨169, true, ((mkRat (14427) 125000))⟩,
    ⟨128, true, ((mkRat (101673) 250000))⟩,
    ⟨138, true, ((mkRat (165011) 1000000))⟩,
    ⟨168, true, ((mkRat (29307) 250000))⟩,
    ⟨129, true, ((mkRat (18499) 50000))⟩,
    ⟨139, true, ((mkRat (264979) 1000000))⟩,
    ⟨169, true, ((mkRat (58247) 500000))⟩,
    ⟨49, true, ((mkRat (308323) 1000000))⟩,
    ⟨12, true, ((mkRat (173199) 1000000))⟩,
    ⟨348, true, ((mkRat (153659) 1000000))⟩,
    ⟨234, true, ((mkRat (288317) 1000000))⟩,
    ⟨349, true, ((mkRat (39433) 250000))⟩,
    ⟨134, true, ((mkRat (61331) 250000))⟩,
    ⟨236, true, ((mkRat (78599) 500000))⟩,
    ⟨68, true, ((mkRat (66233) 500000))⟩,
    ⟨16, true, ((mkRat (20693) 200000))⟩,
    ⟨167, true, ((mkRat (104947) 500000))⟩,
    ⟨346, true, ((mkRat (94343) 500000))⟩,
    ⟨39, true, ((mkRat (475121) 1000000))⟩,
    ⟨123, true, ((mkRat (171599) 500000))⟩,
    ⟨478, false, ((mkRat (112151) 200000))⟩,
    ⟨469, true, ((mkRat (123711) 1000000))⟩,
    ⟨689, true, ((mkRat (64093) 500000))⟩,
    ⟨146, false, ((mkRat (276321) 1000000))⟩,
    ⟨367, true, ((mkRat (85759) 200000))⟩,
    ⟨39, false, ((mkRat (164041) 200000))⟩,
    ⟨379, false, ((mkRat (265309) 500000))⟩,
    ⟨49, false, ((mkRat (63043) 100000))⟩,
    ⟨38, true, ((mkRat (248293) 1000000))⟩,
    ⟨29, true, ((mkRat (1281) 5000))⟩,
    ⟨128, true, ((mkRat (12793) 31250))⟩,
    ⟨138, true, ((mkRat (168077) 1000000))⟩,
    ⟨168, true, ((mkRat (23521) 200000))⟩,
    ⟨129, true, ((mkRat (9281) 25000))⟩,
    ⟨139, true, ((mkRat (268111) 1000000))⟩,
    ⟨169, true, ((mkRat (23361) 200000))⟩,
    ⟨49, true, ((mkRat (309711) 1000000))⟩,
    ⟨36, true, ((mkRat (104981) 500000))⟩,
    ⟨348, true, ((mkRat (77629) 500000))⟩,
    ⟨234, true, ((mkRat (145229) 500000))⟩,
    ⟨349, true, ((mkRat (39639) 250000))⟩,
    ⟨134, true, ((mkRat (122773) 500000))⟩,
    ⟨236, true, ((mkRat (39521) 250000))⟩,
    ⟨68, true, ((mkRat (8307) 62500))⟩,
    ⟨16, true, ((mkRat (103569) 1000000))⟩,
    ⟨167, true, ((mkRat (209967) 1000000))⟩,
    ⟨346, true, ((mkRat (23631) 125000))⟩,
    ⟨39, true, ((mkRat (476299) 1000000))⟩,
    ⟨123, true, ((mkRat (86021) 250000))⟩,
    ⟨478, false, ((mkRat (139789) 250000))⟩,
    ⟨469, true, ((mkRat (15501) 125000))⟩,
    ⟨689, true, ((mkRat (64127) 500000))⟩,
    ⟨146, false, ((mkRat (69051) 250000))⟩,
    ⟨367, true, ((mkRat (107273) 250000))⟩,
    ⟨39, false, ((mkRat (410099) 500000))⟩,
    ⟨379, false, ((mkRat (264739) 500000))⟩,
    ⟨49, false, ((mkRat (630157) 1000000))⟩,
    ⟨38, true, ((mkRat (12487) 50000))⟩,
    ⟨29, true, ((mkRat (256483) 1000000))⟩,
    ⟨128, true, ((mkRat (205157) 500000))⟩,
    ⟨138, true, ((mkRat (168989) 1000000))⟩,
    ⟨168, true, ((mkRat (4709) 40000))⟩,
    ⟨129, true, ((mkRat (371673) 1000000))⟩,
    ⟨139, true, ((mkRat (269043) 1000000))⟩,
    ⟨169, true, ((mkRat (116907) 1000000))⟩,
    ⟨49, true, ((mkRat (38751) 125000))⟩,
    ⟨36, true, ((mkRat (105113) 500000))⟩,
    ⟨348, true, ((mkRat (155789) 1000000))⟩,
    ⟨234, true, ((mkRat (58233) 200000))⟩,
    ⟨349, true, ((mkRat (158801) 1000000))⟩,
    ⟨134, true, ((mkRat (245619) 1000000))⟩,
    ⟨236, true, ((mkRat (15843) 100000))⟩,
    ⟨68, true, ((mkRat (26613) 200000))⟩,
    ⟨16, true, ((mkRat (51803) 500000))⟩,
    ⟨167, true, ((mkRat (209993) 1000000))⟩,
    ⟨346, true, ((mkRat (47291) 250000))⟩,
    ⟨39, true, ((mkRat (476817) 1000000))⟩,
    ⟨123, true, ((mkRat (34443) 100000))⟩,
    ⟨478, false, ((mkRat (4469) 8000))⟩,
    ⟨469, true, ((mkRat (62041) 500000))⟩,
    ⟨689, true, ((mkRat (32069) 250000))⟩,
    ⟨146, false, ((mkRat (276151) 1000000))⟩,
    ⟨367, true, ((mkRat (42921) 100000))⟩,
    ⟨39, false, ((mkRat (205049) 250000))⟩,
    ⟨379, false, ((mkRat (264543) 500000))⟩,
    ⟨49, false, ((mkRat (157519) 250000))⟩,
    ⟨38, true, ((mkRat (250221) 1000000))⟩,
    ⟨29, true, ((mkRat (256567) 1000000))⟩,
    ⟨128, true, ((mkRat (51333) 125000))⟩,
    ⟨138, true, ((mkRat (84639) 500000))⟩,
    ⟨168, true, ((mkRat (58883) 500000))⟩,
    ⟨129, true, ((mkRat (23239) 62500))⟩,
    ⟨139, true, ((mkRat (269343) 1000000))⟩,
    ⟨169, true, ((mkRat (116941) 1000000))⟩,
    ⟨49, true, ((mkRat (155041) 500000))⟩,
    ⟨36, true, ((mkRat (21033) 100000))⟩,
    ⟨348, true, ((mkRat (155957) 1000000))⟩,
    ⟨234, true, ((mkRat (3643) 12500))⟩,
    ⟨349, true, ((mkRat (1271) 8000))⟩,
    ⟨134, true, ((mkRat (245647) 1000000))⟩,
    ⟨236, true, ((mkRat (158569) 1000000))⟩,
    ⟨68, true, ((mkRat (133121) 1000000))⟩,
    ⟨16, true, ((mkRat (51811) 500000))⟩,
    ⟨167, true, ((mkRat (52501) 250000))⟩,
    ⟨346, true, ((mkRat (18921) 100000))⟩,
    ⟨39, true, ((mkRat (119243) 250000))⟩,
    ⟨123, true, ((mkRat (344569) 1000000))⟩,
    ⟨478, false, ((mkRat (558457) 1000000))⟩,
    ⟨469, true, ((mkRat (15513) 125000))⟩,
    ⟨689, true, ((mkRat (32071) 250000))⟩,
    ⟨146, false, ((mkRat (55227) 200000))⟩,
    ⟨367, true, ((mkRat (85849) 200000))⟩,
    ⟨39, false, ((mkRat (164039) 200000))⟩,
    ⟨379, false, ((mkRat (528949) 1000000))⟩,
    ⟨49, false, ((mkRat (12601) 20000))⟩,
    ⟨38, true, ((mkRat (250373) 1000000))⟩,
    ⟨29, true, ((mkRat (16037) 62500))⟩,
    ⟨128, true, ((mkRat (205399) 500000))⟩,
    ⟨138, true, ((mkRat (271) 1600))⟩,
    ⟨168, true, ((mkRat (5889) 50000))⟩,
    ⟨129, true, ((mkRat (92969) 250000))⟩,
    ⟨139, true, ((mkRat (134721) 500000))⟩,
    ⟨169, true, ((mkRat (116953) 1000000))⟩,
    ⟨49, true, ((mkRat (38763) 125000))⟩,
    ⟨36, true, ((mkRat (210361) 1000000))⟩,
    ⟨348, true, ((mkRat (156009) 1000000))⟩,
    ⟨234, true, ((mkRat (5831) 20000))⟩,
    ⟨138, true, ((mkRat (10587) 62500))⟩,
    ⟨349, true, ((mkRat (79449) 500000))⟩,
    ⟨134, true, ((mkRat (245659) 1000000))⟩,
    ⟨236, true, ((mkRat (19827) 125000))⟩,
    ⟨68, true, ((mkRat (66571) 500000))⟩,
    ⟨16, true, ((mkRat (103627) 1000000))⟩,
    ⟨167, true, ((mkRat (26251) 125000))⟩,
    ⟨346, true, ((mkRat (7569) 40000))⟩,
    ⟨189, true, ((mkRat (3717) 31250))⟩,
    ⟨39, true, ((mkRat (477021) 1000000))⟩,
    ⟨123, true, ((mkRat (43077) 125000))⟩,
    ⟨178, true, ((mkRat (19059) 62500))⟩,
    ⟨478, false, ((mkRat (111681) 200000))⟩,
    ⟨469, true, ((mkRat (124111) 1000000))⟩,
    ⟨689, true, ((mkRat (128287) 1000000))⟩,
    ⟨146, false, ((mkRat (27613) 100000))⟩,
    ⟨367, true, ((mkRat (53657) 125000))⟩,
    ⟨39, false, ((mkRat (410097) 500000))⟩,
    ⟨379, false, ((mkRat (264451) 500000))⟩,
    ⟨348, false, ((mkRat (424411) 1000000))⟩,
    ⟨49, false, ((mkRat (630041) 1000000))⟩,
    ⟨38, true, ((mkRat (12521) 50000))⟩,
    ⟨29, true, ((mkRat (1283) 5000))⟩,
    ⟨128, true, ((mkRat (410843) 1000000))⟩,
    ⟨138, true, ((mkRat (169407) 1000000))⟩,
    ⟨168, true, ((mkRat (58893) 500000))⟩,
    ⟨129, true, ((mkRat (371893) 1000000))⟩,
    ⟨139, true, ((mkRat (10779) 40000))⟩,
    ⟨169, true, ((mkRat (116957) 1000000))⟩,
    ⟨49, true, ((mkRat (310111) 1000000))⟩,
    ⟨36, true, ((mkRat (52593) 250000))⟩,
    ⟨348, true, ((mkRat (6241) 40000))⟩,
    ⟨234, true, ((mkRat (291587) 1000000))⟩,
    ⟨349, true, ((mkRat (31781) 200000))⟩,
    ⟨134, true, ((mkRat (245663) 1000000))⟩,
    ⟨236, true, ((mkRat (158631) 1000000))⟩,
    ⟨68, true, ((mkRat (2663) 20000))⟩,
    ⟨16, true, ((mkRat (103629) 1000000))⟩,
    ⟨167, true, ((mkRat (210009) 1000000))⟩,
    ⟨346, true, ((mkRat (189229) 1000000))⟩,
    ⟨39, true, ((mkRat (477037) 1000000))⟩,
    ⟨123, true, ((mkRat (344631) 1000000))⟩,
    ⟨478, false, ((mkRat (558389) 1000000))⟩,
    ⟨469, true, ((mkRat (124113) 1000000))⟩,
    ⟨689, true, ((mkRat (4009) 31250))⟩,
    ⟨379, false, ((mkRat (528887) 1000000))⟩,
    ⟨49, false, ((mkRat (315019) 500000))⟩,
    ⟨38, true, ((mkRat (125217) 500000))⟩,
    ⟨29, true, ((mkRat (128301) 500000))⟩,
    ⟨128, true, ((mkRat (205429) 500000))⟩,
    ⟨138, true, ((mkRat (84709) 500000))⟩,
    ⟨168, true, ((mkRat (117787) 1000000))⟩,
    ⟨139, true, ((mkRat (134743) 500000))⟩,
    ⟨49, true, ((mkRat (310113) 1000000))⟩,
    ⟨348, true, ((mkRat (15603) 100000))⟩,
    ⟨234, true, ((mkRat (291599) 1000000))⟩,
    ⟨349, true, ((mkRat (158907) 1000000))⟩,
    ⟨134, true, ((mkRat (7677) 31250))⟩,
    ⟨236, true, ((mkRat (39659) 250000))⟩,
    ⟨68, true, ((mkRat (4161) 31250))⟩,
    ⟨39, true, ((mkRat (238521) 500000))⟩,
    ⟨123, true, ((mkRat (86159) 250000))⟩,
    ⟨469, true, ((mkRat (62057) 500000))⟩,
    ⟨49, false, ((mkRat (630037) 1000000))⟩,
    ⟨349, false, ((mkRat (396871) 1000000))⟩,
    ⟨38, true, ((mkRat (250439) 1000000))⟩,
    ⟨29, true, ((mkRat (256603) 1000000))⟩,
    ⟨49, true, ((mkRat (155057) 500000))⟩,
    ⟨348, true, ((mkRat (2438) 15625))⟩,
    ⟨234, true, ((mkRat (291603) 1000000))⟩,
    ⟨349, true, ((mkRat (39727) 250000))⟩,
    ⟨236, true, ((mkRat (79319) 500000))⟩,
    ⟨24, false, ((mkRat (45341) 50000))⟩,
    ⟨123, true, ((mkRat (172319) 500000))⟩,
    ⟨367, true, ((mkRat (214631) 500000))⟩,
    ⟨38, true, ((mkRat (250441) 1000000))⟩]
theorem mmpm_node_rmmmmpmmpStage0Records_eq : mmpm_node_rmmmmpmmpStage0Records = mmpm_node_rmmmmpmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmpmmpStage0Area0_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area1_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area2_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area3_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area4_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area5_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area6_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area7_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area8_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area9_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area10_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area11_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area12_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area13_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area14_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area15_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area16_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area17_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area18_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area19_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area20_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area21_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area22_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area23_checked :
    mmpm_node_rmmmmpmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records (276,4) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Area_checked :
    mmpm_node_rmmmmpmmpStage0.area.check .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmpmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 4)] mmpm_node_rmmmmpmmpStage0Records_eq (by decide +kernel) mmpm_node_rmmmmpmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmpStage0Area0_checked, mmpm_node_rmmmmpmmpStage0Area1_checked, mmpm_node_rmmmmpmmpStage0Area2_checked, mmpm_node_rmmmmpmmpStage0Area3_checked, mmpm_node_rmmmmpmmpStage0Area4_checked, mmpm_node_rmmmmpmmpStage0Area5_checked, mmpm_node_rmmmmpmmpStage0Area6_checked, mmpm_node_rmmmmpmmpStage0Area7_checked, mmpm_node_rmmmmpmmpStage0Area8_checked, mmpm_node_rmmmmpmmpStage0Area9_checked, mmpm_node_rmmmmpmmpStage0Area10_checked, mmpm_node_rmmmmpmmpStage0Area11_checked, mmpm_node_rmmmmpmmpStage0Area12_checked, mmpm_node_rmmmmpmmpStage0Area13_checked, mmpm_node_rmmmmpmmpStage0Area14_checked, mmpm_node_rmmmmpmmpStage0Area15_checked, mmpm_node_rmmmmpmmpStage0Area16_checked, mmpm_node_rmmmmpmmpStage0Area17_checked, mmpm_node_rmmmmpmmpStage0Area18_checked, mmpm_node_rmmmmpmmpStage0Area19_checked, mmpm_node_rmmmmpmmpStage0Area20_checked, mmpm_node_rmmmmpmmpStage0Area21_checked, mmpm_node_rmmmmpmmpStage0Area22_checked, mmpm_node_rmmmmpmmpStage0Area23_checked]

theorem mmpm_node_rmmmmpmmpStage0Factors0_checked :
    (listSlice mmpm_node_rmmmmpmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Factors1_checked :
    (listSlice mmpm_node_rmmmmpmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Factors2_checked :
    (listSlice mmpm_node_rmmmmpmmpStage0.coordinate.factors (16,7)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Factors_checked : mmpm_node_rmmmmpmmpStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmpStage0Factors0_checked, mmpm_node_rmmmmpmmpStage0Factors1_checked, mmpm_node_rmmmmpmmpStage0Factors2_checked]

def mmpm_node_rmmmmpmmpStage0CutData1 : List Cut := (mmpm_node_rmmmmpmmpStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rmmmmpmmpStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (830247) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpmmpStage0Cut1_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0CutData1 = some mmpm_node_rmmmmpmmpStage0CutBox1 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage0CutData2 : List Cut := (mmpm_node_rmmmmpmmpStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rmmmmpmmpStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (457397) 500000)), ((mkRat (6383) 15625), (mkRat (830247) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (522279) 1000000)), ((mkRat (232781) 1000000), (mkRat (720183) 1000000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (189289) 500000), (mkRat (680931) 1000000)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpmmpStage0Cut2_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage0CutBox1 mmpm_node_rmmmmpmmpStage0CutData2 = some mmpm_node_rmmmmpmmpStage0CutBox2 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage0CutData3 : List Cut := (mmpm_node_rmmmmpmmpStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rmmmmpmmpStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (457397) 500000)), ((mkRat (6383) 15625), (mkRat (830247) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (522279) 1000000)), ((mkRat (46891) 200000), (mkRat (720183) 1000000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (189289) 500000), (mkRat (680931) 1000000)), ((mkRat (390357) 1000000), (mkRat (21547) 31250)), ((mkRat (588781) 1000000), (mkRat (27517) 31250))]
theorem mmpm_node_rmmmmpmmpStage0Cut3_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage0CutBox2 mmpm_node_rmmmmpmmpStage0CutData3 = some mmpm_node_rmmmmpmmpStage0CutBox3 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage0CutData4 : List Cut := (mmpm_node_rmmmmpmmpStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rmmmmpmmpStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (457397) 500000)), ((mkRat (6383) 15625), (mkRat (830247) 1000000)), ((mkRat (56007) 500000), (mkRat (45531) 200000)), ((mkRat (50831) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (522279) 1000000)), ((mkRat (46891) 200000), (mkRat (720183) 1000000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (319053) 500000), (mkRat (448253) 500000)), ((mkRat (189289) 500000), (mkRat (680931) 1000000)), ((mkRat (390357) 1000000), (mkRat (21547) 31250)), ((mkRat (120507) 200000), (mkRat (27517) 31250))]
theorem mmpm_node_rmmmmpmmpStage0Cut4_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage0CutBox3 mmpm_node_rmmmmpmmpStage0CutData4 = some mmpm_node_rmmmmpmmpStage0CutBox4 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage0CutData5 : List Cut := (mmpm_node_rmmmmpmmpStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rmmmmpmmpStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (228681) 250000)), ((mkRat (6383) 15625), (mkRat (414877) 500000)), ((mkRat (56007) 500000), (mkRat (227463) 1000000)), ((mkRat (50831) 500000), (mkRat (218457) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (522279) 1000000)), ((mkRat (46891) 200000), (mkRat (720183) 1000000)), ((mkRat (176641) 200000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (319053) 500000), (mkRat (448253) 500000)), ((mkRat (189289) 500000), (mkRat (680931) 1000000)), ((mkRat (390357) 1000000), (mkRat (21547) 31250)), ((mkRat (120507) 200000), (mkRat (27517) 31250))]
theorem mmpm_node_rmmmmpmmpStage0Cut5_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage0CutBox4 mmpm_node_rmmmmpmmpStage0CutData5 = some mmpm_node_rmmmmpmmpStage0CutBox5 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage0CutData6 : List Cut := (mmpm_node_rmmmmpmmpStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rmmmmpmmpStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (36531) 40000)), ((mkRat (6383) 15625), (mkRat (414877) 500000)), ((mkRat (56007) 500000), (mkRat (227463) 1000000)), ((mkRat (50831) 500000), (mkRat (218457) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (51659) 100000)), ((mkRat (46891) 200000), (mkRat (360057) 500000)), ((mkRat (176641) 200000), 1), ((mkRat (884551) 1000000), 1), ((mkRat (319053) 500000), (mkRat (895269) 1000000)), ((mkRat (189289) 500000), (mkRat (680931) 1000000)), ((mkRat (390357) 1000000), (mkRat (21547) 31250)), ((mkRat (120507) 200000), (mkRat (27517) 31250))]
theorem mmpm_node_rmmmmpmmpStage0Cut6_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage0CutBox5 mmpm_node_rmmmmpmmpStage0CutData6 = some mmpm_node_rmmmmpmmpStage0CutBox6 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage0CutData7 : List Cut := (mmpm_node_rmmmmpmmpStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rmmmmpmmpStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (36531) 40000)), ((mkRat (6383) 15625), (mkRat (414877) 500000)), ((mkRat (56007) 500000), (mkRat (227463) 1000000)), ((mkRat (50831) 500000), (mkRat (218457) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (51659) 100000)), ((mkRat (238209) 1000000), (mkRat (360057) 500000)), ((mkRat (176641) 200000), 1), ((mkRat (884551) 1000000), 1), ((mkRat (319053) 500000), (mkRat (895269) 1000000)), ((mkRat (389227) 1000000), (mkRat (680851) 1000000)), ((mkRat (401463) 1000000), (mkRat (342903) 500000)), ((mkRat (120507) 200000), (mkRat (27517) 31250))]
theorem mmpm_node_rmmmmpmmpStage0Cut7_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage0CutBox6 mmpm_node_rmmmmpmmpStage0CutData7 = some mmpm_node_rmmmmpmmpStage0CutBox7 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage0CutData8 : List Cut := (mmpm_node_rmmmmpmmpStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rmmmmpmmpStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (36531) 40000)), ((mkRat (408857) 1000000), (mkRat (414877) 500000)), ((mkRat (56007) 500000), (mkRat (227463) 1000000)), ((mkRat (50831) 500000), (mkRat (218457) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (3663) 31250), (mkRat (51659) 100000)), ((mkRat (238209) 1000000), (mkRat (360057) 500000)), ((mkRat (176641) 200000), 1), ((mkRat (884551) 1000000), 1), ((mkRat (642121) 1000000), (mkRat (895269) 1000000)), ((mkRat (389227) 1000000), (mkRat (680851) 1000000)), ((mkRat (401463) 1000000), (mkRat (342903) 500000)), ((mkRat (611787) 1000000), (mkRat (109969) 125000))]
theorem mmpm_node_rmmmmpmmpStage0Cut8_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage0CutBox7 mmpm_node_rmmmmpmmpStage0CutData8 = some mmpm_node_rmmmmpmmpStage0CutBox8 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage0CutData9 : List Cut := (mmpm_node_rmmmmpmmpStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rmmmmpmmpStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (900861) 1000000)), ((mkRat (416309) 1000000), (mkRat (165829) 200000)), ((mkRat (112081) 1000000), (mkRat (227463) 1000000)), ((mkRat (101831) 1000000), (mkRat (218457) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (3663) 31250), (mkRat (51659) 100000)), ((mkRat (238209) 1000000), (mkRat (360057) 500000)), ((mkRat (176641) 200000), 1), ((mkRat (884551) 1000000), 1), ((mkRat (642121) 1000000), (mkRat (895269) 1000000)), ((mkRat (389227) 1000000), (mkRat (680851) 1000000)), ((mkRat (401463) 1000000), (mkRat (342903) 500000)), ((mkRat (611787) 1000000), (mkRat (109969) 125000))]
theorem mmpm_node_rmmmmpmmpStage0Cut9_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage0CutBox8 mmpm_node_rmmmmpmmpStage0CutData9 = some mmpm_node_rmmmmpmmpStage0CutBox9 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage0CutData10 : List Cut := (mmpm_node_rmmmmpmmpStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rmmmmpmmpStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (900861) 1000000)), ((mkRat (416309) 1000000), (mkRat (165829) 200000)), ((mkRat (112081) 1000000), (mkRat (227317) 1000000)), ((mkRat (101831) 1000000), (mkRat (109199) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (3663) 31250), (mkRat (516553) 1000000)), ((mkRat (238209) 1000000), (mkRat (360057) 500000)), ((mkRat (883433) 1000000), 1), ((mkRat (221191) 250000), 1), ((mkRat (642121) 1000000), (mkRat (895269) 1000000)), ((mkRat (389227) 1000000), (mkRat (680851) 1000000)), ((mkRat (401463) 1000000), (mkRat (342903) 500000)), ((mkRat (611787) 1000000), (mkRat (109969) 125000))]
theorem mmpm_node_rmmmmpmmpStage0Cut10_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage0CutBox9 mmpm_node_rmmmmpmmpStage0CutData10 = some mmpm_node_rmmmmpmmpStage0CutBox10 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage0CutData11 : List Cut := (mmpm_node_rmmmmpmmpStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rmmmmpmmpStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (900861) 1000000)), ((mkRat (416309) 1000000), (mkRat (165829) 200000)), ((mkRat (112081) 1000000), (mkRat (227317) 1000000)), ((mkRat (101831) 1000000), (mkRat (109199) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (3663) 31250), (mkRat (516553) 1000000)), ((mkRat (238209) 1000000), (mkRat (720061) 1000000)), ((mkRat (883433) 1000000), 1), ((mkRat (221191) 250000), 1), ((mkRat (642121) 1000000), (mkRat (895269) 1000000)), ((mkRat (389339) 1000000), (mkRat (680791) 1000000)), ((mkRat (402433) 1000000), (mkRat (685783) 1000000)), ((mkRat (611787) 1000000), (mkRat (109969) 125000))]
theorem mmpm_node_rmmmmpmmpStage0Cut11_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage0CutBox10 mmpm_node_rmmmmpmmpStage0CutData11 = some mmpm_node_rmmmmpmmpStage0CutBox11 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage0CutData12 : List Cut := (mmpm_node_rmmmmpmmpStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rmmmmpmmpStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (900861) 1000000)), ((mkRat (416309) 1000000), (mkRat (165829) 200000)), ((mkRat (112081) 1000000), (mkRat (227317) 1000000)), ((mkRat (101831) 1000000), (mkRat (109199) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (117457) 1000000), (mkRat (516553) 1000000)), ((mkRat (240179) 1000000), (mkRat (720061) 1000000)), ((mkRat (883433) 1000000), 1), ((mkRat (221191) 250000), 1), ((mkRat (642287) 1000000), (mkRat (895269) 1000000)), ((mkRat (389339) 1000000), (mkRat (680791) 1000000)), ((mkRat (402433) 1000000), (mkRat (685783) 1000000)), ((mkRat (305953) 500000), (mkRat (875849) 1000000))]
theorem mmpm_node_rmmmmpmmpStage0Cut12_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage0CutBox11 mmpm_node_rmmmmpmmpStage0CutData12 = some mmpm_node_rmmmmpmmpStage0CutBox12 := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage0Cuts_checked :
    fastRefineBox (mmpm_node_rmmmmpmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0.coordinate.updates = some mmpm_node_rmmmmpmmpStage0.coordinate.final := by
  let chunks := mmpm_node_rmmmmpmmpStage0CutData1 ++ (mmpm_node_rmmmmpmmpStage0CutData2 ++ (mmpm_node_rmmmmpmmpStage0CutData3 ++ (mmpm_node_rmmmmpmmpStage0CutData4 ++ (mmpm_node_rmmmmpmmpStage0CutData5 ++ (mmpm_node_rmmmmpmmpStage0CutData6 ++ (mmpm_node_rmmmmpmmpStage0CutData7 ++ (mmpm_node_rmmmmpmmpStage0CutData8 ++ (mmpm_node_rmmmmpmmpStage0CutData9 ++ (mmpm_node_rmmmmpmmpStage0CutData10 ++ (mmpm_node_rmmmmpmmpStage0CutData11 ++ (mmpm_node_rmmmmpmmpStage0CutData12)))))))))))
  have hUpdates : chunks = mmpm_node_rmmmmpmmpStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmmmpmmpStage0CutBox12 = mmpm_node_rmmmmpmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmmmpmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage0Input updates = some mmpm_node_rmmmmpmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmmmpmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmmmpmmpStage0Cut1_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage0Cut2_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage0Cut3_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage0Cut4_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage0Cut5_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage0Cut6_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage0Cut7_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage0Cut8_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage0Cut9_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage0Cut10_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage0Cut11_checked (mmpm_node_rmmmmpmmpStage0Cut12_checked)))))))))))))

theorem mmpm_node_rmmmmpmmpStage0Coordinate_checked :
    mmpm_node_rmmmmpmmpStage0.coordinate.check .mmpm mmpm_node_rmmmmpmmpStage0Input mmpm_node_rmmmmpmmpStage0Facts4 mmpm_node_rmmmmpmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmmmpmmpStage0Factors_checked mmpm_node_rmmmmpmmpStage0Cuts_checked

theorem mmpm_node_rmmmmpmmpStage0_checked : mmpm_node_rmmmmpmmpStage0.check .mmpm mmpm_node_rmmmmpmmpStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmmmpmmpStage0Signs_checked mmpm_node_rmmmmpmmpStage0Area_checked (mmpm_node_rmmmmpmmpStage0Records_eq ▸ mmpm_node_rmmmmpmmpStage0Coordinate_checked)

def mmpm_node_rmmmmpmmpStage1Input : Box := [((mkRat (347) 500), (mkRat (900861) 1000000)), ((mkRat (416309) 1000000), (mkRat (165829) 200000)), ((mkRat (112081) 1000000), (mkRat (227317) 1000000)), ((mkRat (101831) 1000000), (mkRat (109199) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (117457) 1000000), (mkRat (516553) 1000000)), ((mkRat (240179) 1000000), (mkRat (720061) 1000000)), ((mkRat (883433) 1000000), 1), ((mkRat (221191) 250000), 1), ((mkRat (642287) 1000000), (mkRat (895269) 1000000)), ((mkRat (389339) 1000000), (mkRat (680791) 1000000)), ((mkRat (402433) 1000000), (mkRat (685783) 1000000)), ((mkRat (305953) 500000), (mkRat (875849) 1000000))]

def mmpm_node_rmmmmpmmpStage1Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmmmpmmpStage1SignData1 : List SignStep := (mmpm_node_rmmmmpmmpStage1.signs.drop 0).take 8
def mmpm_node_rmmmmpmmpStage1Facts1 : List SFact := mmpm_node_rmmmmpmmpStage1SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpStage1Facts0
theorem mmpm_node_rmmmmpmmpStage1Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts0 mmpm_node_rmmmmpmmpStage1SignData1 = some mmpm_node_rmmmmpmmpStage1Facts1 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1SignData2 : List SignStep := (mmpm_node_rmmmmpmmpStage1.signs.drop 8).take 8
def mmpm_node_rmmmmpmmpStage1Facts2 : List SFact := mmpm_node_rmmmmpmmpStage1SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpStage1Facts1
theorem mmpm_node_rmmmmpmmpStage1Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts1 mmpm_node_rmmmmpmmpStage1SignData2 = some mmpm_node_rmmmmpmmpStage1Facts2 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1SignData3 : List SignStep := (mmpm_node_rmmmmpmmpStage1.signs.drop 16).take 8
def mmpm_node_rmmmmpmmpStage1Facts3 : List SFact := mmpm_node_rmmmmpmmpStage1SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpStage1Facts2
theorem mmpm_node_rmmmmpmmpStage1Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts2 mmpm_node_rmmmmpmmpStage1SignData3 = some mmpm_node_rmmmmpmmpStage1Facts3 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1SignData4 : List SignStep := (mmpm_node_rmmmmpmmpStage1.signs.drop 24).take 5
def mmpm_node_rmmmmpmmpStage1Facts4 : List SFact := mmpm_node_rmmmmpmmpStage1SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmmpStage1Facts3
theorem mmpm_node_rmmmmpmmpStage1Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts3 mmpm_node_rmmmmpmmpStage1SignData4 = some mmpm_node_rmmmmpmmpStage1Facts4 := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Signs_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts0 mmpm_node_rmmmmpmmpStage1.signs = some mmpm_node_rmmmmpmmpStage1Facts4 := by
  let chunks := mmpm_node_rmmmmpmmpStage1SignData1 ++ (mmpm_node_rmmmmpmmpStage1SignData2 ++ (mmpm_node_rmmmmpmmpStage1SignData3 ++ (mmpm_node_rmmmmpmmpStage1SignData4)))
  have hSteps : chunks = mmpm_node_rmmmmpmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts0 steps = some mmpm_node_rmmmmpmmpStage1Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmpmmpStage1Signs1_checked (replaySigns_compose mmpm_node_rmmmmpmmpStage1Signs2_checked (replaySigns_compose mmpm_node_rmmmmpmmpStage1Signs3_checked (mmpm_node_rmmmmpmmpStage1Signs4_checked))))

theorem mmpm_node_rmmmmpmmpStage1Seeds0_checked :
    (listSlice mmpm_node_rmmmmpmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Seeds1_checked :
    (listSlice mmpm_node_rmmmmpmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Seeds2_checked :
    (listSlice mmpm_node_rmmmmpmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Seeds3_checked :
    (listSlice mmpm_node_rmmmmpmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Seeds4_checked :
    (listSlice mmpm_node_rmmmmpmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Seeds5_checked :
    (listSlice mmpm_node_rmmmmpmmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Seeds6_checked :
    (listSlice mmpm_node_rmmmmpmmpStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Seeds7_checked :
    (listSlice mmpm_node_rmmmmpmmpStage1.area.seeds (56,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Seeds_checked : mmpm_node_rmmmmpmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmpStage1Seeds0_checked, mmpm_node_rmmmmpmmpStage1Seeds1_checked, mmpm_node_rmmmmpmmpStage1Seeds2_checked, mmpm_node_rmmmmpmmpStage1Seeds3_checked, mmpm_node_rmmmmpmmpStage1Seeds4_checked, mmpm_node_rmmmmpmmpStage1Seeds5_checked, mmpm_node_rmmmmpmmpStage1Seeds6_checked, mmpm_node_rmmmmpmmpStage1Seeds7_checked]

def mmpm_node_rmmmmpmmpStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (144459223) 500000000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (416309) 1000000))⟩,
    ⟨29, true, ((mkRat (127370987477) 500000000000))⟩,
    ⟨34, true, ((mkRat (475177210917) 500000000000))⟩,
    ⟨37, true, ((mkRat (657447) 1000000))⟩,
    ⟨39, true, ((mkRat (456015865789) 1000000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (22465621437) 200000000000))⟩,
    ⟨239, true, ((mkRat (7538459747) 62500000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (148663739677) 250000000000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (900861) 1000000))⟩,
    ⟨14, false, ((mkRat (98373120339) 500000000000))⟩,
    ⟨17, false, ((mkRat (900861) 1000000))⟩,
    ⟨19, false, ((mkRat (617795159163) 1000000000000))⟩,
    ⟨23, false, ((mkRat (37695750793) 200000000000))⟩,
    ⟨34, false, ((mkRat (988586679689) 1000000000000))⟩,
    ⟨37, false, ((mkRat (900983945927) 1000000000000))⟩,
    ⟨47, false, ((mkRat (227475899279) 250000000000))⟩,
    ⟨48, false, ((mkRat (855622220291) 1000000000000))⟩,
    ⟨49, false, ((mkRat (311736000057) 500000000000))⟩,
    ⟨123, false, ((mkRat (77557321363) 125000000000))⟩,
    ⟨124, false, ((mkRat (202643291) 500000000))⟩,
    ⟨127, false, ((mkRat (196612321231) 200000000000))⟩,
    ⟨129, false, ((mkRat (125342518221) 200000000000))⟩,
    ⟨137, false, ((mkRat (887919) 1000000))⟩,
    ⟨149, false, ((mkRat (56944690853) 250000000000))⟩,
    ⟨237, false, ((mkRat (132833818739) 250000000000))⟩,
    ⟨247, false, ((mkRat (898169) 1000000))⟩,
    ⟨347, false, ((mkRat (797501320311) 1000000000000))⟩,
    ⟨379, false, ((mkRat (530591093073) 1000000000000))⟩,
    ⟨478, false, ((mkRat (548476779709) 1000000000000))⟩,
    ⟨146, false, ((mkRat (219287) 1000000))⟩,
    ⟨16, true, ((mkRat (2302) 15625))⟩,
    ⟨134, true, ((mkRat (55839) 250000))⟩,
    ⟨139, true, ((mkRat (42079) 250000))⟩,
    ⟨234, true, ((mkRat (246323) 1000000))⟩,
    ⟨138, true, ((mkRat (151143) 1000000))⟩,
    ⟨348, true, ((mkRat (68971) 500000))⟩,
    ⟨349, true, ((mkRat (37069) 250000))⟩,
    ⟨134, true, ((mkRat (241083) 1000000))⟩,
    ⟨479, true, ((mkRat (101911) 1000000))⟩,
    ⟨36, true, ((mkRat (55069) 200000))⟩,
    ⟨236, true, ((mkRat (148993) 1000000))⟩,
    ⟨167, true, ((mkRat (230561) 1000000))⟩,
    ⟨139, true, ((mkRat (8549) 40000))⟩,
    ⟨189, true, ((mkRat (119889) 1000000))⟩,
    ⟨47, true, ((mkRat (74337) 100000))⟩,
    ⟨37, true, ((mkRat (14689) 20000))⟩,
    ⟨123, true, ((mkRat (334993) 1000000))⟩,
    ⟨178, true, ((mkRat (305889) 1000000))⟩,
    ⟨478, true, ((mkRat (287911) 1000000))⟩,
    ⟨467, true, ((mkRat (258429) 1000000))⟩,
    ⟨469, true, ((mkRat (121241) 1000000))⟩,
    ⟨67, true, ((mkRat (126649) 1000000))⟩,
    ⟨146, false, ((mkRat (23471) 125000))⟩,
    ⟨367, true, ((mkRat (42947) 100000))⟩,
    ⟨18, false, ((mkRat (403253) 500000))⟩,
    ⟨19, false, ((mkRat (123559) 200000))⟩,
    ⟨39, false, ((mkRat (806577) 1000000))⟩,
    ⟨129, true, ((mkRat (181657) 500000))⟩,
    ⟨169, true, ((mkRat (7411) 62500))⟩,
    ⟨128, true, ((mkRat (201441) 500000))⟩,
    ⟨168, true, ((mkRat (60797) 500000))⟩,
    ⟨348, true, ((mkRat (14763) 100000))⟩,
    ⟨129, true, ((mkRat (74477) 200000))⟩,
    ⟨169, true, ((mkRat (121637) 1000000))⟩,
    ⟨279, true, ((mkRat (31823) 200000))⟩,
    ⟨49, true, ((mkRat (307241) 1000000))⟩,
    ⟨27, true, ((mkRat (379219) 1000000))⟩,
    ⟨38, true, ((mkRat (246783) 1000000))⟩,
    ⟨348, true, ((mkRat (2421) 15625))⟩,
    ⟨234, true, ((mkRat (29233) 100000))⟩,
    ⟨349, true, ((mkRat (79467) 500000))⟩,
    ⟨134, true, ((mkRat (245847) 1000000))⟩,
    ⟨36, true, ((mkRat (290003) 1000000))⟩,
    ⟨236, true, ((mkRat (10129) 62500))⟩,
    ⟨167, true, ((mkRat (4849) 20000))⟩,
    ⟨346, true, ((mkRat (96737) 500000))⟩,
    ⟨89, true, ((mkRat (283159) 1000000))⟩,
    ⟨39, true, ((mkRat (60727) 125000))⟩,
    ⟨123, true, ((mkRat (10877) 31250))⟩,
    ⟨469, true, ((mkRat (1259) 10000))⟩,
    ⟨146, false, ((mkRat (187381) 1000000))⟩,
    ⟨689, true, ((mkRat (26043) 200000))⟩,
    ⟨367, true, ((mkRat (216437) 500000))⟩,
    ⟨379, false, ((mkRat (517841) 1000000))⟩,
    ⟨38, true, ((mkRat (126759) 500000))⟩,
    ⟨29, true, ((mkRat (263147) 1000000))⟩,
    ⟨169, true, ((mkRat (122783) 1000000))⟩,
    ⟨128, true, ((mkRat (414559) 1000000))⟩,
    ⟨168, true, ((mkRat (31297) 250000))⟩,
    ⟨129, true, ((mkRat (74911) 200000))⟩,
    ⟨169, true, ((mkRat (124321) 1000000))⟩,
    ⟨49, true, ((mkRat (3119) 10000))⟩,
    ⟨348, true, ((mkRat (39883) 250000))⟩,
    ⟨234, true, ((mkRat (303149) 1000000))⟩,
    ⟨349, true, ((mkRat (3229) 20000))⟩,
    ⟨134, true, ((mkRat (246967) 1000000))⟩,
    ⟨36, true, ((mkRat (290183) 1000000))⟩,
    ⟨236, true, ((mkRat (165141) 1000000))⟩,
    ⟨68, true, ((mkRat (81783) 500000))⟩,
    ⟨346, true, ((mkRat (194731) 1000000))⟩,
    ⟨39, true, ((mkRat (122083) 250000))⟩,
    ⟨123, true, ((mkRat (351141) 1000000))⟩,
    ⟨478, false, ((mkRat (54497) 100000))⟩,
    ⟨469, true, ((mkRat (63489) 500000))⟩,
    ⟨146, false, ((mkRat (93623) 500000))⟩,
    ⟨689, true, ((mkRat (130457) 1000000))⟩,
    ⟨367, true, ((mkRat (433661) 1000000))⟩,
    ⟨379, false, ((mkRat (515881) 1000000))⟩,
    ⟨38, true, ((mkRat (16109) 62500))⟩,
    ⟨29, true, ((mkRat (5281) 20000))⟩,
    ⟨128, true, ((mkRat (41717) 100000))⟩,
    ⟨168, true, ((mkRat (31397) 250000))⟩,
    ⟨129, true, ((mkRat (187829) 500000))⟩,
    ⟨169, true, ((mkRat (124597) 1000000))⟩,
    ⟨49, true, ((mkRat (156489) 500000))⟩,
    ⟨348, true, ((mkRat (161169) 1000000))⟩,
    ⟨234, true, ((mkRat (61139) 200000))⟩,
    ⟨349, true, ((mkRat (649) 4000))⟩,
    ⟨134, true, ((mkRat (247231) 1000000))⟩,
    ⟨36, true, ((mkRat (145123) 500000))⟩,
    ⟨236, true, ((mkRat (166119) 1000000))⟩,
    ⟨68, true, ((mkRat (32813) 200000))⟩,
    ⟨346, true, ((mkRat (195047) 1000000))⟩,
    ⟨39, true, ((mkRat (122283) 250000))⟩,
    ⟨123, true, ((mkRat (352119) 1000000))⟩,
    ⟨478, false, ((mkRat (543333) 1000000))⟩,
    ⟨469, true, ((mkRat (63627) 500000))⟩,
    ⟨146, false, ((mkRat (5851) 31250))⟩,
    ⟨689, true, ((mkRat (65259) 500000))⟩,
    ⟨367, true, ((mkRat (433863) 1000000))⟩,
    ⟨379, false, ((mkRat (102977) 200000))⟩,
    ⟨38, true, ((mkRat (259251) 1000000))⟩,
    ⟨29, true, ((mkRat (264337) 1000000))⟩,
    ⟨128, true, ((mkRat (209061) 500000))⟩,
    ⟨168, true, ((mkRat (125701) 1000000))⟩,
    ⟨129, true, ((mkRat (5877) 15625))⟩,
    ⟨169, true, ((mkRat (62357) 500000))⟩,
    ⟨49, true, ((mkRat (156627) 500000))⟩,
    ⟨348, true, ((mkRat (2527) 15625))⟩,
    ⟨234, true, ((mkRat (306493) 1000000))⟩,
    ⟨349, true, ((mkRat (162507) 1000000))⟩,
    ⟨134, true, ((mkRat (123657) 500000))⟩,
    ⟨36, true, ((mkRat (290253) 1000000))⟩,
    ⟨236, true, ((mkRat (16643) 100000))⟩,
    ⟨68, true, ((mkRat (32847) 200000))⟩,
    ⟨346, true, ((mkRat (195133) 1000000))⟩,
    ⟨39, true, ((mkRat (489389) 1000000))⟩,
    ⟨123, true, ((mkRat (35243) 100000))⟩,
    ⟨478, false, ((mkRat (271387) 500000))⟩,
    ⟨469, true, ((mkRat (3979) 31250))⟩,
    ⟨146, false, ((mkRat (93613) 500000))⟩,
    ⟨689, true, ((mkRat (65267) 500000))⟩,
    ⟨367, true, ((mkRat (433917) 1000000))⟩,
    ⟨379, false, ((mkRat (25723) 50000))⟩,
    ⟨38, true, ((mkRat (129883) 500000))⟩,
    ⟨29, true, ((mkRat (26443) 100000))⟩,
    ⟨128, true, ((mkRat (20923) 50000))⟩,
    ⟨168, true, ((mkRat (125749) 1000000))⟩,
    ⟨129, true, ((mkRat (376291) 1000000))⟩,
    ⟨169, true, ((mkRat (31189) 250000))⟩,
    ⟨49, true, ((mkRat (19583) 62500))⟩,
    ⟨348, true, ((mkRat (80957) 500000))⟩,
    ⟨234, true, ((mkRat (306747) 1000000))⟩,
    ⟨349, true, ((mkRat (162589) 1000000))⟩,
    ⟨134, true, ((mkRat (12367) 50000))⟩,
    ⟨36, true, ((mkRat (58051) 200000))⟩,
    ⟨236, true, ((mkRat (166529) 1000000))⟩,
    ⟨68, true, ((mkRat (41073) 250000))⟩,
    ⟨346, true, ((mkRat (97579) 500000))⟩,
    ⟨39, true, ((mkRat (489471) 1000000))⟩,
    ⟨123, true, ((mkRat (352529) 1000000))⟩,
    ⟨478, false, ((mkRat (135647) 250000))⟩,
    ⟨469, true, ((mkRat (127353) 1000000))⟩,
    ⟨146, false, ((mkRat (23403) 125000))⟩,
    ⟨689, true, ((mkRat (130539) 1000000))⟩,
    ⟨367, true, ((mkRat (86787) 200000))⟩,
    ⟨379, false, ((mkRat (514313) 1000000))⟩,
    ⟨38, true, ((mkRat (259937) 1000000))⟩,
    ⟨29, true, ((mkRat (264459) 1000000))⟩,
    ⟨128, true, ((mkRat (418571) 1000000))⟩,
    ⟨168, true, ((mkRat (62883) 500000))⟩,
    ⟨129, true, ((mkRat (188173) 500000))⟩,
    ⟨169, true, ((mkRat (12477) 100000))⟩,
    ⟨49, true, ((mkRat (313353) 1000000))⟩,
    ⟨138, true, ((mkRat (1787) 10000))⟩,
    ⟨348, true, ((mkRat (6479) 40000))⟩,
    ⟨234, true, ((mkRat (306827) 1000000))⟩,
    ⟨349, true, ((mkRat (20327) 125000))⟩,
    ⟨134, true, ((mkRat (61837) 250000))⟩,
    ⟨36, true, ((mkRat (18141) 62500))⟩,
    ⟨236, true, ((mkRat (166561) 1000000))⟩,
    ⟨68, true, ((mkRat (164311) 1000000))⟩,
    ⟨346, true, ((mkRat (97583) 500000))⟩,
    ⟨39, true, ((mkRat (244749) 500000))⟩,
    ⟨123, true, ((mkRat (352561) 1000000))⟩,
    ⟨478, false, ((mkRat (542527) 1000000))⟩,
    ⟨469, true, ((mkRat (127361) 1000000))⟩,
    ⟨146, false, ((mkRat (187223) 1000000))⟩,
    ⟨689, true, ((mkRat (130541) 1000000))⟩,
    ⟨379, false, ((mkRat (514263) 1000000))⟩,
    ⟨38, true, ((mkRat (259993) 1000000))⟩,
    ⟨29, true, ((mkRat (264469) 1000000))⟩,
    ⟨128, true, ((mkRat (26163) 62500))⟩,
    ⟨168, true, ((mkRat (31443) 250000))⟩,
    ⟨129, true, ((mkRat (376363) 1000000))⟩,
    ⟨139, true, ((mkRat (697) 2500))⟩,
    ⟨169, true, ((mkRat (62387) 500000))⟩,
    ⟨49, true, ((mkRat (313361) 1000000))⟩,
    ⟨138, true, ((mkRat (178759) 1000000))⟩,
    ⟨348, true, ((mkRat (32399) 200000))⟩,
    ⟨234, true, ((mkRat (306853) 1000000))⟩,
    ⟨349, true, ((mkRat (1301) 8000))⟩,
    ⟨134, true, ((mkRat (247351) 1000000))⟩,
    ⟨36, true, ((mkRat (290257) 1000000))⟩,
    ⟨236, true, ((mkRat (166571) 1000000))⟩,
    ⟨68, true, ((mkRat (164317) 1000000))⟩,
    ⟨189, true, ((mkRat (6031) 50000))⟩,
    ⟨39, true, ((mkRat (489507) 1000000))⟩,
    ⟨123, true, ((mkRat (352571) 1000000))⟩,
    ⟨178, true, ((mkRat (15331) 50000))⟩,
    ⟨469, true, ((mkRat (31841) 250000))⟩,
    ⟨379, false, ((mkRat (64281) 125000))⟩,
    ⟨348, false, ((mkRat (103167) 250000))⟩,
    ⟨349, false, ((mkRat (385661) 1000000))⟩,
    ⟨38, true, ((mkRat (65003) 250000))⟩,
    ⟨29, true, ((mkRat (33059) 125000))⟩,
    ⟨128, true, ((mkRat (418619) 1000000))⟩,
    ⟨168, true, ((mkRat (125773) 1000000))⟩,
    ⟨49, true, ((mkRat (78341) 250000))⟩,
    ⟨348, true, ((mkRat (81001) 500000))⟩,
    ⟨349, true, ((mkRat (40657) 250000))⟩,
    ⟨236, true, ((mkRat (83287) 500000))⟩,
    ⟨68, true, ((mkRat (164319) 1000000))⟩,
    ⟨39, true, ((mkRat (48951) 100000))⟩,
    ⟨123, true, ((mkRat (176287) 500000))⟩,
    ⟨469, true, ((mkRat (25473) 200000))⟩,
    ⟨367, true, ((mkRat (54243) 125000))⟩,
    ⟨38, true, ((mkRat (130009) 500000))⟩,
    ⟨29, true, ((mkRat (264473) 1000000))⟩,
    ⟨49, true, ((mkRat (62673) 200000))⟩,
    ⟨348, true, ((mkRat (40501) 250000))⟩,
    ⟨349, true, ((mkRat (162629) 1000000))⟩,
    ⟨236, true, ((mkRat (6663) 40000))⟩,
    ⟨123, true, ((mkRat (14103) 40000))⟩,
    ⟨38, true, ((mkRat (13001) 50000))⟩]
theorem mmpm_node_rmmmmpmmpStage1Records_eq : mmpm_node_rmmmmpmmpStage1Records = mmpm_node_rmmmmpmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmpmmpStage1Area0_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area1_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area2_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area3_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area4_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area5_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area6_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area7_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area8_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area9_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area10_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area11_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area12_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area13_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area14_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area15_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area16_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area17_checked :
    mmpm_node_rmmmmpmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Area_checked :
    mmpm_node_rmmmmpmmpStage1.area.check .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmpmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12)] mmpm_node_rmmmmpmmpStage1Records_eq (by decide +kernel) mmpm_node_rmmmmpmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmpStage1Area0_checked, mmpm_node_rmmmmpmmpStage1Area1_checked, mmpm_node_rmmmmpmmpStage1Area2_checked, mmpm_node_rmmmmpmmpStage1Area3_checked, mmpm_node_rmmmmpmmpStage1Area4_checked, mmpm_node_rmmmmpmmpStage1Area5_checked, mmpm_node_rmmmmpmmpStage1Area6_checked, mmpm_node_rmmmmpmmpStage1Area7_checked, mmpm_node_rmmmmpmmpStage1Area8_checked, mmpm_node_rmmmmpmmpStage1Area9_checked, mmpm_node_rmmmmpmmpStage1Area10_checked, mmpm_node_rmmmmpmmpStage1Area11_checked, mmpm_node_rmmmmpmmpStage1Area12_checked, mmpm_node_rmmmmpmmpStage1Area13_checked, mmpm_node_rmmmmpmmpStage1Area14_checked, mmpm_node_rmmmmpmmpStage1Area15_checked, mmpm_node_rmmmmpmmpStage1Area16_checked, mmpm_node_rmmmmpmmpStage1Area17_checked]

theorem mmpm_node_rmmmmpmmpStage1Factors0_checked :
    (listSlice mmpm_node_rmmmmpmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Factors1_checked :
    (listSlice mmpm_node_rmmmmpmmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Factors2_checked :
    (listSlice mmpm_node_rmmmmpmmpStage1.coordinate.factors (16,4)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Factors_checked : mmpm_node_rmmmmpmmpStage1.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmmpStage1Factors0_checked, mmpm_node_rmmmmpmmpStage1Factors1_checked, mmpm_node_rmmmmpmmpStage1Factors2_checked]

def mmpm_node_rmmmmpmmpStage1CutData1 : List Cut := (mmpm_node_rmmmmpmmpStage1.coordinate.updates.drop 0).take 5
def mmpm_node_rmmmmpmmpStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (898257) 1000000)), ((mkRat (416443) 1000000), (mkRat (50877) 62500)), ((mkRat (112163) 1000000), (mkRat (227317) 1000000)), ((mkRat (51617) 500000), (mkRat (109199) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (117457) 1000000), (mkRat (516553) 1000000)), ((mkRat (240179) 1000000), (mkRat (720061) 1000000)), ((mkRat (883433) 1000000), 1), ((mkRat (221191) 250000), 1), ((mkRat (642287) 1000000), (mkRat (895269) 1000000)), ((mkRat (389339) 1000000), (mkRat (680791) 1000000)), ((mkRat (402433) 1000000), (mkRat (685783) 1000000)), ((mkRat (305953) 500000), (mkRat (875849) 1000000))]
theorem mmpm_node_rmmmmpmmpStage1Cut1_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1CutData1 = some mmpm_node_rmmmmpmmpStage1CutBox1 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1CutData2 : List Cut := (mmpm_node_rmmmmpmmpStage1.coordinate.updates.drop 5).take 5
def mmpm_node_rmmmmpmmpStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (898257) 1000000)), ((mkRat (416443) 1000000), (mkRat (50877) 62500)), ((mkRat (112163) 1000000), (mkRat (226109) 1000000)), ((mkRat (51617) 500000), (mkRat (8733) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (117457) 1000000), (mkRat (102247) 200000)), ((mkRat (240179) 1000000), (mkRat (720061) 1000000)), ((mkRat (884909) 1000000), 1), ((mkRat (443027) 500000), 1), ((mkRat (642287) 1000000), (mkRat (895269) 1000000)), ((mkRat (389339) 1000000), (mkRat (680791) 1000000)), ((mkRat (402433) 1000000), (mkRat (685783) 1000000)), ((mkRat (305953) 500000), (mkRat (875849) 1000000))]
theorem mmpm_node_rmmmmpmmpStage1Cut2_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1CutBox1 mmpm_node_rmmmmpmmpStage1CutData2 = some mmpm_node_rmmmmpmmpStage1CutBox2 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1CutData3 : List Cut := (mmpm_node_rmmmmpmmpStage1.coordinate.updates.drop 10).take 5
def mmpm_node_rmmmmpmmpStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (898257) 1000000)), ((mkRat (416443) 1000000), (mkRat (50877) 62500)), ((mkRat (112163) 1000000), (mkRat (226109) 1000000)), ((mkRat (51617) 500000), (mkRat (8733) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (32803) 200000), (mkRat (102247) 200000)), ((mkRat (240179) 1000000), (mkRat (355911) 500000)), ((mkRat (884909) 1000000), 1), ((mkRat (443027) 500000), 1), ((mkRat (642287) 1000000), (mkRat (223813) 250000)), ((mkRat (396521) 1000000), (mkRat (339473) 500000)), ((mkRat (402433) 1000000), (mkRat (685783) 1000000)), ((mkRat (305953) 500000), (mkRat (875849) 1000000))]
theorem mmpm_node_rmmmmpmmpStage1Cut3_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1CutBox2 mmpm_node_rmmmmpmmpStage1CutData3 = some mmpm_node_rmmmmpmmpStage1CutBox3 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1CutData4 : List Cut := (mmpm_node_rmmmmpmmpStage1.coordinate.updates.drop 15).take 5
def mmpm_node_rmmmmpmmpStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (898257) 1000000)), ((mkRat (416443) 1000000), (mkRat (50877) 62500)), ((mkRat (112163) 1000000), (mkRat (226109) 1000000)), ((mkRat (51617) 500000), (mkRat (8733) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (32803) 200000), (mkRat (102247) 200000)), ((mkRat (281969) 1000000), (mkRat (139003) 200000)), ((mkRat (884909) 1000000), 1), ((mkRat (443027) 500000), 1), ((mkRat (642287) 1000000), (mkRat (223813) 250000)), ((mkRat (396521) 1000000), (mkRat (339473) 500000)), ((mkRat (411807) 1000000), (mkRat (342877) 500000)), ((mkRat (305953) 500000), (mkRat (875849) 1000000))]
theorem mmpm_node_rmmmmpmmpStage1Cut4_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1CutBox3 mmpm_node_rmmmmpmmpStage1CutData4 = some mmpm_node_rmmmmpmmpStage1CutBox4 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1CutData5 : List Cut := (mmpm_node_rmmmmpmmpStage1.coordinate.updates.drop 20).take 5
def mmpm_node_rmmmmpmmpStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (898257) 1000000)), ((mkRat (416443) 1000000), (mkRat (50877) 62500)), ((mkRat (57123) 500000), (mkRat (226109) 1000000)), ((mkRat (51617) 500000), (mkRat (8733) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (32803) 200000), (mkRat (102247) 200000)), ((mkRat (308653) 1000000), (mkRat (139003) 200000)), ((mkRat (884909) 1000000), 1), ((mkRat (443027) 500000), 1), ((mkRat (648749) 1000000), (mkRat (223813) 250000)), ((mkRat (396521) 1000000), (mkRat (339473) 500000)), ((mkRat (411807) 1000000), (mkRat (342877) 500000)), ((mkRat (12519) 20000), (mkRat (218757) 250000))]
theorem mmpm_node_rmmmmpmmpStage1Cut5_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1CutBox4 mmpm_node_rmmmmpmmpStage1CutData5 = some mmpm_node_rmmmmpmmpStage1CutBox5 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1CutData6 : List Cut := (mmpm_node_rmmmmpmmpStage1.coordinate.updates.drop 25).take 5
def mmpm_node_rmmmmpmmpStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (224443) 250000)), ((mkRat (416609) 1000000), (mkRat (101481) 125000)), ((mkRat (57123) 500000), (mkRat (4517) 20000)), ((mkRat (103533) 1000000), (mkRat (8733) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (32803) 200000), (mkRat (102247) 200000)), ((mkRat (308653) 1000000), (mkRat (139003) 200000)), ((mkRat (884909) 1000000), 1), ((mkRat (443027) 500000), 1), ((mkRat (648749) 1000000), (mkRat (223813) 250000)), ((mkRat (396521) 1000000), (mkRat (339473) 500000)), ((mkRat (411807) 1000000), (mkRat (342877) 500000)), ((mkRat (12519) 20000), (mkRat (218757) 250000))]
theorem mmpm_node_rmmmmpmmpStage1Cut6_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1CutBox5 mmpm_node_rmmmmpmmpStage1CutData6 = some mmpm_node_rmmmmpmmpStage1CutBox6 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1CutData7 : List Cut := (mmpm_node_rmmmmpmmpStage1.coordinate.updates.drop 30).take 5
def mmpm_node_rmmmmpmmpStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (224443) 250000)), ((mkRat (416609) 1000000), (mkRat (101481) 125000)), ((mkRat (57123) 500000), (mkRat (4517) 20000)), ((mkRat (103533) 1000000), (mkRat (216487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (20513) 125000), (mkRat (255043) 500000)), ((mkRat (308653) 1000000), (mkRat (139003) 200000)), ((mkRat (443523) 500000), 1), ((mkRat (222099) 250000), 1), ((mkRat (648749) 1000000), (mkRat (223813) 250000)), ((mkRat (396521) 1000000), (mkRat (339473) 500000)), ((mkRat (411807) 1000000), (mkRat (342877) 500000)), ((mkRat (12519) 20000), (mkRat (218757) 250000))]
theorem mmpm_node_rmmmmpmmpStage1Cut7_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1CutBox6 mmpm_node_rmmmmpmmpStage1CutData7 = some mmpm_node_rmmmmpmmpStage1CutBox7 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1CutData8 : List Cut := (mmpm_node_rmmmmpmmpStage1.coordinate.updates.drop 35).take 5
def mmpm_node_rmmmmpmmpStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (224443) 250000)), ((mkRat (416609) 1000000), (mkRat (101481) 125000)), ((mkRat (57123) 500000), (mkRat (4517) 20000)), ((mkRat (103533) 1000000), (mkRat (216487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (20513) 125000), (mkRat (255043) 500000)), ((mkRat (308653) 1000000), (mkRat (139003) 200000)), ((mkRat (443523) 500000), 1), ((mkRat (222099) 250000), 1), ((mkRat (648749) 1000000), (mkRat (179001) 200000)), ((mkRat (3987) 10000), (mkRat (678839) 1000000)), ((mkRat (413621) 1000000), (mkRat (137003) 200000)), ((mkRat (12519) 20000), (mkRat (218757) 250000))]
theorem mmpm_node_rmmmmpmmpStage1Cut8_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1CutBox7 mmpm_node_rmmmmpmmpStage1CutData8 = some mmpm_node_rmmmmpmmpStage1CutBox8 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1CutData9 : List Cut := (mmpm_node_rmmmmpmmpStage1.coordinate.updates.drop 40).take 5
def mmpm_node_rmmmmpmmpStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (224443) 250000)), ((mkRat (416609) 1000000), (mkRat (101481) 125000)), ((mkRat (57123) 500000), (mkRat (4517) 20000)), ((mkRat (103533) 1000000), (mkRat (216487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (20513) 125000), (mkRat (255043) 500000)), ((mkRat (61801) 200000), (mkRat (694507) 1000000)), ((mkRat (443523) 500000), 1), ((mkRat (222099) 250000), 1), ((mkRat (129951) 200000), (mkRat (179001) 200000)), ((mkRat (3987) 10000), (mkRat (678839) 1000000)), ((mkRat (413621) 1000000), (mkRat (137003) 200000)), ((mkRat (313919) 500000), (mkRat (2187) 2500))]
theorem mmpm_node_rmmmmpmmpStage1Cut9_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1CutBox8 mmpm_node_rmmmmpmmpStage1CutData9 = some mmpm_node_rmmmmpmmpStage1CutBox9 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1CutData10 : List Cut := (mmpm_node_rmmmmpmmpStage1.coordinate.updates.drop 45).take 5
def mmpm_node_rmmmmpmmpStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (894921) 1000000)), ((mkRat (420777) 1000000), (mkRat (4057) 5000)), ((mkRat (114553) 1000000), (mkRat (4517) 20000)), ((mkRat (103589) 1000000), (mkRat (216487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (20513) 125000), (mkRat (255043) 500000)), ((mkRat (61801) 200000), (mkRat (694507) 1000000)), ((mkRat (443523) 500000), 1), ((mkRat (222099) 250000), 1), ((mkRat (129951) 200000), (mkRat (179001) 200000)), ((mkRat (3987) 10000), (mkRat (678839) 1000000)), ((mkRat (413621) 1000000), (mkRat (137003) 200000)), ((mkRat (313919) 500000), (mkRat (2187) 2500))]
theorem mmpm_node_rmmmmpmmpStage1Cut10_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1CutBox9 mmpm_node_rmmmmpmmpStage1CutData10 = some mmpm_node_rmmmmpmmpStage1CutBox10 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1CutData11 : List Cut := (mmpm_node_rmmmmpmmpStage1.coordinate.updates.drop 50).take 5
def mmpm_node_rmmmmpmmpStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (894921) 1000000)), ((mkRat (420777) 1000000), (mkRat (4057) 5000)), ((mkRat (114553) 1000000), (mkRat (112901) 500000)), ((mkRat (103589) 1000000), (mkRat (27027) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (20513) 125000), (mkRat (127479) 250000)), ((mkRat (61801) 200000), (mkRat (694507) 1000000)), ((mkRat (887373) 1000000), 1), ((mkRat (888751) 1000000), 1), ((mkRat (129951) 200000), (mkRat (179001) 200000)), ((mkRat (3987) 10000), (mkRat (678839) 1000000)), ((mkRat (413621) 1000000), (mkRat (137003) 200000)), ((mkRat (313919) 500000), (mkRat (2187) 2500))]
theorem mmpm_node_rmmmmpmmpStage1Cut11_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1CutBox10 mmpm_node_rmmmmpmmpStage1CutData11 = some mmpm_node_rmmmmpmmpStage1CutBox11 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1CutData12 : List Cut := (mmpm_node_rmmmmpmmpStage1.coordinate.updates.drop 55).take 5
def mmpm_node_rmmmmpmmpStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (894921) 1000000)), ((mkRat (420777) 1000000), (mkRat (4057) 5000)), ((mkRat (114553) 1000000), (mkRat (112901) 500000)), ((mkRat (103589) 1000000), (mkRat (27027) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (82313) 500000), (mkRat (127479) 250000)), ((mkRat (61801) 200000), (mkRat (694507) 1000000)), ((mkRat (887373) 1000000), 1), ((mkRat (888751) 1000000), 1), ((mkRat (129951) 200000), (mkRat (894969) 1000000)), ((mkRat (24939) 62500), (mkRat (678819) 1000000)), ((mkRat (413621) 1000000), (mkRat (136981) 200000)), ((mkRat (313919) 500000), (mkRat (2187) 2500))]
theorem mmpm_node_rmmmmpmmpStage1Cut12_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1CutBox11 mmpm_node_rmmmmpmmpStage1CutData12 = some mmpm_node_rmmmmpmmpStage1CutBox12 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1CutData13 : List Cut := (mmpm_node_rmmmmpmmpStage1.coordinate.updates.drop 60).take 5
def mmpm_node_rmmmmpmmpStage1CutBox13 : Box := [((mkRat (347) 500), (mkRat (894921) 1000000)), ((mkRat (420777) 1000000), (mkRat (4057) 5000)), ((mkRat (114553) 1000000), (mkRat (112901) 500000)), ((mkRat (103589) 1000000), (mkRat (27027) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (82313) 500000), (mkRat (127479) 250000)), ((mkRat (61823) 200000), (mkRat (691767) 1000000)), ((mkRat (887373) 1000000), 1), ((mkRat (888751) 1000000), 1), ((mkRat (129951) 200000), (mkRat (894969) 1000000)), ((mkRat (24939) 62500), (mkRat (678819) 1000000)), ((mkRat (51751) 125000), (mkRat (136981) 200000)), ((mkRat (628121) 1000000), (mkRat (873891) 1000000))]
theorem mmpm_node_rmmmmpmmpStage1Cut13_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1CutBox12 mmpm_node_rmmmmpmmpStage1CutData13 = some mmpm_node_rmmmmpmmpStage1CutBox13 := by
  decide +kernel

def mmpm_node_rmmmmpmmpStage1CutData14 : List Cut := (mmpm_node_rmmmmpmmpStage1.coordinate.updates.drop 65).take 1
def mmpm_node_rmmmmpmmpStage1CutBox14 : Box := [((mkRat (347) 500), (mkRat (894921) 1000000)), ((mkRat (420777) 1000000), (mkRat (4057) 5000)), ((mkRat (114553) 1000000), (mkRat (112901) 500000)), ((mkRat (103589) 1000000), (mkRat (27027) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (82313) 500000), (mkRat (127479) 250000)), ((mkRat (61823) 200000), (mkRat (691767) 1000000)), ((mkRat (887373) 1000000), 1), ((mkRat (888751) 1000000), 1), ((mkRat (649913) 1000000), (mkRat (894969) 1000000)), ((mkRat (24939) 62500), (mkRat (678819) 1000000)), ((mkRat (51751) 125000), (mkRat (136981) 200000)), ((mkRat (628121) 1000000), (mkRat (873891) 1000000))]
theorem mmpm_node_rmmmmpmmpStage1Cut14_checked : fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1CutBox13 mmpm_node_rmmmmpmmpStage1CutData14 = some mmpm_node_rmmmmpmmpStage1CutBox14 := by
  decide +kernel

theorem mmpm_node_rmmmmpmmpStage1Cuts_checked :
    fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1.coordinate.updates = some mmpm_node_rmmmmpmmpStage1.coordinate.final := by
  let chunks := mmpm_node_rmmmmpmmpStage1CutData1 ++ (mmpm_node_rmmmmpmmpStage1CutData2 ++ (mmpm_node_rmmmmpmmpStage1CutData3 ++ (mmpm_node_rmmmmpmmpStage1CutData4 ++ (mmpm_node_rmmmmpmmpStage1CutData5 ++ (mmpm_node_rmmmmpmmpStage1CutData6 ++ (mmpm_node_rmmmmpmmpStage1CutData7 ++ (mmpm_node_rmmmmpmmpStage1CutData8 ++ (mmpm_node_rmmmmpmmpStage1CutData9 ++ (mmpm_node_rmmmmpmmpStage1CutData10 ++ (mmpm_node_rmmmmpmmpStage1CutData11 ++ (mmpm_node_rmmmmpmmpStage1CutData12 ++ (mmpm_node_rmmmmpmmpStage1CutData13 ++ (mmpm_node_rmmmmpmmpStage1CutData14)))))))))))))
  have hUpdates : chunks = mmpm_node_rmmmmpmmpStage1.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmmmpmmpStage1CutBox14 = mmpm_node_rmmmmpmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1Input updates = some mmpm_node_rmmmmpmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmmmpmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmmmpmmpStage1Cut1_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage1Cut2_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage1Cut3_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage1Cut4_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage1Cut5_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage1Cut6_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage1Cut7_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage1Cut8_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage1Cut9_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage1Cut10_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage1Cut11_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage1Cut12_checked (fastRefineBox_compose mmpm_node_rmmmmpmmpStage1Cut13_checked (mmpm_node_rmmmmpmmpStage1Cut14_checked)))))))))))))))

theorem mmpm_node_rmmmmpmmpStage1Coordinate_checked :
    mmpm_node_rmmmmpmmpStage1.coordinate.check .mmpm mmpm_node_rmmmmpmmpStage1Input mmpm_node_rmmmmpmmpStage1Facts4 mmpm_node_rmmmmpmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmmmpmmpStage1Factors_checked mmpm_node_rmmmmpmmpStage1Cuts_checked

theorem mmpm_node_rmmmmpmmpStage1_checked : mmpm_node_rmmmmpmmpStage1.check .mmpm mmpm_node_rmmmmpmmpStage1Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmmmpmmpStage1Signs_checked mmpm_node_rmmmmpmmpStage1Area_checked (mmpm_node_rmmmmpmmpStage1Records_eq ▸ mmpm_node_rmmmmpmmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
