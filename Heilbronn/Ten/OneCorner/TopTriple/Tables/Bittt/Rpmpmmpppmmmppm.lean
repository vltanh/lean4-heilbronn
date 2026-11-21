module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpppmmmppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmppmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-306905021) 3125000000)),
    .box (0, 3, 9) true ((mkRat (-374878259) 15625000000)),
    .box (0, 4, 5) false ((mkRat (-7263635703) 40000000000)),
    .box (0, 4, 6) false ((mkRat (-53847874551) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-289127683587) 1000000000000)),
    .box (0, 5, 8) true ((mkRat (3218180089) 200000000000)),
    .box (1, 2, 9) true ((mkRat (44810958379) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (-6186988271) 250000000000)),
    .box (1, 5, 7) true ((mkRat (-108251582529) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-2709578983) 15625000000)),
    .box (1, 5, 9) true ((mkRat (553502547) 100000000000)),
    .box (2, 6, 7) false ((mkRat (19291237293) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-244227295981) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-76404699903) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-1578917073) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-64802482677) 200000000000)),
    .box (4, 5, 9) true ((mkRat (5672781279) 100000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 7), [6], 9, ((1, 7, 9), false)⟩ false ((mkRat (110696036587) 200000000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (2674972521) 3906250000)),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), false),
    .plucker ⟨1, 0, 7, 8, 9⟩ ((1, 8, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (445989) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (12639774249) 31250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (57259543297) 62500000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (7263635703) 40000000000))),
    (.floor (0, 4, 7) false, ((mkRat (719888326803) 1000000000000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (35813818979) 250000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (22928024947) 125000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (887293) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (188564846481) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (887293) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989016750399) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (92424912647) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (24531116109) 31250000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (4775231701) 7812500000))),
    (.cap (0, 4, 7) false .box, ((mkRat (476364544873) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (160474890979) 200000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (156629812549) 250000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (110696036587) 200000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (213567607177) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17349851819) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (346997931579) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (776226707577) 1000000000000))),
    (.cap (5, 6, 7) false .box, ((mkRat (570698819127) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [52, 6, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (357213) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [54, 6, 11], ⟨areaIndex (3, 5, 7), false, ((mkRat (149749) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [56, 44, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (76673) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [5, 11, 6, 10, 54], ⟨areaIndex (0, 4, 5), true, ((mkRat (7753) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 20, 5, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (86163) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 68, 38, 5, 65], ⟨areaIndex (0, 4, 6), true, ((mkRat (14449) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 7⟩), [30, 38, 29, 39, 65], ⟨areaIndex (4, 6, 7), true, ((mkRat (126659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [28, 11, 39, 6, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (37011) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 5⟩), [39, 2, 19, 11, 56], ⟨areaIndex (1, 5, 7), true, ((mkRat (160933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [39, 47, 71, 45, 64], ⟨areaIndex (4, 7, 9), true, ((mkRat (133733) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [15, 68, 25, 1, 16, 5, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (27413) 200000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 5 6), [28, 21, 38, 17, 29, 73, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (147841) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [38, 23, 42, 73, 40, 21, 59], ⟨areaIndex (5, 6, 9), true, ((mkRat (29147) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [69, 4, 5, 16, 1, 25, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (17737) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [30, 4, 10, 25, 7, 78, 52], ⟨areaIndex (2, 5, 7), true, ((mkRat (33489) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [2, 31, 23, 5, 14, 69, 61], ⟨areaIndex (0, 1, 9), true, ((mkRat (111579) 500000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [78, 36, 39, 27, 79, 31, 60], ⟨areaIndex (3, 5, 9), true, ((mkRat (52791) 500000))⟩⟩,
    ⟨.relation (.six 5 7 0 1 3 4), [0, 39, 69, 11, 1, 72, 52], ⟨areaIndex (1, 5, 7), true, ((mkRat (359283) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 42, 5, 22, 1, 34, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (27) 125))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [69, 52, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (83293) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [19, 56, 50], ⟨areaIndex (0, 1, 7), false, ((mkRat (431147) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 80, 14], ⟨areaIndex (0, 1, 7), true, ((mkRat (204579) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [52, 6, 68], ⟨areaIndex (3, 4, 5), false, ((mkRat (43887) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [72, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (83511) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [81, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (145791) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 83, 47], ⟨areaIndex (0, 6, 7), true, ((mkRat (201) 500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 76, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (333841) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 36, 74], ⟨areaIndex (3, 4, 7), true, ((mkRat (319733) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [38, 42, 77], ⟨areaIndex (4, 5, 9), true, ((mkRat (75647) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [74, 63, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (274747) 500000))⟩⟩,
    ⟨.relation (.contact 0), [84], ⟨areaIndex (0, 2, 4), false, ((mkRat (83293) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 3, false⟩, [85, 23, 14, 80, 3, 15, 26], ⟨areaIndex (2, 3, 9), true, ((mkRat (4921) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [95, 78, 68, 4, 88, 26, 92], ⟨areaIndex (3, 5, 7), true, ((mkRat (159379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [95, 78, 68, 4, 89, 96, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (128091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [52, 91, 68, 6, 52], ⟨areaIndex (0, 4, 5), false, ((mkRat (8784) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [54, 97, 11, 6, 0, 86], ⟨areaIndex (0, 1, 5), true, ((mkRat (10131) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [56, 71, 90, 70, 11, 39], ⟨areaIndex (5, 6, 7), true, ((mkRat (152597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 41, 13, 70, 12, 93, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (29323) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [59, 71, 21, 18, 75, 91, 97], ⟨areaIndex (3, 5, 6), true, ((mkRat (86939) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [87, 38, 103, 29, 0, 1, 100], ⟨areaIndex (0, 1, 6), true, ((mkRat (140851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [87, 38, 103, 29, 52, 53], ⟨areaIndex (0, 3, 6), false, ((mkRat (187881) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [87, 38, 103, 29, 5, 68], ⟨areaIndex (0, 4, 6), true, ((mkRat (2297) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [87, 38, 103, 29, 61, 66], ⟨areaIndex (3, 6, 7), false, ((mkRat (589499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [87, 38, 103, 29, 92, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (134261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 1, true⟩, [107, 47, 36, 34, 0, 104, 86], ⟨areaIndex (0, 1, 9), true, ((mkRat (115659) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, true⟩, [107, 47, 36, 34, 105, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (327937) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 5, 7, true⟩, [63, 101, 108, 38, 63], ⟨areaIndex (5, 6, 7), false, ((mkRat (274483) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [63, 45, 74, 93, 24, 25, 26], ⟨areaIndex (2, 3, 9), true, ((mkRat (103833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 7, true⟩, [94, 102, 42, 38, 39, 74], ⟨areaIndex (4, 6, 7), true, ((mkRat (140091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 7, true⟩, [111, 47, 45, 102, 39, 113], ⟨areaIndex (4, 7, 9), true, ((mkRat (70651) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [23, 109, 14], ⟨areaIndex (0, 1, 7), true, ((mkRat (208659) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [52, 29, 106], ⟨areaIndex (0, 3, 6), false, ((mkRat (749009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [97, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (345379) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [98, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (314091) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [56, 114, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (179607) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [42, 106, 83], ⟨areaIndex (0, 4, 9), true, ((mkRat (57001) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [29, 103, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (179939) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [63, 114, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (21677) 40000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [38, 42, 102], ⟨areaIndex (4, 5, 9), true, ((mkRat (75823) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [95, 84, 3, 1, 5], ⟨areaIndex (0, 1, 2), false, ((mkRat (747827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [118, 1, 120, 0, 52], ⟨areaIndex (0, 1, 9), true, ((mkRat (235167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [6, 115, 0, 11, 54], ⟨areaIndex (0, 1, 5), true, ((mkRat (102277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 12, 6, 120, 110], ⟨areaIndex (0, 4, 5), true, ((mkRat (97283) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 20, 5, 119], ⟨areaIndex (1, 3, 4), true, ((mkRat (22989) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 127, 38, 5, 87], ⟨areaIndex (0, 4, 6), true, ((mkRat (73553) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [114, 38, 39, 42, 122], ⟨areaIndex (4, 6, 7), true, ((mkRat (71673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [121, 11, 39, 6, 99], ⟨areaIndex (3, 5, 7), true, ((mkRat (174341) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [128, 14, 31, 115, 20, 117, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (88891) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [121, 90, 38, 117, 29, 11, 56], ⟨areaIndex (3, 5, 6), true, ((mkRat (194641) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [38, 23, 42, 82, 123, 21, 59], ⟨areaIndex (5, 6, 9), true, ((mkRat (126957) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 3 4), [0, 123, 128, 12, 1, 98, 52], ⟨areaIndex (1, 5, 9), true, ((mkRat (183399) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 6), [5, 47, 29, 14, 129, 36, 116], ⟨areaIndex (4, 7, 9), true, ((mkRat (28713) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [128, 52, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (404879) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 125, 14], ⟨areaIndex (0, 1, 7), true, ((mkRat (421167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 52, 129], ⟨areaIndex (0, 3, 6), false, ((mkRat (748911) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [131, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (360341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [42, 129, 83], ⟨areaIndex (0, 4, 9), true, ((mkRat (228053) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [23, 135, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (369399) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 133, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (380641) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [63, 38, 130], ⟨areaIndex (5, 6, 7), false, ((mkRat (539881) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [38, 42, 134], ⟨areaIndex (4, 5, 9), true, ((mkRat (312957) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [136, 63, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (269831) 500000))⟩⟩,
    ⟨.relation (.contact 0), [137], ⟨areaIndex (0, 2, 4), false, ((mkRat (404879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [124, 16, 4, 126, 118, 132, 112], ⟨areaIndex (3, 5, 9), true, ((mkRat (139177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [52, 143, 127, 6, 52], ⟨areaIndex (0, 4, 5), false, ((mkRat (32211) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [54, 131, 11, 6, 0, 138], ⟨areaIndex (0, 1, 5), true, ((mkRat (102733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [110, 148, 12, 6, 5, 141], ⟨areaIndex (0, 4, 5), true, ((mkRat (9729) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [110, 148, 12, 6, 52, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (347677) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [152, 38, 133, 29, 5, 151], ⟨areaIndex (0, 4, 6), true, ((mkRat (74277) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, true⟩, [152, 38, 133, 29, 140, 56, 11], ⟨areaIndex (0, 6, 7), false, ((mkRat (159313) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [152, 38, 133, 29, 61, 66], ⟨areaIndex (3, 6, 7), false, ((mkRat (588471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, true⟩, [155, 47, 36, 34, 139, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (131047) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 7, true⟩, [146, 134, 42, 38, 39, 136], ⟨areaIndex (4, 6, 7), true, ((mkRat (144337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 7, true⟩, [144, 47, 45, 134, 39, 157], ⟨areaIndex (4, 7, 9), true, ((mkRat (36103) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [148, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (325177) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [56, 158, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (357659) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [42, 153, 83], ⟨areaIndex (0, 4, 9), true, ((mkRat (228777) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [63, 38, 157], ⟨areaIndex (5, 6, 7), false, ((mkRat (53889) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [63, 158, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (107763) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [147, 137, 3, 1, 5], ⟨areaIndex (0, 1, 2), false, ((mkRat (706279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [159, 1, 161, 0, 52], ⟨areaIndex (0, 1, 9), true, ((mkRat (236907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 12, 6, 161, 156], ⟨areaIndex (0, 4, 5), true, ((mkRat (7799) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 20, 5, 160], ⟨areaIndex (1, 3, 4), true, ((mkRat (369423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 166, 38, 5, 152], ⟨areaIndex (0, 4, 6), true, ((mkRat (148607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [158, 38, 39, 42, 163], ⟨areaIndex (4, 6, 7), true, ((mkRat (14471) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [143, 11, 39, 6, 149], ⟨areaIndex (3, 5, 7), true, ((mkRat (193919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [32, 14, 140, 47, 154], ⟨areaIndex (3, 7, 9), true, ((mkRat (11663) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [39, 47, 169, 45, 162], ⟨areaIndex (4, 7, 9), true, ((mkRat (72371) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [167, 14, 31, 138, 20, 140, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (22837) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [143, 90, 38, 140, 29, 11, 56], ⟨areaIndex (3, 5, 6), true, ((mkRat (102431) 500000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [38, 23, 42, 142, 145, 21, 59], ⟨areaIndex (5, 6, 9), true, ((mkRat (130281) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [167, 4, 5, 16, 1, 25, 137], ⟨areaIndex (2, 4, 5), true, ((mkRat (19791) 125000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 3 4), [0, 145, 167, 12, 1, 148, 52], ⟨areaIndex (1, 5, 9), true, ((mkRat (3779) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [167, 52, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (808159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 165, 14], ⟨areaIndex (0, 1, 7), true, ((mkRat (422907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 147, 5], ⟨areaIndex (2, 3, 4), true, ((mkRat (99697) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [176, 4, 166], ⟨areaIndex (0, 2, 4), true, ((mkRat (446303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 52, 168], ⟨areaIndex (0, 3, 6), false, ((mkRat (74741) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [170, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (379919) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [42, 168, 83], ⟨areaIndex (0, 4, 9), true, ((mkRat (457607) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [23, 177, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (7499) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 174, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (195431) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [171, 34, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (34913) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [63, 38, 169], ⟨areaIndex (5, 6, 7), false, ((mkRat (538517) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [38, 42, 175], ⟨areaIndex (4, 5, 9), true, ((mkRat (316281) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [172, 63, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (107697) 200000))⟩⟩,
    ⟨.relation (.contact 0), [181], ⟨areaIndex (0, 1, 3), true, ((mkRat (446303) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [178], ⟨areaIndex (0, 2, 4), false, ((mkRat (808159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [164, 16, 4, 150, 159, 173, 112], ⟨areaIndex (3, 5, 9), true, ((mkRat (143363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [52, 186, 166, 6, 52], ⟨areaIndex (0, 4, 5), false, ((mkRat (101031) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [54, 170, 11, 6, 191, 179], ⟨areaIndex (0, 1, 5), true, ((mkRat (102977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [156, 193, 12, 6, 5, 184], ⟨areaIndex (0, 4, 5), true, ((mkRat (97491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [156, 193, 12, 6, 52, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (173767) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 3, 7, false⟩, [154, 47, 14, 83, 183, 187], ⟨areaIndex (3, 7, 9), true, ((mkRat (48103) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [197, 38, 174, 29, 5, 196], ⟨areaIndex (0, 4, 6), true, ((mkRat (148669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, true⟩, [197, 38, 174, 29, 183, 56, 11], ⟨areaIndex (0, 6, 7), false, ((mkRat (634503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [197, 38, 174, 29, 61, 66], ⟨areaIndex (3, 6, 7), false, ((mkRat (147107) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, true⟩, [201, 47, 198, 34, 182, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (10231) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [63, 45, 172, 189, 180, 25, 26], ⟨areaIndex (2, 3, 9), true, ((mkRat (105747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 7, true⟩, [190, 175, 42, 38, 39, 172], ⟨areaIndex (4, 6, 7), true, ((mkRat (18107) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 7, true⟩, [188, 47, 45, 175, 39, 204], ⟨areaIndex (4, 7, 9), true, ((mkRat (144867) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [193, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (329363) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [56, 205, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (714863) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [42, 199, 83], ⟨areaIndex (0, 4, 9), true, ((mkRat (457669) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [198, 34, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (141103) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [63, 38, 204], ⟨areaIndex (5, 6, 7), false, ((mkRat (538371) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [63, 205, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (13459) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [192, 178, 3, 1, 5], ⟨areaIndex (0, 1, 2), false, ((mkRat (140691) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [206, 1, 208, 191, 52], ⟨areaIndex (0, 1, 9), true, ((mkRat (118749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 12, 6, 208, 202], ⟨areaIndex (0, 4, 5), true, ((mkRat (97563) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 20, 5, 207], ⟨areaIndex (1, 3, 4), true, ((mkRat (369659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 214, 38, 5, 197], ⟨areaIndex (0, 4, 6), true, ((mkRat (9293) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [205, 38, 39, 42, 211], ⟨areaIndex (4, 6, 7), true, ((mkRat (144911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [186, 11, 39, 6, 194], ⟨areaIndex (3, 5, 7), true, ((mkRat (7989) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [209, 14, 183, 47, 200], ⟨areaIndex (3, 7, 9), true, ((mkRat (12131) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [39, 47, 217, 45, 210], ⟨areaIndex (4, 7, 9), true, ((mkRat (36229) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [215, 14, 31, 179, 20, 183, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (94311) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [186, 90, 38, 183, 29, 11, 56], ⟨areaIndex (3, 5, 6), true, ((mkRat (105543) 500000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [38, 23, 42, 185, 189, 21, 59], ⟨areaIndex (5, 6, 9), true, ((mkRat (32943) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [215, 4, 5, 16, 1, 25, 178], ⟨areaIndex (2, 4, 5), true, ((mkRat (39667) 250000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 3 4), [191, 189, 215, 12, 1, 193, 52], ⟨areaIndex (1, 5, 9), true, ((mkRat (38193) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [191, 42, 5, 22, 1, 34, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (108023) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [215, 52, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (807923) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 213, 14], ⟨areaIndex (0, 1, 7), true, ((mkRat (211749) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 192, 5], ⟨areaIndex (2, 3, 4), true, ((mkRat (200993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [224, 4, 214], ⟨areaIndex (0, 2, 4), true, ((mkRat (223397) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 52, 216], ⟨areaIndex (0, 3, 6), false, ((mkRat (747329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [218, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (15429) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [42, 216, 226], ⟨areaIndex (0, 4, 9), true, ((mkRat (228867) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 226, 47], ⟨areaIndex (0, 6, 7), true, ((mkRat (201023) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [23, 225, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (75393) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 222, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (198543) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [219, 34, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (35381) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [63, 38, 217], ⟨areaIndex (5, 6, 7), false, ((mkRat (134579) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [38, 42, 223], ⟨areaIndex (4, 5, 9), true, ((mkRat (79443) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [220, 63, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (538311) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [230], ⟨areaIndex (0, 1, 3), true, ((mkRat (223397) 500000))⟩⟩,
    ⟨.relation (.contact 0), [227], ⟨areaIndex (0, 2, 4), false, ((mkRat (807923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [212, 16, 4, 195, 206, 221, 203], ⟨areaIndex (3, 5, 9), true, ((mkRat (73133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [52, 236, 214, 6, 52], ⟨areaIndex (0, 4, 5), false, ((mkRat (498931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [54, 218, 11, 6, 241, 228], ⟨areaIndex (0, 1, 5), true, ((mkRat (20621) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [202, 243, 12, 6, 5, 233], ⟨areaIndex (0, 4, 5), true, ((mkRat (39027) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [202, 243, 12, 6, 52, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (138973) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 3, 7, false⟩, [200, 47, 14, 226, 232, 237], ⟨areaIndex (3, 7, 9), true, ((mkRat (98023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [247, 38, 222, 29, 5, 246], ⟨areaIndex (0, 4, 6), true, ((mkRat (148733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, true⟩, [247, 38, 222, 29, 232, 56, 11], ⟨areaIndex (0, 6, 7), false, ((mkRat (633633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [247, 38, 222, 29, 61, 66], ⟨areaIndex (3, 6, 7), false, ((mkRat (588397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, true⟩, [251, 47, 248, 34, 231, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (654647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [63, 45, 220, 239, 229, 25, 26], ⟨areaIndex (2, 3, 9), true, ((mkRat (52969) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 7, true⟩, [240, 223, 42, 38, 39, 220], ⟨areaIndex (4, 6, 7), true, ((mkRat (144933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 7, true⟩, [238, 47, 45, 223, 39, 254], ⟨areaIndex (4, 7, 9), true, ((mkRat (72467) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [52, 29, 249], ⟨areaIndex (0, 3, 6), false, ((mkRat (186821) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [243, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (166133) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [56, 255, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (178699) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [42, 249, 226], ⟨areaIndex (0, 4, 9), true, ((mkRat (457779) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [248, 34, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (284023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [242, 227, 3, 1, 5], ⟨areaIndex (0, 1, 2), false, ((mkRat (703039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [257, 1, 259, 241, 52], ⟨areaIndex (0, 1, 9), true, ((mkRat (7439) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 12, 6, 259, 252], ⟨areaIndex (0, 4, 5), true, ((mkRat (97591) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 20, 5, 258], ⟨areaIndex (1, 3, 4), true, ((mkRat (369693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 263, 38, 5, 247], ⟨areaIndex (0, 4, 6), true, ((mkRat (148739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [236, 11, 39, 6, 244], ⟨areaIndex (3, 5, 7), true, ((mkRat (12711) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [260, 14, 232, 47, 250], ⟨areaIndex (3, 7, 9), true, ((mkRat (983) 10000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [264, 14, 31, 228, 20, 232, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (190383) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [236, 234, 38, 232, 29, 11, 56], ⟨areaIndex (3, 5, 6), true, ((mkRat (107149) 500000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [38, 23, 42, 235, 239, 21, 59], ⟨areaIndex (5, 6, 9), true, ((mkRat (132361) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [264, 4, 5, 16, 1, 25, 227], ⟨areaIndex (2, 4, 5), true, ((mkRat (79359) 500000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 3 4), [241, 239, 264, 12, 1, 243, 52], ⟨areaIndex (1, 5, 9), true, ((mkRat (24009) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [241, 42, 5, 22, 1, 34, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (216119) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 6), [5, 47, 29, 14, 265, 267, 256], ⟨areaIndex (4, 7, 9), true, ((mkRat (29031) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [264, 52, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (807889) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 262, 14], ⟨areaIndex (0, 1, 7), true, ((mkRat (26503) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 242, 5], ⟨areaIndex (2, 3, 4), true, ((mkRat (201229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [271, 4, 263], ⟨areaIndex (0, 2, 4), true, ((mkRat (4469) 10000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 52, 265], ⟨areaIndex (0, 3, 6), false, ((mkRat (373639) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [266, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (6084) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [42, 265, 273], ⟨areaIndex (0, 4, 9), true, ((mkRat (228929) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [274, 56, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (28583) 40000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 273, 47], ⟨areaIndex (0, 6, 7), true, ((mkRat (402119) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [23, 272, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (47259) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 269, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (200149) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [267, 34, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (2843) 10000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [38, 42, 270], ⟨areaIndex (4, 5, 9), true, ((mkRat (318361) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [278], ⟨areaIndex (0, 1, 3), true, ((mkRat (4469) 10000))⟩⟩,
    ⟨.relation (.contact 0), [275], ⟨areaIndex (0, 2, 4), false, ((mkRat (807889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [261, 16, 4, 245, 257, 268, 253], ⟨areaIndex (3, 5, 9), true, ((mkRat (147047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [52, 285, 263, 6, 52], ⟨areaIndex (0, 4, 5), false, ((mkRat (495719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [54, 266, 11, 6, 288, 276], ⟨areaIndex (0, 1, 5), true, ((mkRat (51591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [252, 290, 12, 6, 5, 281], ⟨areaIndex (0, 4, 5), true, ((mkRat (195193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [252, 290, 12, 6, 52, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (173701) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 3, 7, false⟩, [250, 47, 14, 273, 280, 286], ⟨areaIndex (3, 7, 9), true, ((mkRat (98877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [294, 38, 269, 29, 5, 293], ⟨areaIndex (0, 4, 6), true, ((mkRat (74377) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, true⟩, [294, 38, 269, 29, 280, 56, 11], ⟨areaIndex (0, 6, 7), false, ((mkRat (158279) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [294, 38, 269, 29, 61, 66], ⟨areaIndex (3, 6, 7), false, ((mkRat (588387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, true⟩, [298, 47, 295, 34, 279, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (327291) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [63, 45, 274, 287, 277, 25, 26], ⟨areaIndex (2, 3, 9), true, ((mkRat (52983) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [52, 29, 296], ⟨areaIndex (0, 3, 6), false, ((mkRat (747263) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [290, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (333047) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [42, 296, 273], ⟨areaIndex (0, 4, 9), true, ((mkRat (457873) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [295, 34, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (284877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [289, 275, 3, 1, 5], ⟨areaIndex (0, 1, 2), false, ((mkRat (702979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [302, 1, 303, 288, 52], ⟨areaIndex (0, 1, 9), true, ((mkRat (238213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 12, 6, 303, 299], ⟨areaIndex (0, 4, 5), true, ((mkRat (39043) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 20, 5, 282], ⟨areaIndex (1, 3, 4), true, ((mkRat (23113) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 307, 38, 5, 294], ⟨areaIndex (0, 4, 6), true, ((mkRat (148757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [285, 11, 39, 6, 291], ⟨areaIndex (3, 5, 7), true, ((mkRat (205297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [304, 14, 280, 47, 297], ⟨areaIndex (3, 7, 9), true, ((mkRat (49521) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [308, 14, 31, 276, 20, 280, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (191517) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [285, 283, 38, 280, 29, 11, 56], ⟨areaIndex (3, 5, 6), true, ((mkRat (5401) 25000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [38, 23, 42, 284, 287, 21, 59], ⟨areaIndex (5, 6, 9), true, ((mkRat (66323) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [308, 4, 5, 16, 1, 25, 275], ⟨areaIndex (2, 4, 5), true, ((mkRat (79369) 500000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 3 4), [288, 287, 308, 12, 1, 290, 52], ⟨areaIndex (1, 5, 9), true, ((mkRat (24057) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [288, 42, 5, 22, 1, 34, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (43227) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 6), [5, 47, 29, 14, 309, 311, 301], ⟨areaIndex (4, 7, 9), true, ((mkRat (145309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [308, 52, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (403887) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 306, 14], ⟨areaIndex (0, 1, 7), true, ((mkRat (424213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 289, 5], ⟨areaIndex (2, 3, 4), true, ((mkRat (201263) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [315, 4, 307], ⟨areaIndex (0, 2, 4), true, ((mkRat (446953) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 52, 309], ⟨areaIndex (0, 3, 6), false, ((mkRat (37363) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [310, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (391297) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [42, 309, 317], ⟨areaIndex (0, 4, 9), true, ((mkRat (114473) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [318, 56, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (714421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 317, 47], ⟨areaIndex (0, 6, 7), true, ((mkRat (80427) 200000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [23, 316, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (47307) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 313, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (10051) 25000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [311, 34, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (142521) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [38, 42, 314], ⟨areaIndex (4, 5, 9), true, ((mkRat (159323) 500000))⟩⟩,
    ⟨.relation (.contact 0), [322], ⟨areaIndex (0, 1, 3), true, ((mkRat (446953) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [319], ⟨areaIndex (0, 2, 4), false, ((mkRat (403887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [305, 16, 4, 292, 302, 312, 300], ⟨areaIndex (3, 5, 9), true, ((mkRat (5893) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [52, 329, 307, 6, 52], ⟨areaIndex (0, 4, 5), false, ((mkRat (493977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [54, 310, 11, 6, 332, 320], ⟨areaIndex (0, 1, 5), true, ((mkRat (12901) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [299, 334, 12, 6, 5, 325], ⟨areaIndex (0, 4, 5), true, ((mkRat (195217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [299, 334, 12, 6, 52, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (347387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 3, 7, false⟩, [297, 47, 14, 317, 324, 330], ⟨areaIndex (3, 7, 9), true, ((mkRat (99349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [338, 38, 313, 29, 5, 337], ⟨areaIndex (0, 4, 6), true, ((mkRat (37191) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, true⟩, [338, 38, 313, 29, 324, 56, 11], ⟨areaIndex (0, 6, 7), false, ((mkRat (126569) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [338, 38, 313, 29, 61, 66], ⟨areaIndex (3, 6, 7), false, ((mkRat (588383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, true⟩, [342, 47, 339, 34, 323, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (163637) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [63, 45, 318, 331, 321, 25, 26], ⟨areaIndex (2, 3, 9), true, ((mkRat (105971) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [52, 29, 340], ⟨areaIndex (0, 3, 6), false, ((mkRat (747253) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [334, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (13333) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [42, 340, 317], ⟨areaIndex (0, 4, 9), true, ((mkRat (457899) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [339, 34, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (285349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [333, 319, 3, 1, 5], ⟨areaIndex (0, 1, 2), false, ((mkRat (87847) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [346, 1, 347, 332, 52], ⟨areaIndex (0, 1, 9), true, ((mkRat (9531) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 12, 6, 347, 343], ⟨areaIndex (0, 4, 5), true, ((mkRat (195229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 20, 5, 326], ⟨areaIndex (1, 3, 4), true, ((mkRat (369887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 351, 38, 5, 338], ⟨areaIndex (0, 4, 6), true, ((mkRat (29753) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [329, 11, 39, 6, 335], ⟨areaIndex (3, 5, 7), true, ((mkRat (206349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [348, 14, 324, 47, 341], ⟨areaIndex (3, 7, 9), true, ((mkRat (24859) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [352, 14, 31, 320, 20, 324, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (24013) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [329, 327, 38, 324, 29, 11, 56], ⟨areaIndex (3, 5, 6), true, ((mkRat (21697) 100000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [38, 23, 42, 328, 331, 21, 59], ⟨areaIndex (5, 6, 9), true, ((mkRat (132759) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [352, 4, 5, 16, 1, 25, 319], ⟨areaIndex (2, 4, 5), true, ((mkRat (15877) 100000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 3 4), [332, 331, 352, 12, 1, 334, 52], ⟨areaIndex (1, 5, 9), true, ((mkRat (48159) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [332, 42, 5, 22, 1, 34, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (216143) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 6), [5, 47, 29, 14, 353, 355, 345], ⟨areaIndex (4, 7, 9), true, ((mkRat (14539) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [352, 52, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (161539) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 350, 14], ⟨areaIndex (0, 1, 7), true, ((mkRat (16971) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 333, 5], ⟨areaIndex (2, 3, 4), true, ((mkRat (100689) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [359, 4, 351], ⟨areaIndex (0, 2, 4), true, ((mkRat (446999) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 52, 353], ⟨areaIndex (0, 3, 6), false, ((mkRat (186813) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [354, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (392349) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [42, 353, 361], ⟨areaIndex (0, 4, 9), true, ((mkRat (114477) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [362, 56, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (35717) 50000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 361, 47], ⟨areaIndex (0, 6, 7), true, ((mkRat (402143) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [23, 360, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (94659) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 357, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (40297) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [355, 34, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (71359) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [38, 42, 358], ⟨areaIndex (4, 5, 9), true, ((mkRat (318759) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [362, 63, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (537837) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [366], ⟨areaIndex (0, 1, 3), true, ((mkRat (446999) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [363], ⟨areaIndex (0, 2, 4), false, ((mkRat (161539) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [349, 16, 4, 336, 346, 356, 344], ⟨areaIndex (3, 5, 9), true, ((mkRat (29491) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [52, 373, 351, 6, 52], ⟨areaIndex (0, 4, 5), false, ((mkRat (493047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [54, 354, 11, 6, 377, 364], ⟨areaIndex (0, 1, 5), true, ((mkRat (103221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [343, 379, 12, 6, 5, 369], ⟨areaIndex (0, 4, 5), true, ((mkRat (19523) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [343, 379, 12, 6, 52, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (694759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [343, 379, 12, 6, 13, 33, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (119427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 3, 7, false⟩, [341, 47, 14, 361, 368, 374], ⟨areaIndex (3, 7, 9), true, ((mkRat (24901) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [383, 38, 357, 29, 5, 382], ⟨areaIndex (0, 4, 6), true, ((mkRat (4649) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, true⟩, [383, 38, 357, 29, 368, 56, 11], ⟨areaIndex (0, 6, 7), false, ((mkRat (316349) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [383, 38, 357, 29, 61, 66], ⟨areaIndex (3, 6, 7), false, ((mkRat (588381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, true⟩, [388, 47, 385, 34, 367, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (65453) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [63, 45, 362, 375, 365, 25, 26], ⟨areaIndex (2, 3, 9), true, ((mkRat (1656) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 7, true⟩, [376, 358, 42, 38, 39, 362], ⟨areaIndex (4, 6, 7), true, ((mkRat (72571) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [52, 29, 386], ⟨areaIndex (0, 3, 6), false, ((mkRat (747249) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [379, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (66691) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [42, 386, 361], ⟨areaIndex (0, 4, 9), true, ((mkRat (457911) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [385, 34, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (71401) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [63, 38, 391], ⟨areaIndex (5, 6, 7), false, ((mkRat (107617) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [38, 41, 384], ⟨areaIndex (4, 5, 8), true, ((mkRat (305427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [378, 363, 3, 1, 5], ⟨areaIndex (0, 1, 2), false, ((mkRat (702637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [393, 1, 394, 377, 52], ⟨areaIndex (0, 1, 9), true, ((mkRat (119157) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 12, 6, 394, 389], ⟨areaIndex (0, 4, 5), true, ((mkRat (48809) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 20, 5, 370], ⟨areaIndex (1, 3, 4), true, ((mkRat (369929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 400, 38, 5, 383], ⟨areaIndex (0, 4, 6), true, ((mkRat (148769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [373, 11, 39, 6, 380], ⟨areaIndex (3, 5, 7), true, ((mkRat (206913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [395, 14, 368, 47, 387], ⟨areaIndex (3, 7, 9), true, ((mkRat (24913) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [401, 14, 31, 364, 20, 368, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (96211) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [373, 371, 38, 368, 29, 11, 56], ⟨areaIndex (3, 5, 6), true, ((mkRat (54367) 250000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [38, 23, 42, 372, 375, 21, 59], ⟨areaIndex (5, 6, 9), true, ((mkRat (16601) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [401, 4, 5, 16, 1, 25, 363], ⟨areaIndex (2, 4, 5), true, ((mkRat (15879) 100000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 3 4), [377, 375, 401, 12, 1, 379, 52], ⟨areaIndex (1, 5, 9), true, ((mkRat (96359) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [377, 42, 5, 22, 1, 34, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (216149) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 6), [5, 47, 29, 14, 402, 404, 392], ⟨areaIndex (4, 7, 9), true, ((mkRat (29087) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [401, 52, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (807653) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 399, 14], ⟨areaIndex (0, 1, 7), true, ((mkRat (212157) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 378, 5], ⟨areaIndex (2, 3, 4), true, ((mkRat (201457) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [408, 4, 400], ⟨areaIndex (0, 2, 4), true, ((mkRat (223513) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 52, 402], ⟨areaIndex (0, 3, 6), false, ((mkRat (46703) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [403, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (392913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [42, 402, 410], ⟨areaIndex (0, 4, 9), true, ((mkRat (228959) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [411, 56, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (142859) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 410, 47], ⟨areaIndex (0, 6, 7), true, ((mkRat (402149) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [23, 409, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (189359) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 406, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (100867) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [404, 34, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (71413) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [38, 42, 407], ⟨areaIndex (4, 5, 9), true, ((mkRat (39851) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [411, 63, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (8403) 15625))⟩⟩,
    ⟨.relation (.contact 0), [415], ⟨areaIndex (0, 1, 3), true, ((mkRat (223513) 500000))⟩⟩,
    ⟨.relation (.contact 0), [412], ⟨areaIndex (0, 2, 4), false, ((mkRat (807653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [398, 16, 4, 381, 393, 405, 390], ⟨areaIndex (3, 5, 9), true, ((mkRat (36883) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [52, 422, 400, 6, 52], ⟨areaIndex (0, 4, 5), false, ((mkRat (492549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [54, 403, 11, 6, 426, 413], ⟨areaIndex (0, 1, 5), true, ((mkRat (103229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [389, 428, 12, 6, 5, 418], ⟨areaIndex (0, 4, 5), true, ((mkRat (195237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [389, 428, 12, 6, 52, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (694751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [389, 428, 12, 6, 13, 33, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (29857) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 3, 7, false⟩, [387, 47, 14, 410, 417, 423], ⟨areaIndex (3, 7, 9), true, ((mkRat (99741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [432, 38, 406, 29, 5, 431], ⟨areaIndex (0, 4, 6), true, ((mkRat (148771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, true⟩, [432, 38, 406, 29, 417, 56, 11], ⟨areaIndex (0, 6, 7), false, ((mkRat (316309) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [432, 38, 406, 29, 61, 66], ⟨areaIndex (3, 6, 7), false, ((mkRat (588379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, true⟩, [437, 47, 434, 34, 416, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (16363) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [63, 45, 411, 424, 414, 25, 26], ⟨areaIndex (2, 3, 9), true, ((mkRat (52997) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 7, true⟩, [425, 407, 42, 38, 39, 411], ⟨areaIndex (4, 6, 7), true, ((mkRat (72581) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 8, true⟩, [396, 47, 45, 407, 397, 41, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (64857) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [52, 29, 435], ⟨areaIndex (0, 3, 6), false, ((mkRat (373623) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [428, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (83383) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [41, 435, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (334771) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [42, 435, 410], ⟨areaIndex (0, 4, 9), true, ((mkRat (1431) 3125))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 37, 441], ⟨areaIndex (3, 4, 8), true, ((mkRat (157857) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [434, 34, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (285741) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [63, 38, 440], ⟨areaIndex (5, 6, 7), false, ((mkRat (107613) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [38, 41, 433], ⟨areaIndex (4, 5, 8), true, ((mkRat (76357) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [427, 412, 3, 1, 5], ⟨areaIndex (0, 1, 2), false, ((mkRat (702563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [443, 1, 445, 426, 52], ⟨areaIndex (0, 1, 9), true, ((mkRat (119169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 12, 6, 445, 438], ⟨areaIndex (0, 4, 5), true, ((mkRat (4881) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 20, 5, 419], ⟨areaIndex (1, 3, 4), true, ((mkRat (369953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 452, 38, 5, 432], ⟨areaIndex (0, 4, 6), true, ((mkRat (37193) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [422, 11, 39, 6, 429], ⟨areaIndex (3, 5, 7), true, ((mkRat (12951) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [447, 14, 417, 47, 436], ⟨areaIndex (3, 7, 9), true, ((mkRat (99767) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [453, 14, 31, 413, 20, 417, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (192593) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [422, 420, 38, 417, 29, 11, 56], ⟨areaIndex (3, 5, 6), true, ((mkRat (27217) 125000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [38, 23, 42, 421, 424, 21, 59], ⟨areaIndex (5, 6, 9), true, ((mkRat (13283) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [453, 4, 5, 16, 1, 25, 412], ⟨areaIndex (2, 4, 5), true, ((mkRat (158801) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [446, 4, 444, 25, 8, 460, 52], ⟨areaIndex (2, 5, 8), true, ((mkRat (86299) 500000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 3 4), [426, 424, 453, 12, 1, 428, 52], ⟨areaIndex (1, 5, 9), true, ((mkRat (96379) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [426, 42, 5, 22, 1, 34, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (216153) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 6), [5, 47, 29, 14, 454, 456, 442], ⟨areaIndex (4, 7, 9), true, ((mkRat (145459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [453, 52, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (807629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 451, 14], ⟨areaIndex (0, 1, 7), true, ((mkRat (212169) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [460, 4, 452], ⟨areaIndex (0, 2, 4), true, ((mkRat (447041) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 52, 454], ⟨areaIndex (0, 3, 6), false, ((mkRat (149449) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [455, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (6144) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [42, 454, 463], ⟨areaIndex (0, 4, 9), true, ((mkRat (18317) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [464, 56, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (714271) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 463, 47], ⟨areaIndex (0, 6, 7), true, ((mkRat (402153) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [23, 462, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (189379) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 458, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (50467) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [456, 34, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (285767) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [38, 42, 459], ⟨areaIndex (4, 5, 9), true, ((mkRat (31883) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [464, 63, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (67221) 125000))⟩⟩,
    ⟨.relation (.contact 0), [467], ⟨areaIndex (0, 1, 3), true, ((mkRat (447041) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [465], ⟨areaIndex (0, 2, 4), false, ((mkRat (807629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [450, 16, 4, 430, 443, 457, 439], ⟨areaIndex (3, 5, 9), true, ((mkRat (147577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 4, true⟩, [479, 460, 452, 4, 479], ⟨areaIndex (2, 4, 5), false, ((mkRat (519389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [52, 474, 452, 6, 52], ⟨areaIndex (0, 4, 5), false, ((mkRat (492281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [54, 455, 11, 6, 478, 466], ⟨areaIndex (0, 1, 5), true, ((mkRat (103233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [438, 480, 12, 6, 5, 470], ⟨areaIndex (0, 4, 5), true, ((mkRat (195241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [438, 480, 12, 6, 52, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (347373) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 3, 7, false⟩, [436, 47, 14, 463, 469, 475], ⟨areaIndex (3, 7, 9), true, ((mkRat (12477) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [485, 38, 458, 29, 5, 484], ⟨areaIndex (0, 4, 6), true, ((mkRat (148773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, true⟩, [485, 38, 458, 29, 469, 56, 11], ⟨areaIndex (0, 6, 7), false, ((mkRat (9884) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [62, 441, 37, 31, 25, 460, 461], ⟨areaIndex (2, 5, 9), true, ((mkRat (28121) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, true⟩, [437, 47, 486, 34, 468, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (327257) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 7, true⟩, [477, 459, 42, 38, 39, 464], ⟨areaIndex (4, 6, 7), true, ((mkRat (145173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 8, true⟩, [448, 47, 45, 459, 449, 41, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (32429) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 7, 3, 2, 5), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 5, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (213567607177) 250000000000))⟩, ⟨.seed (.cost (2, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 5, 7) false .box), ((mkRat (302774952021) 500000000000))⟩⟩) ⟨areaIndex (4, 5, 7), areaIndex (2, 4, 5), areaIndex (2, 4, 7), (mkRat (20164) 15625)⟩, [39, 481], ⟨areaIndex (2, 4, 7), true, ((mkRat (103671) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [16, 4, 483], ⟨areaIndex (0, 1, 2), true, ((mkRat (289233) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [489, 4, 12], ⟨areaIndex (0, 2, 9), true, ((mkRat (74621) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [52, 29, 487], ⟨areaIndex (0, 3, 6), false, ((mkRat (186811) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [480, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (333577) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [42, 487, 463], ⟨areaIndex (0, 4, 9), true, ((mkRat (228963) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [491, 18, 21], ⟨areaIndex (1, 4, 7), true, ((mkRat (331173) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 37, 492], ⟨areaIndex (3, 4, 8), true, ((mkRat (78929) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [486, 34, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (35727) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [63, 38, 491], ⟨areaIndex (5, 6, 7), false, ((mkRat (269027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 12, 6, 498, 490], ⟨areaIndex (0, 4, 5), true, ((mkRat (195243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 20, 5, 471], ⟨areaIndex (1, 3, 4), true, ((mkRat (73993) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [474, 11, 39, 6, 482], ⟨areaIndex (3, 5, 7), true, ((mkRat (10369) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [501, 14, 469, 47, 488], ⟨areaIndex (3, 7, 9), true, ((mkRat (99829) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 7), [460, 469, 39, 3, 493, 6, 52], ⟨areaIndex (2, 5, 7), true, ((mkRat (167389) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [504, 14, 31, 466, 20, 469, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (38537) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [474, 472, 38, 469, 29, 11, 56], ⟨areaIndex (3, 5, 6), true, ((mkRat (217881) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [38, 23, 42, 473, 476, 21, 59], ⟨areaIndex (5, 6, 9), true, ((mkRat (3321) 25000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [504, 4, 5, 16, 1, 25, 465], ⟨areaIndex (2, 4, 5), true, ((mkRat (158807) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [478, 42, 5, 22, 1, 34, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (54039) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 6), [5, 47, 29, 14, 487, 506, 496], ⟨areaIndex (4, 7, 9), true, ((mkRat (145471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [504, 52, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (807617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [511, 4, 503], ⟨areaIndex (0, 2, 4), true, ((mkRat (8941) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [507, 4, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (353389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [505, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (19669) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [42, 487, 512], ⟨areaIndex (0, 4, 9), true, ((mkRat (457929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [513, 56, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (714259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 512, 47], ⟨areaIndex (0, 6, 7), true, ((mkRat (100539) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [506, 508, 23], ⟨areaIndex (1, 3, 7), true, ((mkRat (192757) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 509, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (403881) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 506, 513], ⟨areaIndex (3, 4, 7), true, ((mkRat (3383) 10000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [506, 34, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (285829) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [38, 42, 510], ⟨areaIndex (4, 5, 9), true, ((mkRat (7971) 25000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [513, 63, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (134439) 250000))⟩⟩,
    ⟨.relation (.contact 0), [515], ⟨areaIndex (0, 1, 3), true, ((mkRat (8941) 20000))⟩⟩,
    ⟨.relation (.contact 0), [514], ⟨areaIndex (0, 2, 4), false, ((mkRat (807617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [52, 522, 503, 6, 52], ⟨areaIndex (0, 4, 5), false, ((mkRat (61517) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, false⟩, [56, 513, 14, 518, 50, 59], ⟨areaIndex (1, 4, 9), false, ((mkRat (88747) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 3, 7, false⟩, [488, 47, 14, 512, 517, 524], ⟨areaIndex (3, 7, 9), true, ((mkRat (19971) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 2, false⟩, [59, 491, 21, 18, 494, 515, 516], ⟨areaIndex (0, 2, 6), true, ((mkRat (32653) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 4, false⟩, [530, 42, 22, 18, 1, 519], ⟨areaIndex (0, 4, 6), false, ((mkRat (395373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 7, true⟩, [526, 510, 42, 38, 39, 513], ⟨areaIndex (4, 6, 7), true, ((mkRat (72589) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 8, true⟩, [502, 47, 45, 510, 449, 41, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (129717) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 515 (0, 2, 4) true, [((mkRat (-8941) 20000), []), (1, [1])]⟩,
    ⟨.endpoint 528 (0, 2, 4) true, [((mkRat (807617) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 517 (0, 3, 7) true, [((mkRat (-19669) 50000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 8 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 527 (0, 1, 3) false, [((mkRat (-8941) 20000), []), (1, [0])]⟩,
    ⟨.endpoint 514 (0, 1, 3) false, [((mkRat (807617) 1000000), []), (-1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 521 (1, 3, 7) true, [((mkRat (-192757) 500000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 500 (3, 4, 8) false, [((mkRat (-328929) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 504 (1, 3, 4) true, [((mkRat (126007) 200000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 43 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 499 (1, 4, 7) false, [((mkRat (-331173) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 16 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 532 (0, 2, 6) true, [((mkRat (-32653) 100000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 524 (3, 6, 7) false, [((mkRat (-285829) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 535 (4, 8, 9) false, [((mkRat (-129717) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 495 (0, 2, 9) true, [((mkRat (-74621) 250000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 20 (1, 4, 9) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 513 (4, 7, 9) false, [((mkRat (-145471) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 37 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 38 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 11 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 520 (0, 6, 7) false, [((mkRat (-100539) 250000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 21 (1, 6, 7) false, [((mkRat (-93) 1000), []), (1, [0, 6]), (-1, [0, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 497 (0, 3, 9) true, [((mkRat (-333577) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 529 (0, 4, 5) false, [((mkRat (61517) 125000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 533 (0, 4, 6) false, [((mkRat (395373) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 518 (0, 4, 9) false, [((mkRat (-457929) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 39 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 525 (4, 5, 9) true, [((mkRat (-7971) 25000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 534 (4, 6, 7) true, [((mkRat (-72589) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 23 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 47 (6, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [6, 13]), (1, [7, 8]), (-1, [7, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 516 (0, 2, 7) true, [((mkRat (-353389) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 35 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 523 (3, 4, 7) false, [((mkRat (-13383) 10000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 4 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 531 (3, 7, 9) true, [((mkRat (-19971) 200000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩],
    [⟨0, 2, true, ((mkRat (104813) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (8941) 20000))⟩,
    ⟨2, 1, false, ((mkRat (807617) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (122109) 250000))⟩,
    ⟨4, 11, true, ((mkRat (148223) 200000))⟩,
    ⟨5, 0, true, ((mkRat (8941) 20000))⟩,
    ⟨6, 0, false, ((mkRat (807617) 1000000))⟩,
    ⟨7, 3, true, ((mkRat (115153) 1000000))⟩,
    ⟨8, 9, true, ((mkRat (490327) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (233917) 500000))⟩,
    ⟨10, 0, false, ((mkRat (12059) 15625))⟩,
    ⟨11, 9, false, ((mkRat (439207) 500000))⟩,
    ⟨12, 0, false, ((mkRat (716999) 1000000))⟩,
    ⟨13, 4, false, ((mkRat (546493) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (50539) 125000))⟩,
    ⟨15, 6, false, ((mkRat (315261) 500000))⟩,
    ⟨16, 13, false, ((mkRat (830411) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (184793) 500000))⟩,
    ⟨18, 12, true, ((mkRat (237397) 500000))⟩,
    ⟨19, 13, false, ((mkRat (39309) 50000))⟩,
    ⟨20, 12, false, ((mkRat (434167) 500000))⟩,
    ⟨21, 6, true, ((mkRat (240623) 1000000))⟩,
    ⟨22, 4, true, ((mkRat (226329) 1000000))⟩,
    ⟨23, 7, true, ((mkRat (520139) 1000000))⟩,
    ⟨24, 7, true, ((mkRat (550463) 1000000))⟩,
    ⟨25, 13, true, ((mkRat (383341) 1000000))⟩,
    ⟨26, 4, false, ((mkRat (134113) 250000))⟩,
    ⟨27, 6, false, ((mkRat (22947) 40000))⟩,
    ⟨28, 12, true, ((mkRat (502071) 1000000))⟩,
    ⟨29, 3, false, ((mkRat (212421) 1000000))⟩,
    ⟨29, 5, false, ((mkRat (25051) 125000))⟩,
    ⟨29, 8, true, ((mkRat (22903) 25000))⟩,
    ⟨30, 12, true, ((mkRat (503017) 1000000))⟩,
    ⟨31, 7, false, ((mkRat (12792) 15625))⟩,
    ⟨32, 13, false, ((mkRat (4803) 6250))⟩,
    ⟨33, 13, false, ((mkRat (74559) 100000))⟩,
    ⟨34, 1, false, ((mkRat (716999) 1000000))⟩,
    ⟨35, 2, false, ((mkRat (387461) 1000000))⟩,
    ⟨36, 10, false, ((mkRat (879783) 1000000))⟩,
    ⟨37, 9, false, ((mkRat (878373) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (129707) 1000000))⟩,
    ⟨38, 9, true, ((mkRat (61609) 125000))⟩,
    ⟨3, 9, true, ((mkRat (512207) 1000000))⟩,
    ⟨4, 11, true, ((mkRat (754681) 1000000))⟩,
    ⟨7, 3, true, ((mkRat (129707) 1000000))⟩,
    ⟨39, 10, false, ((mkRat (43789) 50000))⟩,
    ⟨40, 9, true, ((mkRat (259213) 500000))⟩,
    ⟨9, 10, true, ((mkRat (123119) 250000))⟩,
    ⟨11, 9, false, ((mkRat (218837) 250000))⟩,
    ⟨12, 0, false, ((mkRat (709393) 1000000))⟩,
    ⟨13, 4, false, ((mkRat (467979) 1000000))⟩,
    ⟨41, 1, true, ((mkRat (464053) 1000000))⟩,
    ⟨41, 5, true, ((mkRat (129707) 1000000))⟩,
    ⟨42, 12, false, ((mkRat (433041) 500000))⟩,
    ⟨17, 13, true, ((mkRat (52037) 125000))⟩,
    ⟨20, 12, false, ((mkRat (426117) 500000))⟩,
    ⟨21, 6, true, ((mkRat (256697) 1000000))⟩,
    ⟨22, 4, true, ((mkRat (241991) 1000000))⟩,
    ⟨24, 7, true, ((mkRat (139593) 250000))⟩,
    ⟨27, 6, false, ((mkRat (1779) 3125))⟩,
    ⟨28, 12, true, ((mkRat (20477) 40000))⟩,
    ⟨29, 3, false, ((mkRat (195977) 1000000))⟩,
    ⟨29, 5, false, ((mkRat (37297) 200000))⟩,
    ⟨29, 8, true, ((mkRat (471611) 500000))⟩,
    ⟨30, 12, true, ((mkRat (52889) 100000))⟩,
    ⟨31, 7, false, ((mkRat (814997) 1000000))⟩,
    ⟨33, 13, false, ((mkRat (369117) 500000))⟩,
    ⟨34, 0, true, ((mkRat (464053) 1000000))⟩,
    ⟨34, 1, false, ((mkRat (709393) 1000000))⟩,
    ⟨35, 2, false, ((mkRat (377217) 1000000))⟩,
    ⟨36, 10, false, ((mkRat (218819) 250000))⟩,
    ⟨37, 9, false, ((mkRat (13676) 15625))⟩,
    ⟨0, 2, true, ((mkRat (131097) 1000000))⟩,
    ⟨4, 11, true, ((mkRat (379281) 500000))⟩,
    ⟨7, 0, true, ((mkRat (94909) 200000))⟩,
    ⟨7, 3, true, ((mkRat (131097) 1000000))⟩,
    ⟨39, 10, false, ((mkRat (875029) 1000000))⟩,
    ⟨40, 9, true, ((mkRat (260219) 500000))⟩,
    ⟨9, 10, true, ((mkRat (494447) 1000000))⟩,
    ⟨11, 9, false, ((mkRat (874989) 1000000))⟩,
    ⟨12, 0, false, ((mkRat (704997) 1000000))⟩,
    ⟨13, 4, false, ((mkRat (223481) 500000))⟩,
    ⟨41, 1, true, ((mkRat (498699) 1000000))⟩,
    ⟨41, 5, true, ((mkRat (131097) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (420759) 1000000))⟩,
    ⟨20, 12, false, ((mkRat (212827) 250000))⟩,
    ⟨21, 6, true, ((mkRat (261739) 1000000))⟩,
    ⟨22, 4, true, ((mkRat (247607) 1000000))⟩,
    ⟨24, 7, true, ((mkRat (144889) 250000))⟩,
    ⟨27, 6, false, ((mkRat (277547) 500000))⟩,
    ⟨29, 3, false, ((mkRat (193509) 1000000))⟩,
    ⟨29, 5, false, ((mkRat (18453) 100000))⟩,
    ⟨29, 8, true, ((mkRat (946567) 1000000))⟩,
    ⟨30, 12, true, ((mkRat (266571) 500000))⟩,
    ⟨31, 7, false, ((mkRat (814123) 1000000))⟩,
    ⟨33, 13, false, ((mkRat (736759) 1000000))⟩,
    ⟨34, 0, true, ((mkRat (498699) 1000000))⟩,
    ⟨34, 1, false, ((mkRat (704997) 1000000))⟩,
    ⟨35, 2, false, ((mkRat (376221) 1000000))⟩,
    ⟨36, 10, false, ((mkRat (437491) 500000))⟩],
    [((mkRat (498699) 1000000), (mkRat (704997) 1000000)), ((mkRat (498699) 1000000), (mkRat (704997) 1000000)), ((mkRat (131097) 1000000), (mkRat (376221) 1000000)), ((mkRat (131097) 1000000), (mkRat (193509) 1000000)), ((mkRat (247607) 1000000), (mkRat (223481) 500000)), ((mkRat (131097) 1000000), (mkRat (18453) 100000)), ((mkRat (261739) 1000000), (mkRat (277547) 500000)), ((mkRat (144889) 250000), (mkRat (814123) 1000000)), ((mkRat (946567) 1000000), 1), ((mkRat (260219) 500000), (mkRat (874989) 1000000)), ((mkRat (494447) 1000000), (mkRat (437491) 500000)), ((mkRat (379281) 500000), 1), ((mkRat (266571) 500000), (mkRat (212827) 250000)), ((mkRat (420759) 1000000), (mkRat (736759) 1000000))]⟩⟩

def bittt_node_rpmpmmpppmmmppmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-185358990113) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-25119763233) 250000000000)),
    .box (0, 4, 5) false ((mkRat (-21189878423) 100000000000)),
    .box (0, 4, 6) false ((mkRat (-104198872393) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-390572502669) 1000000000000)),
    .box (0, 5, 8) true ((mkRat (-13182416337) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-21934571661) 125000000000)),
    .box (1, 3, 5) false ((mkRat (-37466218719) 250000000000)),
    .box (1, 5, 6) true ((mkRat (-80159151871) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-75691184099) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-27460477173) 125000000000)),
    .box (1, 5, 9) true ((mkRat (-66330235359) 500000000000)),
    .box (1, 8, 9) false ((mkRat (34877167687) 500000000000)),
    .box (2, 4, 5) true ((mkRat (804829853) 50000000000)),
    .box (2, 4, 9) false ((mkRat (-677471553) 15625000000)),
    .box (2, 5, 6) false ((mkRat (3435435007) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-42820026001) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-19230550317) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-13142091177) 500000000000)),
    .box (2, 6, 7) false ((mkRat (-210219581953) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (14964162749) 250000000000)),
    .box (2, 6, 9) false ((mkRat (19209517947) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-86821656663) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-58853481849) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-6641765577) 125000000000)),
    .box (3, 6, 8) false ((mkRat (8267862511) 125000000000)),
    .box (4, 5, 7) true ((mkRat (-246274889837) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-130150153337) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (12938933031) 250000000000)),
    .box (5, 6, 7) false ((mkRat (-63800206427) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (3719808747) 62500000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 7), [6], 9, ((1, 7, 9), false)⟩ false ((mkRat (498451082317) 1000000000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (129272781631) 200000000000)),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (498699) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (123481363293) 1000000000000))),
    (.floor (0, 1, 7) false, ((mkRat (472052016333) 1000000000000))),
    (.floor (0, 1, 9) false, ((mkRat (132938691129) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (498699) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (927197850511) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (21189878423) 100000000000))),
    (.floor (0, 4, 7) false, ((mkRat (777248753599) 1000000000000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (119770346403) 500000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (5657149099) 15625000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (3966935873) 7812500000))),
    (.floor (3, 4, 5) true, ((mkRat (86821656663) 200000000000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (497020770009) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (704997) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (136423264473) 1000000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (704997) 1000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (704997) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (982813576591) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (152069465121) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (750896906001) 1000000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (429775576591) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (465886069757) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (286217647709) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (185973) 250000))),
    (.cap (1, 4, 7) false .box, ((mkRat (498451082317) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161592497619) 250000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (139924783389) 250000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (740427391799) 1000000000000))),
    (.cap (5, 6, 7) false .box, ((mkRat (64440655113) 125000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [54, 9, 11], ⟨areaIndex (3, 4, 5), false, ((mkRat (135583) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [58, 43, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (745773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [8, 13, 9, 12, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (92207) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 1, 21, 8, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (358469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [30, 11, 37, 8, 66], ⟨areaIndex (0, 4, 6), true, ((mkRat (156267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 7⟩), [31, 37, 30, 38, 66], ⟨areaIndex (4, 6, 7), true, ((mkRat (133481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [29, 13, 38, 9, 57], ⟨areaIndex (3, 5, 7), true, ((mkRat (244113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [29, 14, 39, 9, 57], ⟨areaIndex (3, 5, 9), true, ((mkRat (15431) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 5⟩), [38, 3, 20, 13, 58], ⟨areaIndex (1, 5, 7), true, ((mkRat (379439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 5, 6, 9⟩), [72, 46, 33, 45, 65], ⟨areaIndex (3, 7, 9), true, ((mkRat (2949) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [38, 46, 71, 45, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (37319) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [17, 11, 26, 1, 18, 8, 53], ⟨areaIndex (1, 3, 5), true, ((mkRat (206577) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [69, 16, 32, 3, 21, 68, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (48333) 250000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [37, 24, 41, 74, 39, 22, 61], ⟨areaIndex (5, 6, 9), true, ((mkRat (140201) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [69, 7, 8, 18, 1, 26, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (181867) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 1 3 4), [0, 38, 69, 13, 1, 72, 54], ⟨areaIndex (1, 5, 7), true, ((mkRat (409169) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 3 4), [0, 39, 69, 14, 1, 73, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (47523) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 41, 8, 23, 1, 34, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (49353) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [30, 54, 70], ⟨areaIndex (0, 3, 6), false, ((mkRat (733547) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [72, 9, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (430113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [73, 9, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (34031) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [41, 70, 83], ⟨areaIndex (0, 4, 9), true, ((mkRat (15501) 31250))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 83, 46], ⟨areaIndex (0, 6, 7), true, ((mkRat (86553) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [75, 78, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (3807) 10000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [71, 19, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (319481) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [37, 41, 79], ⟨areaIndex (4, 5, 9), true, ((mkRat (326201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 0, 4, false⟩, [49, 18, 7, 2, 1, 53], ⟨areaIndex (0, 4, 5), false, ((mkRat (84753) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [49, 18, 7, 2, 8, 69, 25], ⟨areaIndex (3, 4, 5), true, ((mkRat (232889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 3, true⟩, [52, 24, 16, 4, 50, 56], ⟨areaIndex (0, 3, 9), false, ((mkRat (161447) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [52, 24, 16, 4, 1, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (336837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 7, false⟩, [52, 24, 16, 4, 85, 89], ⟨areaIndex (3, 7, 9), true, ((mkRat (53479) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 7, false⟩, [54, 93, 11, 9, 52, 60, 90], ⟨areaIndex (1, 5, 7), false, ((mkRat (156209) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [54, 93, 11, 9, 86, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (1063) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [94, 98, 14, 9, 1, 69, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (2469) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 4, 7, true⟩, [95, 41, 83, 70, 12, 76], ⟨areaIndex (4, 6, 7), true, ((mkRat (35481) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [61, 100, 22, 19, 77, 93, 72], ⟨areaIndex (3, 5, 6), true, ((mkRat (261941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 5, true⟩, [97, 45, 24, 82, 99, 64], ⟨areaIndex (4, 5, 9), false, ((mkRat (993) 2000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 7, true⟩, [97, 45, 24, 82, 90, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (30169) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, true⟩, [66, 37, 101, 30, 85, 58, 13], ⟨areaIndex (0, 6, 7), false, ((mkRat (302179) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [66, 37, 101, 30, 62, 63], ⟨areaIndex (3, 6, 7), false, ((mkRat (34113) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 5, 7, true⟩, [66, 37, 101, 30, 72, 64], ⟨areaIndex (5, 6, 7), false, ((mkRat (125947) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, true⟩, [105, 46, 96, 34, 84, 56], ⟨areaIndex (0, 3, 9), false, ((mkRat (19361) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [64, 45, 103, 91, 25, 26, 27], ⟨areaIndex (2, 3, 9), true, ((mkRat (63397) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 7, true⟩, [102, 79, 41, 37, 38, 103], ⟨areaIndex (4, 6, 7), true, ((mkRat (19781) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 7, true⟩, [106, 46, 45, 79, 38, 109], ⟨areaIndex (4, 7, 9), true, ((mkRat (78663) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [98, 9, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (4451) 12500))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [96, 34, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (146479) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [64, 37, 109], ⟨areaIndex (5, 6, 7), false, ((mkRat (24459) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [64, 110, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (245051) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 14, 9, 87, 107], ⟨areaIndex (0, 4, 5), true, ((mkRat (106819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [32, 9, 93, 111, 54], ⟨areaIndex (3, 5, 9), true, ((mkRat (88777) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 1, 21, 8, 95], ⟨areaIndex (1, 3, 4), true, ((mkRat (198417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [25, 87, 32, 6, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (114961) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [30, 115, 37, 8, 66], ⟨areaIndex (0, 4, 6), true, ((mkRat (31301) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [110, 37, 38, 41, 114], ⟨areaIndex (4, 6, 7), true, ((mkRat (20193) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [93, 13, 38, 9, 92], ⟨areaIndex (3, 5, 7), true, ((mkRat (127263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [112, 16, 85, 46, 104], ⟨areaIndex (3, 7, 9), true, ((mkRat (111267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [38, 46, 120, 45, 113], ⟨areaIndex (4, 7, 9), true, ((mkRat (3253) 20000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 7), [80, 85, 38, 5, 28, 9, 54], ⟨areaIndex (2, 5, 7), true, ((mkRat (19331) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [117, 16, 32, 3, 21, 85, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (215511) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [93, 88, 37, 85, 30, 13, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (4196) 15625))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [30, 16, 41, 85, 32, 88, 58], ⟨areaIndex (3, 6, 9), true, ((mkRat (47703) 500000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [37, 24, 41, 81, 91, 22, 61], ⟨areaIndex (5, 6, 9), true, ((mkRat (30911) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [117, 7, 8, 18, 1, 26, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (11683) 62500))⟩⟩,
    ⟨.relation (.six 5 7 0 1 3 4), [0, 38, 117, 13, 1, 121, 54], ⟨areaIndex (1, 5, 7), true, ((mkRat (82757) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 41, 8, 23, 1, 127, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (61789) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [124, 7, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (37931) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [121, 9, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (220263) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [116, 9, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (181777) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [41, 119, 131], ⟨areaIndex (0, 4, 9), true, ((mkRat (496661) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 131, 46], ⟨areaIndex (0, 6, 7), true, ((mkRat (108289) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [122, 127, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (299673) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [36, 127, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (140703) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [64, 37, 120], ⟨areaIndex (5, 6, 7), false, ((mkRat (121471) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [37, 41, 128], ⟨areaIndex (4, 5, 9), true, ((mkRat (68111) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [123, 64, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (242389) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [45, 128, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (68111) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [49, 18, 7, 2, 8, 117, 25], ⟨areaIndex (3, 4, 5), true, ((mkRat (47431) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [49, 18, 7, 2, 134, 125, 108], ⟨areaIndex (3, 5, 9), true, ((mkRat (37539) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [54, 143, 115, 9, 54], ⟨areaIndex (0, 4, 5), false, ((mkRat (25969) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [107, 144, 14, 9, 8, 135], ⟨areaIndex (0, 4, 5), true, ((mkRat (213733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [107, 144, 14, 9, 54, 32], ⟨areaIndex (3, 4, 5), false, ((mkRat (673797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [107, 144, 14, 9, 15, 138, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (121281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [58, 123, 16, 135, 132, 28], ⟨areaIndex (2, 7, 9), true, ((mkRat (29223) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 3, 7, false⟩, [104, 46, 16, 131, 133, 137], ⟨areaIndex (3, 7, 9), true, ((mkRat (113903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [147, 37, 126, 30, 54, 55], ⟨areaIndex (0, 3, 6), false, ((mkRat (293) 400))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [147, 37, 126, 30, 8, 146], ⟨areaIndex (0, 4, 6), true, ((mkRat (6299) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [147, 37, 126, 30, 62, 63], ⟨areaIndex (3, 6, 7), false, ((mkRat (545193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, true⟩, [153, 46, 150, 127, 151, 56], ⟨areaIndex (0, 3, 9), false, ((mkRat (123793) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 7, true⟩, [64, 142, 120, 37, 58, 13], ⟨areaIndex (0, 6, 7), false, ((mkRat (295579) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 7, true⟩, [141, 128, 41, 37, 38, 123], ⟨areaIndex (4, 6, 7), true, ((mkRat (8217) 50000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 7, true⟩, [139, 46, 45, 128, 38, 156], ⟨areaIndex (4, 7, 9), true, ((mkRat (164289) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [144, 9, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (74739) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [41, 152, 131], ⟨areaIndex (0, 4, 9), true, ((mkRat (497631) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [118, 149, 157], ⟨areaIndex (2, 4, 7), true, ((mkRat (511103) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [150, 127, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (302309) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [64, 37, 156], ⟨areaIndex (5, 6, 7), false, ((mkRat (30193) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [64, 157, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (483139) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 40, 148], ⟨areaIndex (4, 5, 8), true, ((mkRat (307281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [158, 1, 159, 0, 54], ⟨areaIndex (0, 1, 9), true, ((mkRat (287869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 14, 9, 159, 154], ⟨areaIndex (0, 4, 5), true, ((mkRat (214081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [32, 9, 143, 158, 54], ⟨areaIndex (3, 5, 9), true, ((mkRat (189147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [25, 159, 32, 6, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (230511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [30, 166, 37, 8, 147], ⟨areaIndex (0, 4, 6), true, ((mkRat (157523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [157, 37, 38, 41, 163], ⟨areaIndex (4, 6, 7), true, ((mkRat (165213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [143, 13, 38, 9, 145], ⟨areaIndex (3, 5, 7), true, ((mkRat (32687) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [160, 16, 157, 132, 58], ⟨areaIndex (2, 7, 9), true, ((mkRat (29473) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [161, 16, 133, 46, 155], ⟨areaIndex (3, 7, 9), true, ((mkRat (116861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [38, 46, 170, 45, 162], ⟨areaIndex (4, 7, 9), true, ((mkRat (5169) 31250))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 7), [129, 133, 38, 5, 160, 9, 54], ⟨areaIndex (2, 5, 7), true, ((mkRat (197821) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [117, 16, 32, 3, 21, 133, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (218629) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [143, 136, 37, 133, 30, 13, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (54749) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [30, 16, 41, 133, 32, 136, 58], ⟨areaIndex (3, 6, 9), true, ((mkRat (24121) 250000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [37, 24, 41, 130, 140, 22, 61], ⟨areaIndex (5, 6, 9), true, ((mkRat (79047) 500000))⟩⟩,
    ⟨.relation (.six 5 7 0 1 3 4), [0, 38, 117, 13, 1, 171, 54], ⟨areaIndex (1, 5, 7), true, ((mkRat (103611) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 41, 8, 23, 1, 178, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (247331) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 4 5 7 8), [44, 41, 42, 179, 164, 46, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (18699) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [24, 165, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (473869) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [175, 7, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (383821) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [30, 54, 169], ⟨areaIndex (0, 3, 6), false, ((mkRat (732291) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [171, 9, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (55937) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [167, 9, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (375147) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [41, 169, 181], ⟨areaIndex (0, 4, 9), true, ((mkRat (248927) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 181, 46], ⟨areaIndex (0, 6, 7), true, ((mkRat (433331) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [168, 172, 174], ⟨areaIndex (2, 4, 7), true, ((mkRat (513811) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [173, 178, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (61269) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [36, 178, 182], ⟨areaIndex (3, 6, 8), true, ((mkRat (282979) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [64, 37, 170], ⟨areaIndex (5, 6, 7), false, ((mkRat (96443) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [37, 41, 179], ⟨areaIndex (4, 5, 9), true, ((mkRat (172047) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [174, 64, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (24101) 50000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [45, 179, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (172047) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [49, 18, 7, 2, 187, 176, 108], ⟨areaIndex (3, 5, 9), true, ((mkRat (11903) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [154, 197, 14, 9, 8, 188], ⟨areaIndex (0, 4, 5), true, ((mkRat (42823) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [154, 197, 14, 9, 54, 32], ⟨areaIndex (3, 4, 5), false, ((mkRat (21047) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [154, 197, 14, 9, 15, 192, 182], ⟨areaIndex (5, 6, 8), true, ((mkRat (60809) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [58, 174, 16, 188, 184, 190], ⟨areaIndex (2, 7, 9), true, ((mkRat (119419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 3, 7, false⟩, [155, 46, 16, 181, 186, 191], ⟨areaIndex (3, 7, 9), true, ((mkRat (118593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [199, 37, 177, 30, 8, 198], ⟨areaIndex (0, 4, 6), true, ((mkRat (39399) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [199, 37, 177, 30, 62, 63], ⟨areaIndex (3, 6, 7), false, ((mkRat (545149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, true⟩, [204, 46, 202, 178, 185, 56], ⟨areaIndex (0, 3, 9), false, ((mkRat (99) 160))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 7, true⟩, [64, 196, 170, 37, 58, 13], ⟨areaIndex (0, 6, 7), false, ((mkRat (3663) 6250))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 7, true⟩, [195, 179, 41, 37, 38, 174], ⟨areaIndex (4, 6, 7), true, ((mkRat (41453) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 7, true⟩, [193, 46, 45, 179, 38, 207], ⟨areaIndex (4, 7, 9), true, ((mkRat (165823) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [197, 9, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (5882) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [58, 208, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (13459) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [41, 203, 181], ⟨areaIndex (0, 4, 9), true, ((mkRat (497927) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [168, 201, 208], ⟨areaIndex (2, 4, 7), true, ((mkRat (515753) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [202, 178, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (308077) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [64, 37, 207], ⟨areaIndex (5, 6, 7), false, ((mkRat (30101) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [64, 208, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (96321) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 40, 200], ⟨areaIndex (4, 5, 8), true, ((mkRat (153809) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [209, 1, 211, 0, 54], ⟨areaIndex (0, 1, 9), true, ((mkRat (288279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 14, 9, 211, 205], ⟨areaIndex (0, 4, 5), true, ((mkRat (1071) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [32, 9, 143, 209, 54], ⟨areaIndex (3, 5, 9), true, ((mkRat (7619) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 1, 21, 8, 210], ⟨areaIndex (1, 3, 4), true, ((mkRat (397261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [25, 211, 32, 6, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (11531) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [30, 218, 37, 8, 199], ⟨areaIndex (0, 4, 6), true, ((mkRat (19701) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [208, 37, 38, 41, 215], ⟨areaIndex (4, 6, 7), true, ((mkRat (33207) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [212, 16, 208, 184, 58], ⟨areaIndex (2, 7, 9), true, ((mkRat (119783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [213, 16, 186, 46, 206], ⟨areaIndex (3, 7, 9), true, ((mkRat (23979) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [38, 46, 223, 45, 214], ⟨areaIndex (4, 7, 9), true, ((mkRat (20759) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 7), [129, 186, 38, 5, 212, 9, 54], ⟨areaIndex (2, 5, 7), true, ((mkRat (99793) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [220, 16, 32, 183, 21, 186, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (11047) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [143, 189, 37, 186, 30, 13, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (274529) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [30, 16, 41, 186, 32, 189, 58], ⟨areaIndex (3, 6, 9), true, ((mkRat (97197) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [37, 24, 41, 180, 194, 22, 61], ⟨areaIndex (5, 6, 9), true, ((mkRat (79439) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [220, 7, 8, 18, 1, 26, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (23373) 125000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 3 4), [0, 194, 220, 14, 1, 219, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (46043) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 41, 8, 23, 1, 230, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (247447) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 4 5 7 8), [44, 41, 42, 231, 216, 46, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (23409) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [24, 217, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (474279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [227, 7, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (192793) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [30, 54, 222], ⟨areaIndex (0, 3, 6), false, ((mkRat (366103) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [219, 9, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (15059) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [41, 222, 234], ⟨areaIndex (0, 4, 9), true, ((mkRat (99611) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 234, 46], ⟨areaIndex (0, 6, 7), true, ((mkRat (433447) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [24, 233, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (83243) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [221, 224, 226], ⟨areaIndex (2, 4, 7), true, ((mkRat (20659) 40000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [225, 230, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (77523) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [36, 230, 235], ⟨areaIndex (3, 6, 8), true, ((mkRat (283833) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [64, 37, 223], ⟨areaIndex (5, 6, 7), false, ((mkRat (481393) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [37, 41, 231], ⟨areaIndex (4, 5, 9), true, ((mkRat (172439) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [226, 64, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (120339) 250000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [45, 231, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (172439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [49, 18, 7, 2, 8, 220, 25], ⟨areaIndex (3, 4, 5), true, ((mkRat (47439) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [49, 18, 7, 2, 239, 228, 108], ⟨areaIndex (3, 5, 9), true, ((mkRat (191129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [54, 250, 218, 9, 54], ⟨areaIndex (0, 4, 5), false, ((mkRat (6491) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [205, 251, 14, 9, 8, 240], ⟨areaIndex (0, 4, 5), true, ((mkRat (214219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [205, 251, 14, 9, 54, 32], ⟨areaIndex (3, 4, 5), false, ((mkRat (168349) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [205, 251, 14, 9, 15, 245, 235], ⟨areaIndex (5, 6, 8), true, ((mkRat (60889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [58, 226, 16, 240, 237, 243], ⟨areaIndex (2, 7, 9), true, ((mkRat (120273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 3, 7, false⟩, [206, 46, 16, 234, 186, 244], ⟨areaIndex (3, 7, 9), true, ((mkRat (24043) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [254, 37, 229, 30, 8, 253], ⟨areaIndex (0, 4, 6), true, ((mkRat (39409) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [254, 37, 229, 30, 62, 63], ⟨areaIndex (3, 6, 7), false, ((mkRat (545133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, true⟩, [259, 46, 257, 230, 238, 56], ⟨areaIndex (0, 3, 9), false, ((mkRat (38667) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 7, true⟩, [64, 249, 223, 37, 58, 13], ⟨areaIndex (0, 6, 7), false, ((mkRat (292471) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 7, true⟩, [248, 231, 41, 37, 38, 226], ⟨areaIndex (4, 6, 7), true, ((mkRat (166169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 7, true⟩, [246, 46, 45, 231, 38, 262], ⟨areaIndex (4, 7, 9), true, ((mkRat (6647) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [251, 9, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (377129) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [58, 263, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (336299) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [41, 258, 234], ⟨areaIndex (0, 4, 9), true, ((mkRat (498083) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [221, 256, 263], ⟨areaIndex (2, 4, 7), true, ((mkRat (129267) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [257, 230, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (77603) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [64, 37, 262], ⟨areaIndex (5, 6, 7), false, ((mkRat (481259) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [64, 263, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (481253) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 40, 255], ⟨areaIndex (4, 5, 8), true, ((mkRat (153889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [264, 1, 266, 0, 54], ⟨areaIndex (0, 1, 9), true, ((mkRat (288423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 14, 9, 266, 260], ⟨areaIndex (0, 4, 5), true, ((mkRat (214251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 1, 21, 8, 265], ⟨areaIndex (1, 3, 4), true, ((mkRat (397469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [25, 266, 32, 6, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (115339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [30, 273, 37, 8, 254], ⟨areaIndex (0, 4, 6), true, ((mkRat (3941) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [263, 37, 38, 41, 270], ⟨areaIndex (4, 6, 7), true, ((mkRat (10389) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [250, 13, 38, 9, 252], ⟨areaIndex (3, 5, 7), true, ((mkRat (65391) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [267, 16, 263, 237, 58], ⟨areaIndex (2, 7, 9), true, ((mkRat (963) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [268, 16, 186, 46, 261], ⟨areaIndex (3, 7, 9), true, ((mkRat (120499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [38, 46, 277, 45, 269], ⟨areaIndex (4, 7, 9), true, ((mkRat (20779) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 7), [232, 186, 38, 5, 267, 9, 54], ⟨areaIndex (2, 5, 7), true, ((mkRat (24967) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [274, 16, 32, 236, 21, 186, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (110501) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [250, 241, 37, 186, 30, 13, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (137313) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [30, 16, 41, 186, 32, 241, 58], ⟨areaIndex (3, 6, 9), true, ((mkRat (97209) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [37, 24, 41, 242, 247, 22, 61], ⟨areaIndex (5, 6, 9), true, ((mkRat (79677) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [274, 7, 8, 18, 1, 26, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (46753) 250000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 3 4), [0, 247, 274, 14, 1, 251, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (115347) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 41, 8, 23, 1, 285, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (247449) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 4 5 7 8), [44, 41, 42, 286, 271, 46, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (23429) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [24, 272, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (474423) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [282, 7, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (48217) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [30, 54, 276], ⟨areaIndex (0, 3, 6), false, ((mkRat (366087) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [278, 9, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (111891) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [41, 276, 289], ⟨areaIndex (0, 4, 9), true, ((mkRat (498089) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 289, 46], ⟨areaIndex (0, 6, 7), true, ((mkRat (433449) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [24, 288, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (208347) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [275, 279, 281], ⟨areaIndex (2, 4, 7), true, ((mkRat (103457) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [280, 285, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (77677) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [36, 285, 290], ⟨areaIndex (3, 6, 8), true, ((mkRat (11357) 40000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [64, 37, 277], ⟨areaIndex (5, 6, 7), false, ((mkRat (120301) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [37, 41, 286], ⟨areaIndex (4, 5, 9), true, ((mkRat (172677) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [281, 64, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (120299) 250000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [45, 286, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (172677) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [49, 18, 7, 2, 8, 274, 25], ⟨areaIndex (3, 4, 5), true, ((mkRat (474429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [49, 18, 7, 2, 264, 283, 108], ⟨areaIndex (3, 5, 9), true, ((mkRat (191263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [54, 305, 273, 9, 54], ⟨areaIndex (0, 4, 5), false, ((mkRat (83077) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [260, 306, 14, 9, 54, 32], ⟨areaIndex (3, 4, 5), false, ((mkRat (673357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [260, 306, 14, 9, 15, 300, 290], ⟨areaIndex (5, 6, 8), true, ((mkRat (121807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [58, 281, 16, 295, 292, 298], ⟨areaIndex (2, 7, 9), true, ((mkRat (120447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 3, 7, false⟩, [261, 46, 16, 289, 294, 299], ⟨areaIndex (3, 7, 9), true, ((mkRat (120557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [308, 37, 284, 30, 8, 273], ⟨areaIndex (0, 4, 6), true, ((mkRat (3153) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [308, 37, 284, 30, 62, 63], ⟨areaIndex (3, 6, 7), false, ((mkRat (545127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, true⟩, [313, 46, 311, 285, 293, 56], ⟨areaIndex (0, 3, 9), false, ((mkRat (154663) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 7, true⟩, [64, 304, 277, 37, 58, 13], ⟨areaIndex (0, 6, 7), false, ((mkRat (14617) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 7, true⟩, [303, 286, 41, 37, 38, 281], ⟨areaIndex (4, 6, 7), true, ((mkRat (33251) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 7, true⟩, [301, 46, 45, 286, 38, 316], ⟨areaIndex (4, 7, 9), true, ((mkRat (166257) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [306, 9, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (377263) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [58, 317, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (168129) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [41, 312, 289], ⟨areaIndex (0, 4, 9), true, ((mkRat (498099) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [275, 310, 317], ⟨areaIndex (2, 4, 7), true, ((mkRat (258691) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [311, 285, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (155383) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [64, 37, 316], ⟨areaIndex (5, 6, 7), false, ((mkRat (481173) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [64, 317, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (481171) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 40, 309], ⟨areaIndex (4, 5, 8), true, ((mkRat (307807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [318, 1, 320, 0, 54], ⟨areaIndex (0, 1, 9), true, ((mkRat (72111) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 14, 9, 320, 314], ⟨areaIndex (0, 4, 5), true, ((mkRat (10713) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 1, 21, 8, 319], ⟨areaIndex (1, 3, 4), true, ((mkRat (397517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [25, 320, 32, 6, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (57671) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [30, 327, 37, 8, 308], ⟨areaIndex (0, 4, 6), true, ((mkRat (157651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [317, 37, 38, 41, 324], ⟨areaIndex (4, 6, 7), true, ((mkRat (166269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [305, 13, 38, 9, 307], ⟨areaIndex (3, 5, 7), true, ((mkRat (130799) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [321, 16, 317, 292, 58], ⟨areaIndex (2, 7, 9), true, ((mkRat (120467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [322, 16, 294, 46, 315], ⟨areaIndex (3, 7, 9), true, ((mkRat (120621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [38, 46, 331, 45, 323], ⟨areaIndex (4, 7, 9), true, ((mkRat (16627) 100000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 7), [287, 294, 38, 5, 321, 9, 54], ⟨areaIndex (2, 5, 7), true, ((mkRat (12487) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [328, 16, 32, 291, 21, 294, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (221041) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [305, 296, 37, 294, 30, 13, 58], ⟨areaIndex (3, 5, 6), true, ((mkRat (68663) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [30, 16, 41, 294, 32, 296, 58], ⟨areaIndex (3, 6, 9), true, ((mkRat (1519) 15625))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [37, 24, 41, 297, 302, 22, 61], ⟨areaIndex (5, 6, 9), true, ((mkRat (159533) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [328, 7, 8, 18, 1, 26, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (93509) 500000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 3 4), [0, 302, 328, 14, 1, 306, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (230953) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 41, 8, 23, 1, 339, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (4949) 20000))⟩⟩,
    ⟨.relation (.six 6 9 4 5 7 8), [44, 41, 42, 340, 325, 46, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (46871) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [24, 326, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (118611) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [336, 7, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (6028) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [30, 54, 330], ⟨areaIndex (0, 3, 6), false, ((mkRat (732163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [332, 9, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (223799) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [41, 330, 343], ⟨areaIndex (0, 4, 9), true, ((mkRat (498101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 343, 46], ⟨areaIndex (0, 6, 7), true, ((mkRat (8669) 20000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [24, 342, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (416953) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [329, 333, 335], ⟨areaIndex (2, 4, 7), true, ((mkRat (517421) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [334, 339, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (310837) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [36, 339, 344], ⟨areaIndex (3, 6, 8), true, ((mkRat (141979) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [64, 37, 331], ⟨areaIndex (5, 6, 7), false, ((mkRat (481159) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [37, 41, 340], ⟨areaIndex (4, 5, 9), true, ((mkRat (345533) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [335, 64, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (240579) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [45, 340, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (345533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [49, 18, 7, 2, 8, 328, 25], ⟨areaIndex (3, 4, 5), true, ((mkRat (237219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [49, 18, 7, 2, 318, 337, 108], ⟨areaIndex (3, 5, 9), true, ((mkRat (38259) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [54, 359, 327, 9, 54], ⟨areaIndex (0, 4, 5), false, ((mkRat (25961) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [314, 360, 14, 9, 54, 32], ⟨areaIndex (3, 4, 5), false, ((mkRat (673347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [314, 360, 14, 9, 15, 354, 344], ⟨areaIndex (5, 6, 8), true, ((mkRat (121817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [58, 335, 16, 349, 346, 352], ⟨areaIndex (2, 7, 9), true, ((mkRat (60243) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 3, 7, false⟩, [315, 46, 16, 343, 348, 353], ⟨areaIndex (3, 7, 9), true, ((mkRat (120637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [362, 37, 338, 30, 8, 327], ⟨areaIndex (0, 4, 6), true, ((mkRat (157653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [362, 37, 338, 30, 62, 63], ⟨areaIndex (3, 6, 7), false, ((mkRat (272563) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 0, 3, true⟩, [367, 46, 365, 339, 347, 56], ⟨areaIndex (0, 3, 9), false, ((mkRat (309323) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 7, true⟩, [64, 358, 331, 37, 58, 13], ⟨areaIndex (0, 6, 7), false, ((mkRat (292309) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 7, true⟩, [357, 340, 41, 37, 38, 335], ⟨areaIndex (4, 6, 7), true, ((mkRat (41569) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 7, true⟩, [355, 46, 45, 340, 38, 370], ⟨areaIndex (4, 7, 9), true, ((mkRat (41569) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [360, 9, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (75459) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [58, 371, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (672497) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [41, 366, 343], ⟨areaIndex (0, 4, 9), true, ((mkRat (498103) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [329, 364, 371], ⟨areaIndex (2, 4, 7), true, ((mkRat (258723) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [365, 339, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (310853) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [64, 37, 370], ⟨areaIndex (5, 6, 7), false, ((mkRat (7518) 15625))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [64, 371, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (7518) 15625))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 40, 363], ⟨areaIndex (4, 5, 8), true, ((mkRat (307817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [372, 1, 374, 0, 54], ⟨areaIndex (0, 1, 9), true, ((mkRat (288449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 14, 9, 374, 368], ⟨areaIndex (0, 4, 5), true, ((mkRat (214263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 1, 21, 8, 373], ⟨areaIndex (1, 3, 4), true, ((mkRat (397529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [25, 374, 32, 6, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (46137) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [30, 381, 37, 8, 362], ⟨areaIndex (0, 4, 6), true, ((mkRat (78827) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [371, 37, 38, 41, 378], ⟨areaIndex (4, 6, 7), true, ((mkRat (166279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [359, 13, 38, 9, 361], ⟨areaIndex (3, 5, 7), true, ((mkRat (52321) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [375, 16, 371, 346, 58], ⟨areaIndex (2, 7, 9), true, ((mkRat (120491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [376, 16, 348, 46, 369], ⟨areaIndex (3, 7, 9), true, ((mkRat (120653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [38, 46, 385, 45, 377], ⟨areaIndex (4, 7, 9), true, ((mkRat (166279) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 7), [341, 348, 38, 5, 375, 9, 54], ⟨areaIndex (2, 5, 7), true, ((mkRat (199807) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [382, 16, 32, 345, 21, 348, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (44211) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [30, 16, 41, 348, 32, 350, 58], ⟨areaIndex (3, 6, 9), true, ((mkRat (97219) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [37, 24, 41, 351, 356, 22, 61], ⟨areaIndex (5, 6, 9), true, ((mkRat (79807) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [382, 7, 8, 18, 1, 26, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (9351) 50000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 3 4), [0, 356, 382, 14, 1, 360, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (28881) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 41, 8, 23, 1, 392, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (247451) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 4 5 7 8), [44, 41, 42, 393, 379, 46, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (46877) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [24, 380, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (474449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [390, 7, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (385807) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [386, 9, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (89521) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [41, 384, 396], ⟨areaIndex (0, 4, 9), true, ((mkRat (99621) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [16, 396, 46], ⟨areaIndex (0, 6, 7), true, ((mkRat (433451) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [24, 395, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (52131) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [383, 387, 389], ⟨areaIndex (2, 4, 7), true, ((mkRat (103491) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [388, 392, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (38859) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [36, 392, 397], ⟨areaIndex (3, 6, 8), true, ((mkRat (283973) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [64, 37, 385], ⟨areaIndex (5, 6, 7), false, ((mkRat (481149) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [37, 41, 393], ⟨areaIndex (4, 5, 9), true, ((mkRat (172807) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [389, 64, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (481149) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [45, 393, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (172807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [49, 18, 7, 2, 8, 382, 25], ⟨areaIndex (3, 4, 5), true, ((mkRat (11861) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [49, 18, 7, 2, 372, 391, 108], ⟨areaIndex (3, 5, 9), true, ((mkRat (23913) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [54, 411, 381, 9, 54], ⟨areaIndex (0, 4, 5), false, ((mkRat (207687) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [368, 412, 14, 9, 15, 406, 397], ⟨areaIndex (5, 6, 8), true, ((mkRat (121821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [58, 389, 16, 401, 399, 404], ⟨areaIndex (2, 7, 9), true, ((mkRat (7531) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 3, 7, false⟩, [369, 46, 16, 396, 400, 405], ⟨areaIndex (3, 7, 9), true, ((mkRat (120657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 7, true⟩, [64, 410, 385, 37, 58, 13], ⟨areaIndex (0, 6, 7), false, ((mkRat (146151) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 7, true⟩, [409, 393, 41, 37, 38, 389], ⟨areaIndex (4, 6, 7), true, ((mkRat (166281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [409, 393, 41, 37, 42, 44, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (128951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 7, true⟩, [407, 46, 45, 393, 38, 418], ⟨areaIndex (4, 7, 9), true, ((mkRat (166281) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [412, 9, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (47163) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [58, 420, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (168123) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [383, 415, 420], ⟨areaIndex (2, 4, 7), true, ((mkRat (258731) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [416, 392, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (77719) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [64, 37, 418], ⟨areaIndex (5, 6, 7), false, ((mkRat (481147) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [64, 420, 45], ⟨areaIndex (4, 5, 9), false, ((mkRat (481147) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 40, 414], ⟨areaIndex (4, 5, 8), true, ((mkRat (307821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 1, 21, 8, 422], ⟨areaIndex (1, 3, 4), true, ((mkRat (99383) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [25, 401, 32, 6, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (115343) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 7, 9⟩), [420, 37, 38, 41, 426], ⟨areaIndex (4, 6, 7), true, ((mkRat (83141) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [411, 13, 38, 9, 413], ⟨areaIndex (3, 5, 7), true, ((mkRat (261607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [423, 16, 420, 399, 58], ⟨areaIndex (2, 7, 9), true, ((mkRat (120497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [424, 16, 400, 46, 417], ⟨areaIndex (3, 7, 9), true, ((mkRat (6033) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [38, 46, 430, 45, 425], ⟨areaIndex (4, 7, 9), true, ((mkRat (83141) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 7), [394, 400, 38, 5, 423, 9, 54], ⟨areaIndex (2, 5, 7), true, ((mkRat (199811) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [428, 16, 32, 398, 21, 400, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (110529) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [30, 16, 41, 400, 32, 402, 58], ⟨areaIndex (3, 6, 9), true, ((mkRat (4861) 50000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [37, 24, 41, 403, 408, 22, 61], ⟨areaIndex (5, 6, 9), true, ((mkRat (159647) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [32, 7, 401, 26, 421, 394, 54], ⟨areaIndex (2, 5, 9), true, ((mkRat (127731) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 3 4), [0, 408, 428, 14, 1, 412, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (23109) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [435, 7, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (385811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [439, 7, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (313731) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [431, 9, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (447607) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [434, 58, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (672491) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [430, 19, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (176141) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [24, 440, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (41709) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [429, 432, 434], ⟨areaIndex (2, 4, 7), true, ((mkRat (103493) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [433, 437, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (1943) 6250))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [64, 37, 430], ⟨areaIndex (5, 6, 7), false, ((mkRat (240573) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [37, 41, 438], ⟨areaIndex (4, 5, 9), true, ((mkRat (345647) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [45, 438, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (345647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [49, 18, 7, 2, 8, 428, 25], ⟨areaIndex (3, 4, 5), true, ((mkRat (474441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [49, 18, 7, 2, 421, 436, 108], ⟨areaIndex (3, 5, 9), true, ((mkRat (95653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [54, 452, 381, 9, 54], ⟨areaIndex (0, 4, 5), false, ((mkRat (415373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, false⟩, [58, 434, 16, 401, 51, 61], ⟨areaIndex (1, 4, 9), false, ((mkRat (76819) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [58, 434, 16, 401, 441, 447], ⟨areaIndex (2, 7, 9), true, ((mkRat (120499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 3, 7, false⟩, [417, 46, 16, 396, 443, 448], ⟨areaIndex (3, 7, 9), true, ((mkRat (120661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 4, false⟩, [455, 41, 23, 19, 1, 444], ⟨areaIndex (0, 4, 6), false, ((mkRat (81079) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 7, true⟩, [64, 451, 430, 37, 58, 13], ⟨areaIndex (0, 6, 7), false, ((mkRat (2923) 5000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 8, true⟩, [449, 46, 45, 438, 427, 40, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (67261) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [453, 9, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (188653) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [429, 456, 434], ⟨areaIndex (2, 4, 7), true, ((mkRat (517467) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [32, 36, 460], ⟨areaIndex (3, 4, 8), true, ((mkRat (160261) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [457, 437, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (310881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [452, 13, 38, 9, 454], ⟨areaIndex (3, 5, 7), true, ((mkRat (32701) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [464, 16, 443, 46, 459], ⟨areaIndex (3, 7, 9), true, ((mkRat (60331) 500000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [37, 24, 41, 446, 450, 22, 61], ⟨areaIndex (5, 6, 9), true, ((mkRat (159661) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 3 4), [0, 450, 428, 14, 1, 453, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (231107) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [465, 9, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (55951) 125000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [24, 468, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (417107) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 466, 434], ⟨areaIndex (3, 4, 7), true, ((mkRat (47493) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [37, 41, 467], ⟨areaIndex (4, 5, 9), true, ((mkRat (345661) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 7), [394, 469, 38, 5, 462, 9, 54], ⟨areaIndex (2, 5, 7), true, ((mkRat (49953) 250000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 9), [37, 24, 41, 470, 472, 22, 61], ⟨areaIndex (5, 6, 9), true, ((mkRat (159667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [473, 7, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (96453) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [37, 41, 474], ⟨areaIndex (4, 5, 9), true, ((mkRat (345667) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 475 (0, 2, 7) true, [((mkRat (-96453) 250000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 469 (0, 3, 7) true, [((mkRat (-55951) 125000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 10 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 35 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 463 (3, 4, 8) false, [((mkRat (-660261) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 42 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 445 (1, 4, 7) false, [((mkRat (-176141) 500000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 7 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 466 (3, 7, 9) true, [((mkRat (-60331) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 442 (0, 2, 9) true, [((mkRat (-313731) 1000000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 21 (1, 4, 9) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 37 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 9 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 13 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 402 (0, 6, 7) false, [((mkRat (-433451) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 22 (1, 6, 7) false, [((mkRat (-93) 1000), []), (1, [0, 6]), (-1, [0, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 461 (0, 3, 9) true, [((mkRat (-188653) 500000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 458 (0, 4, 6) false, [((mkRat (81079) 250000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 401 (0, 4, 9) false, [((mkRat (-99621) 200000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 444 (0, 4, 9) false, [((mkRat (672491) 1000000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.endpoint 38 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 476 (4, 5, 9) true, [((mkRat (-345667) 1000000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 430 (4, 6, 7) true, [((mkRat (-83141) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 46 (6, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [6, 13]), (1, [7, 8]), (-1, [7, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 471 (3, 4, 7) false, [((mkRat (-172493) 125000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 419 (6, 7, 8) true, [((mkRat (-128951) 1000000), []), (1, [6, 9]), (-1, [6, 11]), (-1, [7, 8]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩],
    [⟨0, 2, true, ((mkRat (26383) 200000))⟩,
    ⟨1, 9, true, ((mkRat (547253) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (286237) 500000))⟩,
    ⟨3, 11, true, ((mkRat (94903) 125000))⟩,
    ⟨4, 3, true, ((mkRat (26383) 200000))⟩,
    ⟨5, 10, false, ((mkRat (174969) 200000))⟩,
    ⟨6, 10, true, ((mkRat (501143) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (43741) 50000))⟩,
    ⟨8, 0, false, ((mkRat (665773) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (42649) 100000))⟩,
    ⟨10, 1, true, ((mkRat (503983) 1000000))⟩,
    ⟨10, 5, true, ((mkRat (26383) 200000))⟩,
    ⟨11, 12, false, ((mkRat (837581) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (44501) 100000))⟩,
    ⟨13, 12, true, ((mkRat (535827) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (263819) 1000000))⟩,
    ⟨15, 2, false, ((mkRat (369659) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (249041) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (3653) 6250))⟩,
    ⟨18, 7, true, ((mkRat (305581) 500000))⟩,
    ⟨19, 13, true, ((mkRat (447989) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (481857) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (557201) 1000000))⟩,
    ⟨22, 12, false, ((mkRat (815061) 1000000))⟩,
    ⟨23, 3, false, ((mkRat (192367) 1000000))⟩,
    ⟨23, 5, false, ((mkRat (3673) 20000))⟩,
    ⟨23, 8, true, ((mkRat (189653) 200000))⟩,
    ⟨24, 12, true, ((mkRat (565627) 1000000))⟩,
    ⟨25, 7, false, ((mkRat (789429) 1000000))⟩,
    ⟨26, 13, false, ((mkRat (727041) 1000000))⟩,
    ⟨27, 0, true, ((mkRat (503983) 1000000))⟩,
    ⟨27, 1, false, ((mkRat (665773) 1000000))⟩,
    ⟨28, 10, false, ((mkRat (13669) 15625))⟩,
    ⟨0, 2, true, ((mkRat (139687) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (289747) 500000))⟩,
    ⟨2, 9, true, ((mkRat (145017) 250000))⟩,
    ⟨3, 11, true, ((mkRat (764003) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (139687) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (873493) 1000000))⟩,
    ⟨29, 9, true, ((mkRat (581321) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (512251) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (54579) 62500))⟩,
    ⟨8, 0, false, ((mkRat (663533) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (196627) 500000))⟩,
    ⟨10, 1, true, ((mkRat (253199) 500000))⟩,
    ⟨10, 5, true, ((mkRat (139687) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (117807) 250000))⟩,
    ⟨14, 6, true, ((mkRat (34319) 125000))⟩,
    ⟨15, 2, false, ((mkRat (363997) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (258181) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (77277) 125000))⟩,
    ⟨20, 6, false, ((mkRat (476177) 1000000))⟩,
    ⟨22, 12, false, ((mkRat (16247) 20000))⟩,
    ⟨23, 3, false, ((mkRat (182111) 1000000))⟩,
    ⟨23, 5, false, ((mkRat (87931) 500000))⟩,
    ⟨23, 8, true, ((mkRat (38553) 40000))⟩,
    ⟨23, 9, true, ((mkRat (305313) 500000))⟩,
    ⟨24, 12, true, ((mkRat (289537) 500000))⟩,
    ⟨25, 7, false, ((mkRat (196713) 250000))⟩,
    ⟨26, 13, false, ((mkRat (180679) 250000))⟩,
    ⟨27, 0, true, ((mkRat (253199) 500000))⟩,
    ⟨27, 1, false, ((mkRat (663533) 1000000))⟩,
    ⟨28, 10, false, ((mkRat (109153) 125000))⟩,
    ⟨30, 9, false, ((mkRat (436609) 500000))⟩,
    ⟨0, 2, true, ((mkRat (70079) 500000))⟩,
    ⟨3, 11, true, ((mkRat (191449) 250000))⟩,
    ⟨4, 0, true, ((mkRat (510677) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (70079) 500000))⟩,
    ⟨5, 10, false, ((mkRat (174627) 200000))⟩,
    ⟨6, 10, true, ((mkRat (256463) 500000))⟩,
    ⟨7, 9, false, ((mkRat (873121) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (766407) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (655977) 1000000))⟩,
    ⟨9, 1, true, ((mkRat (101633) 200000))⟩,
    ⟨9, 4, false, ((mkRat (23779) 62500))⟩,
    ⟨10, 1, true, ((mkRat (528823) 1000000))⟩,
    ⟨10, 5, true, ((mkRat (70079) 500000))⟩,
    ⟨31, 11, true, ((mkRat (394853) 500000))⟩,
    ⟨12, 13, true, ((mkRat (236409) 500000))⟩,
    ⟨14, 6, true, ((mkRat (138787) 500000))⟩,
    ⟨15, 2, false, ((mkRat (160473) 500000))⟩,
    ⟨16, 4, true, ((mkRat (16327) 62500))⟩,
    ⟨18, 7, true, ((mkRat (31571) 50000))⟩,
    ⟨20, 6, false, ((mkRat (467611) 1000000))⟩,
    ⟨22, 12, false, ((mkRat (402053) 500000))⟩,
    ⟨23, 3, false, ((mkRat (181043) 1000000))⟩,
    ⟨23, 5, false, ((mkRat (17501) 100000))⟩,
    ⟨23, 8, true, ((mkRat (241287) 250000))⟩,
    ⟨23, 9, true, ((mkRat (125123) 200000))⟩,
    ⟨24, 12, true, ((mkRat (290607) 500000))⟩,
    ⟨25, 7, false, ((mkRat (786337) 1000000))⟩,
    ⟨26, 13, false, ((mkRat (90107) 125000))⟩,
    ⟨27, 0, true, ((mkRat (528823) 1000000))⟩,
    ⟨27, 1, false, ((mkRat (655977) 1000000))⟩,
    ⟨28, 10, false, ((mkRat (436559) 500000))⟩],
    [((mkRat (528823) 1000000), (mkRat (655977) 1000000)), ((mkRat (528823) 1000000), (mkRat (655977) 1000000)), ((mkRat (70079) 500000), (mkRat (160473) 500000)), ((mkRat (70079) 500000), (mkRat (181043) 1000000)), ((mkRat (16327) 62500), (mkRat (23779) 62500)), ((mkRat (70079) 500000), (mkRat (17501) 100000)), ((mkRat (138787) 500000), (mkRat (467611) 1000000)), ((mkRat (31571) 50000), (mkRat (786337) 1000000)), ((mkRat (241287) 250000), 1), ((mkRat (125123) 200000), (mkRat (873121) 1000000)), ((mkRat (256463) 500000), (mkRat (436559) 500000)), ((mkRat (394853) 500000), 1), ((mkRat (290607) 500000), (mkRat (402053) 500000)), ((mkRat (236409) 500000), (mkRat (90107) 125000))]⟩⟩

def bittt_node_rpmpmmpppmmmppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-240671059997) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-53685848931) 250000000000)),
    .box (0, 4, 5) false ((mkRat (-22954766457) 100000000000)),
    .box (0, 4, 6) false ((mkRat (-135213190509) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-56338508399) 125000000000)),
    .box (0, 5, 8) true ((mkRat (-13373024153) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-52222984947) 200000000000)),
    .box (1, 3, 5) false ((mkRat (-2574249493) 12500000000)),
    .box (1, 3, 9) true ((mkRat (-5782853817) 500000000000)),
    .box (1, 5, 6) true ((mkRat (-12416087961) 100000000000)),
    .box (1, 5, 7) true ((mkRat (-91691769267) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-124815437347) 500000000000)),
    .box (1, 5, 9) true ((mkRat (-92166591331) 500000000000)),
    .box (1, 6, 9) false ((mkRat (50084565111) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (4009654233) 250000000000)),
    .box (2, 4, 5) true ((mkRat (-1606774767) 20000000000)),
    .box (2, 4, 6) false ((mkRat (1963004343) 25000000000)),
    .box (2, 4, 9) false ((mkRat (-37448586003) 250000000000)),
    .box (2, 5, 6) false ((mkRat (-4970575229) 100000000000)),
    .box (2, 5, 7) false ((mkRat (-30794011027) 200000000000)),
    .box (2, 5, 8) false ((mkRat (-28594464621) 250000000000)),
    .box (2, 5, 9) false ((mkRat (-968622793) 12500000000)),
    .box (2, 6, 7) false ((mkRat (-31306134791) 100000000000)),
    .box (2, 6, 8) false ((mkRat (-35839084383) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (-30273922257) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (34053054393) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-62841982491) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-9654073341) 31250000000)),
    .box (3, 5, 9) false ((mkRat (-3833692443) 31250000000)),
    .box (3, 6, 8) false ((mkRat (-11441405853) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-114443710573) 200000000000)),
    .box (4, 5, 9) true ((mkRat (-56251477917) 250000000000)),
    .box (4, 6, 7) true ((mkRat (-10735269393) 200000000000)),
    .box (4, 6, 9) true ((mkRat (39194989659) 500000000000)),
    .box (5, 6, 7) false ((mkRat (-177198851491) 1000000000000)),
    .box (6, 7, 9) false ((mkRat (16916852499) 250000000000)),
    .box (6, 8, 9) false ((mkRat (9142579797) 500000000000)),
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .capacity ⟨(1, 4, 7), [6], 9, ((1, 7, 9), false)⟩ false ((mkRat (28600676679) 62500000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (1969468101) 3125000000)),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false),
    .capacity ⟨(0, 2, 8), [5], 9, ((2, 8, 9), false)⟩ true ((mkRat (655977) 1000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (528823) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (8634093121) 62500000000))),
    (.floor (0, 1, 7) false, ((mkRat (127598115201) 250000000000))),
    (.floor (0, 1, 9) false, ((mkRat (153679665561) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (528823) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (208807348019) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (470947486661) 500000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 6) true, ((mkRat (240671059997) 500000000000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (22954766457) 100000000000))),
    (.floor (0, 4, 7) false, ((mkRat (807075554797) 1000000000000))),
    (.floor (0, 4, 9) false, ((mkRat (56338508399) 125000000000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (54773539859) 200000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (28078914831) 50000000000))),
    (.floor (1, 3, 4) true, ((mkRat (195490137449) 500000000000))),
    (.floor (1, 4, 5) false, ((mkRat (78640594561) 500000000000))),
    (.floor (1, 4, 7) false, ((mkRat (73180177303) 250000000000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 6) true, ((mkRat (30453000561) 125000000000))),
    (.floor (2, 3, 9) true, ((mkRat (5755942839) 50000000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (62841982491) 125000000000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (430305824529) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (655977) 1000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (655977) 1000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (655977) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (245088933759) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (92230973327) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (232027329423) 250000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (90204933759) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (91231505283) 100000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (108308415519) 200000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (28600676679) 62500000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (59591747709) 100000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (238139539281) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (162105714693) 200000000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (485057004537) 1000000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (361983258459) 500000000000))),
    (.cap (5, 6, 7) false .box, ((mkRat (237872858007) 500000000000)))], #[⟨.relation (.fan (0, 1, 7) 9), [52, 28, 19], ⟨areaIndex (0, 1, 9), false, ((mkRat (469977) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [58, 46, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (181579) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [30, 32, 37], ⟨areaIndex (2, 3, 4), true, ((mkRat (53703) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [61, 32, 37], ⟨areaIndex (2, 3, 6), false, ((mkRat (204959) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [31, 35, 42], ⟨areaIndex (2, 3, 8), true, ((mkRat (150559) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [62, 35, 42], ⟨areaIndex (2, 3, 9), false, ((mkRat (7257) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [6, 16, 7, 14, 57], ⟨areaIndex (0, 2, 7), true, ((mkRat (344323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 16, 10, 14, 57], ⟨areaIndex (0, 3, 7), true, ((mkRat (45079) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 17, 10, 15, 57], ⟨areaIndex (0, 3, 9), true, ((mkRat (179469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 5⟩), [20, 7, 21, 6, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (173481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [38, 0, 23, 74, 54], ⟨areaIndex (1, 3, 7), true, ((mkRat (330279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [32, 9, 37, 6, 61], ⟨areaIndex (0, 4, 6), true, ((mkRat (229523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 6⟩), [32, 23, 37, 20, 61], ⟨areaIndex (1, 4, 6), true, ((mkRat (103757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 7⟩), [33, 37, 32, 38, 61], ⟨areaIndex (4, 6, 7), true, ((mkRat (18981) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 7⟩), [76, 16, 43, 7, 57], ⟨areaIndex (2, 5, 7), true, ((mkRat (22359) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [36, 16, 43, 10, 57], ⟨areaIndex (3, 5, 7), true, ((mkRat (154227) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 5, 6, 9⟩), [82, 48, 40, 47, 66], ⟨areaIndex (3, 7, 9), true, ((mkRat (114837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [43, 48, 80, 47, 66], ⟨areaIndex (4, 7, 9), true, ((mkRat (41337) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 4, 8⟩), [34, 42, 35, 39, 72], ⟨areaIndex (4, 8, 9), true, ((mkRat (119181) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [20, 10, 24, 5, 21, 9, 51], ⟨areaIndex (2, 4, 5), true, ((mkRat (9733) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [40, 1, 26, 9, 77, 78, 58], ⟨areaIndex (1, 3, 6), true, ((mkRat (51887) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 8 9), [71, 19, 42, 73, 35, 74, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (35121) 100000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [69, 18, 37, 8, 32, 12, 70], ⟨areaIndex (0, 4, 8), true, ((mkRat (349667) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [9, 28, 39, 3, 75, 25, 68], ⟨areaIndex (1, 3, 7), true, ((mkRat (66123) 200000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 4 6), [69, 26, 37, 22, 32, 90, 60], ⟨areaIndex (2, 3, 6), true, ((mkRat (33579) 125000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 6 9), [32, 28, 44, 22, 34, 26, 60], ⟨areaIndex (2, 6, 9), true, ((mkRat (18973) 100000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 9), [10, 34, 17, 69, 75, 86, 53], ⟨areaIndex (3, 5, 9), true, ((mkRat (103489) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [23, 7, 9, 21, 1, 29, 51], ⟨areaIndex (2, 4, 5), true, ((mkRat (4043) 20000))⟩⟩,
    ⟨.relation (.six 4 6 0 1 7 9), [3, 44, 28, 78, 19, 79, 67], ⟨areaIndex (4, 6, 7), true, ((mkRat (166947) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 44, 9, 27, 1, 41, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (13427) 50000))⟩⟩,
    ⟨.relation (.six 6 9 0 4 7 8), [45, 96, 88, 44, 89, 48, 58], ⟨areaIndex (6, 8, 9), true, ((mkRat (4941) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 85, 9, 35, 6, 42, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (124061) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [81, 7, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (40959) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [82, 10, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (247227) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [93, 10, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (196489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [42, 56, 98], ⟨areaIndex (0, 3, 9), false, ((mkRat (146747) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [44, 78, 96], ⟨areaIndex (0, 4, 9), true, ((mkRat (591063) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [84, 103, 19], ⟨areaIndex (0, 4, 7), true, ((mkRat (849411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [19, 96, 48], ⟨areaIndex (0, 6, 7), true, ((mkRat (22727) 50000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [19, 98, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (217061) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [37, 87, 79], ⟨areaIndex (1, 3, 4), true, ((mkRat (80861) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [95, 79, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (45463) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 9)), [44, 79, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (289757) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [91, 32, 37], ⟨areaIndex (2, 3, 4), true, ((mkRat (56829) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [32, 92, 44], ⟨areaIndex (2, 4, 9), true, ((mkRat (37573) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 83, 84], ⟨areaIndex (3, 4, 7), true, ((mkRat (74637) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [42, 41, 97], ⟨areaIndex (3, 6, 8), true, ((mkRat (14241) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [50, 21, 7, 2, 9, 107, 110], ⟨areaIndex (3, 4, 5), true, ((mkRat (67081) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [50, 21, 7, 2, 103, 109, 111], ⟨areaIndex (4, 5, 9), true, ((mkRat (382477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [52, 28, 19, 4, 1, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (640447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 4, false⟩, [52, 28, 19, 4, 6, 20, 63], ⟨areaIndex (2, 4, 9), false, ((mkRat (233453) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 7, true⟩, [52, 28, 19, 4, 104, 108], ⟨areaIndex (4, 7, 9), true, ((mkRat (171987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 7, false⟩, [53, 94, 13, 7, 99, 33], ⟨areaIndex (2, 5, 7), true, ((mkRat (56153) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, false⟩, [54, 114, 13, 10, 55, 104], ⟨areaIndex (0, 5, 7), false, ((mkRat (11461) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [54, 114, 13, 10, 101, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (111969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, true⟩, [54, 37, 78, 11, 100, 58], ⟨areaIndex (0, 6, 7), false, ((mkRat (248207) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [54, 37, 78, 11, 104, 112], ⟨areaIndex (4, 6, 7), true, ((mkRat (41987) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 5, 7, true⟩, [54, 37, 78, 11, 120, 82, 65], ⟨areaIndex (5, 6, 7), false, ((mkRat (107743) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [102, 121, 17, 10, 18, 113, 97], ⟨areaIndex (5, 6, 8), true, ((mkRat (124313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 7, false⟩, [58, 123, 105, 78, 99, 33], ⟨areaIndex (2, 6, 7), true, ((mkRat (42117) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 4, 7, false⟩, [58, 123, 105, 78, 58], ⟨areaIndex (4, 6, 7), false, ((mkRat (228253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 5, 7, false⟩, [58, 123, 105, 78, 16, 43], ⟨areaIndex (5, 6, 7), true, ((mkRat (362889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, false⟩, [58, 118, 19, 103, 6, 99], ⟨areaIndex (0, 2, 9), true, ((mkRat (319269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, true⟩, [116, 44, 96, 78, 1, 109], ⟨areaIndex (1, 4, 6), true, ((mkRat (117347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 4, false⟩, [116, 44, 96, 78, 6, 117], ⟨areaIndex (2, 4, 6), false, ((mkRat (63271) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 9, false⟩, [116, 44, 96, 78, 129, 111], ⟨areaIndex (2, 6, 9), true, ((mkRat (40781) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 4, 7, true⟩, [116, 44, 96, 78, 104, 118], ⟨areaIndex (4, 6, 7), true, ((mkRat (9249) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [116, 44, 96, 78, 106, 45, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (71267) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 2, 4, false⟩, [122, 48, 19, 96, 6, 131, 63], ⟨areaIndex (2, 4, 9), false, ((mkRat (43147) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 2, 7, false⟩, [122, 48, 19, 96, 99, 126], ⟨areaIndex (2, 7, 9), true, ((mkRat (155637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 5, 7, true⟩, [122, 48, 19, 96, 120, 124], ⟨areaIndex (5, 7, 9), false, ((mkRat (18931) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 6), 9, 7, 8, false⟩, [122, 48, 19, 96, 106, 134], ⟨areaIndex (7, 8, 9), true, ((mkRat (1688) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [60, 133, 26, 130, 21, 94, 119], ⟨areaIndex (2, 5, 6), true, ((mkRat (37233) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 5, false⟩, [135, 44, 132, 32, 94, 115], ⟨areaIndex (4, 5, 6), true, ((mkRat (126011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 5, 7, true⟩, [135, 44, 132, 32, 119, 65, 137], ⟨areaIndex (5, 6, 7), false, ((mkRat (198053) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 9, 5, 6, true⟩, [64, 138, 35, 136, 139, 128, 125], ⟨areaIndex (5, 6, 9), true, ((mkRat (87769) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 6), 9, 4, 6, true⟩, [141, 48, 47, 142, 140, 127], ⟨areaIndex (4, 6, 9), false, ((mkRat (91487) 1000000))⟩⟩]⟩, .interval 44 143⟩

def bittt_node_rpmpmmpppmmmppmStage0Input : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104801) 1000000), (mkRat (24659) 62500)), ((mkRat (104801) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (623457) 1000000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (232149) 1000000), (mkRat (32731) 50000)), ((mkRat (178243) 500000), (mkRat (838997) 1000000)), ((mkRat (28341) 31250), 1), ((mkRat (225527) 500000), (mkRat (880041) 1000000)), ((mkRat (449519) 1000000), (mkRat (880043) 1000000)), ((mkRat (148221) 200000), 1), ((mkRat (469191) 1000000), (mkRat (54431) 62500)), ((mkRat (367599) 1000000), (mkRat (847289) 1000000))]

def bittt_node_rpmpmmpppmmmppmStage0Facts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmpmmpppmmmppmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmppmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmppmStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmmppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmStage0Facts0
theorem bittt_node_rpmpmmpppmmmppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts0 bittt_node_rpmpmmpppmmmppmStage0SignData1 = some bittt_node_rpmpmmpppmmmppmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmppmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmppmStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmmppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmStage0Facts1
theorem bittt_node_rpmpmmpppmmmppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts1 bittt_node_rpmpmmpppmmmppmStage0SignData2 = some bittt_node_rpmpmmpppmmmppmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmppmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmppmStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmmppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmStage0Facts2
theorem bittt_node_rpmpmmpppmmmppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts2 bittt_node_rpmpmmpppmmmppmStage0SignData3 = some bittt_node_rpmpmmpppmmmppmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmppmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmppmStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmmppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmStage0Facts3
theorem bittt_node_rpmpmmpppmmmppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts3 bittt_node_rpmpmmpppmmmppmStage0SignData4 = some bittt_node_rpmpmmpppmmmppmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmppmStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpppmmmppmStage0Facts5 : List SFact := bittt_node_rpmpmmpppmmmppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmStage0Facts4
theorem bittt_node_rpmpmmpppmmmppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts4 bittt_node_rpmpmmpppmmmppmStage0SignData5 = some bittt_node_rpmpmmpppmmmppmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0SignData6 : List SignStep := (bittt_node_rpmpmmpppmmmppmStage0.signs.drop 40).take 1
def bittt_node_rpmpmmpppmmmppmStage0Facts6 : List SFact := bittt_node_rpmpmmpppmmmppmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmStage0Facts5
theorem bittt_node_rpmpmmpppmmmppmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmppmStage0SignData6 = some bittt_node_rpmpmmpppmmmppmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts0 bittt_node_rpmpmmpppmmmppmStage0.signs = some bittt_node_rpmpmmpppmmmppmStage0Facts6 := by
  let chunks := bittt_node_rpmpmmpppmmmppmStage0SignData1 ++ (bittt_node_rpmpmmpppmmmppmStage0SignData2 ++ (bittt_node_rpmpmmpppmmmppmStage0SignData3 ++ (bittt_node_rpmpmmpppmmmppmStage0SignData4 ++ (bittt_node_rpmpmmpppmmmppmStage0SignData5 ++ (bittt_node_rpmpmmpppmmmppmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts0 steps = some bittt_node_rpmpmmpppmmmppmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmppmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppmStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppmStage0Signs5_checked (bittt_node_rpmpmmpppmmmppmStage0Signs6_checked))))))

theorem bittt_node_rpmpmmpppmmmppmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Seeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage0.area.seeds (64,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Seeds_checked : bittt_node_rpmpmmpppmmmppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppmStage0Seeds0_checked, bittt_node_rpmpmmpppmmmppmStage0Seeds1_checked, bittt_node_rpmpmmpppmmmppmStage0Seeds2_checked, bittt_node_rpmpmmpppmmmppmStage0Seeds3_checked, bittt_node_rpmpmmpppmmmppmStage0Seeds4_checked, bittt_node_rpmpmmpppmmmppmStage0Seeds5_checked, bittt_node_rpmpmmpppmmmppmStage0Seeds6_checked, bittt_node_rpmpmmpppmmmppmStage0Seeds7_checked, bittt_node_rpmpmmpppmmmppmStage0Seeds8_checked]

def bittt_node_rpmpmmpppmmmppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (445989) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (12639774249) 31250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (57259543297) 62500000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (7263635703) 40000000000))⟩,
    ⟨47, true, ((mkRat (719888326803) 1000000000000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (35813818979) 250000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (22928024947) 125000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (887293) 1000000))⟩,
    ⟨14, false, ((mkRat (188564846481) 1000000000000))⟩,
    ⟨24, false, ((mkRat (887293) 1000000))⟩,
    ⟨34, false, ((mkRat (989016750399) 1000000000000))⟩,
    ⟨35, false, ((mkRat (92424912647) 500000000000))⟩,
    ⟨37, false, ((mkRat (24531116109) 31250000000))⟩,
    ⟨45, false, ((mkRat (4775231701) 7812500000))⟩,
    ⟨47, false, ((mkRat (476364544873) 500000000000))⟩,
    ⟨48, false, ((mkRat (160474890979) 200000000000))⟩,
    ⟨134, false, ((mkRat (156629812549) 250000000000))⟩,
    ⟨147, false, ((mkRat (110696036587) 200000000000))⟩,
    ⟨247, false, ((mkRat (213567607177) 250000000000))⟩,
    ⟨347, false, ((mkRat (17349851819) 25000000000))⟩,
    ⟨348, false, ((mkRat (346997931579) 500000000000))⟩,
    ⟨457, false, ((mkRat (776226707577) 1000000000000))⟩,
    ⟨567, false, ((mkRat (570698819127) 1000000000000))⟩,
    ⟨345, false, ((mkRat (357213) 500000))⟩,
    ⟨357, false, ((mkRat (149749) 250000))⟩,
    ⟨49, false, ((mkRat (76673) 100000))⟩,
    ⟨45, true, ((mkRat (7753) 40000))⟩,
    ⟨134, true, ((mkRat (86163) 250000))⟩,
    ⟨46, true, ((mkRat (14449) 100000))⟩,
    ⟨467, true, ((mkRat (126659) 1000000))⟩,
    ⟨357, true, ((mkRat (37011) 250000))⟩,
    ⟨157, true, ((mkRat (160933) 500000))⟩,
    ⟨479, true, ((mkRat (133733) 1000000))⟩,
    ⟨135, true, ((mkRat (27413) 200000))⟩,
    ⟨356, true, ((mkRat (147841) 1000000))⟩,
    ⟨569, true, ((mkRat (29147) 250000))⟩,
    ⟨245, true, ((mkRat (17737) 125000))⟩,
    ⟨257, true, ((mkRat (33489) 250000))⟩,
    ⟨19, true, ((mkRat (111579) 500000))⟩,
    ⟨359, true, ((mkRat (52791) 500000))⟩,
    ⟨157, true, ((mkRat (359283) 1000000))⟩,
    ⟨69, true, ((mkRat (27) 125))⟩,
    ⟨13, false, ((mkRat (83293) 100000))⟩,
    ⟨17, false, ((mkRat (431147) 500000))⟩,
    ⟨17, true, ((mkRat (204579) 500000))⟩,
    ⟨345, false, ((mkRat (43887) 62500))⟩,
    ⟨37, true, ((mkRat (83511) 250000))⟩,
    ⟨39, true, ((mkRat (145791) 500000))⟩,
    ⟨67, true, ((mkRat (201) 500))⟩,
    ⟨345, true, ((mkRat (333841) 1000000))⟩,
    ⟨347, true, ((mkRat (319733) 1000000))⟩,
    ⟨459, true, ((mkRat (75647) 250000))⟩,
    ⟨459, false, ((mkRat (274747) 500000))⟩,
    ⟨24, false, ((mkRat (83293) 100000))⟩,
    ⟨239, true, ((mkRat (4921) 50000))⟩,
    ⟨357, true, ((mkRat (159379) 1000000))⟩,
    ⟨359, true, ((mkRat (128091) 1000000))⟩,
    ⟨45, false, ((mkRat (8784) 15625))⟩,
    ⟨15, true, ((mkRat (10131) 100000))⟩,
    ⟨567, true, ((mkRat (152597) 500000))⟩,
    ⟨569, true, ((mkRat (29323) 250000))⟩,
    ⟨356, true, ((mkRat (86939) 500000))⟩,
    ⟨16, true, ((mkRat (140851) 1000000))⟩,
    ⟨36, false, ((mkRat (187881) 250000))⟩,
    ⟨46, true, ((mkRat (2297) 15625))⟩,
    ⟨367, false, ((mkRat (589499) 1000000))⟩,
    ⟨467, true, ((mkRat (134261) 1000000))⟩,
    ⟨19, true, ((mkRat (115659) 500000))⟩,
    ⟨39, false, ((mkRat (327937) 500000))⟩,
    ⟨567, false, ((mkRat (274483) 500000))⟩,
    ⟨239, true, ((mkRat (103833) 1000000))⟩,
    ⟨467, true, ((mkRat (140091) 1000000))⟩,
    ⟨479, true, ((mkRat (70651) 500000))⟩,
    ⟨17, true, ((mkRat (208659) 500000))⟩,
    ⟨36, false, ((mkRat (749009) 1000000))⟩,
    ⟨37, true, ((mkRat (345379) 1000000))⟩,
    ⟨39, true, ((mkRat (314091) 1000000))⟩,
    ⟨49, false, ((mkRat (179607) 250000))⟩,
    ⟨49, true, ((mkRat (57001) 125000))⟩,
    ⟨345, true, ((mkRat (179939) 500000))⟩,
    ⟨459, false, ((mkRat (21677) 40000))⟩,
    ⟨459, true, ((mkRat (75823) 250000))⟩,
    ⟨12, false, ((mkRat (747827) 1000000))⟩,
    ⟨19, true, ((mkRat (235167) 1000000))⟩,
    ⟨15, true, ((mkRat (102277) 1000000))⟩,
    ⟨45, true, ((mkRat (97283) 500000))⟩,
    ⟨134, true, ((mkRat (22989) 62500))⟩,
    ⟨46, true, ((mkRat (73553) 500000))⟩,
    ⟨467, true, ((mkRat (71673) 500000))⟩,
    ⟨357, true, ((mkRat (174341) 1000000))⟩,
    ⟨139, true, ((mkRat (88891) 500000))⟩,
    ⟨356, true, ((mkRat (194641) 1000000))⟩,
    ⟨569, true, ((mkRat (126957) 1000000))⟩,
    ⟨159, true, ((mkRat (183399) 1000000))⟩,
    ⟨479, true, ((mkRat (28713) 200000))⟩,
    ⟨13, false, ((mkRat (404879) 500000))⟩,
    ⟨17, true, ((mkRat (421167) 1000000))⟩,
    ⟨36, false, ((mkRat (748911) 1000000))⟩,
    ⟨37, true, ((mkRat (360341) 1000000))⟩,
    ⟨49, true, ((mkRat (228053) 500000))⟩,
    ⟨157, true, ((mkRat (369399) 1000000))⟩,
    ⟨345, true, ((mkRat (380641) 1000000))⟩,
    ⟨567, false, ((mkRat (539881) 1000000))⟩,
    ⟨459, true, ((mkRat (312957) 1000000))⟩,
    ⟨459, false, ((mkRat (269831) 500000))⟩,
    ⟨24, false, ((mkRat (404879) 500000))⟩,
    ⟨359, true, ((mkRat (139177) 1000000))⟩,
    ⟨45, false, ((mkRat (32211) 62500))⟩,
    ⟨15, true, ((mkRat (102733) 1000000))⟩,
    ⟨45, true, ((mkRat (9729) 50000))⟩,
    ⟨345, false, ((mkRat (347677) 500000))⟩,
    ⟨46, true, ((mkRat (74277) 500000))⟩,
    ⟨67, false, ((mkRat (159313) 250000))⟩,
    ⟨367, false, ((mkRat (588471) 1000000))⟩,
    ⟨39, false, ((mkRat (131047) 200000))⟩,
    ⟨467, true, ((mkRat (144337) 1000000))⟩,
    ⟨479, true, ((mkRat (36103) 250000))⟩,
    ⟨39, true, ((mkRat (325177) 1000000))⟩,
    ⟨49, false, ((mkRat (357659) 500000))⟩,
    ⟨49, true, ((mkRat (228777) 500000))⟩,
    ⟨567, false, ((mkRat (53889) 100000))⟩,
    ⟨459, false, ((mkRat (107763) 200000))⟩,
    ⟨12, false, ((mkRat (706279) 1000000))⟩,
    ⟨19, true, ((mkRat (236907) 1000000))⟩,
    ⟨45, true, ((mkRat (7799) 40000))⟩,
    ⟨134, true, ((mkRat (369423) 1000000))⟩,
    ⟨46, true, ((mkRat (148607) 1000000))⟩,
    ⟨467, true, ((mkRat (14471) 100000))⟩,
    ⟨357, true, ((mkRat (193919) 1000000))⟩,
    ⟨379, true, ((mkRat (11663) 125000))⟩,
    ⟨479, true, ((mkRat (72371) 500000))⟩,
    ⟨139, true, ((mkRat (22837) 125000))⟩,
    ⟨356, true, ((mkRat (102431) 500000))⟩,
    ⟨569, true, ((mkRat (130281) 1000000))⟩,
    ⟨245, true, ((mkRat (19791) 125000))⟩,
    ⟨159, true, ((mkRat (3779) 20000))⟩,
    ⟨13, false, ((mkRat (808159) 1000000))⟩,
    ⟨17, true, ((mkRat (422907) 1000000))⟩,
    ⟨234, true, ((mkRat (99697) 500000))⟩,
    ⟨24, true, ((mkRat (446303) 1000000))⟩,
    ⟨36, false, ((mkRat (74741) 100000))⟩,
    ⟨37, true, ((mkRat (379919) 1000000))⟩,
    ⟨49, true, ((mkRat (457607) 1000000))⟩,
    ⟨157, true, ((mkRat (7499) 20000))⟩,
    ⟨345, true, ((mkRat (195431) 500000))⟩,
    ⟨367, true, ((mkRat (34913) 125000))⟩,
    ⟨567, false, ((mkRat (538517) 1000000))⟩,
    ⟨459, true, ((mkRat (316281) 1000000))⟩,
    ⟨459, false, ((mkRat (107697) 200000))⟩,
    ⟨13, true, ((mkRat (446303) 1000000))⟩,
    ⟨24, false, ((mkRat (808159) 1000000))⟩,
    ⟨359, true, ((mkRat (143363) 1000000))⟩,
    ⟨45, false, ((mkRat (101031) 200000))⟩,
    ⟨15, true, ((mkRat (102977) 1000000))⟩,
    ⟨45, true, ((mkRat (97491) 500000))⟩,
    ⟨345, false, ((mkRat (173767) 250000))⟩,
    ⟨379, true, ((mkRat (48103) 500000))⟩,
    ⟨46, true, ((mkRat (148669) 1000000))⟩,
    ⟨67, false, ((mkRat (634503) 1000000))⟩,
    ⟨367, false, ((mkRat (147107) 250000))⟩,
    ⟨39, false, ((mkRat (10231) 15625))⟩,
    ⟨239, true, ((mkRat (105747) 1000000))⟩,
    ⟨467, true, ((mkRat (18107) 125000))⟩,
    ⟨479, true, ((mkRat (144867) 1000000))⟩,
    ⟨39, true, ((mkRat (329363) 1000000))⟩,
    ⟨49, false, ((mkRat (714863) 1000000))⟩,
    ⟨49, true, ((mkRat (457669) 1000000))⟩,
    ⟨367, true, ((mkRat (141103) 500000))⟩,
    ⟨567, false, ((mkRat (538371) 1000000))⟩,
    ⟨459, false, ((mkRat (13459) 25000))⟩,
    ⟨12, false, ((mkRat (140691) 200000))⟩,
    ⟨19, true, ((mkRat (118749) 500000))⟩,
    ⟨45, true, ((mkRat (97563) 500000))⟩,
    ⟨134, true, ((mkRat (369659) 1000000))⟩,
    ⟨46, true, ((mkRat (9293) 62500))⟩,
    ⟨467, true, ((mkRat (144911) 1000000))⟩,
    ⟨357, true, ((mkRat (7989) 40000))⟩,
    ⟨379, true, ((mkRat (12131) 125000))⟩,
    ⟨479, true, ((mkRat (36229) 250000))⟩,
    ⟨139, true, ((mkRat (94311) 500000))⟩,
    ⟨356, true, ((mkRat (105543) 500000))⟩,
    ⟨569, true, ((mkRat (32943) 250000))⟩,
    ⟨245, true, ((mkRat (39667) 250000))⟩,
    ⟨159, true, ((mkRat (38193) 200000))⟩,
    ⟨69, true, ((mkRat (108023) 500000))⟩,
    ⟨13, false, ((mkRat (807923) 1000000))⟩,
    ⟨17, true, ((mkRat (211749) 500000))⟩,
    ⟨234, true, ((mkRat (200993) 1000000))⟩,
    ⟨24, true, ((mkRat (223397) 500000))⟩,
    ⟨36, false, ((mkRat (747329) 1000000))⟩,
    ⟨37, true, ((mkRat (15429) 40000))⟩,
    ⟨49, true, ((mkRat (228867) 500000))⟩,
    ⟨67, true, ((mkRat (201023) 500000))⟩,
    ⟨157, true, ((mkRat (75393) 200000))⟩,
    ⟨345, true, ((mkRat (198543) 500000))⟩,
    ⟨367, true, ((mkRat (35381) 125000))⟩,
    ⟨567, false, ((mkRat (134579) 250000))⟩,
    ⟨459, true, ((mkRat (79443) 250000))⟩,
    ⟨459, false, ((mkRat (538311) 1000000))⟩,
    ⟨13, true, ((mkRat (223397) 500000))⟩,
    ⟨24, false, ((mkRat (807923) 1000000))⟩,
    ⟨359, true, ((mkRat (73133) 500000))⟩,
    ⟨45, false, ((mkRat (498931) 1000000))⟩,
    ⟨15, true, ((mkRat (20621) 200000))⟩,
    ⟨45, true, ((mkRat (39027) 200000))⟩,
    ⟨345, false, ((mkRat (138973) 200000))⟩,
    ⟨379, true, ((mkRat (98023) 1000000))⟩,
    ⟨46, true, ((mkRat (148733) 1000000))⟩,
    ⟨67, false, ((mkRat (633633) 1000000))⟩,
    ⟨367, false, ((mkRat (588397) 1000000))⟩,
    ⟨39, false, ((mkRat (654647) 1000000))⟩,
    ⟨239, true, ((mkRat (52969) 500000))⟩,
    ⟨467, true, ((mkRat (144933) 1000000))⟩,
    ⟨479, true, ((mkRat (72467) 500000))⟩,
    ⟨36, false, ((mkRat (186821) 250000))⟩,
    ⟨39, true, ((mkRat (166133) 500000))⟩,
    ⟨49, false, ((mkRat (178699) 250000))⟩,
    ⟨49, true, ((mkRat (457779) 1000000))⟩,
    ⟨367, true, ((mkRat (284023) 1000000))⟩,
    ⟨12, false, ((mkRat (703039) 1000000))⟩,
    ⟨19, true, ((mkRat (7439) 31250))⟩,
    ⟨45, true, ((mkRat (97591) 500000))⟩,
    ⟨134, true, ((mkRat (369693) 1000000))⟩,
    ⟨46, true, ((mkRat (148739) 1000000))⟩,
    ⟨357, true, ((mkRat (12711) 62500))⟩,
    ⟨379, true, ((mkRat (983) 10000))⟩,
    ⟨139, true, ((mkRat (190383) 1000000))⟩,
    ⟨356, true, ((mkRat (107149) 500000))⟩,
    ⟨569, true, ((mkRat (132361) 1000000))⟩,
    ⟨245, true, ((mkRat (79359) 500000))⟩,
    ⟨159, true, ((mkRat (24009) 125000))⟩,
    ⟨69, true, ((mkRat (216119) 1000000))⟩,
    ⟨479, true, ((mkRat (29031) 200000))⟩,
    ⟨13, false, ((mkRat (807889) 1000000))⟩,
    ⟨17, true, ((mkRat (26503) 62500))⟩,
    ⟨234, true, ((mkRat (201229) 1000000))⟩,
    ⟨24, true, ((mkRat (4469) 10000))⟩,
    ⟨36, false, ((mkRat (373639) 500000))⟩,
    ⟨37, true, ((mkRat (6084) 15625))⟩,
    ⟨49, true, ((mkRat (228929) 500000))⟩,
    ⟨49, false, ((mkRat (28583) 40000))⟩,
    ⟨67, true, ((mkRat (402119) 1000000))⟩,
    ⟨157, true, ((mkRat (47259) 125000))⟩,
    ⟨345, true, ((mkRat (200149) 500000))⟩,
    ⟨367, true, ((mkRat (2843) 10000))⟩,
    ⟨459, true, ((mkRat (318361) 1000000))⟩,
    ⟨13, true, ((mkRat (4469) 10000))⟩,
    ⟨24, false, ((mkRat (807889) 1000000))⟩,
    ⟨359, true, ((mkRat (147047) 1000000))⟩,
    ⟨45, false, ((mkRat (495719) 1000000))⟩,
    ⟨15, true, ((mkRat (51591) 500000))⟩,
    ⟨45, true, ((mkRat (195193) 1000000))⟩,
    ⟨345, false, ((mkRat (173701) 250000))⟩,
    ⟨379, true, ((mkRat (98877) 1000000))⟩,
    ⟨46, true, ((mkRat (74377) 500000))⟩,
    ⟨67, false, ((mkRat (158279) 250000))⟩,
    ⟨367, false, ((mkRat (588387) 1000000))⟩,
    ⟨39, false, ((mkRat (327291) 500000))⟩,
    ⟨239, true, ((mkRat (52983) 500000))⟩,
    ⟨36, false, ((mkRat (747263) 1000000))⟩,
    ⟨39, true, ((mkRat (333047) 1000000))⟩,
    ⟨49, true, ((mkRat (457873) 1000000))⟩,
    ⟨367, true, ((mkRat (284877) 1000000))⟩,
    ⟨12, false, ((mkRat (702979) 1000000))⟩,
    ⟨19, true, ((mkRat (238213) 1000000))⟩,
    ⟨45, true, ((mkRat (39043) 200000))⟩,
    ⟨134, true, ((mkRat (23113) 62500))⟩,
    ⟨46, true, ((mkRat (148757) 1000000))⟩,
    ⟨357, true, ((mkRat (205297) 1000000))⟩,
    ⟨379, true, ((mkRat (49521) 500000))⟩,
    ⟨139, true, ((mkRat (191517) 1000000))⟩,
    ⟨356, true, ((mkRat (5401) 25000))⟩,
    ⟨569, true, ((mkRat (66323) 500000))⟩,
    ⟨245, true, ((mkRat (79369) 500000))⟩,
    ⟨159, true, ((mkRat (24057) 125000))⟩,
    ⟨69, true, ((mkRat (43227) 200000))⟩,
    ⟨479, true, ((mkRat (145309) 1000000))⟩,
    ⟨13, false, ((mkRat (403887) 500000))⟩,
    ⟨17, true, ((mkRat (424213) 1000000))⟩,
    ⟨234, true, ((mkRat (201263) 1000000))⟩,
    ⟨24, true, ((mkRat (446953) 1000000))⟩,
    ⟨36, false, ((mkRat (37363) 50000))⟩,
    ⟨37, true, ((mkRat (391297) 1000000))⟩,
    ⟨49, true, ((mkRat (114473) 250000))⟩,
    ⟨49, false, ((mkRat (714421) 1000000))⟩,
    ⟨67, true, ((mkRat (80427) 200000))⟩,
    ⟨157, true, ((mkRat (47307) 125000))⟩,
    ⟨345, true, ((mkRat (10051) 25000))⟩,
    ⟨367, true, ((mkRat (142521) 500000))⟩,
    ⟨459, true, ((mkRat (159323) 500000))⟩,
    ⟨13, true, ((mkRat (446953) 1000000))⟩,
    ⟨24, false, ((mkRat (403887) 500000))⟩,
    ⟨359, true, ((mkRat (5893) 40000))⟩,
    ⟨45, false, ((mkRat (493977) 1000000))⟩,
    ⟨15, true, ((mkRat (12901) 125000))⟩,
    ⟨45, true, ((mkRat (195217) 1000000))⟩,
    ⟨345, false, ((mkRat (347387) 500000))⟩,
    ⟨379, true, ((mkRat (99349) 1000000))⟩,
    ⟨46, true, ((mkRat (37191) 250000))⟩,
    ⟨67, false, ((mkRat (126569) 200000))⟩,
    ⟨367, false, ((mkRat (588383) 1000000))⟩,
    ⟨39, false, ((mkRat (163637) 250000))⟩,
    ⟨239, true, ((mkRat (105971) 1000000))⟩,
    ⟨36, false, ((mkRat (747253) 1000000))⟩,
    ⟨39, true, ((mkRat (13333) 40000))⟩,
    ⟨49, true, ((mkRat (457899) 1000000))⟩,
    ⟨367, true, ((mkRat (285349) 1000000))⟩,
    ⟨12, false, ((mkRat (87847) 125000))⟩,
    ⟨19, true, ((mkRat (9531) 40000))⟩,
    ⟨45, true, ((mkRat (195229) 1000000))⟩,
    ⟨134, true, ((mkRat (369887) 1000000))⟩,
    ⟨46, true, ((mkRat (29753) 200000))⟩,
    ⟨357, true, ((mkRat (206349) 1000000))⟩,
    ⟨379, true, ((mkRat (24859) 250000))⟩,
    ⟨139, true, ((mkRat (24013) 125000))⟩,
    ⟨356, true, ((mkRat (21697) 100000))⟩,
    ⟨569, true, ((mkRat (132759) 1000000))⟩,
    ⟨245, true, ((mkRat (15877) 100000))⟩,
    ⟨159, true, ((mkRat (48159) 250000))⟩,
    ⟨69, true, ((mkRat (216143) 1000000))⟩,
    ⟨479, true, ((mkRat (14539) 100000))⟩,
    ⟨13, false, ((mkRat (161539) 200000))⟩,
    ⟨17, true, ((mkRat (16971) 40000))⟩,
    ⟨234, true, ((mkRat (100689) 500000))⟩,
    ⟨24, true, ((mkRat (446999) 1000000))⟩,
    ⟨36, false, ((mkRat (186813) 250000))⟩,
    ⟨37, true, ((mkRat (392349) 1000000))⟩,
    ⟨49, true, ((mkRat (114477) 250000))⟩,
    ⟨49, false, ((mkRat (35717) 50000))⟩,
    ⟨67, true, ((mkRat (402143) 1000000))⟩,
    ⟨157, true, ((mkRat (94659) 250000))⟩,
    ⟨345, true, ((mkRat (40297) 100000))⟩,
    ⟨367, true, ((mkRat (71359) 250000))⟩,
    ⟨459, true, ((mkRat (318759) 1000000))⟩,
    ⟨459, false, ((mkRat (537837) 1000000))⟩,
    ⟨13, true, ((mkRat (446999) 1000000))⟩,
    ⟨24, false, ((mkRat (161539) 200000))⟩,
    ⟨359, true, ((mkRat (29491) 200000))⟩,
    ⟨45, false, ((mkRat (493047) 1000000))⟩,
    ⟨15, true, ((mkRat (103221) 1000000))⟩,
    ⟨45, true, ((mkRat (19523) 100000))⟩,
    ⟨345, false, ((mkRat (694759) 1000000))⟩,
    ⟨568, true, ((mkRat (119427) 1000000))⟩,
    ⟨379, true, ((mkRat (24901) 250000))⟩,
    ⟨46, true, ((mkRat (4649) 31250))⟩,
    ⟨67, false, ((mkRat (316349) 500000))⟩,
    ⟨367, false, ((mkRat (588381) 1000000))⟩,
    ⟨39, false, ((mkRat (65453) 100000))⟩,
    ⟨239, true, ((mkRat (1656) 15625))⟩,
    ⟨467, true, ((mkRat (72571) 500000))⟩,
    ⟨36, false, ((mkRat (747249) 1000000))⟩,
    ⟨39, true, ((mkRat (66691) 200000))⟩,
    ⟨49, true, ((mkRat (457911) 1000000))⟩,
    ⟨367, true, ((mkRat (71401) 250000))⟩,
    ⟨567, false, ((mkRat (107617) 200000))⟩,
    ⟨458, true, ((mkRat (305427) 1000000))⟩,
    ⟨12, false, ((mkRat (702637) 1000000))⟩,
    ⟨19, true, ((mkRat (119157) 500000))⟩,
    ⟨45, true, ((mkRat (48809) 250000))⟩,
    ⟨134, true, ((mkRat (369929) 1000000))⟩,
    ⟨46, true, ((mkRat (148769) 1000000))⟩,
    ⟨357, true, ((mkRat (206913) 1000000))⟩,
    ⟨379, true, ((mkRat (24913) 250000))⟩,
    ⟨139, true, ((mkRat (96211) 500000))⟩,
    ⟨356, true, ((mkRat (54367) 250000))⟩,
    ⟨569, true, ((mkRat (16601) 125000))⟩,
    ⟨245, true, ((mkRat (15879) 100000))⟩,
    ⟨159, true, ((mkRat (96359) 500000))⟩,
    ⟨69, true, ((mkRat (216149) 1000000))⟩,
    ⟨479, true, ((mkRat (29087) 200000))⟩,
    ⟨13, false, ((mkRat (807653) 1000000))⟩,
    ⟨17, true, ((mkRat (212157) 500000))⟩,
    ⟨234, true, ((mkRat (201457) 1000000))⟩,
    ⟨24, true, ((mkRat (223513) 500000))⟩,
    ⟨36, false, ((mkRat (46703) 62500))⟩,
    ⟨37, true, ((mkRat (392913) 1000000))⟩,
    ⟨49, true, ((mkRat (228959) 500000))⟩,
    ⟨49, false, ((mkRat (142859) 200000))⟩,
    ⟨67, true, ((mkRat (402149) 1000000))⟩,
    ⟨157, true, ((mkRat (189359) 500000))⟩,
    ⟨345, true, ((mkRat (100867) 250000))⟩,
    ⟨367, true, ((mkRat (71413) 250000))⟩,
    ⟨459, true, ((mkRat (39851) 125000))⟩,
    ⟨459, false, ((mkRat (8403) 15625))⟩,
    ⟨13, true, ((mkRat (223513) 500000))⟩,
    ⟨24, false, ((mkRat (807653) 1000000))⟩,
    ⟨359, true, ((mkRat (36883) 250000))⟩,
    ⟨45, false, ((mkRat (492549) 1000000))⟩,
    ⟨15, true, ((mkRat (103229) 1000000))⟩,
    ⟨45, true, ((mkRat (195237) 1000000))⟩,
    ⟨345, false, ((mkRat (694751) 1000000))⟩,
    ⟨568, true, ((mkRat (29857) 250000))⟩,
    ⟨379, true, ((mkRat (99741) 1000000))⟩,
    ⟨46, true, ((mkRat (148771) 1000000))⟩,
    ⟨67, false, ((mkRat (316309) 500000))⟩,
    ⟨367, false, ((mkRat (588379) 1000000))⟩,
    ⟨39, false, ((mkRat (16363) 25000))⟩,
    ⟨239, true, ((mkRat (52997) 500000))⟩,
    ⟨467, true, ((mkRat (72581) 500000))⟩,
    ⟨489, true, ((mkRat (64857) 500000))⟩,
    ⟨36, false, ((mkRat (373623) 500000))⟩,
    ⟨39, true, ((mkRat (83383) 250000))⟩,
    ⟨48, true, ((mkRat (334771) 1000000))⟩,
    ⟨49, true, ((mkRat (1431) 3125))⟩,
    ⟨348, true, ((mkRat (157857) 500000))⟩,
    ⟨367, true, ((mkRat (285741) 1000000))⟩,
    ⟨567, false, ((mkRat (107613) 200000))⟩,
    ⟨458, true, ((mkRat (76357) 250000))⟩,
    ⟨12, false, ((mkRat (702563) 1000000))⟩,
    ⟨19, true, ((mkRat (119169) 500000))⟩,
    ⟨45, true, ((mkRat (4881) 25000))⟩,
    ⟨134, true, ((mkRat (369953) 1000000))⟩,
    ⟨46, true, ((mkRat (37193) 250000))⟩,
    ⟨357, true, ((mkRat (12951) 62500))⟩,
    ⟨379, true, ((mkRat (99767) 1000000))⟩,
    ⟨139, true, ((mkRat (192593) 1000000))⟩,
    ⟨356, true, ((mkRat (27217) 125000))⟩,
    ⟨569, true, ((mkRat (13283) 100000))⟩,
    ⟨245, true, ((mkRat (158801) 1000000))⟩,
    ⟨258, true, ((mkRat (86299) 500000))⟩,
    ⟨159, true, ((mkRat (96379) 500000))⟩,
    ⟨69, true, ((mkRat (216153) 1000000))⟩,
    ⟨479, true, ((mkRat (145459) 1000000))⟩,
    ⟨13, false, ((mkRat (807629) 1000000))⟩,
    ⟨17, true, ((mkRat (212169) 500000))⟩,
    ⟨24, true, ((mkRat (447041) 1000000))⟩,
    ⟨36, false, ((mkRat (149449) 200000))⟩,
    ⟨37, true, ((mkRat (6144) 15625))⟩,
    ⟨49, true, ((mkRat (18317) 40000))⟩,
    ⟨49, false, ((mkRat (714271) 1000000))⟩,
    ⟨67, true, ((mkRat (402153) 1000000))⟩,
    ⟨157, true, ((mkRat (189379) 500000))⟩,
    ⟨345, true, ((mkRat (50467) 125000))⟩,
    ⟨367, true, ((mkRat (285767) 1000000))⟩,
    ⟨459, true, ((mkRat (31883) 100000))⟩,
    ⟨459, false, ((mkRat (67221) 125000))⟩,
    ⟨13, true, ((mkRat (447041) 1000000))⟩,
    ⟨24, false, ((mkRat (807629) 1000000))⟩,
    ⟨359, true, ((mkRat (147577) 1000000))⟩,
    ⟨245, false, ((mkRat (519389) 1000000))⟩,
    ⟨45, false, ((mkRat (492281) 1000000))⟩,
    ⟨15, true, ((mkRat (103233) 1000000))⟩,
    ⟨45, true, ((mkRat (195241) 1000000))⟩,
    ⟨345, false, ((mkRat (347373) 500000))⟩,
    ⟨379, true, ((mkRat (12477) 125000))⟩,
    ⟨46, true, ((mkRat (148773) 1000000))⟩,
    ⟨67, false, ((mkRat (9884) 15625))⟩,
    ⟨259, true, ((mkRat (28121) 250000))⟩,
    ⟨39, false, ((mkRat (327257) 500000))⟩,
    ⟨467, true, ((mkRat (145173) 1000000))⟩,
    ⟨489, true, ((mkRat (32429) 250000))⟩,
    ⟨247, true, ((mkRat (103671) 250000))⟩,
    ⟨12, true, ((mkRat (289233) 1000000))⟩,
    ⟨29, true, ((mkRat (74621) 250000))⟩,
    ⟨36, false, ((mkRat (186811) 250000))⟩,
    ⟨39, true, ((mkRat (333577) 1000000))⟩,
    ⟨49, true, ((mkRat (228963) 500000))⟩,
    ⟨147, true, ((mkRat (331173) 1000000))⟩,
    ⟨348, true, ((mkRat (78929) 250000))⟩,
    ⟨367, true, ((mkRat (35727) 125000))⟩,
    ⟨567, false, ((mkRat (269027) 500000))⟩,
    ⟨45, true, ((mkRat (195243) 1000000))⟩,
    ⟨134, true, ((mkRat (73993) 200000))⟩,
    ⟨357, true, ((mkRat (10369) 50000))⟩,
    ⟨379, true, ((mkRat (99829) 1000000))⟩,
    ⟨257, true, ((mkRat (167389) 1000000))⟩,
    ⟨139, true, ((mkRat (38537) 200000))⟩,
    ⟨356, true, ((mkRat (217881) 1000000))⟩,
    ⟨569, true, ((mkRat (3321) 25000))⟩,
    ⟨245, true, ((mkRat (158807) 1000000))⟩,
    ⟨69, true, ((mkRat (54039) 250000))⟩,
    ⟨479, true, ((mkRat (145471) 1000000))⟩,
    ⟨13, false, ((mkRat (807617) 1000000))⟩,
    ⟨24, true, ((mkRat (8941) 20000))⟩,
    ⟨27, true, ((mkRat (353389) 1000000))⟩,
    ⟨37, true, ((mkRat (19669) 50000))⟩,
    ⟨49, true, ((mkRat (457929) 1000000))⟩,
    ⟨49, false, ((mkRat (714259) 1000000))⟩,
    ⟨67, true, ((mkRat (100539) 250000))⟩,
    ⟨137, true, ((mkRat (192757) 500000))⟩,
    ⟨345, true, ((mkRat (403881) 1000000))⟩,
    ⟨347, true, ((mkRat (3383) 10000))⟩,
    ⟨367, true, ((mkRat (285829) 1000000))⟩,
    ⟨459, true, ((mkRat (7971) 25000))⟩,
    ⟨459, false, ((mkRat (134439) 250000))⟩,
    ⟨13, true, ((mkRat (8941) 20000))⟩,
    ⟨24, false, ((mkRat (807617) 1000000))⟩,
    ⟨45, false, ((mkRat (61517) 125000))⟩,
    ⟨149, false, ((mkRat (88747) 200000))⟩,
    ⟨379, true, ((mkRat (19971) 200000))⟩,
    ⟨26, true, ((mkRat (32653) 100000))⟩,
    ⟨46, false, ((mkRat (395373) 1000000))⟩,
    ⟨467, true, ((mkRat (72589) 500000))⟩,
    ⟨489, true, ((mkRat (129717) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmppmStage0Records_eq : bittt_node_rpmpmmpppmmmppmStage0Records = bittt_node_rpmpmmpppmmmppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmppmStage0Area0_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area1_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area2_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area3_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area4_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area5_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area6_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area7_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area8_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area9_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area10_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area11_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area12_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area13_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area14_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area15_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area16_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area17_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area18_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area19_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area20_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area21_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area22_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area23_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area24_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area25_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area26_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area27_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area28_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area29_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area30_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area31_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area32_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area33_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area34_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area35_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area36_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area37_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area38_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area39_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records (468,3) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Area_checked :
    bittt_node_rpmpmmpppmmmppmStage0.area.check .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 3)] bittt_node_rpmpmmpppmmmppmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppmStage0Area0_checked, bittt_node_rpmpmmpppmmmppmStage0Area1_checked, bittt_node_rpmpmmpppmmmppmStage0Area2_checked, bittt_node_rpmpmmpppmmmppmStage0Area3_checked, bittt_node_rpmpmmpppmmmppmStage0Area4_checked, bittt_node_rpmpmmpppmmmppmStage0Area5_checked, bittt_node_rpmpmmpppmmmppmStage0Area6_checked, bittt_node_rpmpmmpppmmmppmStage0Area7_checked, bittt_node_rpmpmmpppmmmppmStage0Area8_checked, bittt_node_rpmpmmpppmmmppmStage0Area9_checked, bittt_node_rpmpmmpppmmmppmStage0Area10_checked, bittt_node_rpmpmmpppmmmppmStage0Area11_checked, bittt_node_rpmpmmpppmmmppmStage0Area12_checked, bittt_node_rpmpmmpppmmmppmStage0Area13_checked, bittt_node_rpmpmmpppmmmppmStage0Area14_checked, bittt_node_rpmpmmpppmmmppmStage0Area15_checked, bittt_node_rpmpmmpppmmmppmStage0Area16_checked, bittt_node_rpmpmmpppmmmppmStage0Area17_checked, bittt_node_rpmpmmpppmmmppmStage0Area18_checked, bittt_node_rpmpmmpppmmmppmStage0Area19_checked, bittt_node_rpmpmmpppmmmppmStage0Area20_checked, bittt_node_rpmpmmpppmmmppmStage0Area21_checked, bittt_node_rpmpmmpppmmmppmStage0Area22_checked, bittt_node_rpmpmmpppmmmppmStage0Area23_checked, bittt_node_rpmpmmpppmmmppmStage0Area24_checked, bittt_node_rpmpmmpppmmmppmStage0Area25_checked, bittt_node_rpmpmmpppmmmppmStage0Area26_checked, bittt_node_rpmpmmpppmmmppmStage0Area27_checked, bittt_node_rpmpmmpppmmmppmStage0Area28_checked, bittt_node_rpmpmmpppmmmppmStage0Area29_checked, bittt_node_rpmpmmpppmmmppmStage0Area30_checked, bittt_node_rpmpmmpppmmmppmStage0Area31_checked, bittt_node_rpmpmmpppmmmppmStage0Area32_checked, bittt_node_rpmpmmpppmmmppmStage0Area33_checked, bittt_node_rpmpmmpppmmmppmStage0Area34_checked, bittt_node_rpmpmmpppmmmppmStage0Area35_checked, bittt_node_rpmpmmpppmmmppmStage0Area36_checked, bittt_node_rpmpmmpppmmmppmStage0Area37_checked, bittt_node_rpmpmmpppmmmppmStage0Area38_checked, bittt_node_rpmpmmpppmmmppmStage0Area39_checked]

theorem bittt_node_rpmpmmpppmmmppmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Factors5_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors (40,3)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Factors_checked : bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppmStage0Factors0_checked, bittt_node_rpmpmmpppmmmppmStage0Factors1_checked, bittt_node_rpmpmmpppmmmppmStage0Factors2_checked, bittt_node_rpmpmmpppmmmppmStage0Factors3_checked, bittt_node_rpmpmmpppmmmppmStage0Factors4_checked, bittt_node_rpmpmmpppmmmppmStage0Factors5_checked]

def bittt_node_rpmpmmpppmmmppmStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox1 : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (8941) 20000), (mkRat (807617) 1000000)), ((mkRat (104813) 1000000), (mkRat (24659) 62500)), ((mkRat (104801) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (623457) 1000000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (232149) 1000000), (mkRat (32731) 50000)), ((mkRat (178243) 500000), (mkRat (838997) 1000000)), ((mkRat (28341) 31250), 1), ((mkRat (122109) 250000), (mkRat (880041) 1000000)), ((mkRat (449519) 1000000), (mkRat (880043) 1000000)), ((mkRat (148223) 200000), 1), ((mkRat (469191) 1000000), (mkRat (54431) 62500)), ((mkRat (367599) 1000000), (mkRat (847289) 1000000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0CutData1 = some bittt_node_rpmpmmpppmmmppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox2 : Box := [((mkRat (8941) 20000), (mkRat (807617) 1000000)), ((mkRat (8941) 20000), (mkRat (807617) 1000000)), ((mkRat (104813) 1000000), (mkRat (24659) 62500)), ((mkRat (115153) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (623457) 1000000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (232149) 1000000), (mkRat (32731) 50000)), ((mkRat (178243) 500000), (mkRat (838997) 1000000)), ((mkRat (28341) 31250), 1), ((mkRat (490327) 1000000), (mkRat (880041) 1000000)), ((mkRat (233917) 500000), (mkRat (880043) 1000000)), ((mkRat (148223) 200000), 1), ((mkRat (469191) 1000000), (mkRat (54431) 62500)), ((mkRat (367599) 1000000), (mkRat (847289) 1000000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox1 bittt_node_rpmpmmpppmmmppmStage0CutData2 = some bittt_node_rpmpmmpppmmmppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox3 : Box := [((mkRat (8941) 20000), (mkRat (716999) 1000000)), ((mkRat (8941) 20000), (mkRat (807617) 1000000)), ((mkRat (104813) 1000000), (mkRat (24659) 62500)), ((mkRat (115153) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (546493) 1000000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (232149) 1000000), (mkRat (32731) 50000)), ((mkRat (50539) 125000), (mkRat (838997) 1000000)), ((mkRat (28341) 31250), 1), ((mkRat (490327) 1000000), (mkRat (439207) 500000)), ((mkRat (233917) 500000), (mkRat (880043) 1000000)), ((mkRat (148223) 200000), 1), ((mkRat (469191) 1000000), (mkRat (54431) 62500)), ((mkRat (367599) 1000000), (mkRat (847289) 1000000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox2 bittt_node_rpmpmmpppmmmppmStage0CutData3 = some bittt_node_rpmpmmpppmmmppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox4 : Box := [((mkRat (8941) 20000), (mkRat (716999) 1000000)), ((mkRat (8941) 20000), (mkRat (807617) 1000000)), ((mkRat (104813) 1000000), (mkRat (24659) 62500)), ((mkRat (115153) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (546493) 1000000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (232149) 1000000), (mkRat (315261) 500000)), ((mkRat (50539) 125000), (mkRat (838997) 1000000)), ((mkRat (28341) 31250), 1), ((mkRat (490327) 1000000), (mkRat (439207) 500000)), ((mkRat (233917) 500000), (mkRat (880043) 1000000)), ((mkRat (148223) 200000), 1), ((mkRat (237397) 500000), (mkRat (54431) 62500)), ((mkRat (184793) 500000), (mkRat (39309) 50000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox3 bittt_node_rpmpmmpppmmmppmStage0CutData4 = some bittt_node_rpmpmmpppmmmppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox5 : Box := [((mkRat (8941) 20000), (mkRat (716999) 1000000)), ((mkRat (8941) 20000), (mkRat (807617) 1000000)), ((mkRat (104813) 1000000), (mkRat (24659) 62500)), ((mkRat (115153) 1000000), (mkRat (212517) 1000000)), ((mkRat (226329) 1000000), (mkRat (546493) 1000000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (240623) 1000000), (mkRat (315261) 500000)), ((mkRat (550463) 1000000), (mkRat (838997) 1000000)), ((mkRat (28341) 31250), 1), ((mkRat (490327) 1000000), (mkRat (439207) 500000)), ((mkRat (233917) 500000), (mkRat (880043) 1000000)), ((mkRat (148223) 200000), 1), ((mkRat (237397) 500000), (mkRat (434167) 500000)), ((mkRat (184793) 500000), (mkRat (39309) 50000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox4 bittt_node_rpmpmmpppmmmppmStage0CutData5 = some bittt_node_rpmpmmpppmmmppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox6 : Box := [((mkRat (8941) 20000), (mkRat (716999) 1000000)), ((mkRat (8941) 20000), (mkRat (807617) 1000000)), ((mkRat (104813) 1000000), (mkRat (24659) 62500)), ((mkRat (115153) 1000000), (mkRat (212421) 1000000)), ((mkRat (226329) 1000000), (mkRat (134113) 250000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (240623) 1000000), (mkRat (22947) 40000)), ((mkRat (550463) 1000000), (mkRat (838997) 1000000)), ((mkRat (28341) 31250), 1), ((mkRat (490327) 1000000), (mkRat (439207) 500000)), ((mkRat (233917) 500000), (mkRat (880043) 1000000)), ((mkRat (148223) 200000), 1), ((mkRat (502071) 1000000), (mkRat (434167) 500000)), ((mkRat (383341) 1000000), (mkRat (39309) 50000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox5 bittt_node_rpmpmmpppmmmppmStage0CutData6 = some bittt_node_rpmpmmpppmmmppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData7 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox7 : Box := [((mkRat (8941) 20000), (mkRat (716999) 1000000)), ((mkRat (8941) 20000), (mkRat (807617) 1000000)), ((mkRat (104813) 1000000), (mkRat (24659) 62500)), ((mkRat (115153) 1000000), (mkRat (212421) 1000000)), ((mkRat (226329) 1000000), (mkRat (134113) 250000)), ((mkRat (1823) 15625), (mkRat (25051) 125000)), ((mkRat (240623) 1000000), (mkRat (22947) 40000)), ((mkRat (550463) 1000000), (mkRat (12792) 15625)), ((mkRat (22903) 25000), 1), ((mkRat (490327) 1000000), (mkRat (439207) 500000)), ((mkRat (233917) 500000), (mkRat (880043) 1000000)), ((mkRat (148223) 200000), 1), ((mkRat (503017) 1000000), (mkRat (434167) 500000)), ((mkRat (383341) 1000000), (mkRat (4803) 6250))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox6 bittt_node_rpmpmmpppmmmppmStage0CutData7 = some bittt_node_rpmpmmpppmmmppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData8 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox8 : Box := [((mkRat (8941) 20000), (mkRat (716999) 1000000)), ((mkRat (8941) 20000), (mkRat (716999) 1000000)), ((mkRat (104813) 1000000), (mkRat (387461) 1000000)), ((mkRat (115153) 1000000), (mkRat (212421) 1000000)), ((mkRat (226329) 1000000), (mkRat (134113) 250000)), ((mkRat (1823) 15625), (mkRat (25051) 125000)), ((mkRat (240623) 1000000), (mkRat (22947) 40000)), ((mkRat (550463) 1000000), (mkRat (12792) 15625)), ((mkRat (22903) 25000), 1), ((mkRat (490327) 1000000), (mkRat (878373) 1000000)), ((mkRat (233917) 500000), (mkRat (879783) 1000000)), ((mkRat (148223) 200000), 1), ((mkRat (503017) 1000000), (mkRat (434167) 500000)), ((mkRat (383341) 1000000), (mkRat (74559) 100000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox7 bittt_node_rpmpmmpppmmmppmStage0CutData8 = some bittt_node_rpmpmmpppmmmppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData9 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox9 : Box := [((mkRat (8941) 20000), (mkRat (716999) 1000000)), ((mkRat (8941) 20000), (mkRat (716999) 1000000)), ((mkRat (129707) 1000000), (mkRat (387461) 1000000)), ((mkRat (129707) 1000000), (mkRat (212421) 1000000)), ((mkRat (226329) 1000000), (mkRat (134113) 250000)), ((mkRat (1823) 15625), (mkRat (25051) 125000)), ((mkRat (240623) 1000000), (mkRat (22947) 40000)), ((mkRat (550463) 1000000), (mkRat (12792) 15625)), ((mkRat (22903) 25000), 1), ((mkRat (512207) 1000000), (mkRat (878373) 1000000)), ((mkRat (233917) 500000), (mkRat (879783) 1000000)), ((mkRat (754681) 1000000), 1), ((mkRat (503017) 1000000), (mkRat (434167) 500000)), ((mkRat (383341) 1000000), (mkRat (74559) 100000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox8 bittt_node_rpmpmmpppmmmppmStage0CutData9 = some bittt_node_rpmpmmpppmmmppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData10 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox10 : Box := [((mkRat (8941) 20000), (mkRat (709393) 1000000)), ((mkRat (8941) 20000), (mkRat (716999) 1000000)), ((mkRat (129707) 1000000), (mkRat (387461) 1000000)), ((mkRat (129707) 1000000), (mkRat (212421) 1000000)), ((mkRat (226329) 1000000), (mkRat (134113) 250000)), ((mkRat (1823) 15625), (mkRat (25051) 125000)), ((mkRat (240623) 1000000), (mkRat (22947) 40000)), ((mkRat (550463) 1000000), (mkRat (12792) 15625)), ((mkRat (22903) 25000), 1), ((mkRat (259213) 500000), (mkRat (218837) 250000)), ((mkRat (123119) 250000), (mkRat (43789) 50000)), ((mkRat (754681) 1000000), 1), ((mkRat (503017) 1000000), (mkRat (434167) 500000)), ((mkRat (383341) 1000000), (mkRat (74559) 100000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox9 bittt_node_rpmpmmpppmmmppmStage0CutData10 = some bittt_node_rpmpmmpppmmmppmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData11 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox11 : Box := [((mkRat (8941) 20000), (mkRat (709393) 1000000)), ((mkRat (464053) 1000000), (mkRat (716999) 1000000)), ((mkRat (129707) 1000000), (mkRat (387461) 1000000)), ((mkRat (129707) 1000000), (mkRat (212421) 1000000)), ((mkRat (226329) 1000000), (mkRat (467979) 1000000)), ((mkRat (129707) 1000000), (mkRat (25051) 125000)), ((mkRat (240623) 1000000), (mkRat (22947) 40000)), ((mkRat (550463) 1000000), (mkRat (12792) 15625)), ((mkRat (22903) 25000), 1), ((mkRat (259213) 500000), (mkRat (218837) 250000)), ((mkRat (123119) 250000), (mkRat (43789) 50000)), ((mkRat (754681) 1000000), 1), ((mkRat (503017) 1000000), (mkRat (433041) 500000)), ((mkRat (52037) 125000), (mkRat (74559) 100000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox10 bittt_node_rpmpmmpppmmmppmStage0CutData11 = some bittt_node_rpmpmmpppmmmppmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData12 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox12 : Box := [((mkRat (8941) 20000), (mkRat (709393) 1000000)), ((mkRat (464053) 1000000), (mkRat (716999) 1000000)), ((mkRat (129707) 1000000), (mkRat (387461) 1000000)), ((mkRat (129707) 1000000), (mkRat (212421) 1000000)), ((mkRat (241991) 1000000), (mkRat (467979) 1000000)), ((mkRat (129707) 1000000), (mkRat (25051) 125000)), ((mkRat (256697) 1000000), (mkRat (1779) 3125)), ((mkRat (139593) 250000), (mkRat (12792) 15625)), ((mkRat (22903) 25000), 1), ((mkRat (259213) 500000), (mkRat (218837) 250000)), ((mkRat (123119) 250000), (mkRat (43789) 50000)), ((mkRat (754681) 1000000), 1), ((mkRat (503017) 1000000), (mkRat (426117) 500000)), ((mkRat (52037) 125000), (mkRat (74559) 100000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox11 bittt_node_rpmpmmpppmmmppmStage0CutData12 = some bittt_node_rpmpmmpppmmmppmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData13 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox13 : Box := [((mkRat (8941) 20000), (mkRat (709393) 1000000)), ((mkRat (464053) 1000000), (mkRat (716999) 1000000)), ((mkRat (129707) 1000000), (mkRat (387461) 1000000)), ((mkRat (129707) 1000000), (mkRat (195977) 1000000)), ((mkRat (241991) 1000000), (mkRat (467979) 1000000)), ((mkRat (129707) 1000000), (mkRat (37297) 200000)), ((mkRat (256697) 1000000), (mkRat (1779) 3125)), ((mkRat (139593) 250000), (mkRat (12792) 15625)), ((mkRat (471611) 500000), 1), ((mkRat (259213) 500000), (mkRat (218837) 250000)), ((mkRat (123119) 250000), (mkRat (43789) 50000)), ((mkRat (754681) 1000000), 1), ((mkRat (52889) 100000), (mkRat (426117) 500000)), ((mkRat (52037) 125000), (mkRat (74559) 100000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox12 bittt_node_rpmpmmpppmmmppmStage0CutData13 = some bittt_node_rpmpmmpppmmmppmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData14 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox14 : Box := [((mkRat (464053) 1000000), (mkRat (709393) 1000000)), ((mkRat (464053) 1000000), (mkRat (709393) 1000000)), ((mkRat (129707) 1000000), (mkRat (377217) 1000000)), ((mkRat (129707) 1000000), (mkRat (195977) 1000000)), ((mkRat (241991) 1000000), (mkRat (467979) 1000000)), ((mkRat (129707) 1000000), (mkRat (37297) 200000)), ((mkRat (256697) 1000000), (mkRat (1779) 3125)), ((mkRat (139593) 250000), (mkRat (814997) 1000000)), ((mkRat (471611) 500000), 1), ((mkRat (259213) 500000), (mkRat (218837) 250000)), ((mkRat (123119) 250000), (mkRat (43789) 50000)), ((mkRat (754681) 1000000), 1), ((mkRat (52889) 100000), (mkRat (426117) 500000)), ((mkRat (52037) 125000), (mkRat (369117) 500000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox13 bittt_node_rpmpmmpppmmmppmStage0CutData14 = some bittt_node_rpmpmmpppmmmppmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData15 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox15 : Box := [((mkRat (94909) 200000), (mkRat (709393) 1000000)), ((mkRat (464053) 1000000), (mkRat (709393) 1000000)), ((mkRat (131097) 1000000), (mkRat (377217) 1000000)), ((mkRat (129707) 1000000), (mkRat (195977) 1000000)), ((mkRat (241991) 1000000), (mkRat (467979) 1000000)), ((mkRat (129707) 1000000), (mkRat (37297) 200000)), ((mkRat (256697) 1000000), (mkRat (1779) 3125)), ((mkRat (139593) 250000), (mkRat (814997) 1000000)), ((mkRat (471611) 500000), 1), ((mkRat (259213) 500000), (mkRat (13676) 15625)), ((mkRat (123119) 250000), (mkRat (218819) 250000)), ((mkRat (379281) 500000), 1), ((mkRat (52889) 100000), (mkRat (426117) 500000)), ((mkRat (52037) 125000), (mkRat (369117) 500000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox14 bittt_node_rpmpmmpppmmmppmStage0CutData15 = some bittt_node_rpmpmmpppmmmppmStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData16 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox16 : Box := [((mkRat (94909) 200000), (mkRat (709393) 1000000)), ((mkRat (464053) 1000000), (mkRat (709393) 1000000)), ((mkRat (131097) 1000000), (mkRat (377217) 1000000)), ((mkRat (131097) 1000000), (mkRat (195977) 1000000)), ((mkRat (241991) 1000000), (mkRat (467979) 1000000)), ((mkRat (129707) 1000000), (mkRat (37297) 200000)), ((mkRat (256697) 1000000), (mkRat (1779) 3125)), ((mkRat (139593) 250000), (mkRat (814997) 1000000)), ((mkRat (471611) 500000), 1), ((mkRat (260219) 500000), (mkRat (874989) 1000000)), ((mkRat (494447) 1000000), (mkRat (875029) 1000000)), ((mkRat (379281) 500000), 1), ((mkRat (52889) 100000), (mkRat (426117) 500000)), ((mkRat (52037) 125000), (mkRat (369117) 500000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox15 bittt_node_rpmpmmpppmmmppmStage0CutData16 = some bittt_node_rpmpmmpppmmmppmStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData17 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 80).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox17 : Box := [((mkRat (94909) 200000), (mkRat (704997) 1000000)), ((mkRat (498699) 1000000), (mkRat (709393) 1000000)), ((mkRat (131097) 1000000), (mkRat (377217) 1000000)), ((mkRat (131097) 1000000), (mkRat (195977) 1000000)), ((mkRat (241991) 1000000), (mkRat (223481) 500000)), ((mkRat (131097) 1000000), (mkRat (37297) 200000)), ((mkRat (256697) 1000000), (mkRat (1779) 3125)), ((mkRat (139593) 250000), (mkRat (814997) 1000000)), ((mkRat (471611) 500000), 1), ((mkRat (260219) 500000), (mkRat (874989) 1000000)), ((mkRat (494447) 1000000), (mkRat (875029) 1000000)), ((mkRat (379281) 500000), 1), ((mkRat (52889) 100000), (mkRat (426117) 500000)), ((mkRat (420759) 1000000), (mkRat (369117) 500000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut17_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox16 bittt_node_rpmpmmpppmmmppmStage0CutData17 = some bittt_node_rpmpmmpppmmmppmStage0CutBox17 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData18 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 85).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox18 : Box := [((mkRat (94909) 200000), (mkRat (704997) 1000000)), ((mkRat (498699) 1000000), (mkRat (709393) 1000000)), ((mkRat (131097) 1000000), (mkRat (377217) 1000000)), ((mkRat (131097) 1000000), (mkRat (195977) 1000000)), ((mkRat (247607) 1000000), (mkRat (223481) 500000)), ((mkRat (131097) 1000000), (mkRat (37297) 200000)), ((mkRat (261739) 1000000), (mkRat (277547) 500000)), ((mkRat (144889) 250000), (mkRat (814997) 1000000)), ((mkRat (471611) 500000), 1), ((mkRat (260219) 500000), (mkRat (874989) 1000000)), ((mkRat (494447) 1000000), (mkRat (875029) 1000000)), ((mkRat (379281) 500000), 1), ((mkRat (52889) 100000), (mkRat (212827) 250000)), ((mkRat (420759) 1000000), (mkRat (369117) 500000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut18_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox17 bittt_node_rpmpmmpppmmmppmStage0CutData18 = some bittt_node_rpmpmmpppmmmppmStage0CutBox18 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData19 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 90).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox19 : Box := [((mkRat (94909) 200000), (mkRat (704997) 1000000)), ((mkRat (498699) 1000000), (mkRat (709393) 1000000)), ((mkRat (131097) 1000000), (mkRat (377217) 1000000)), ((mkRat (131097) 1000000), (mkRat (193509) 1000000)), ((mkRat (247607) 1000000), (mkRat (223481) 500000)), ((mkRat (131097) 1000000), (mkRat (18453) 100000)), ((mkRat (261739) 1000000), (mkRat (277547) 500000)), ((mkRat (144889) 250000), (mkRat (814123) 1000000)), ((mkRat (946567) 1000000), 1), ((mkRat (260219) 500000), (mkRat (874989) 1000000)), ((mkRat (494447) 1000000), (mkRat (875029) 1000000)), ((mkRat (379281) 500000), 1), ((mkRat (266571) 500000), (mkRat (212827) 250000)), ((mkRat (420759) 1000000), (mkRat (369117) 500000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut19_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox18 bittt_node_rpmpmmpppmmmppmStage0CutData19 = some bittt_node_rpmpmmpppmmmppmStage0CutBox19 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage0CutData20 : List Cut := (bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates.drop 95).take 5
def bittt_node_rpmpmmpppmmmppmStage0CutBox20 : Box := [((mkRat (498699) 1000000), (mkRat (704997) 1000000)), ((mkRat (498699) 1000000), (mkRat (704997) 1000000)), ((mkRat (131097) 1000000), (mkRat (376221) 1000000)), ((mkRat (131097) 1000000), (mkRat (193509) 1000000)), ((mkRat (247607) 1000000), (mkRat (223481) 500000)), ((mkRat (131097) 1000000), (mkRat (18453) 100000)), ((mkRat (261739) 1000000), (mkRat (277547) 500000)), ((mkRat (144889) 250000), (mkRat (814123) 1000000)), ((mkRat (946567) 1000000), 1), ((mkRat (260219) 500000), (mkRat (874989) 1000000)), ((mkRat (494447) 1000000), (mkRat (437491) 500000)), ((mkRat (379281) 500000), 1), ((mkRat (266571) 500000), (mkRat (212827) 250000)), ((mkRat (420759) 1000000), (mkRat (736759) 1000000))]
theorem bittt_node_rpmpmmpppmmmppmStage0Cut20_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0CutBox19 bittt_node_rpmpmmpppmmmppmStage0CutData20 = some bittt_node_rpmpmmpppmmmppmStage0CutBox20 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates = some bittt_node_rpmpmmpppmmmppmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmppmStage0CutData1 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData2 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData3 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData4 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData5 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData6 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData7 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData8 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData9 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData10 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData11 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData12 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData13 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData14 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData15 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData16 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData17 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData18 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData19 ++ (bittt_node_rpmpmmpppmmmppmStage0CutData20)))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmppmStage0CutBox20 = bittt_node_rpmpmmpppmmmppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0Input updates = some bittt_node_rpmpmmpppmmmppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut16_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut17_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut18_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage0Cut19_checked (bittt_node_rpmpmmpppmmmppmStage0Cut20_checked)))))))))))))))))))))

theorem bittt_node_rpmpmmpppmmmppmStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmmppmStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmmppmStage0Input bittt_node_rpmpmmpppmmmppmStage0Facts6 bittt_node_rpmpmmpppmmmppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmppmStage0Factors_checked bittt_node_rpmpmmpppmmmppmStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmmppmStage0_checked : bittt_node_rpmpmmpppmmmppmStage0.check .bittt bittt_node_rpmpmmpppmmmppmStage0Input (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmppmStage0Signs_checked bittt_node_rpmpmmpppmmmppmStage0Area_checked (bittt_node_rpmpmmpppmmmppmStage0Records_eq ▸ bittt_node_rpmpmmpppmmmppmStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmmppmStage1Input : Box := [((mkRat (498699) 1000000), (mkRat (704997) 1000000)), ((mkRat (498699) 1000000), (mkRat (704997) 1000000)), ((mkRat (131097) 1000000), (mkRat (376221) 1000000)), ((mkRat (131097) 1000000), (mkRat (193509) 1000000)), ((mkRat (247607) 1000000), (mkRat (223481) 500000)), ((mkRat (131097) 1000000), (mkRat (18453) 100000)), ((mkRat (261739) 1000000), (mkRat (277547) 500000)), ((mkRat (144889) 250000), (mkRat (814123) 1000000)), ((mkRat (946567) 1000000), 1), ((mkRat (260219) 500000), (mkRat (874989) 1000000)), ((mkRat (494447) 1000000), (mkRat (437491) 500000)), ((mkRat (379281) 500000), 1), ((mkRat (266571) 500000), (mkRat (212827) 250000)), ((mkRat (420759) 1000000), (mkRat (736759) 1000000))]

def bittt_node_rpmpmmpppmmmppmStage1Facts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmpmmpppmmmppmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmppmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmppmStage1Facts1 : List SFact := bittt_node_rpmpmmpppmmmppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmStage1Facts0
theorem bittt_node_rpmpmmpppmmmppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts0 bittt_node_rpmpmmpppmmmppmStage1SignData1 = some bittt_node_rpmpmmpppmmmppmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmppmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmppmStage1Facts2 : List SFact := bittt_node_rpmpmmpppmmmppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmStage1Facts1
theorem bittt_node_rpmpmmpppmmmppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts1 bittt_node_rpmpmmpppmmmppmStage1SignData2 = some bittt_node_rpmpmmpppmmmppmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmppmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmppmStage1Facts3 : List SFact := bittt_node_rpmpmmpppmmmppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmStage1Facts2
theorem bittt_node_rpmpmmpppmmmppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts2 bittt_node_rpmpmmpppmmmppmStage1SignData3 = some bittt_node_rpmpmmpppmmmppmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmppmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmppmStage1Facts4 : List SFact := bittt_node_rpmpmmpppmmmppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmStage1Facts3
theorem bittt_node_rpmpmmpppmmmppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts3 bittt_node_rpmpmmpppmmmppmStage1SignData4 = some bittt_node_rpmpmmpppmmmppmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmppmStage1.signs.drop 32).take 8
def bittt_node_rpmpmmpppmmmppmStage1Facts5 : List SFact := bittt_node_rpmpmmpppmmmppmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmStage1Facts4
theorem bittt_node_rpmpmmpppmmmppmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts4 bittt_node_rpmpmmpppmmmppmStage1SignData5 = some bittt_node_rpmpmmpppmmmppmStage1Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1SignData6 : List SignStep := (bittt_node_rpmpmmpppmmmppmStage1.signs.drop 40).take 1
def bittt_node_rpmpmmpppmmmppmStage1Facts6 : List SFact := bittt_node_rpmpmmpppmmmppmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmStage1Facts5
theorem bittt_node_rpmpmmpppmmmppmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmppmStage1SignData6 = some bittt_node_rpmpmmpppmmmppmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts0 bittt_node_rpmpmmpppmmmppmStage1.signs = some bittt_node_rpmpmmpppmmmppmStage1Facts6 := by
  let chunks := bittt_node_rpmpmmpppmmmppmStage1SignData1 ++ (bittt_node_rpmpmmpppmmmppmStage1SignData2 ++ (bittt_node_rpmpmmpppmmmppmStage1SignData3 ++ (bittt_node_rpmpmmpppmmmppmStage1SignData4 ++ (bittt_node_rpmpmmpppmmmppmStage1SignData5 ++ (bittt_node_rpmpmmpppmmmppmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts0 steps = some bittt_node_rpmpmmpppmmmppmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmppmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppmStage1Signs4_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppmStage1Signs5_checked (bittt_node_rpmpmmpppmmmppmStage1Signs6_checked))))))

theorem bittt_node_rpmpmmpppmmmppmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Seeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage1.area.seeds (64,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Seeds_checked : bittt_node_rpmpmmpppmmmppmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppmStage1Seeds0_checked, bittt_node_rpmpmmpppmmmppmStage1Seeds1_checked, bittt_node_rpmpmmpppmmmppmStage1Seeds2_checked, bittt_node_rpmpmmpppmmmppmStage1Seeds3_checked, bittt_node_rpmpmmpppmmmppmStage1Seeds4_checked, bittt_node_rpmpmmpppmmmppmStage1Seeds5_checked, bittt_node_rpmpmmpppmmmppmStage1Seeds6_checked, bittt_node_rpmpmmpppmmmppmStage1Seeds7_checked, bittt_node_rpmpmmpppmmmppmStage1Seeds8_checked]

def bittt_node_rpmpmmpppmmmppmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (498699) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (123481363293) 1000000000000))⟩,
    ⟨17, true, ((mkRat (472052016333) 1000000000000))⟩,
    ⟨19, true, ((mkRat (132938691129) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (498699) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (927197850511) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (21189878423) 100000000000))⟩,
    ⟨47, true, ((mkRat (777248753599) 1000000000000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (119770346403) 500000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (5657149099) 15625000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (3966935873) 7812500000))⟩,
    ⟨345, true, ((mkRat (86821656663) 200000000000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (497020770009) 1000000000000))⟩,
    ⟨13, false, ((mkRat (704997) 1000000))⟩,
    ⟨14, false, ((mkRat (136423264473) 1000000000000))⟩,
    ⟨17, false, ((mkRat (704997) 1000000))⟩,
    ⟨24, false, ((mkRat (704997) 1000000))⟩,
    ⟨34, false, ((mkRat (982813576591) 1000000000000))⟩,
    ⟨35, false, ((mkRat (152069465121) 1000000000000))⟩,
    ⟨37, false, ((mkRat (750896906001) 1000000000000))⟩,
    ⟨45, false, ((mkRat (429775576591) 1000000000000))⟩,
    ⟨47, false, ((mkRat (465886069757) 500000000000))⟩,
    ⟨134, false, ((mkRat (286217647709) 500000000000))⟩,
    ⟨137, false, ((mkRat (185973) 250000))⟩,
    ⟨147, false, ((mkRat (498451082317) 1000000000000))⟩,
    ⟨347, false, ((mkRat (161592497619) 250000000000))⟩,
    ⟨357, false, ((mkRat (139924783389) 250000000000))⟩,
    ⟨457, false, ((mkRat (740427391799) 1000000000000))⟩,
    ⟨567, false, ((mkRat (64440655113) 125000000000))⟩,
    ⟨345, false, ((mkRat (135583) 200000))⟩,
    ⟨49, false, ((mkRat (745773) 1000000))⟩,
    ⟨37, true, ((mkRat (92207) 250000))⟩,
    ⟨134, true, ((mkRat (358469) 1000000))⟩,
    ⟨46, true, ((mkRat (156267) 1000000))⟩,
    ⟨467, true, ((mkRat (133481) 1000000))⟩,
    ⟨357, true, ((mkRat (244113) 1000000))⟩,
    ⟨359, true, ((mkRat (15431) 100000))⟩,
    ⟨157, true, ((mkRat (379439) 1000000))⟩,
    ⟨379, true, ((mkRat (2949) 31250))⟩,
    ⟨479, true, ((mkRat (37319) 250000))⟩,
    ⟨135, true, ((mkRat (206577) 1000000))⟩,
    ⟨139, true, ((mkRat (48333) 250000))⟩,
    ⟨569, true, ((mkRat (140201) 1000000))⟩,
    ⟨245, true, ((mkRat (181867) 1000000))⟩,
    ⟨157, true, ((mkRat (409169) 1000000))⟩,
    ⟨159, true, ((mkRat (47523) 250000))⟩,
    ⟨69, true, ((mkRat (49353) 200000))⟩,
    ⟨36, false, ((mkRat (733547) 1000000))⟩,
    ⟨37, true, ((mkRat (430113) 1000000))⟩,
    ⟨39, true, ((mkRat (34031) 100000))⟩,
    ⟨49, true, ((mkRat (15501) 31250))⟩,
    ⟨67, true, ((mkRat (86553) 200000))⟩,
    ⟨137, true, ((mkRat (3807) 10000))⟩,
    ⟨147, true, ((mkRat (319481) 1000000))⟩,
    ⟨459, true, ((mkRat (326201) 1000000))⟩,
    ⟨45, false, ((mkRat (84753) 200000))⟩,
    ⟨345, true, ((mkRat (232889) 500000))⟩,
    ⟨39, false, ((mkRat (161447) 250000))⟩,
    ⟨49, false, ((mkRat (336837) 500000))⟩,
    ⟨379, true, ((mkRat (53479) 500000))⟩,
    ⟨157, false, ((mkRat (156209) 250000))⟩,
    ⟨359, true, ((mkRat (1063) 6250))⟩,
    ⟨145, true, ((mkRat (2469) 15625))⟩,
    ⟨467, true, ((mkRat (35481) 250000))⟩,
    ⟨356, true, ((mkRat (261941) 1000000))⟩,
    ⟨459, false, ((mkRat (993) 2000))⟩,
    ⟨479, true, ((mkRat (30169) 200000))⟩,
    ⟨67, false, ((mkRat (302179) 500000))⟩,
    ⟨367, false, ((mkRat (34113) 62500))⟩,
    ⟨567, false, ((mkRat (125947) 250000))⟩,
    ⟨39, false, ((mkRat (19361) 31250))⟩,
    ⟨239, true, ((mkRat (63397) 500000))⟩,
    ⟨467, true, ((mkRat (19781) 125000))⟩,
    ⟨479, true, ((mkRat (78663) 500000))⟩,
    ⟨39, true, ((mkRat (4451) 12500))⟩,
    ⟨367, true, ((mkRat (146479) 500000))⟩,
    ⟨567, false, ((mkRat (24459) 50000))⟩,
    ⟨459, false, ((mkRat (245051) 500000))⟩,
    ⟨45, true, ((mkRat (106819) 500000))⟩,
    ⟨359, true, ((mkRat (88777) 500000))⟩,
    ⟨134, true, ((mkRat (198417) 500000))⟩,
    ⟨249, true, ((mkRat (114961) 500000))⟩,
    ⟨46, true, ((mkRat (31301) 200000))⟩,
    ⟨467, true, ((mkRat (20193) 125000))⟩,
    ⟨357, true, ((mkRat (127263) 500000))⟩,
    ⟨379, true, ((mkRat (111267) 1000000))⟩,
    ⟨479, true, ((mkRat (3253) 20000))⟩,
    ⟨257, true, ((mkRat (19331) 100000))⟩,
    ⟨139, true, ((mkRat (215511) 1000000))⟩,
    ⟨356, true, ((mkRat (4196) 15625))⟩,
    ⟨369, true, ((mkRat (47703) 500000))⟩,
    ⟨569, true, ((mkRat (30911) 200000))⟩,
    ⟨245, true, ((mkRat (11683) 62500))⟩,
    ⟨157, true, ((mkRat (82757) 200000))⟩,
    ⟨69, true, ((mkRat (61789) 250000))⟩,
    ⟨27, true, ((mkRat (37931) 100000))⟩,
    ⟨37, true, ((mkRat (220263) 500000))⟩,
    ⟨39, true, ((mkRat (181777) 500000))⟩,
    ⟨49, true, ((mkRat (496661) 1000000))⟩,
    ⟨67, true, ((mkRat (108289) 250000))⟩,
    ⟨367, true, ((mkRat (299673) 1000000))⟩,
    ⟨368, true, ((mkRat (140703) 500000))⟩,
    ⟨567, false, ((mkRat (121471) 250000))⟩,
    ⟨459, true, ((mkRat (68111) 200000))⟩,
    ⟨459, false, ((mkRat (242389) 500000))⟩,
    ⟨567, true, ((mkRat (68111) 200000))⟩,
    ⟨345, true, ((mkRat (47431) 100000))⟩,
    ⟨359, true, ((mkRat (37539) 200000))⟩,
    ⟨45, false, ((mkRat (25969) 62500))⟩,
    ⟨45, true, ((mkRat (213733) 1000000))⟩,
    ⟨345, false, ((mkRat (673797) 1000000))⟩,
    ⟨568, true, ((mkRat (121281) 1000000))⟩,
    ⟨279, true, ((mkRat (29223) 250000))⟩,
    ⟨379, true, ((mkRat (113903) 1000000))⟩,
    ⟨36, false, ((mkRat (293) 400))⟩,
    ⟨46, true, ((mkRat (6299) 40000))⟩,
    ⟨367, false, ((mkRat (545193) 1000000))⟩,
    ⟨39, false, ((mkRat (123793) 200000))⟩,
    ⟨67, false, ((mkRat (295579) 500000))⟩,
    ⟨467, true, ((mkRat (8217) 50000))⟩,
    ⟨479, true, ((mkRat (164289) 1000000))⟩,
    ⟨39, true, ((mkRat (74739) 200000))⟩,
    ⟨49, true, ((mkRat (497631) 1000000))⟩,
    ⟨247, true, ((mkRat (511103) 1000000))⟩,
    ⟨367, true, ((mkRat (302309) 1000000))⟩,
    ⟨567, false, ((mkRat (30193) 62500))⟩,
    ⟨459, false, ((mkRat (483139) 1000000))⟩,
    ⟨458, true, ((mkRat (307281) 1000000))⟩,
    ⟨19, true, ((mkRat (287869) 1000000))⟩,
    ⟨45, true, ((mkRat (214081) 1000000))⟩,
    ⟨359, true, ((mkRat (189147) 1000000))⟩,
    ⟨249, true, ((mkRat (230511) 1000000))⟩,
    ⟨46, true, ((mkRat (157523) 1000000))⟩,
    ⟨467, true, ((mkRat (165213) 1000000))⟩,
    ⟨357, true, ((mkRat (32687) 125000))⟩,
    ⟨279, true, ((mkRat (29473) 250000))⟩,
    ⟨379, true, ((mkRat (116861) 1000000))⟩,
    ⟨479, true, ((mkRat (5169) 31250))⟩,
    ⟨257, true, ((mkRat (197821) 1000000))⟩,
    ⟨139, true, ((mkRat (218629) 1000000))⟩,
    ⟨356, true, ((mkRat (54749) 200000))⟩,
    ⟨369, true, ((mkRat (24121) 250000))⟩,
    ⟨569, true, ((mkRat (79047) 500000))⟩,
    ⟨157, true, ((mkRat (103611) 250000))⟩,
    ⟨69, true, ((mkRat (247331) 1000000))⟩,
    ⟨689, true, ((mkRat (18699) 200000))⟩,
    ⟨17, true, ((mkRat (473869) 1000000))⟩,
    ⟨27, true, ((mkRat (383821) 1000000))⟩,
    ⟨36, false, ((mkRat (732291) 1000000))⟩,
    ⟨37, true, ((mkRat (55937) 125000))⟩,
    ⟨39, true, ((mkRat (375147) 1000000))⟩,
    ⟨49, true, ((mkRat (248927) 500000))⟩,
    ⟨67, true, ((mkRat (433331) 1000000))⟩,
    ⟨247, true, ((mkRat (513811) 1000000))⟩,
    ⟨367, true, ((mkRat (61269) 200000))⟩,
    ⟨368, true, ((mkRat (282979) 1000000))⟩,
    ⟨567, false, ((mkRat (96443) 200000))⟩,
    ⟨459, true, ((mkRat (172047) 500000))⟩,
    ⟨459, false, ((mkRat (24101) 50000))⟩,
    ⟨567, true, ((mkRat (172047) 500000))⟩,
    ⟨359, true, ((mkRat (11903) 62500))⟩,
    ⟨45, true, ((mkRat (42823) 200000))⟩,
    ⟨345, false, ((mkRat (21047) 31250))⟩,
    ⟨568, true, ((mkRat (60809) 500000))⟩,
    ⟨279, true, ((mkRat (119419) 1000000))⟩,
    ⟨379, true, ((mkRat (118593) 1000000))⟩,
    ⟨46, true, ((mkRat (39399) 250000))⟩,
    ⟨367, false, ((mkRat (545149) 1000000))⟩,
    ⟨39, false, ((mkRat (99) 160))⟩,
    ⟨67, false, ((mkRat (3663) 6250))⟩,
    ⟨467, true, ((mkRat (41453) 250000))⟩,
    ⟨479, true, ((mkRat (165823) 1000000))⟩,
    ⟨39, true, ((mkRat (5882) 15625))⟩,
    ⟨49, false, ((mkRat (13459) 20000))⟩,
    ⟨49, true, ((mkRat (497927) 1000000))⟩,
    ⟨247, true, ((mkRat (515753) 1000000))⟩,
    ⟨367, true, ((mkRat (308077) 1000000))⟩,
    ⟨567, false, ((mkRat (30101) 62500))⟩,
    ⟨459, false, ((mkRat (96321) 200000))⟩,
    ⟨458, true, ((mkRat (153809) 500000))⟩,
    ⟨19, true, ((mkRat (288279) 1000000))⟩,
    ⟨45, true, ((mkRat (1071) 5000))⟩,
    ⟨359, true, ((mkRat (7619) 40000))⟩,
    ⟨134, true, ((mkRat (397261) 1000000))⟩,
    ⟨249, true, ((mkRat (11531) 50000))⟩,
    ⟨46, true, ((mkRat (19701) 125000))⟩,
    ⟨467, true, ((mkRat (33207) 200000))⟩,
    ⟨279, true, ((mkRat (119783) 1000000))⟩,
    ⟨379, true, ((mkRat (23979) 200000))⟩,
    ⟨479, true, ((mkRat (20759) 125000))⟩,
    ⟨257, true, ((mkRat (99793) 500000))⟩,
    ⟨139, true, ((mkRat (11047) 50000))⟩,
    ⟨356, true, ((mkRat (274529) 1000000))⟩,
    ⟨369, true, ((mkRat (97197) 1000000))⟩,
    ⟨569, true, ((mkRat (79439) 500000))⟩,
    ⟨245, true, ((mkRat (23373) 125000))⟩,
    ⟨159, true, ((mkRat (46043) 200000))⟩,
    ⟨69, true, ((mkRat (247447) 1000000))⟩,
    ⟨689, true, ((mkRat (23409) 250000))⟩,
    ⟨17, true, ((mkRat (474279) 1000000))⟩,
    ⟨27, true, ((mkRat (192793) 500000))⟩,
    ⟨36, false, ((mkRat (366103) 500000))⟩,
    ⟨39, true, ((mkRat (15059) 40000))⟩,
    ⟨49, true, ((mkRat (99611) 200000))⟩,
    ⟨67, true, ((mkRat (433447) 1000000))⟩,
    ⟨157, true, ((mkRat (83243) 200000))⟩,
    ⟨247, true, ((mkRat (20659) 40000))⟩,
    ⟨367, true, ((mkRat (77523) 250000))⟩,
    ⟨368, true, ((mkRat (283833) 1000000))⟩,
    ⟨567, false, ((mkRat (481393) 1000000))⟩,
    ⟨459, true, ((mkRat (172439) 500000))⟩,
    ⟨459, false, ((mkRat (120339) 250000))⟩,
    ⟨567, true, ((mkRat (172439) 500000))⟩,
    ⟨345, true, ((mkRat (47439) 100000))⟩,
    ⟨359, true, ((mkRat (191129) 1000000))⟩,
    ⟨45, false, ((mkRat (6491) 15625))⟩,
    ⟨45, true, ((mkRat (214219) 1000000))⟩,
    ⟨345, false, ((mkRat (168349) 250000))⟩,
    ⟨568, true, ((mkRat (60889) 500000))⟩,
    ⟨279, true, ((mkRat (120273) 1000000))⟩,
    ⟨379, true, ((mkRat (24043) 200000))⟩,
    ⟨46, true, ((mkRat (39409) 250000))⟩,
    ⟨367, false, ((mkRat (545133) 1000000))⟩,
    ⟨39, false, ((mkRat (38667) 62500))⟩,
    ⟨67, false, ((mkRat (292471) 500000))⟩,
    ⟨467, true, ((mkRat (166169) 1000000))⟩,
    ⟨479, true, ((mkRat (6647) 40000))⟩,
    ⟨39, true, ((mkRat (377129) 1000000))⟩,
    ⟨49, false, ((mkRat (336299) 500000))⟩,
    ⟨49, true, ((mkRat (498083) 1000000))⟩,
    ⟨247, true, ((mkRat (129267) 250000))⟩,
    ⟨367, true, ((mkRat (77603) 250000))⟩,
    ⟨567, false, ((mkRat (481259) 1000000))⟩,
    ⟨459, false, ((mkRat (481253) 1000000))⟩,
    ⟨458, true, ((mkRat (153889) 500000))⟩,
    ⟨19, true, ((mkRat (288423) 1000000))⟩,
    ⟨45, true, ((mkRat (214251) 1000000))⟩,
    ⟨134, true, ((mkRat (397469) 1000000))⟩,
    ⟨249, true, ((mkRat (115339) 500000))⟩,
    ⟨46, true, ((mkRat (3941) 25000))⟩,
    ⟨467, true, ((mkRat (10389) 62500))⟩,
    ⟨357, true, ((mkRat (65391) 250000))⟩,
    ⟨279, true, ((mkRat (963) 8000))⟩,
    ⟨379, true, ((mkRat (120499) 1000000))⟩,
    ⟨479, true, ((mkRat (20779) 125000))⟩,
    ⟨257, true, ((mkRat (24967) 125000))⟩,
    ⟨139, true, ((mkRat (110501) 500000))⟩,
    ⟨356, true, ((mkRat (137313) 500000))⟩,
    ⟨369, true, ((mkRat (97209) 1000000))⟩,
    ⟨569, true, ((mkRat (79677) 500000))⟩,
    ⟨245, true, ((mkRat (46753) 250000))⟩,
    ⟨159, true, ((mkRat (115347) 500000))⟩,
    ⟨69, true, ((mkRat (247449) 1000000))⟩,
    ⟨689, true, ((mkRat (23429) 250000))⟩,
    ⟨17, true, ((mkRat (474423) 1000000))⟩,
    ⟨27, true, ((mkRat (48217) 125000))⟩,
    ⟨36, false, ((mkRat (366087) 500000))⟩,
    ⟨37, true, ((mkRat (111891) 250000))⟩,
    ⟨49, true, ((mkRat (498089) 1000000))⟩,
    ⟨67, true, ((mkRat (433449) 1000000))⟩,
    ⟨157, true, ((mkRat (208347) 500000))⟩,
    ⟨247, true, ((mkRat (103457) 200000))⟩,
    ⟨367, true, ((mkRat (77677) 250000))⟩,
    ⟨368, true, ((mkRat (11357) 40000))⟩,
    ⟨567, false, ((mkRat (120301) 250000))⟩,
    ⟨459, true, ((mkRat (172677) 500000))⟩,
    ⟨459, false, ((mkRat (120299) 250000))⟩,
    ⟨567, true, ((mkRat (172677) 500000))⟩,
    ⟨345, true, ((mkRat (474429) 1000000))⟩,
    ⟨359, true, ((mkRat (191263) 1000000))⟩,
    ⟨45, false, ((mkRat (83077) 200000))⟩,
    ⟨345, false, ((mkRat (673357) 1000000))⟩,
    ⟨568, true, ((mkRat (121807) 1000000))⟩,
    ⟨279, true, ((mkRat (120447) 1000000))⟩,
    ⟨379, true, ((mkRat (120557) 1000000))⟩,
    ⟨46, true, ((mkRat (3153) 20000))⟩,
    ⟨367, false, ((mkRat (545127) 1000000))⟩,
    ⟨39, false, ((mkRat (154663) 250000))⟩,
    ⟨67, false, ((mkRat (14617) 25000))⟩,
    ⟨467, true, ((mkRat (33251) 200000))⟩,
    ⟨479, true, ((mkRat (166257) 1000000))⟩,
    ⟨39, true, ((mkRat (377263) 1000000))⟩,
    ⟨49, false, ((mkRat (168129) 250000))⟩,
    ⟨49, true, ((mkRat (498099) 1000000))⟩,
    ⟨247, true, ((mkRat (258691) 500000))⟩,
    ⟨367, true, ((mkRat (155383) 500000))⟩,
    ⟨567, false, ((mkRat (481173) 1000000))⟩,
    ⟨459, false, ((mkRat (481171) 1000000))⟩,
    ⟨458, true, ((mkRat (307807) 1000000))⟩,
    ⟨19, true, ((mkRat (72111) 250000))⟩,
    ⟨45, true, ((mkRat (10713) 50000))⟩,
    ⟨134, true, ((mkRat (397517) 1000000))⟩,
    ⟨249, true, ((mkRat (57671) 250000))⟩,
    ⟨46, true, ((mkRat (157651) 1000000))⟩,
    ⟨467, true, ((mkRat (166269) 1000000))⟩,
    ⟨357, true, ((mkRat (130799) 500000))⟩,
    ⟨279, true, ((mkRat (120467) 1000000))⟩,
    ⟨379, true, ((mkRat (120621) 1000000))⟩,
    ⟨479, true, ((mkRat (16627) 100000))⟩,
    ⟨257, true, ((mkRat (12487) 62500))⟩,
    ⟨139, true, ((mkRat (221041) 1000000))⟩,
    ⟨356, true, ((mkRat (68663) 250000))⟩,
    ⟨369, true, ((mkRat (1519) 15625))⟩,
    ⟨569, true, ((mkRat (159533) 1000000))⟩,
    ⟨245, true, ((mkRat (93509) 500000))⟩,
    ⟨159, true, ((mkRat (230953) 1000000))⟩,
    ⟨69, true, ((mkRat (4949) 20000))⟩,
    ⟨689, true, ((mkRat (46871) 500000))⟩,
    ⟨17, true, ((mkRat (118611) 250000))⟩,
    ⟨27, true, ((mkRat (6028) 15625))⟩,
    ⟨36, false, ((mkRat (732163) 1000000))⟩,
    ⟨37, true, ((mkRat (223799) 500000))⟩,
    ⟨49, true, ((mkRat (498101) 1000000))⟩,
    ⟨67, true, ((mkRat (8669) 20000))⟩,
    ⟨157, true, ((mkRat (416953) 1000000))⟩,
    ⟨247, true, ((mkRat (517421) 1000000))⟩,
    ⟨367, true, ((mkRat (310837) 1000000))⟩,
    ⟨368, true, ((mkRat (141979) 500000))⟩,
    ⟨567, false, ((mkRat (481159) 1000000))⟩,
    ⟨459, true, ((mkRat (345533) 1000000))⟩,
    ⟨459, false, ((mkRat (240579) 500000))⟩,
    ⟨567, true, ((mkRat (345533) 1000000))⟩,
    ⟨345, true, ((mkRat (237219) 500000))⟩,
    ⟨359, true, ((mkRat (38259) 200000))⟩,
    ⟨45, false, ((mkRat (25961) 62500))⟩,
    ⟨345, false, ((mkRat (673347) 1000000))⟩,
    ⟨568, true, ((mkRat (121817) 1000000))⟩,
    ⟨279, true, ((mkRat (60243) 500000))⟩,
    ⟨379, true, ((mkRat (120637) 1000000))⟩,
    ⟨46, true, ((mkRat (157653) 1000000))⟩,
    ⟨367, false, ((mkRat (272563) 500000))⟩,
    ⟨39, false, ((mkRat (309323) 500000))⟩,
    ⟨67, false, ((mkRat (292309) 500000))⟩,
    ⟨467, true, ((mkRat (41569) 250000))⟩,
    ⟨479, true, ((mkRat (41569) 250000))⟩,
    ⟨39, true, ((mkRat (75459) 200000))⟩,
    ⟨49, false, ((mkRat (672497) 1000000))⟩,
    ⟨49, true, ((mkRat (498103) 1000000))⟩,
    ⟨247, true, ((mkRat (258723) 500000))⟩,
    ⟨367, true, ((mkRat (310853) 1000000))⟩,
    ⟨567, false, ((mkRat (7518) 15625))⟩,
    ⟨459, false, ((mkRat (7518) 15625))⟩,
    ⟨458, true, ((mkRat (307817) 1000000))⟩,
    ⟨19, true, ((mkRat (288449) 1000000))⟩,
    ⟨45, true, ((mkRat (214263) 1000000))⟩,
    ⟨134, true, ((mkRat (397529) 1000000))⟩,
    ⟨249, true, ((mkRat (46137) 200000))⟩,
    ⟨46, true, ((mkRat (78827) 500000))⟩,
    ⟨467, true, ((mkRat (166279) 1000000))⟩,
    ⟨357, true, ((mkRat (52321) 200000))⟩,
    ⟨279, true, ((mkRat (120491) 1000000))⟩,
    ⟨379, true, ((mkRat (120653) 1000000))⟩,
    ⟨479, true, ((mkRat (166279) 1000000))⟩,
    ⟨257, true, ((mkRat (199807) 1000000))⟩,
    ⟨139, true, ((mkRat (44211) 200000))⟩,
    ⟨369, true, ((mkRat (97219) 1000000))⟩,
    ⟨569, true, ((mkRat (79807) 500000))⟩,
    ⟨245, true, ((mkRat (9351) 50000))⟩,
    ⟨159, true, ((mkRat (28881) 125000))⟩,
    ⟨69, true, ((mkRat (247451) 1000000))⟩,
    ⟨689, true, ((mkRat (46877) 500000))⟩,
    ⟨17, true, ((mkRat (474449) 1000000))⟩,
    ⟨27, true, ((mkRat (385807) 1000000))⟩,
    ⟨37, true, ((mkRat (89521) 200000))⟩,
    ⟨49, true, ((mkRat (99621) 200000))⟩,
    ⟨67, true, ((mkRat (433451) 1000000))⟩,
    ⟨157, true, ((mkRat (52131) 125000))⟩,
    ⟨247, true, ((mkRat (103491) 200000))⟩,
    ⟨367, true, ((mkRat (38859) 125000))⟩,
    ⟨368, true, ((mkRat (283973) 1000000))⟩,
    ⟨567, false, ((mkRat (481149) 1000000))⟩,
    ⟨459, true, ((mkRat (172807) 500000))⟩,
    ⟨459, false, ((mkRat (481149) 1000000))⟩,
    ⟨567, true, ((mkRat (172807) 500000))⟩,
    ⟨345, true, ((mkRat (11861) 25000))⟩,
    ⟨359, true, ((mkRat (23913) 125000))⟩,
    ⟨45, false, ((mkRat (207687) 500000))⟩,
    ⟨568, true, ((mkRat (121821) 1000000))⟩,
    ⟨279, true, ((mkRat (7531) 62500))⟩,
    ⟨379, true, ((mkRat (120657) 1000000))⟩,
    ⟨67, false, ((mkRat (146151) 250000))⟩,
    ⟨467, true, ((mkRat (166281) 1000000))⟩,
    ⟨678, true, ((mkRat (128951) 1000000))⟩,
    ⟨479, true, ((mkRat (166281) 1000000))⟩,
    ⟨39, true, ((mkRat (47163) 125000))⟩,
    ⟨49, false, ((mkRat (168123) 250000))⟩,
    ⟨247, true, ((mkRat (258731) 500000))⟩,
    ⟨367, true, ((mkRat (77719) 250000))⟩,
    ⟨567, false, ((mkRat (481147) 1000000))⟩,
    ⟨459, false, ((mkRat (481147) 1000000))⟩,
    ⟨458, true, ((mkRat (307821) 1000000))⟩,
    ⟨134, true, ((mkRat (99383) 250000))⟩,
    ⟨249, true, ((mkRat (115343) 500000))⟩,
    ⟨467, true, ((mkRat (83141) 500000))⟩,
    ⟨357, true, ((mkRat (261607) 1000000))⟩,
    ⟨279, true, ((mkRat (120497) 1000000))⟩,
    ⟨379, true, ((mkRat (6033) 50000))⟩,
    ⟨479, true, ((mkRat (83141) 500000))⟩,
    ⟨257, true, ((mkRat (199811) 1000000))⟩,
    ⟨139, true, ((mkRat (110529) 500000))⟩,
    ⟨369, true, ((mkRat (4861) 50000))⟩,
    ⟨569, true, ((mkRat (159647) 1000000))⟩,
    ⟨259, true, ((mkRat (127731) 1000000))⟩,
    ⟨159, true, ((mkRat (23109) 100000))⟩,
    ⟨27, true, ((mkRat (385811) 1000000))⟩,
    ⟨29, true, ((mkRat (313731) 1000000))⟩,
    ⟨37, true, ((mkRat (447607) 1000000))⟩,
    ⟨49, false, ((mkRat (672491) 1000000))⟩,
    ⟨147, true, ((mkRat (176141) 500000))⟩,
    ⟨157, true, ((mkRat (41709) 100000))⟩,
    ⟨247, true, ((mkRat (103493) 200000))⟩,
    ⟨367, true, ((mkRat (1943) 6250))⟩,
    ⟨567, false, ((mkRat (240573) 500000))⟩,
    ⟨459, true, ((mkRat (345647) 1000000))⟩,
    ⟨567, true, ((mkRat (345647) 1000000))⟩,
    ⟨345, true, ((mkRat (474441) 1000000))⟩,
    ⟨359, true, ((mkRat (95653) 500000))⟩,
    ⟨45, false, ((mkRat (415373) 1000000))⟩,
    ⟨149, false, ((mkRat (76819) 200000))⟩,
    ⟨279, true, ((mkRat (120499) 1000000))⟩,
    ⟨379, true, ((mkRat (120661) 1000000))⟩,
    ⟨46, false, ((mkRat (81079) 250000))⟩,
    ⟨67, false, ((mkRat (2923) 5000))⟩,
    ⟨489, true, ((mkRat (67261) 500000))⟩,
    ⟨39, true, ((mkRat (188653) 500000))⟩,
    ⟨247, true, ((mkRat (517467) 1000000))⟩,
    ⟨348, true, ((mkRat (160261) 500000))⟩,
    ⟨367, true, ((mkRat (310881) 1000000))⟩,
    ⟨357, true, ((mkRat (32701) 125000))⟩,
    ⟨379, true, ((mkRat (60331) 500000))⟩,
    ⟨569, true, ((mkRat (159661) 1000000))⟩,
    ⟨159, true, ((mkRat (231107) 1000000))⟩,
    ⟨37, true, ((mkRat (55951) 125000))⟩,
    ⟨157, true, ((mkRat (417107) 1000000))⟩,
    ⟨347, true, ((mkRat (47493) 125000))⟩,
    ⟨459, true, ((mkRat (345661) 1000000))⟩,
    ⟨257, true, ((mkRat (49953) 250000))⟩,
    ⟨569, true, ((mkRat (159667) 1000000))⟩,
    ⟨27, true, ((mkRat (96453) 250000))⟩,
    ⟨459, true, ((mkRat (345667) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmppmStage1Records_eq : bittt_node_rpmpmmpppmmmppmStage1Records = bittt_node_rpmpmmpppmmmppmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmppmStage1Area0_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area1_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area2_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area3_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area4_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area5_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area6_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area7_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area8_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area9_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area10_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area11_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area12_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area13_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area14_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area15_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area16_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area17_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area18_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area19_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area20_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area21_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area22_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area23_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area24_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area25_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area26_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area27_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area28_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area29_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area30_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area31_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area32_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area33_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area34_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records (408,3) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Area_checked :
    bittt_node_rpmpmmpppmmmppmStage1.area.check .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmppmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 3)] bittt_node_rpmpmmpppmmmppmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmppmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppmStage1Area0_checked, bittt_node_rpmpmmpppmmmppmStage1Area1_checked, bittt_node_rpmpmmpppmmmppmStage1Area2_checked, bittt_node_rpmpmmpppmmmppmStage1Area3_checked, bittt_node_rpmpmmpppmmmppmStage1Area4_checked, bittt_node_rpmpmmpppmmmppmStage1Area5_checked, bittt_node_rpmpmmpppmmmppmStage1Area6_checked, bittt_node_rpmpmmpppmmmppmStage1Area7_checked, bittt_node_rpmpmmpppmmmppmStage1Area8_checked, bittt_node_rpmpmmpppmmmppmStage1Area9_checked, bittt_node_rpmpmmpppmmmppmStage1Area10_checked, bittt_node_rpmpmmpppmmmppmStage1Area11_checked, bittt_node_rpmpmmpppmmmppmStage1Area12_checked, bittt_node_rpmpmmpppmmmppmStage1Area13_checked, bittt_node_rpmpmmpppmmmppmStage1Area14_checked, bittt_node_rpmpmmpppmmmppmStage1Area15_checked, bittt_node_rpmpmmpppmmmppmStage1Area16_checked, bittt_node_rpmpmmpppmmmppmStage1Area17_checked, bittt_node_rpmpmmpppmmmppmStage1Area18_checked, bittt_node_rpmpmmpppmmmppmStage1Area19_checked, bittt_node_rpmpmmpppmmmppmStage1Area20_checked, bittt_node_rpmpmmpppmmmppmStage1Area21_checked, bittt_node_rpmpmmpppmmmppmStage1Area22_checked, bittt_node_rpmpmmpppmmmppmStage1Area23_checked, bittt_node_rpmpmmpppmmmppmStage1Area24_checked, bittt_node_rpmpmmpppmmmppmStage1Area25_checked, bittt_node_rpmpmmpppmmmppmStage1Area26_checked, bittt_node_rpmpmmpppmmmppmStage1Area27_checked, bittt_node_rpmpmmpppmmmppmStage1Area28_checked, bittt_node_rpmpmmpppmmmppmStage1Area29_checked, bittt_node_rpmpmmpppmmmppmStage1Area30_checked, bittt_node_rpmpmmpppmmmppmStage1Area31_checked, bittt_node_rpmpmmpppmmmppmStage1Area32_checked, bittt_node_rpmpmmpppmmmppmStage1Area33_checked, bittt_node_rpmpmmpppmmmppmStage1Area34_checked]

theorem bittt_node_rpmpmmpppmmmppmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Factors_checked : bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppmStage1Factors0_checked, bittt_node_rpmpmmpppmmmppmStage1Factors1_checked, bittt_node_rpmpmmpppmmmppmStage1Factors2_checked, bittt_node_rpmpmmpppmmmppmStage1Factors3_checked]

def bittt_node_rpmpmmpppmmmppmStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox1 : Box := [((mkRat (498699) 1000000), (mkRat (704997) 1000000)), ((mkRat (498699) 1000000), (mkRat (704997) 1000000)), ((mkRat (26383) 200000), (mkRat (376221) 1000000)), ((mkRat (26383) 200000), (mkRat (193509) 1000000)), ((mkRat (247607) 1000000), (mkRat (223481) 500000)), ((mkRat (131097) 1000000), (mkRat (18453) 100000)), ((mkRat (261739) 1000000), (mkRat (277547) 500000)), ((mkRat (144889) 250000), (mkRat (814123) 1000000)), ((mkRat (946567) 1000000), 1), ((mkRat (286237) 500000), (mkRat (874989) 1000000)), ((mkRat (494447) 1000000), (mkRat (437491) 500000)), ((mkRat (94903) 125000), 1), ((mkRat (266571) 500000), (mkRat (212827) 250000)), ((mkRat (420759) 1000000), (mkRat (736759) 1000000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1CutData1 = some bittt_node_rpmpmmpppmmmppmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData2 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox2 : Box := [((mkRat (498699) 1000000), (mkRat (665773) 1000000)), ((mkRat (498699) 1000000), (mkRat (704997) 1000000)), ((mkRat (26383) 200000), (mkRat (376221) 1000000)), ((mkRat (26383) 200000), (mkRat (193509) 1000000)), ((mkRat (247607) 1000000), (mkRat (42649) 100000)), ((mkRat (131097) 1000000), (mkRat (18453) 100000)), ((mkRat (261739) 1000000), (mkRat (277547) 500000)), ((mkRat (144889) 250000), (mkRat (814123) 1000000)), ((mkRat (946567) 1000000), 1), ((mkRat (286237) 500000), (mkRat (43741) 50000)), ((mkRat (501143) 1000000), (mkRat (174969) 200000)), ((mkRat (94903) 125000), 1), ((mkRat (266571) 500000), (mkRat (212827) 250000)), ((mkRat (420759) 1000000), (mkRat (736759) 1000000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox1 bittt_node_rpmpmmpppmmmppmStage1CutData2 = some bittt_node_rpmpmmpppmmmppmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData3 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox3 : Box := [((mkRat (498699) 1000000), (mkRat (665773) 1000000)), ((mkRat (503983) 1000000), (mkRat (704997) 1000000)), ((mkRat (26383) 200000), (mkRat (376221) 1000000)), ((mkRat (26383) 200000), (mkRat (193509) 1000000)), ((mkRat (247607) 1000000), (mkRat (42649) 100000)), ((mkRat (26383) 200000), (mkRat (18453) 100000)), ((mkRat (261739) 1000000), (mkRat (277547) 500000)), ((mkRat (144889) 250000), (mkRat (814123) 1000000)), ((mkRat (946567) 1000000), 1), ((mkRat (286237) 500000), (mkRat (43741) 50000)), ((mkRat (501143) 1000000), (mkRat (174969) 200000)), ((mkRat (94903) 125000), 1), ((mkRat (535827) 1000000), (mkRat (837581) 1000000)), ((mkRat (44501) 100000), (mkRat (736759) 1000000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox2 bittt_node_rpmpmmpppmmmppmStage1CutData3 = some bittt_node_rpmpmmpppmmmppmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData4 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox4 : Box := [((mkRat (498699) 1000000), (mkRat (665773) 1000000)), ((mkRat (503983) 1000000), (mkRat (704997) 1000000)), ((mkRat (26383) 200000), (mkRat (369659) 1000000)), ((mkRat (26383) 200000), (mkRat (193509) 1000000)), ((mkRat (249041) 1000000), (mkRat (42649) 100000)), ((mkRat (26383) 200000), (mkRat (18453) 100000)), ((mkRat (263819) 1000000), (mkRat (277547) 500000)), ((mkRat (305581) 500000), (mkRat (814123) 1000000)), ((mkRat (946567) 1000000), 1), ((mkRat (286237) 500000), (mkRat (43741) 50000)), ((mkRat (501143) 1000000), (mkRat (174969) 200000)), ((mkRat (94903) 125000), 1), ((mkRat (535827) 1000000), (mkRat (837581) 1000000)), ((mkRat (44501) 100000), (mkRat (736759) 1000000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox3 bittt_node_rpmpmmpppmmmppmStage1CutData4 = some bittt_node_rpmpmmpppmmmppmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData5 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox5 : Box := [((mkRat (498699) 1000000), (mkRat (665773) 1000000)), ((mkRat (503983) 1000000), (mkRat (704997) 1000000)), ((mkRat (26383) 200000), (mkRat (369659) 1000000)), ((mkRat (26383) 200000), (mkRat (192367) 1000000)), ((mkRat (249041) 1000000), (mkRat (42649) 100000)), ((mkRat (26383) 200000), (mkRat (18453) 100000)), ((mkRat (263819) 1000000), (mkRat (481857) 1000000)), ((mkRat (305581) 500000), (mkRat (814123) 1000000)), ((mkRat (946567) 1000000), 1), ((mkRat (286237) 500000), (mkRat (43741) 50000)), ((mkRat (501143) 1000000), (mkRat (174969) 200000)), ((mkRat (94903) 125000), 1), ((mkRat (557201) 1000000), (mkRat (815061) 1000000)), ((mkRat (447989) 1000000), (mkRat (736759) 1000000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox4 bittt_node_rpmpmmpppmmmppmStage1CutData5 = some bittt_node_rpmpmmpppmmmppmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData6 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox6 : Box := [((mkRat (498699) 1000000), (mkRat (665773) 1000000)), ((mkRat (503983) 1000000), (mkRat (704997) 1000000)), ((mkRat (26383) 200000), (mkRat (369659) 1000000)), ((mkRat (26383) 200000), (mkRat (192367) 1000000)), ((mkRat (249041) 1000000), (mkRat (42649) 100000)), ((mkRat (26383) 200000), (mkRat (3673) 20000)), ((mkRat (263819) 1000000), (mkRat (481857) 1000000)), ((mkRat (305581) 500000), (mkRat (789429) 1000000)), ((mkRat (189653) 200000), 1), ((mkRat (286237) 500000), (mkRat (43741) 50000)), ((mkRat (501143) 1000000), (mkRat (174969) 200000)), ((mkRat (94903) 125000), 1), ((mkRat (565627) 1000000), (mkRat (815061) 1000000)), ((mkRat (447989) 1000000), (mkRat (727041) 1000000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox5 bittt_node_rpmpmmpppmmmppmStage1CutData6 = some bittt_node_rpmpmmpppmmmppmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData7 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox7 : Box := [((mkRat (503983) 1000000), (mkRat (665773) 1000000)), ((mkRat (503983) 1000000), (mkRat (665773) 1000000)), ((mkRat (139687) 1000000), (mkRat (369659) 1000000)), ((mkRat (26383) 200000), (mkRat (192367) 1000000)), ((mkRat (249041) 1000000), (mkRat (42649) 100000)), ((mkRat (26383) 200000), (mkRat (3673) 20000)), ((mkRat (263819) 1000000), (mkRat (481857) 1000000)), ((mkRat (305581) 500000), (mkRat (789429) 1000000)), ((mkRat (189653) 200000), 1), ((mkRat (289747) 500000), (mkRat (43741) 50000)), ((mkRat (501143) 1000000), (mkRat (13669) 15625)), ((mkRat (94903) 125000), 1), ((mkRat (565627) 1000000), (mkRat (815061) 1000000)), ((mkRat (447989) 1000000), (mkRat (727041) 1000000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox6 bittt_node_rpmpmmpppmmmppmStage1CutData7 = some bittt_node_rpmpmmpppmmmppmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData8 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox8 : Box := [((mkRat (503983) 1000000), (mkRat (665773) 1000000)), ((mkRat (503983) 1000000), (mkRat (665773) 1000000)), ((mkRat (139687) 1000000), (mkRat (369659) 1000000)), ((mkRat (139687) 1000000), (mkRat (192367) 1000000)), ((mkRat (249041) 1000000), (mkRat (42649) 100000)), ((mkRat (26383) 200000), (mkRat (3673) 20000)), ((mkRat (263819) 1000000), (mkRat (481857) 1000000)), ((mkRat (305581) 500000), (mkRat (789429) 1000000)), ((mkRat (189653) 200000), 1), ((mkRat (581321) 1000000), (mkRat (43741) 50000)), ((mkRat (501143) 1000000), (mkRat (873493) 1000000)), ((mkRat (764003) 1000000), 1), ((mkRat (565627) 1000000), (mkRat (815061) 1000000)), ((mkRat (447989) 1000000), (mkRat (727041) 1000000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox7 bittt_node_rpmpmmpppmmmppmStage1CutData8 = some bittt_node_rpmpmmpppmmmppmStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData9 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox9 : Box := [((mkRat (503983) 1000000), (mkRat (663533) 1000000)), ((mkRat (253199) 500000), (mkRat (665773) 1000000)), ((mkRat (139687) 1000000), (mkRat (369659) 1000000)), ((mkRat (139687) 1000000), (mkRat (192367) 1000000)), ((mkRat (249041) 1000000), (mkRat (196627) 500000)), ((mkRat (26383) 200000), (mkRat (3673) 20000)), ((mkRat (263819) 1000000), (mkRat (481857) 1000000)), ((mkRat (305581) 500000), (mkRat (789429) 1000000)), ((mkRat (189653) 200000), 1), ((mkRat (581321) 1000000), (mkRat (54579) 62500)), ((mkRat (512251) 1000000), (mkRat (873493) 1000000)), ((mkRat (764003) 1000000), 1), ((mkRat (565627) 1000000), (mkRat (815061) 1000000)), ((mkRat (447989) 1000000), (mkRat (727041) 1000000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox8 bittt_node_rpmpmmpppmmmppmStage1CutData9 = some bittt_node_rpmpmmpppmmmppmStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData10 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox10 : Box := [((mkRat (503983) 1000000), (mkRat (663533) 1000000)), ((mkRat (253199) 500000), (mkRat (665773) 1000000)), ((mkRat (139687) 1000000), (mkRat (363997) 1000000)), ((mkRat (139687) 1000000), (mkRat (192367) 1000000)), ((mkRat (258181) 1000000), (mkRat (196627) 500000)), ((mkRat (139687) 1000000), (mkRat (3673) 20000)), ((mkRat (34319) 125000), (mkRat (481857) 1000000)), ((mkRat (305581) 500000), (mkRat (789429) 1000000)), ((mkRat (189653) 200000), 1), ((mkRat (581321) 1000000), (mkRat (54579) 62500)), ((mkRat (512251) 1000000), (mkRat (873493) 1000000)), ((mkRat (764003) 1000000), 1), ((mkRat (565627) 1000000), (mkRat (815061) 1000000)), ((mkRat (117807) 250000), (mkRat (727041) 1000000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox9 bittt_node_rpmpmmpppmmmppmStage1CutData10 = some bittt_node_rpmpmmpppmmmppmStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData11 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox11 : Box := [((mkRat (503983) 1000000), (mkRat (663533) 1000000)), ((mkRat (253199) 500000), (mkRat (665773) 1000000)), ((mkRat (139687) 1000000), (mkRat (363997) 1000000)), ((mkRat (139687) 1000000), (mkRat (182111) 1000000)), ((mkRat (258181) 1000000), (mkRat (196627) 500000)), ((mkRat (139687) 1000000), (mkRat (87931) 500000)), ((mkRat (34319) 125000), (mkRat (476177) 1000000)), ((mkRat (77277) 125000), (mkRat (789429) 1000000)), ((mkRat (189653) 200000), 1), ((mkRat (581321) 1000000), (mkRat (54579) 62500)), ((mkRat (512251) 1000000), (mkRat (873493) 1000000)), ((mkRat (764003) 1000000), 1), ((mkRat (565627) 1000000), (mkRat (16247) 20000)), ((mkRat (117807) 250000), (mkRat (727041) 1000000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox10 bittt_node_rpmpmmpppmmmppmStage1CutData11 = some bittt_node_rpmpmmpppmmmppmStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData12 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox12 : Box := [((mkRat (503983) 1000000), (mkRat (663533) 1000000)), ((mkRat (253199) 500000), (mkRat (665773) 1000000)), ((mkRat (139687) 1000000), (mkRat (363997) 1000000)), ((mkRat (139687) 1000000), (mkRat (182111) 1000000)), ((mkRat (258181) 1000000), (mkRat (196627) 500000)), ((mkRat (139687) 1000000), (mkRat (87931) 500000)), ((mkRat (34319) 125000), (mkRat (476177) 1000000)), ((mkRat (77277) 125000), (mkRat (196713) 250000)), ((mkRat (38553) 40000), 1), ((mkRat (305313) 500000), (mkRat (54579) 62500)), ((mkRat (512251) 1000000), (mkRat (873493) 1000000)), ((mkRat (764003) 1000000), 1), ((mkRat (289537) 500000), (mkRat (16247) 20000)), ((mkRat (117807) 250000), (mkRat (180679) 250000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox11 bittt_node_rpmpmmpppmmmppmStage1CutData12 = some bittt_node_rpmpmmpppmmmppmStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData13 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox13 : Box := [((mkRat (253199) 500000), (mkRat (663533) 1000000)), ((mkRat (253199) 500000), (mkRat (663533) 1000000)), ((mkRat (70079) 500000), (mkRat (363997) 1000000)), ((mkRat (139687) 1000000), (mkRat (182111) 1000000)), ((mkRat (258181) 1000000), (mkRat (196627) 500000)), ((mkRat (139687) 1000000), (mkRat (87931) 500000)), ((mkRat (34319) 125000), (mkRat (476177) 1000000)), ((mkRat (77277) 125000), (mkRat (196713) 250000)), ((mkRat (38553) 40000), 1), ((mkRat (305313) 500000), (mkRat (436609) 500000)), ((mkRat (512251) 1000000), (mkRat (109153) 125000)), ((mkRat (764003) 1000000), 1), ((mkRat (289537) 500000), (mkRat (16247) 20000)), ((mkRat (117807) 250000), (mkRat (180679) 250000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox12 bittt_node_rpmpmmpppmmmppmStage1CutData13 = some bittt_node_rpmpmmpppmmmppmStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData14 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox14 : Box := [((mkRat (510677) 1000000), (mkRat (663533) 1000000)), ((mkRat (253199) 500000), (mkRat (663533) 1000000)), ((mkRat (70079) 500000), (mkRat (363997) 1000000)), ((mkRat (70079) 500000), (mkRat (182111) 1000000)), ((mkRat (258181) 1000000), (mkRat (196627) 500000)), ((mkRat (139687) 1000000), (mkRat (87931) 500000)), ((mkRat (34319) 125000), (mkRat (476177) 1000000)), ((mkRat (77277) 125000), (mkRat (196713) 250000)), ((mkRat (38553) 40000), 1), ((mkRat (305313) 500000), (mkRat (436609) 500000)), ((mkRat (256463) 500000), (mkRat (174627) 200000)), ((mkRat (191449) 250000), 1), ((mkRat (289537) 500000), (mkRat (16247) 20000)), ((mkRat (117807) 250000), (mkRat (180679) 250000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox13 bittt_node_rpmpmmpppmmmppmStage1CutData14 = some bittt_node_rpmpmmpppmmmppmStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData15 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox15 : Box := [((mkRat (510677) 1000000), (mkRat (655977) 1000000)), ((mkRat (101633) 200000), (mkRat (663533) 1000000)), ((mkRat (70079) 500000), (mkRat (363997) 1000000)), ((mkRat (70079) 500000), (mkRat (182111) 1000000)), ((mkRat (258181) 1000000), (mkRat (23779) 62500)), ((mkRat (139687) 1000000), (mkRat (87931) 500000)), ((mkRat (34319) 125000), (mkRat (476177) 1000000)), ((mkRat (77277) 125000), (mkRat (196713) 250000)), ((mkRat (38553) 40000), 1), ((mkRat (305313) 500000), (mkRat (873121) 1000000)), ((mkRat (256463) 500000), (mkRat (174627) 200000)), ((mkRat (766407) 1000000), 1), ((mkRat (289537) 500000), (mkRat (16247) 20000)), ((mkRat (117807) 250000), (mkRat (180679) 250000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox14 bittt_node_rpmpmmpppmmmppmStage1CutData15 = some bittt_node_rpmpmmpppmmmppmStage1CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData16 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox16 : Box := [((mkRat (510677) 1000000), (mkRat (655977) 1000000)), ((mkRat (528823) 1000000), (mkRat (663533) 1000000)), ((mkRat (70079) 500000), (mkRat (363997) 1000000)), ((mkRat (70079) 500000), (mkRat (182111) 1000000)), ((mkRat (258181) 1000000), (mkRat (23779) 62500)), ((mkRat (70079) 500000), (mkRat (87931) 500000)), ((mkRat (138787) 500000), (mkRat (476177) 1000000)), ((mkRat (77277) 125000), (mkRat (196713) 250000)), ((mkRat (38553) 40000), 1), ((mkRat (305313) 500000), (mkRat (873121) 1000000)), ((mkRat (256463) 500000), (mkRat (174627) 200000)), ((mkRat (394853) 500000), 1), ((mkRat (289537) 500000), (mkRat (16247) 20000)), ((mkRat (236409) 500000), (mkRat (180679) 250000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut16_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox15 bittt_node_rpmpmmpppmmmppmStage1CutData16 = some bittt_node_rpmpmmpppmmmppmStage1CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData17 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 80).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox17 : Box := [((mkRat (510677) 1000000), (mkRat (655977) 1000000)), ((mkRat (528823) 1000000), (mkRat (663533) 1000000)), ((mkRat (70079) 500000), (mkRat (160473) 500000)), ((mkRat (70079) 500000), (mkRat (182111) 1000000)), ((mkRat (16327) 62500), (mkRat (23779) 62500)), ((mkRat (70079) 500000), (mkRat (87931) 500000)), ((mkRat (138787) 500000), (mkRat (467611) 1000000)), ((mkRat (31571) 50000), (mkRat (196713) 250000)), ((mkRat (38553) 40000), 1), ((mkRat (305313) 500000), (mkRat (873121) 1000000)), ((mkRat (256463) 500000), (mkRat (174627) 200000)), ((mkRat (394853) 500000), 1), ((mkRat (289537) 500000), (mkRat (402053) 500000)), ((mkRat (236409) 500000), (mkRat (180679) 250000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut17_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox16 bittt_node_rpmpmmpppmmmppmStage1CutData17 = some bittt_node_rpmpmmpppmmmppmStage1CutBox17 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData18 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 85).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox18 : Box := [((mkRat (510677) 1000000), (mkRat (655977) 1000000)), ((mkRat (528823) 1000000), (mkRat (663533) 1000000)), ((mkRat (70079) 500000), (mkRat (160473) 500000)), ((mkRat (70079) 500000), (mkRat (181043) 1000000)), ((mkRat (16327) 62500), (mkRat (23779) 62500)), ((mkRat (70079) 500000), (mkRat (17501) 100000)), ((mkRat (138787) 500000), (mkRat (467611) 1000000)), ((mkRat (31571) 50000), (mkRat (196713) 250000)), ((mkRat (241287) 250000), 1), ((mkRat (125123) 200000), (mkRat (873121) 1000000)), ((mkRat (256463) 500000), (mkRat (174627) 200000)), ((mkRat (394853) 500000), 1), ((mkRat (290607) 500000), (mkRat (402053) 500000)), ((mkRat (236409) 500000), (mkRat (180679) 250000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut18_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox17 bittt_node_rpmpmmpppmmmppmStage1CutData18 = some bittt_node_rpmpmmpppmmmppmStage1CutBox18 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmStage1CutData19 : List Cut := (bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates.drop 90).take 5
def bittt_node_rpmpmmpppmmmppmStage1CutBox19 : Box := [((mkRat (528823) 1000000), (mkRat (655977) 1000000)), ((mkRat (528823) 1000000), (mkRat (655977) 1000000)), ((mkRat (70079) 500000), (mkRat (160473) 500000)), ((mkRat (70079) 500000), (mkRat (181043) 1000000)), ((mkRat (16327) 62500), (mkRat (23779) 62500)), ((mkRat (70079) 500000), (mkRat (17501) 100000)), ((mkRat (138787) 500000), (mkRat (467611) 1000000)), ((mkRat (31571) 50000), (mkRat (786337) 1000000)), ((mkRat (241287) 250000), 1), ((mkRat (125123) 200000), (mkRat (873121) 1000000)), ((mkRat (256463) 500000), (mkRat (436559) 500000)), ((mkRat (394853) 500000), 1), ((mkRat (290607) 500000), (mkRat (402053) 500000)), ((mkRat (236409) 500000), (mkRat (90107) 125000))]
theorem bittt_node_rpmpmmpppmmmppmStage1Cut19_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1CutBox18 bittt_node_rpmpmmpppmmmppmStage1CutData19 = some bittt_node_rpmpmmpppmmmppmStage1CutBox19 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates = some bittt_node_rpmpmmpppmmmppmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmppmStage1CutData1 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData2 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData3 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData4 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData5 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData6 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData7 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData8 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData9 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData10 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData11 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData12 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData13 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData14 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData15 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData16 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData17 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData18 ++ (bittt_node_rpmpmmpppmmmppmStage1CutData19))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmppmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmppmStage1CutBox19 = bittt_node_rpmpmmpppmmmppmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1Input updates = some bittt_node_rpmpmmpppmmmppmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut16_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut17_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppmStage1Cut18_checked (bittt_node_rpmpmmpppmmmppmStage1Cut19_checked))))))))))))))))))))

theorem bittt_node_rpmpmmpppmmmppmStage1Coordinate_checked :
    bittt_node_rpmpmmpppmmmppmStage1.coordinate.check .bittt bittt_node_rpmpmmpppmmmppmStage1Input bittt_node_rpmpmmpppmmmppmStage1Facts6 bittt_node_rpmpmmpppmmmppmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmppmStage1Factors_checked bittt_node_rpmpmmpppmmmppmStage1Cuts_checked

theorem bittt_node_rpmpmmpppmmmppmStage1_checked : bittt_node_rpmpmmpppmmmppmStage1.check .bittt bittt_node_rpmpmmpppmmmppmStage1Input (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmppmStage1Signs_checked bittt_node_rpmpmmpppmmmppmStage1Area_checked (bittt_node_rpmpmmpppmmmppmStage1Records_eq ▸ bittt_node_rpmpmmpppmmmppmStage1Coordinate_checked)

def bittt_node_rpmpmmpppmmmppmEndInput : Box := [((mkRat (528823) 1000000), (mkRat (655977) 1000000)), ((mkRat (528823) 1000000), (mkRat (655977) 1000000)), ((mkRat (70079) 500000), (mkRat (160473) 500000)), ((mkRat (70079) 500000), (mkRat (181043) 1000000)), ((mkRat (16327) 62500), (mkRat (23779) 62500)), ((mkRat (70079) 500000), (mkRat (17501) 100000)), ((mkRat (138787) 500000), (mkRat (467611) 1000000)), ((mkRat (31571) 50000), (mkRat (786337) 1000000)), ((mkRat (241287) 250000), 1), ((mkRat (125123) 200000), (mkRat (873121) 1000000)), ((mkRat (256463) 500000), (mkRat (436559) 500000)), ((mkRat (394853) 500000), 1), ((mkRat (290607) 500000), (mkRat (402053) 500000)), ((mkRat (236409) 500000), (mkRat (90107) 125000))]

def bittt_node_rpmpmmpppmmmppmEndFacts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmpmmpppmmmppmEndSignData1 : List SignStep := (bittt_node_rpmpmmpppmmmppmEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmppmEndFacts1 : List SFact := bittt_node_rpmpmmpppmmmppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmEndFacts0
theorem bittt_node_rpmpmmpppmmmppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts0 bittt_node_rpmpmmpppmmmppmEndSignData1 = some bittt_node_rpmpmmpppmmmppmEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmEndSignData2 : List SignStep := (bittt_node_rpmpmmpppmmmppmEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmppmEndFacts2 : List SFact := bittt_node_rpmpmmpppmmmppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmEndFacts1
theorem bittt_node_rpmpmmpppmmmppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts1 bittt_node_rpmpmmpppmmmppmEndSignData2 = some bittt_node_rpmpmmpppmmmppmEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmEndSignData3 : List SignStep := (bittt_node_rpmpmmpppmmmppmEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmppmEndFacts3 : List SFact := bittt_node_rpmpmmpppmmmppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmEndFacts2
theorem bittt_node_rpmpmmpppmmmppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts2 bittt_node_rpmpmmpppmmmppmEndSignData3 = some bittt_node_rpmpmmpppmmmppmEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmEndSignData4 : List SignStep := (bittt_node_rpmpmmpppmmmppmEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmppmEndFacts4 : List SFact := bittt_node_rpmpmmpppmmmppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmEndFacts3
theorem bittt_node_rpmpmmpppmmmppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts3 bittt_node_rpmpmmpppmmmppmEndSignData4 = some bittt_node_rpmpmmpppmmmppmEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmEndSignData5 : List SignStep := (bittt_node_rpmpmmpppmmmppmEnd.signs.drop 32).take 8
def bittt_node_rpmpmmpppmmmppmEndFacts5 : List SFact := bittt_node_rpmpmmpppmmmppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmEndFacts4
theorem bittt_node_rpmpmmpppmmmppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts4 bittt_node_rpmpmmpppmmmppmEndSignData5 = some bittt_node_rpmpmmpppmmmppmEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppmEndSignData6 : List SignStep := (bittt_node_rpmpmmpppmmmppmEnd.signs.drop 40).take 3
def bittt_node_rpmpmmpppmmmppmEndFacts6 : List SFact := bittt_node_rpmpmmpppmmmppmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppmEndFacts5
theorem bittt_node_rpmpmmpppmmmppmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts5 bittt_node_rpmpmmpppmmmppmEndSignData6 = some bittt_node_rpmpmmpppmmmppmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts0 bittt_node_rpmpmmpppmmmppmEnd.signs = some bittt_node_rpmpmmpppmmmppmEndFacts6 := by
  let chunks := bittt_node_rpmpmmpppmmmppmEndSignData1 ++ (bittt_node_rpmpmmpppmmmppmEndSignData2 ++ (bittt_node_rpmpmmpppmmmppmEndSignData3 ++ (bittt_node_rpmpmmpppmmmppmEndSignData4 ++ (bittt_node_rpmpmmpppmmmppmEndSignData5 ++ (bittt_node_rpmpmmpppmmmppmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts0 steps = some bittt_node_rpmpmmpppmmmppmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmppmEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppmEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppmEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppmEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppmEndSigns5_checked (bittt_node_rpmpmmpppmmmppmEndSigns6_checked))))))

theorem bittt_node_rpmpmmpppmmmppmEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndSeeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndSeeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmppmEnd.area.seeds (64,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndSeeds_checked : bittt_node_rpmpmmpppmmmppmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppmEndSeeds0_checked, bittt_node_rpmpmmpppmmmppmEndSeeds1_checked, bittt_node_rpmpmmpppmmmppmEndSeeds2_checked, bittt_node_rpmpmmpppmmmppmEndSeeds3_checked, bittt_node_rpmpmmpppmmmppmEndSeeds4_checked, bittt_node_rpmpmmpppmmmppmEndSeeds5_checked, bittt_node_rpmpmmpppmmmppmEndSeeds6_checked, bittt_node_rpmpmmpppmmmppmEndSeeds7_checked, bittt_node_rpmpmmpppmmmppmEndSeeds8_checked]

def bittt_node_rpmpmmpppmmmppmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (528823) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (8634093121) 62500000000))⟩,
    ⟨17, true, ((mkRat (127598115201) 250000000000))⟩,
    ⟨19, true, ((mkRat (153679665561) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (528823) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (208807348019) 500000000000))⟩,
    ⟨34, true, ((mkRat (470947486661) 500000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (240671059997) 500000000000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (22954766457) 100000000000))⟩,
    ⟨47, true, ((mkRat (807075554797) 1000000000000))⟩,
    ⟨49, true, ((mkRat (56338508399) 125000000000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (54773539859) 200000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (28078914831) 50000000000))⟩,
    ⟨134, true, ((mkRat (195490137449) 500000000000))⟩,
    ⟨145, true, ((mkRat (78640594561) 500000000000))⟩,
    ⟨147, true, ((mkRat (73180177303) 250000000000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (30453000561) 125000000000))⟩,
    ⟨239, true, ((mkRat (5755942839) 50000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (62841982491) 125000000000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (430305824529) 1000000000000))⟩,
    ⟨13, false, ((mkRat (655977) 1000000))⟩,
    ⟨17, false, ((mkRat (655977) 1000000))⟩,
    ⟨24, false, ((mkRat (655977) 1000000))⟩,
    ⟨34, false, ((mkRat (245088933759) 250000000000))⟩,
    ⟨37, false, ((mkRat (92230973327) 125000000000))⟩,
    ⟨38, false, ((mkRat (232027329423) 250000000000))⟩,
    ⟨45, false, ((mkRat (90204933759) 250000000000))⟩,
    ⟨47, false, ((mkRat (91231505283) 100000000000))⟩,
    ⟨134, false, ((mkRat (108308415519) 200000000000))⟩,
    ⟨147, false, ((mkRat (28600676679) 62500000000))⟩,
    ⟨234, false, ((mkRat (59591747709) 100000000000))⟩,
    ⟨238, false, ((mkRat (238139539281) 500000000000))⟩,
    ⟨247, false, ((mkRat (162105714693) 200000000000))⟩,
    ⟨278, false, ((mkRat (485057004537) 1000000000000))⟩,
    ⟨457, false, ((mkRat (361983258459) 500000000000))⟩,
    ⟨567, false, ((mkRat (237872858007) 500000000000))⟩,
    ⟨19, false, ((mkRat (469977) 1000000))⟩,
    ⟨49, false, ((mkRat (181579) 250000))⟩,
    ⟨234, true, ((mkRat (53703) 125000))⟩,
    ⟨236, false, ((mkRat (204959) 500000))⟩,
    ⟨238, true, ((mkRat (150559) 500000))⟩,
    ⟨239, false, ((mkRat (7257) 25000))⟩,
    ⟨27, true, ((mkRat (344323) 1000000))⟩,
    ⟨37, true, ((mkRat (45079) 100000))⟩,
    ⟨39, true, ((mkRat (179469) 500000))⟩,
    ⟨245, true, ((mkRat (173481) 1000000))⟩,
    ⟨137, true, ((mkRat (330279) 1000000))⟩,
    ⟨46, true, ((mkRat (229523) 1000000))⟩,
    ⟨146, true, ((mkRat (103757) 1000000))⟩,
    ⟨467, true, ((mkRat (18981) 125000))⟩,
    ⟨257, true, ((mkRat (22359) 100000))⟩,
    ⟨357, true, ((mkRat (154227) 500000))⟩,
    ⟨379, true, ((mkRat (114837) 1000000))⟩,
    ⟨479, true, ((mkRat (41337) 250000))⟩,
    ⟨489, true, ((mkRat (119181) 1000000))⟩,
    ⟨245, true, ((mkRat (9733) 50000))⟩,
    ⟨136, true, ((mkRat (51887) 250000))⟩,
    ⟨78, true, ((mkRat (35121) 100000))⟩,
    ⟨48, true, ((mkRat (349667) 1000000))⟩,
    ⟨137, true, ((mkRat (66123) 200000))⟩,
    ⟨236, true, ((mkRat (33579) 125000))⟩,
    ⟨269, true, ((mkRat (18973) 100000))⟩,
    ⟨359, true, ((mkRat (103489) 500000))⟩,
    ⟨245, true, ((mkRat (4043) 20000))⟩,
    ⟨467, true, ((mkRat (166947) 1000000))⟩,
    ⟨69, true, ((mkRat (13427) 50000))⟩,
    ⟨689, true, ((mkRat (4941) 50000))⟩,
    ⟨89, true, ((mkRat (124061) 500000))⟩,
    ⟨27, true, ((mkRat (40959) 100000))⟩,
    ⟨37, true, ((mkRat (247227) 500000))⟩,
    ⟨39, true, ((mkRat (196489) 500000))⟩,
    ⟨39, false, ((mkRat (146747) 250000))⟩,
    ⟨49, true, ((mkRat (591063) 1000000))⟩,
    ⟨47, true, ((mkRat (849411) 1000000))⟩,
    ⟨67, true, ((mkRat (22727) 50000))⟩,
    ⟨78, true, ((mkRat (217061) 500000))⟩,
    ⟨134, true, ((mkRat (80861) 200000))⟩,
    ⟨147, true, ((mkRat (45463) 125000))⟩,
    ⟨149, true, ((mkRat (289757) 1000000))⟩,
    ⟨234, true, ((mkRat (56829) 125000))⟩,
    ⟨249, true, ((mkRat (37573) 100000))⟩,
    ⟨347, true, ((mkRat (74637) 200000))⟩,
    ⟨368, true, ((mkRat (14241) 50000))⟩,
    ⟨345, true, ((mkRat (67081) 125000))⟩,
    ⟨459, true, ((mkRat (382477) 1000000))⟩,
    ⟨49, false, ((mkRat (640447) 1000000))⟩,
    ⟨249, false, ((mkRat (233453) 500000))⟩,
    ⟨479, true, ((mkRat (171987) 1000000))⟩,
    ⟨257, true, ((mkRat (56153) 250000))⟩,
    ⟨57, false, ((mkRat (11461) 62500))⟩,
    ⟨359, true, ((mkRat (111969) 500000))⟩,
    ⟨67, false, ((mkRat (248207) 500000))⟩,
    ⟨467, true, ((mkRat (41987) 250000))⟩,
    ⟨567, false, ((mkRat (107743) 250000))⟩,
    ⟨568, true, ((mkRat (124313) 1000000))⟩,
    ⟨267, true, ((mkRat (42117) 100000))⟩,
    ⟨467, false, ((mkRat (228253) 1000000))⟩,
    ⟨567, true, ((mkRat (362889) 1000000))⟩,
    ⟨29, true, ((mkRat (319269) 1000000))⟩,
    ⟨146, true, ((mkRat (117347) 1000000))⟩,
    ⟨246, false, ((mkRat (63271) 500000))⟩,
    ⟨269, true, ((mkRat (40781) 200000))⟩,
    ⟨467, true, ((mkRat (9249) 50000))⟩,
    ⟨678, true, ((mkRat (71267) 500000))⟩,
    ⟨249, false, ((mkRat (43147) 100000))⟩,
    ⟨279, true, ((mkRat (155637) 1000000))⟩,
    ⟨579, false, ((mkRat (18931) 125000))⟩,
    ⟨789, true, ((mkRat (1688) 15625))⟩,
    ⟨256, true, ((mkRat (37233) 250000))⟩,
    ⟨456, true, ((mkRat (126011) 1000000))⟩,
    ⟨567, false, ((mkRat (198053) 500000))⟩,
    ⟨569, true, ((mkRat (87769) 500000))⟩,
    ⟨469, false, ((mkRat (91487) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmppmEndRecords_eq : bittt_node_rpmpmmpppmmmppmEndRecords = bittt_node_rpmpmmpppmmmppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmppmEndArea0_checked :
    bittt_node_rpmpmmpppmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 bittt_node_rpmpmmpppmmmppmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndArea1_checked :
    bittt_node_rpmpmmpppmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 bittt_node_rpmpmmpppmmmppmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndArea2_checked :
    bittt_node_rpmpmmpppmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 bittt_node_rpmpmmpppmmmppmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndArea3_checked :
    bittt_node_rpmpmmpppmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 bittt_node_rpmpmmpppmmmppmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndArea4_checked :
    bittt_node_rpmpmmpppmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 bittt_node_rpmpmmpppmmmppmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndArea5_checked :
    bittt_node_rpmpmmpppmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 bittt_node_rpmpmmpppmmmppmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndArea6_checked :
    bittt_node_rpmpmmpppmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 bittt_node_rpmpmmpppmmmppmEndRecords (72,5) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppmEndArea_checked :
    bittt_node_rpmpmmpppmmmppmEnd.area.check .bittt bittt_node_rpmpmmpppmmmppmEndInput bittt_node_rpmpmmpppmmmppmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 5)] bittt_node_rpmpmmpppmmmppmEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpppmmmppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppmEndArea0_checked, bittt_node_rpmpmmpppmmmppmEndArea1_checked, bittt_node_rpmpmmpppmmmppmEndArea2_checked, bittt_node_rpmpmmpppmmmppmEndArea3_checked, bittt_node_rpmpmmpppmmmppmEndArea4_checked, bittt_node_rpmpmmpppmmmppmEndArea5_checked, bittt_node_rpmpmmpppmmmppmEndArea6_checked]

theorem bittt_node_rpmpmmpppmmmppmEnd_checked : bittt_node_rpmpmmpppmmmppmEnd.check .bittt bittt_node_rpmpmmpppmmmppmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpmmpppmmmppmEndSigns_checked bittt_node_rpmpmmpppmmmppmEndArea_checked
  rw [← bittt_node_rpmpmmpppmmmppmEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpppmmmppm : Branch :=
  .refine bittt_node_rpmpmmpppmmmppmStage0 (.refine bittt_node_rpmpmmpppmmmppmStage1 (.area bittt_node_rpmpmmpppmmmppmEnd))

theorem bittt_node_rpmpmmpppmmmppm_checked : bittt_node_rpmpmmpppmmmppm.check .bittt [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104801) 1000000), (mkRat (24659) 62500)), ((mkRat (104801) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (623457) 1000000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (232149) 1000000), (mkRat (32731) 50000)), ((mkRat (178243) 500000), (mkRat (838997) 1000000)), ((mkRat (28341) 31250), 1), ((mkRat (225527) 500000), (mkRat (880041) 1000000)), ((mkRat (449519) 1000000), (mkRat (880043) 1000000)), ((mkRat (148221) 200000), 1), ((mkRat (469191) 1000000), (mkRat (54431) 62500)), ((mkRat (367599) 1000000), (mkRat (847289) 1000000))] (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  change bittt_node_rpmpmmpppmmmppmStage0.check .bittt bittt_node_rpmpmmpppmmmppmStage0Input (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) && (bittt_node_rpmpmmpppmmmppmStage1.check .bittt bittt_node_rpmpmmpppmmmppmStage1Input (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) && (bittt_node_rpmpmmpppmmmppmEnd.check .bittt bittt_node_rpmpmmpppmmmppmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))))) = true
  rw [bittt_node_rpmpmmpppmmmppmStage0_checked, bittt_node_rpmpmmpppmmmppmStage1_checked, bittt_node_rpmpmmpppmmmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
