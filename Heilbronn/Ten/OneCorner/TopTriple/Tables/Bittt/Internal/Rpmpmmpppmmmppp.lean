module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpppmmmppp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmpppStage0 : Stage :=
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
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (2674972521) 3906250000)),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 3, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (445989) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (103535900361) 1000000000000))),
    (.floor (0, 1, 7) false, ((mkRat (12639774249) 31250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (57259543297) 62500000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (7263635703) 40000000000))),
    (.floor (0, 4, 7) false, ((mkRat (719888326803) 1000000000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (22928024947) 125000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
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
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (787288867849) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (887293) 1000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (887293) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (780855993599) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (887293) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989016750399) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (24531116109) 31250000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (4775231701) 7812500000))),
    (.cap (0, 4, 8) false .box, ((mkRat (160474890979) 200000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19381) 25000))),
    (.cap (2, 4, 7) false .box, ((mkRat (213567607177) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (346997931579) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (776226707577) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (2674972521) 3906250000)))], #[⟨.relation (.fan (0, 3, 4) 5), [56, 7, 10], ⟨areaIndex (3, 4, 5), false, ((mkRat (357213) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [63, 45, 48], ⟨areaIndex (4, 5, 9), false, ((mkRat (590227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [7, 3, 0, 13, 57], ⟨areaIndex (0, 1, 5), true, ((mkRat (20151) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 13, 7, 11, 57], ⟨areaIndex (0, 4, 5), true, ((mkRat (7753) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [9, 13, 7, 16, 57], ⟨areaIndex (0, 5, 8), true, ((mkRat (115273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [22, 25, 20, 26, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (9441) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 8, 9⟩), [34, 22, 38, 19, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (32597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 68, 39, 6, 65], ⟨areaIndex (0, 4, 6), true, ((mkRat (14449) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [31, 13, 40, 7, 58], ⟨areaIndex (3, 5, 7), true, ((mkRat (37011) 250000))⟩⟩,
    ⟨.relation (.six 0 6 4 5 7 8), [40, 15, 47, 72, 44, 12, 64], ⟨areaIndex (0, 6, 7), true, ((mkRat (41437) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [20, 16, 25, 9, 21, 15, 54], ⟨areaIndex (3, 6, 7), true, ((mkRat (149113) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [31, 15, 39, 9, 32, 69, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (126137) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [19, 5, 6, 18, 1, 28, 52], ⟨areaIndex (2, 4, 5), true, ((mkRat (27003) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [33, 5, 11, 28, 8, 77, 56], ⟨areaIndex (2, 5, 7), true, ((mkRat (26403) 200000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [77, 37, 40, 30, 78, 34, 61], ⟨areaIndex (3, 5, 9), true, ((mkRat (52311) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [68, 50, 13, 46, 11, 49, 63], ⟨areaIndex (0, 8, 9), true, ((mkRat (60307) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [56, 7, 68], ⟨areaIndex (3, 4, 5), false, ((mkRat (43887) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [76, 7, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (312137) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [73, 7, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (83511) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [79, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (145311) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [42, 72, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (33049) 100000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [17, 80, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (153307) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [75, 20, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (335113) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 76, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (312137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [51, 18, 5, 67, 83, 87, 29], ⟨areaIndex (3, 5, 7), true, ((mkRat (150073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [53, 25, 74, 2, 85, 23, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (29473) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 3, 7, false⟩, [54, 70, 15, 2, 83, 87, 36], ⟨areaIndex (3, 6, 7), true, ((mkRat (150979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [55, 77, 68, 5, 84, 30, 34], ⟨areaIndex (3, 5, 9), true, ((mkRat (123071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [56, 88, 68, 7, 56], ⟨areaIndex (0, 4, 5), false, ((mkRat (14597) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [56, 32, 72, 82, 86, 36, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (56543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [57, 89, 13, 7, 9, 86], ⟨areaIndex (0, 5, 8), true, ((mkRat (7409) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [57, 89, 13, 7, 53, 60], ⟨areaIndex (1, 5, 7), false, ((mkRat (768899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [57, 89, 13, 7, 15, 35, 94], ⟨areaIndex (5, 6, 8), true, ((mkRat (23483) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [59, 90, 15, 72, 14, 41, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (57279) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [81, 39, 76, 32, 0, 1, 67], ⟨areaIndex (0, 1, 6), true, ((mkRat (140777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [81, 39, 76, 32, 6, 68], ⟨areaIndex (0, 4, 6), true, ((mkRat (2297) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [81, 39, 76, 32, 33, 40], ⟨areaIndex (4, 6, 7), true, ((mkRat (64433) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [63, 48, 45, 41, 27, 28, 29], ⟨areaIndex (2, 3, 9), true, ((mkRat (103833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [66, 98, 43, 39, 44, 47, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (122307) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [92, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (309071) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [90, 100, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (3579) 10000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [91, 20, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (336979) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 90, 97], ⟨areaIndex (4, 5, 8), true, ((mkRat (328307) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [39, 43, 98], ⟨areaIndex (4, 5, 9), true, ((mkRat (150279) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [88, 13, 40, 7, 93], ⟨areaIndex (3, 5, 7), true, ((mkRat (2504) 15625))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [20, 86, 25, 9, 106, 15, 54], ⟨areaIndex (3, 6, 7), true, ((mkRat (159307) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [88, 15, 39, 9, 32, 95, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (130357) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 8), [103, 68, 86, 39, 15, 40, 64], ⟨areaIndex (0, 6, 7), true, ((mkRat (42627) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [110, 20, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (345307) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 111, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (316357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [51, 18, 5, 67, 104, 71, 102], ⟨areaIndex (3, 5, 9), true, ((mkRat (131213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [53, 25, 112, 99, 105, 23, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (24153) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [57, 109, 13, 7, 15, 35, 103], ⟨areaIndex (5, 6, 8), true, ((mkRat (118507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [59, 116, 15, 100, 13, 40, 47], ⟨areaIndex (5, 6, 7), true, ((mkRat (196737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [59, 116, 15, 100, 14, 108, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (117057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [96, 118, 25, 24, 23, 107, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (6073) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [115, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (317213) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 120, 117], ⟨areaIndex (4, 5, 8), true, ((mkRat (332967) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [39, 43, 119], ⟨areaIndex (4, 5, 9), true, ((mkRat (303057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 19, 121, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (65711) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [20, 86, 25, 9, 113, 15, 54], ⟨areaIndex (3, 6, 7), true, ((mkRat (160299) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [114, 15, 39, 9, 32, 95, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (65423) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [125, 20, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (346299) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 126, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (158423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [51, 18, 5, 67, 121, 124, 102], ⟨areaIndex (3, 5, 9), true, ((mkRat (132297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [59, 120, 15, 100, 14, 123, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (58673) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [96, 118, 25, 24, 23, 122, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (15253) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [129, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (318297) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 131, 117], ⟨areaIndex (4, 5, 8), true, ((mkRat (333531) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [39, 43, 130], ⟨areaIndex (4, 5, 9), true, ((mkRat (151673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 19, 132, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (8233) 62500))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [20, 86, 25, 9, 127, 15, 54], ⟨areaIndex (3, 6, 7), true, ((mkRat (160417) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [128, 15, 39, 9, 32, 95, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (130903) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [136, 20, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (346417) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 137, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (316903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [51, 18, 5, 67, 132, 135, 102], ⟨areaIndex (3, 5, 9), true, ((mkRat (66231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [56, 139, 68, 7, 56], ⟨areaIndex (0, 4, 5), false, ((mkRat (289557) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [59, 131, 15, 100, 14, 134, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (5869) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [96, 118, 25, 24, 23, 133, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (30523) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [140, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (159231) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 143, 117], ⟨areaIndex (4, 5, 8), true, ((mkRat (333599) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [39, 43, 142], ⟨areaIndex (4, 5, 9), true, ((mkRat (15169) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 19, 144, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (5271) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [139, 13, 40, 7, 141], ⟨areaIndex (3, 5, 7), true, ((mkRat (162341) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [20, 86, 25, 9, 138, 15, 54], ⟨areaIndex (3, 6, 7), true, ((mkRat (160431) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [139, 15, 39, 9, 32, 95, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (130909) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [148, 7, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (348341) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [149, 20, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (346431) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 150, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (316909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [51, 18, 5, 67, 144, 147, 102], ⟨areaIndex (3, 5, 9), true, ((mkRat (132487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [59, 143, 15, 100, 14, 146, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (14673) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [96, 118, 25, 24, 23, 145, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (1221) 10000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [63, 118, 101, 39, 6, 7, 151], ⟨areaIndex (0, 3, 6), true, ((mkRat (332223) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [154, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (318487) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 156, 117], ⟨areaIndex (4, 5, 8), true, ((mkRat (333607) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [39, 43, 155], ⟨areaIndex (4, 5, 9), true, ((mkRat (37923) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 19, 158, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (65891) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [20, 86, 25, 9, 152, 15, 54], ⟨areaIndex (3, 6, 7), true, ((mkRat (160433) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [153, 15, 39, 9, 32, 95, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (13091) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [162, 20, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (346433) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 163, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (31691) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [51, 18, 5, 67, 158, 161, 102], ⟨areaIndex (3, 5, 9), true, ((mkRat (13249) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [56, 165, 68, 7, 56], ⟨areaIndex (0, 4, 5), false, ((mkRat (579107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [96, 118, 25, 24, 23, 159, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (122101) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [166, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (31849) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 168, 117], ⟨areaIndex (4, 5, 8), true, ((mkRat (41701) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 19, 169, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (131783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [51, 18, 5, 67, 169, 171, 102], ⟨areaIndex (3, 5, 9), true, ((mkRat (132491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [96, 118, 25, 24, 23, 170, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (61051) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [172, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (318491) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 173, 117], ⟨areaIndex (4, 5, 8), true, ((mkRat (333609) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 9 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 164 (1, 3, 7) true, [((mkRat (-346433) 1000000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 22 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 175 (4, 5, 8) true, [((mkRat (-333609) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 38 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 39 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 25 (1, 6, 7) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 157 (0, 3, 6) true, [((mkRat (-332223) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 174 (0, 3, 9) true, [((mkRat (-318491) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 167 (0, 4, 5) false, [((mkRat (579107) 1000000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 40 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 160 (4, 5, 9) true, [((mkRat (-37923) 125000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 35 (3, 6, 8) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [9] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩],
    [⟨0, 2, true, ((mkRat (104813) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (148223) 200000))⟩,
    ⟨2, 3, true, ((mkRat (104813) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (225623) 500000))⟩,
    ⟨4, 2, false, ((mkRat (286919) 1000000))⟩,
    ⟨4, 11, true, ((mkRat (839739) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (96497) 200000))⟩,
    ⟨6, 12, false, ((mkRat (430449) 500000))⟩,
    ⟨7, 6, true, ((mkRat (29021) 125000))⟩,
    ⟨8, 7, false, ((mkRat (79261) 100000))⟩,
    ⟨9, 7, true, ((mkRat (356557) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (91917) 250000))⟩,
    ⟨11, 4, false, ((mkRat (623423) 1000000))⟩,
    ⟨12, 8, true, ((mkRat (453461) 500000))⟩,
    ⟨13, 12, true, ((mkRat (469203) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (3273) 5000))⟩,
    ⟨15, 4, false, ((mkRat (309959) 500000))⟩,
    ⟨6, 12, false, ((mkRat (107611) 125000))⟩,
    ⟨7, 6, true, ((mkRat (238527) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (198141) 250000))⟩,
    ⟨9, 7, true, ((mkRat (357223) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (65451) 100000))⟩],
    [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (309959) 500000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (238527) 1000000), (mkRat (65451) 100000)), ((mkRat (357223) 1000000), (mkRat (198141) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (225623) 500000), (mkRat (880041) 1000000)), ((mkRat (96497) 200000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (469203) 1000000), (mkRat (107611) 125000)), ((mkRat (91917) 250000), (mkRat (847289) 1000000))]⟩⟩

def bittt_node_rpmpmmpppmmmpppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-16943164531) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-15082859491) 125000000000)),
    .box (0, 4, 5) false ((mkRat (-7263635703) 40000000000)),
    .box (0, 4, 6) false ((mkRat (-17523419103) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-289139683587) 1000000000000)),
    .box (0, 5, 8) true ((mkRat (-6191111959) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (22369543823) 500000000000)),
    .box (1, 3, 5) false ((mkRat (-1622678527) 62500000000)),
    .box (1, 5, 7) true ((mkRat (-4330978273) 20000000000)),
    .box (1, 5, 8) true ((mkRat (-10176165277) 50000000000)),
    .box (1, 5, 9) true ((mkRat (1822454423) 500000000000)),
    .box (2, 6, 7) false ((mkRat (9425580151) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-24740283119) 100000000000)),
    .box (3, 5, 8) false ((mkRat (-109760420149) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-20798393773) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-326041269021) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (27226068641) 500000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (534986223) 781250000)),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 3, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (445989) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (106380418203) 1000000000000))),
    (.floor (0, 1, 7) false, ((mkRat (202238617929) 500000000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (939024834877) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (719898326803) 1000000000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (22929037111) 125000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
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
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (787288867849) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (887293) 1000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (887293) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (780855993599) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (887293) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989014235031) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (392491892207) 500000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (9495144651) 15625000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (792027436193) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (193807) 250000))),
    (.cap (2, 4, 7) false .box, ((mkRat (106782483527) 125000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (704394624803) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (69397581801) 100000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (776217547149) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (534986223) 781250000)))], #[⟨.relation (.fan (4, 5, 7) 9), [62, 43, 46], ⟨areaIndex (4, 5, 9), false, ((mkRat (295109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [6, 3, 0, 11, 55], ⟨areaIndex (0, 1, 5), true, ((mkRat (100757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [5, 11, 6, 9, 55], ⟨areaIndex (0, 4, 5), true, ((mkRat (98269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 11, 6, 14, 55], ⟨areaIndex (0, 5, 8), true, ((mkRat (57637) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [20, 23, 18, 24, 58], ⟨areaIndex (1, 6, 8), true, ((mkRat (23603) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 8, 9⟩), [32, 20, 36, 17, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (16299) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [30, 66, 37, 5, 60], ⟨areaIndex (0, 4, 6), true, ((mkRat (74963) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [29, 11, 38, 6, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (74453) 500000))⟩⟩,
    ⟨.relation (.six 0 6 4 5 7 8), [38, 13, 45, 70, 42, 10, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (83983) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 14, 23, 8, 19, 13, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (149113) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [29, 13, 37, 8, 30, 67, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (25557) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [17, 4, 5, 16, 1, 26, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (34353) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [31, 4, 9, 26, 7, 75, 54], ⟨areaIndex (2, 5, 7), true, ((mkRat (132693) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [75, 35, 38, 28, 76, 32, 59], ⟨areaIndex (3, 5, 9), true, ((mkRat (52479) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [66, 48, 11, 44, 9, 47, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (60471) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [54, 6, 66], ⟨areaIndex (3, 4, 5), false, ((mkRat (699477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [74, 6, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (62757) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [71, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (167453) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [77, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (145479) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [40, 70, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (167963) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [15, 78, 48], ⟨areaIndex (0, 7, 8), true, ((mkRat (153471) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [73, 18, 23], ⟨areaIndex (1, 3, 7), true, ((mkRat (335113) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [30, 74, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (62757) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [49, 16, 4, 65, 81, 85, 27], ⟨areaIndex (3, 5, 7), true, ((mkRat (6007) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [51, 23, 72, 2, 83, 21, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (118461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 3, 7, false⟩, [52, 68, 13, 2, 81, 85, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (37771) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [53, 75, 66, 4, 82, 28, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (123657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [54, 86, 66, 6, 54], ⟨areaIndex (0, 4, 5), false, ((mkRat (58223) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [54, 30, 70, 80, 84, 34, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (113117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [55, 87, 11, 6, 8, 84], ⟨areaIndex (0, 5, 8), true, ((mkRat (23717) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [55, 87, 11, 6, 51, 58], ⟨areaIndex (1, 5, 7), false, ((mkRat (12014) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [55, 87, 11, 6, 13, 33, 92], ⟨areaIndex (5, 6, 8), true, ((mkRat (117419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 88, 13, 70, 12, 39, 47], ⟨areaIndex (5, 6, 9), true, ((mkRat (2871) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [79, 37, 74, 30, 0, 1, 65], ⟨areaIndex (0, 1, 6), true, ((mkRat (140963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [79, 37, 74, 30, 5, 66], ⟨areaIndex (0, 4, 6), true, ((mkRat (7549) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [79, 37, 74, 30, 31, 38], ⟨areaIndex (4, 6, 7), true, ((mkRat (64683) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [62, 46, 43, 39, 25, 26, 27], ⟨areaIndex (2, 3, 9), true, ((mkRat (51917) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [64, 96, 41, 37, 42, 45, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (122307) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [90, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (309657) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [88, 98, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (362441) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [89, 18, 23], ⟨areaIndex (1, 3, 7), true, ((mkRat (84271) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 88, 95], ⟨areaIndex (4, 5, 8), true, ((mkRat (4111) 12500))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [37, 41, 96], ⟨areaIndex (4, 5, 9), true, ((mkRat (7521) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [86, 11, 38, 6, 91], ⟨areaIndex (3, 5, 7), true, ((mkRat (80487) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 84, 23, 8, 104, 13, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (79679) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [86, 13, 37, 8, 30, 93, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (66129) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 8), [101, 66, 84, 37, 13, 38, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (1069) 6250))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [23, 97, 110], ⟨areaIndex (0, 1, 7), true, ((mkRat (405003) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [108, 18, 23], ⟨areaIndex (1, 3, 7), true, ((mkRat (172679) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [30, 109, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (159129) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [49, 16, 4, 65, 102, 69, 100], ⟨areaIndex (3, 5, 9), true, ((mkRat (32821) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [51, 23, 110, 97, 103, 21, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (3031) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [55, 107, 11, 6, 0, 111], ⟨areaIndex (0, 1, 5), true, ((mkRat (5041) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [55, 107, 11, 6, 13, 33, 101], ⟨areaIndex (5, 6, 8), true, ((mkRat (29627) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [57, 115, 13, 98, 11, 38, 45], ⟨areaIndex (5, 6, 7), true, ((mkRat (7961) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 115, 13, 98, 12, 106, 47], ⟨areaIndex (5, 6, 9), true, ((mkRat (29351) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [94, 118, 23, 22, 21, 105, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (12153) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [79, 37, 109, 30, 0, 1, 116], ⟨areaIndex (0, 1, 6), true, ((mkRat (140971) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [23, 121, 110], ⟨areaIndex (0, 1, 7), true, ((mkRat (405011) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [114, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (79321) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [120, 98, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (36551) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 120, 117], ⟨areaIndex (4, 5, 8), true, ((mkRat (166519) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [37, 41, 119], ⟨areaIndex (4, 5, 9), true, ((mkRat (75851) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [6, 122, 0, 11, 55], ⟨areaIndex (0, 1, 5), true, ((mkRat (100821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [32, 0, 17, 123, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (131443) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 84, 23, 8, 112, 13, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (20043) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [113, 13, 37, 8, 30, 93, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (132783) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [129, 18, 23], ⟨areaIndex (1, 3, 7), true, ((mkRat (43293) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [30, 130, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (318783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [49, 16, 4, 127, 123, 128, 100], ⟨areaIndex (3, 5, 9), true, ((mkRat (132309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [51, 23, 110, 121, 124, 21, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (60781) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 134, 13, 98, 12, 126, 47], ⟨areaIndex (5, 6, 9), true, ((mkRat (23541) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [94, 118, 23, 22, 21, 125, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (122033) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [133, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (318309) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 136, 117], ⟨areaIndex (4, 5, 8), true, ((mkRat (333541) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [37, 41, 135], ⟨areaIndex (4, 5, 9), true, ((mkRat (60741) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [32, 0, 17, 137, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (32933) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 84, 23, 8, 131, 13, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (160461) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [132, 13, 37, 8, 30, 93, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (26569) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [141, 18, 23], ⟨areaIndex (1, 3, 7), true, ((mkRat (346461) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [30, 142, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (63769) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [49, 16, 4, 127, 137, 140, 100], ⟨areaIndex (3, 5, 9), true, ((mkRat (8279) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 136, 13, 98, 12, 139, 47], ⟨areaIndex (5, 6, 9), true, ((mkRat (117741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [94, 118, 23, 22, 21, 138, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (61047) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [145, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (4976) 15625))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [37, 41, 146], ⟨areaIndex (4, 5, 9), true, ((mkRat (303741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [32, 0, 17, 148, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (2059) 15625))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 84, 23, 8, 143, 13, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (6419) 40000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [144, 13, 37, 8, 30, 93, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (33213) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [151, 18, 23], ⟨areaIndex (1, 3, 7), true, ((mkRat (13859) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [30, 152, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (79713) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [49, 16, 4, 127, 148, 150, 100], ⟨areaIndex (3, 5, 9), true, ((mkRat (16561) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [57, 147, 13, 98, 12, 149, 47], ⟨areaIndex (5, 6, 9), true, ((mkRat (23549) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [155, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (39811) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [37, 41, 156], ⟨areaIndex (4, 5, 9), true, ((mkRat (60749) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [32, 0, 17, 157, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (65891) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 84, 23, 8, 153, 13, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (160477) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [154, 13, 37, 8, 30, 93, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (132853) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [160, 18, 23], ⟨areaIndex (1, 3, 7), true, ((mkRat (346477) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [30, 161, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (318853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [49, 16, 4, 127, 157, 159, 100], ⟨areaIndex (3, 5, 9), true, ((mkRat (132491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [54, 163, 66, 6, 54], ⟨areaIndex (0, 4, 5), false, ((mkRat (288581) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [164, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (318491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [32, 0, 17, 166, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (131783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [163, 11, 38, 6, 165], ⟨areaIndex (3, 5, 7), true, ((mkRat (40801) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [168, 6, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (87301) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [49, 16, 4, 127, 166, 167, 100], ⟨areaIndex (3, 5, 9), true, ((mkRat (33123) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [62, 118, 99, 37, 5, 6, 169], ⟨areaIndex (0, 3, 6), true, ((mkRat (17031) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [170, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (79623) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 162 (1, 3, 7) true, [((mkRat (-346477) 1000000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 171 (0, 3, 6) true, [((mkRat (-17031) 50000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 158 (4, 5, 9) true, [((mkRat (-60749) 200000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 33 (3, 6, 8) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 43 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 172 (0, 3, 9) true, [((mkRat (-79623) 250000), []), (-1, [2, 12]), (1, [13])]⟩],
    [⟨0, 9, true, ((mkRat (45129) 100000))⟩,
    ⟨1, 7, true, ((mkRat (18281) 50000))⟩,
    ⟨2, 12, true, ((mkRat (117403) 250000))⟩,
    ⟨3, 6, false, ((mkRat (130677) 200000))⟩,
    ⟨4, 13, false, ((mkRat (847227) 1000000))⟩,
    ⟨5, 13, true, ((mkRat (367713) 1000000))⟩],
    [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (309959) 500000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (238527) 1000000), (mkRat (130677) 200000)), ((mkRat (18281) 50000), (mkRat (198141) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (45129) 100000), (mkRat (880041) 1000000)), ((mkRat (96497) 200000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (117403) 250000), (mkRat (107611) 125000)), ((mkRat (367713) 1000000), (mkRat (847227) 1000000))]⟩⟩

def bittt_node_rpmpmmpppmmmpppStage0Input : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104801) 1000000), (mkRat (24659) 62500)), ((mkRat (104801) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (623457) 1000000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (232149) 1000000), (mkRat (32731) 50000)), ((mkRat (178243) 500000), (mkRat (838997) 1000000)), ((mkRat (28341) 31250), 1), ((mkRat (225527) 500000), (mkRat (880041) 1000000)), ((mkRat (449519) 1000000), (mkRat (880043) 1000000)), ((mkRat (148221) 200000), 1), ((mkRat (469191) 1000000), (mkRat (54431) 62500)), ((mkRat (367599) 1000000), (mkRat (847289) 1000000))]

def bittt_node_rpmpmmpppmmmpppStage0Facts0 : List SFact := (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmpmmpppmmmpppStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmpppStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmpppStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmmpppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppStage0Facts0
theorem bittt_node_rpmpmmpppmmmpppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts0 bittt_node_rpmpmmpppmmmpppStage0SignData1 = some bittt_node_rpmpmmpppmmmpppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmpppStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmpppStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmmpppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppStage0Facts1
theorem bittt_node_rpmpmmpppmmmpppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts1 bittt_node_rpmpmmpppmmmpppStage0SignData2 = some bittt_node_rpmpmmpppmmmpppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmpppStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmpppStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmmpppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppStage0Facts2
theorem bittt_node_rpmpmmpppmmmpppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts2 bittt_node_rpmpmmpppmmmpppStage0SignData3 = some bittt_node_rpmpmmpppmmmpppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmpppStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmpppStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmmpppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppStage0Facts3
theorem bittt_node_rpmpmmpppmmmpppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts3 bittt_node_rpmpmmpppmmmpppStage0SignData4 = some bittt_node_rpmpmmpppmmmpppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmpppStage0.signs.drop 32).take 7
def bittt_node_rpmpmmpppmmmpppStage0Facts5 : List SFact := bittt_node_rpmpmmpppmmmpppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppStage0Facts4
theorem bittt_node_rpmpmmpppmmmpppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts4 bittt_node_rpmpmmpppmmmpppStage0SignData5 = some bittt_node_rpmpmmpppmmmpppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts0 bittt_node_rpmpmmpppmmmpppStage0.signs = some bittt_node_rpmpmmpppmmmpppStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmpppStage0SignData1 ++ (bittt_node_rpmpmmpppmmmpppStage0SignData2 ++ (bittt_node_rpmpmmpppmmmpppStage0SignData3 ++ (bittt_node_rpmpmmpppmmmpppStage0SignData4 ++ (bittt_node_rpmpmmpppmmmpppStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts0 steps = some bittt_node_rpmpmmpppmmmpppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmpppStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpppStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpppStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpppStage0Signs4_checked (bittt_node_rpmpmmpppmmmpppStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmpppStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Seeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage0.area.seeds (64,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Seeds_checked : bittt_node_rpmpmmpppmmmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpppStage0Seeds0_checked, bittt_node_rpmpmmpppmmmpppStage0Seeds1_checked, bittt_node_rpmpmmpppmmmpppStage0Seeds2_checked, bittt_node_rpmpmmpppmmmpppStage0Seeds3_checked, bittt_node_rpmpmmpppmmmpppStage0Seeds4_checked, bittt_node_rpmpmmpppmmmpppStage0Seeds5_checked, bittt_node_rpmpmmpppmmmpppStage0Seeds6_checked, bittt_node_rpmpmmpppmmmpppStage0Seeds7_checked, bittt_node_rpmpmmpppmmmpppStage0Seeds8_checked]

def bittt_node_rpmpmmpppmmmpppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (445989) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (103535900361) 1000000000000))⟩,
    ⟨17, true, ((mkRat (12639774249) 31250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (57259543297) 62500000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (7263635703) 40000000000))⟩,
    ⟨47, true, ((mkRat (719888326803) 1000000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (22928024947) 125000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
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
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (787288867849) 1000000000000))⟩,
    ⟨13, false, ((mkRat (887293) 1000000))⟩,
    ⟨17, false, ((mkRat (887293) 1000000))⟩,
    ⟨18, false, ((mkRat (780855993599) 1000000000000))⟩,
    ⟨24, false, ((mkRat (887293) 1000000))⟩,
    ⟨34, false, ((mkRat (989016750399) 1000000000000))⟩,
    ⟨37, false, ((mkRat (24531116109) 31250000000))⟩,
    ⟨45, false, ((mkRat (4775231701) 7812500000))⟩,
    ⟨48, false, ((mkRat (160474890979) 200000000000))⟩,
    ⟨137, false, ((mkRat (19381) 25000))⟩,
    ⟨247, false, ((mkRat (213567607177) 250000000000))⟩,
    ⟨348, false, ((mkRat (346997931579) 500000000000))⟩,
    ⟨457, false, ((mkRat (776226707577) 1000000000000))⟩,
    ⟨458, false, ((mkRat (2674972521) 3906250000))⟩,
    ⟨345, false, ((mkRat (357213) 500000))⟩,
    ⟨459, false, ((mkRat (590227) 1000000))⟩,
    ⟨15, true, ((mkRat (20151) 200000))⟩,
    ⟨45, true, ((mkRat (7753) 40000))⟩,
    ⟨58, true, ((mkRat (115273) 1000000))⟩,
    ⟨168, true, ((mkRat (9441) 100000))⟩,
    ⟨139, true, ((mkRat (32597) 250000))⟩,
    ⟨46, true, ((mkRat (14449) 100000))⟩,
    ⟨357, true, ((mkRat (37011) 250000))⟩,
    ⟨67, true, ((mkRat (41437) 250000))⟩,
    ⟨367, true, ((mkRat (149113) 1000000))⟩,
    ⟨356, true, ((mkRat (126137) 1000000))⟩,
    ⟨245, true, ((mkRat (27003) 200000))⟩,
    ⟨257, true, ((mkRat (26403) 200000))⟩,
    ⟨359, true, ((mkRat (52311) 500000))⟩,
    ⟨89, true, ((mkRat (60307) 500000))⟩,
    ⟨345, false, ((mkRat (43887) 62500))⟩,
    ⟨36, true, ((mkRat (312137) 1000000))⟩,
    ⟨37, true, ((mkRat (83511) 250000))⟩,
    ⟨39, true, ((mkRat (145311) 500000))⟩,
    ⟨48, true, ((mkRat (33049) 100000))⟩,
    ⟨78, true, ((mkRat (153307) 500000))⟩,
    ⟨137, true, ((mkRat (335113) 1000000))⟩,
    ⟨345, true, ((mkRat (312137) 1000000))⟩,
    ⟨357, true, ((mkRat (150073) 1000000))⟩,
    ⟨468, true, ((mkRat (29473) 250000))⟩,
    ⟨367, true, ((mkRat (150979) 1000000))⟩,
    ⟨359, true, ((mkRat (123071) 1000000))⟩,
    ⟨45, false, ((mkRat (14597) 25000))⟩,
    ⟨678, true, ((mkRat (56543) 500000))⟩,
    ⟨58, true, ((mkRat (7409) 62500))⟩,
    ⟨157, false, ((mkRat (768899) 1000000))⟩,
    ⟨568, true, ((mkRat (23483) 200000))⟩,
    ⟨569, true, ((mkRat (57279) 500000))⟩,
    ⟨16, true, ((mkRat (140777) 1000000))⟩,
    ⟨46, true, ((mkRat (2297) 15625))⟩,
    ⟨467, true, ((mkRat (64433) 500000))⟩,
    ⟨239, true, ((mkRat (103833) 1000000))⟩,
    ⟨678, true, ((mkRat (122307) 1000000))⟩,
    ⟨39, true, ((mkRat (309071) 1000000))⟩,
    ⟨48, true, ((mkRat (3579) 10000))⟩,
    ⟨137, true, ((mkRat (336979) 1000000))⟩,
    ⟨458, true, ((mkRat (328307) 1000000))⟩,
    ⟨459, true, ((mkRat (150279) 500000))⟩,
    ⟨357, true, ((mkRat (2504) 15625))⟩,
    ⟨367, true, ((mkRat (159307) 1000000))⟩,
    ⟨356, true, ((mkRat (130357) 1000000))⟩,
    ⟨67, true, ((mkRat (42627) 250000))⟩,
    ⟨137, true, ((mkRat (345307) 1000000))⟩,
    ⟨345, true, ((mkRat (316357) 1000000))⟩,
    ⟨359, true, ((mkRat (131213) 1000000))⟩,
    ⟨468, true, ((mkRat (24153) 200000))⟩,
    ⟨568, true, ((mkRat (118507) 1000000))⟩,
    ⟨567, true, ((mkRat (196737) 1000000))⟩,
    ⟨569, true, ((mkRat (117057) 1000000))⟩,
    ⟨468, true, ((mkRat (6073) 50000))⟩,
    ⟨39, true, ((mkRat (317213) 1000000))⟩,
    ⟨458, true, ((mkRat (332967) 1000000))⟩,
    ⟨459, true, ((mkRat (303057) 1000000))⟩,
    ⟨139, true, ((mkRat (65711) 500000))⟩,
    ⟨367, true, ((mkRat (160299) 1000000))⟩,
    ⟨356, true, ((mkRat (65423) 500000))⟩,
    ⟨137, true, ((mkRat (346299) 1000000))⟩,
    ⟨345, true, ((mkRat (158423) 500000))⟩,
    ⟨359, true, ((mkRat (132297) 1000000))⟩,
    ⟨569, true, ((mkRat (58673) 500000))⟩,
    ⟨468, true, ((mkRat (15253) 125000))⟩,
    ⟨39, true, ((mkRat (318297) 1000000))⟩,
    ⟨458, true, ((mkRat (333531) 1000000))⟩,
    ⟨459, true, ((mkRat (151673) 500000))⟩,
    ⟨139, true, ((mkRat (8233) 62500))⟩,
    ⟨367, true, ((mkRat (160417) 1000000))⟩,
    ⟨356, true, ((mkRat (130903) 1000000))⟩,
    ⟨137, true, ((mkRat (346417) 1000000))⟩,
    ⟨345, true, ((mkRat (316903) 1000000))⟩,
    ⟨359, true, ((mkRat (66231) 500000))⟩,
    ⟨45, false, ((mkRat (289557) 500000))⟩,
    ⟨569, true, ((mkRat (5869) 50000))⟩,
    ⟨468, true, ((mkRat (30523) 250000))⟩,
    ⟨39, true, ((mkRat (159231) 500000))⟩,
    ⟨458, true, ((mkRat (333599) 1000000))⟩,
    ⟨459, true, ((mkRat (15169) 50000))⟩,
    ⟨139, true, ((mkRat (5271) 40000))⟩,
    ⟨357, true, ((mkRat (162341) 1000000))⟩,
    ⟨367, true, ((mkRat (160431) 1000000))⟩,
    ⟨356, true, ((mkRat (130909) 1000000))⟩,
    ⟨37, true, ((mkRat (348341) 1000000))⟩,
    ⟨137, true, ((mkRat (346431) 1000000))⟩,
    ⟨345, true, ((mkRat (316909) 1000000))⟩,
    ⟨359, true, ((mkRat (132487) 1000000))⟩,
    ⟨569, true, ((mkRat (14673) 125000))⟩,
    ⟨468, true, ((mkRat (1221) 10000))⟩,
    ⟨36, true, ((mkRat (332223) 1000000))⟩,
    ⟨39, true, ((mkRat (318487) 1000000))⟩,
    ⟨458, true, ((mkRat (333607) 1000000))⟩,
    ⟨459, true, ((mkRat (37923) 125000))⟩,
    ⟨139, true, ((mkRat (65891) 500000))⟩,
    ⟨367, true, ((mkRat (160433) 1000000))⟩,
    ⟨356, true, ((mkRat (13091) 100000))⟩,
    ⟨137, true, ((mkRat (346433) 1000000))⟩,
    ⟨345, true, ((mkRat (31691) 100000))⟩,
    ⟨359, true, ((mkRat (13249) 100000))⟩,
    ⟨45, false, ((mkRat (579107) 1000000))⟩,
    ⟨468, true, ((mkRat (122101) 1000000))⟩,
    ⟨39, true, ((mkRat (31849) 100000))⟩,
    ⟨458, true, ((mkRat (41701) 125000))⟩,
    ⟨139, true, ((mkRat (131783) 1000000))⟩,
    ⟨359, true, ((mkRat (132491) 1000000))⟩,
    ⟨468, true, ((mkRat (61051) 500000))⟩,
    ⟨39, true, ((mkRat (318491) 1000000))⟩,
    ⟨458, true, ((mkRat (333609) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmpppStage0Records_eq : bittt_node_rpmpmmpppmmmpppStage0Records = bittt_node_rpmpmmpppmmmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmpppStage0Area0_checked :
    bittt_node_rpmpmmpppmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmpppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Area1_checked :
    bittt_node_rpmpmmpppmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmpppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Area2_checked :
    bittt_node_rpmpmmpppmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmpppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Area3_checked :
    bittt_node_rpmpmmpppmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmpppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Area4_checked :
    bittt_node_rpmpmmpppmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmpppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Area5_checked :
    bittt_node_rpmpmmpppmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmpppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Area6_checked :
    bittt_node_rpmpmmpppmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmpppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Area7_checked :
    bittt_node_rpmpmmpppmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmpppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Area8_checked :
    bittt_node_rpmpmmpppmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmpppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Area9_checked :
    bittt_node_rpmpmmpppmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmpppStage0Records (108,3) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Area_checked :
    bittt_node_rpmpmmpppmmmpppStage0.area.check .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 3)] bittt_node_rpmpmmpppmmmpppStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpppStage0Area0_checked, bittt_node_rpmpmmpppmmmpppStage0Area1_checked, bittt_node_rpmpmmpppmmmpppStage0Area2_checked, bittt_node_rpmpmmpppmmmpppStage0Area3_checked, bittt_node_rpmpmmpppmmmpppStage0Area4_checked, bittt_node_rpmpmmpppmmmpppStage0Area5_checked, bittt_node_rpmpmmpppmmmpppStage0Area6_checked, bittt_node_rpmpmmpppmmmpppStage0Area7_checked, bittt_node_rpmpmmpppmmmpppStage0Area8_checked, bittt_node_rpmpmmpppmmmpppStage0Area9_checked]

theorem bittt_node_rpmpmmpppmmmpppStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Factors_checked : bittt_node_rpmpmmpppmmmpppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpppStage0Factors0_checked, bittt_node_rpmpmmpppmmmpppStage0Factors1_checked]

def bittt_node_rpmpmmpppmmmpppStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmmpppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmpppStage0CutBox1 : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (623457) 1000000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (232149) 1000000), (mkRat (32731) 50000)), ((mkRat (178243) 500000), (mkRat (838997) 1000000)), ((mkRat (28341) 31250), 1), ((mkRat (225623) 500000), (mkRat (880041) 1000000)), ((mkRat (449519) 1000000), (mkRat (880043) 1000000)), ((mkRat (148223) 200000), 1), ((mkRat (469191) 1000000), (mkRat (54431) 62500)), ((mkRat (367599) 1000000), (mkRat (847289) 1000000))]
theorem bittt_node_rpmpmmpppmmmpppStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0CutData1 = some bittt_node_rpmpmmpppmmmpppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmmmpppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmpppStage0CutBox2 : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (623457) 1000000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (29021) 125000), (mkRat (32731) 50000)), ((mkRat (178243) 500000), (mkRat (79261) 100000)), ((mkRat (28341) 31250), 1), ((mkRat (225623) 500000), (mkRat (880041) 1000000)), ((mkRat (96497) 200000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (469191) 1000000), (mkRat (430449) 500000)), ((mkRat (367599) 1000000), (mkRat (847289) 1000000))]
theorem bittt_node_rpmpmmpppmmmpppStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpppStage0CutBox1 bittt_node_rpmpmmpppmmmpppStage0CutData2 = some bittt_node_rpmpmmpppmmmpppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmmmpppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmpppStage0CutBox3 : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (623423) 1000000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (29021) 125000), (mkRat (32731) 50000)), ((mkRat (356557) 1000000), (mkRat (79261) 100000)), ((mkRat (453461) 500000), 1), ((mkRat (225623) 500000), (mkRat (880041) 1000000)), ((mkRat (96497) 200000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (469203) 1000000), (mkRat (430449) 500000)), ((mkRat (91917) 250000), (mkRat (847289) 1000000))]
theorem bittt_node_rpmpmmpppmmmpppStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpppStage0CutBox2 bittt_node_rpmpmmpppmmmpppStage0CutData3 = some bittt_node_rpmpmmpppmmmpppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmmmpppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmpppStage0CutBox4 : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (309959) 500000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (238527) 1000000), (mkRat (3273) 5000)), ((mkRat (356557) 1000000), (mkRat (198141) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (225623) 500000), (mkRat (880041) 1000000)), ((mkRat (96497) 200000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (469203) 1000000), (mkRat (107611) 125000)), ((mkRat (91917) 250000), (mkRat (847289) 1000000))]
theorem bittt_node_rpmpmmpppmmmpppStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpppStage0CutBox3 bittt_node_rpmpmmpppmmmpppStage0CutData4 = some bittt_node_rpmpmmpppmmmpppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmmmpppStage0.coordinate.updates.drop 20).take 2
def bittt_node_rpmpmmpppmmmpppStage0CutBox5 : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (309959) 500000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (238527) 1000000), (mkRat (65451) 100000)), ((mkRat (357223) 1000000), (mkRat (198141) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (225623) 500000), (mkRat (880041) 1000000)), ((mkRat (96497) 200000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (469203) 1000000), (mkRat (107611) 125000)), ((mkRat (91917) 250000), (mkRat (847289) 1000000))]
theorem bittt_node_rpmpmmpppmmmpppStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpppStage0CutBox4 bittt_node_rpmpmmpppmmmpppStage0CutData5 = some bittt_node_rpmpmmpppmmmpppStage0CutBox5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0.coordinate.updates = some bittt_node_rpmpmmpppmmmpppStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmpppStage0CutData1 ++ (bittt_node_rpmpmmpppmmmpppStage0CutData2 ++ (bittt_node_rpmpmmpppmmmpppStage0CutData3 ++ (bittt_node_rpmpmmpppmmmpppStage0CutData4 ++ (bittt_node_rpmpmmpppmmmpppStage0CutData5))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmpppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmpppStage0CutBox5 = bittt_node_rpmpmmpppmmmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpppStage0Input updates = some bittt_node_rpmpmmpppmmmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmpppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpppStage0Cut4_checked (bittt_node_rpmpmmpppmmmpppStage0Cut5_checked))))))

theorem bittt_node_rpmpmmpppmmmpppStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmmpppStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmmpppStage0Input bittt_node_rpmpmmpppmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmpppStage0Factors_checked bittt_node_rpmpmmpppmmmpppStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmmpppStage0_checked : bittt_node_rpmpmmpppmmmpppStage0.check .bittt bittt_node_rpmpmmpppmmmpppStage0Input (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmpppStage0Signs_checked bittt_node_rpmpmmpppmmmpppStage0Area_checked (bittt_node_rpmpmmpppmmmpppStage0Records_eq ▸ bittt_node_rpmpmmpppmmmpppStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmmpppStage1Input : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (309959) 500000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (238527) 1000000), (mkRat (65451) 100000)), ((mkRat (357223) 1000000), (mkRat (198141) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (225623) 500000), (mkRat (880041) 1000000)), ((mkRat (96497) 200000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (469203) 1000000), (mkRat (107611) 125000)), ((mkRat (91917) 250000), (mkRat (847289) 1000000))]

def bittt_node_rpmpmmpppmmmpppStage1Facts0 : List SFact := (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmpmmpppmmmpppStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmpppStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmpppStage1Facts1 : List SFact := bittt_node_rpmpmmpppmmmpppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppStage1Facts0
theorem bittt_node_rpmpmmpppmmmpppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts0 bittt_node_rpmpmmpppmmmpppStage1SignData1 = some bittt_node_rpmpmmpppmmmpppStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmpppStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmpppStage1Facts2 : List SFact := bittt_node_rpmpmmpppmmmpppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppStage1Facts1
theorem bittt_node_rpmpmmpppmmmpppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts1 bittt_node_rpmpmmpppmmmpppStage1SignData2 = some bittt_node_rpmpmmpppmmmpppStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmpppStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmpppStage1Facts3 : List SFact := bittt_node_rpmpmmpppmmmpppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppStage1Facts2
theorem bittt_node_rpmpmmpppmmmpppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts2 bittt_node_rpmpmmpppmmmpppStage1SignData3 = some bittt_node_rpmpmmpppmmmpppStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmpppStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmpppStage1Facts4 : List SFact := bittt_node_rpmpmmpppmmmpppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppStage1Facts3
theorem bittt_node_rpmpmmpppmmmpppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts3 bittt_node_rpmpmmpppmmmpppStage1SignData4 = some bittt_node_rpmpmmpppmmmpppStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmpppStage1.signs.drop 32).take 7
def bittt_node_rpmpmmpppmmmpppStage1Facts5 : List SFact := bittt_node_rpmpmmpppmmmpppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppStage1Facts4
theorem bittt_node_rpmpmmpppmmmpppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts4 bittt_node_rpmpmmpppmmmpppStage1SignData5 = some bittt_node_rpmpmmpppmmmpppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts0 bittt_node_rpmpmmpppmmmpppStage1.signs = some bittt_node_rpmpmmpppmmmpppStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmpppStage1SignData1 ++ (bittt_node_rpmpmmpppmmmpppStage1SignData2 ++ (bittt_node_rpmpmmpppmmmpppStage1SignData3 ++ (bittt_node_rpmpmmpppmmmpppStage1SignData4 ++ (bittt_node_rpmpmmpppmmmpppStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmpppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts0 steps = some bittt_node_rpmpmmpppmmmpppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmpppStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpppStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpppStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpppStage1Signs4_checked (bittt_node_rpmpmmpppmmmpppStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmpppStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Seeds_checked : bittt_node_rpmpmmpppmmmpppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpppStage1Seeds0_checked, bittt_node_rpmpmmpppmmmpppStage1Seeds1_checked, bittt_node_rpmpmmpppmmmpppStage1Seeds2_checked, bittt_node_rpmpmmpppmmmpppStage1Seeds3_checked, bittt_node_rpmpmmpppmmmpppStage1Seeds4_checked, bittt_node_rpmpmmpppmmmpppStage1Seeds5_checked, bittt_node_rpmpmmpppmmmpppStage1Seeds6_checked, bittt_node_rpmpmmpppmmmpppStage1Seeds7_checked]

def bittt_node_rpmpmmpppmmmpppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (445989) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (106380418203) 1000000000000))⟩,
    ⟨17, true, ((mkRat (202238617929) 500000000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (939024834877) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (719898326803) 1000000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (22929037111) 125000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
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
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (787288867849) 1000000000000))⟩,
    ⟨13, false, ((mkRat (887293) 1000000))⟩,
    ⟨17, false, ((mkRat (887293) 1000000))⟩,
    ⟨18, false, ((mkRat (780855993599) 1000000000000))⟩,
    ⟨24, false, ((mkRat (887293) 1000000))⟩,
    ⟨34, false, ((mkRat (989014235031) 1000000000000))⟩,
    ⟨37, false, ((mkRat (392491892207) 500000000000))⟩,
    ⟨45, false, ((mkRat (9495144651) 15625000000))⟩,
    ⟨48, false, ((mkRat (792027436193) 1000000000000))⟩,
    ⟨137, false, ((mkRat (193807) 250000))⟩,
    ⟨247, false, ((mkRat (106782483527) 125000000000))⟩,
    ⟨345, false, ((mkRat (704394624803) 1000000000000))⟩,
    ⟨348, false, ((mkRat (69397581801) 100000000000))⟩,
    ⟨457, false, ((mkRat (776217547149) 1000000000000))⟩,
    ⟨458, false, ((mkRat (534986223) 781250000))⟩,
    ⟨459, false, ((mkRat (295109) 500000))⟩,
    ⟨15, true, ((mkRat (100757) 1000000))⟩,
    ⟨45, true, ((mkRat (98269) 500000))⟩,
    ⟨58, true, ((mkRat (57637) 500000))⟩,
    ⟨168, true, ((mkRat (23603) 250000))⟩,
    ⟨139, true, ((mkRat (16299) 125000))⟩,
    ⟨46, true, ((mkRat (74963) 500000))⟩,
    ⟨357, true, ((mkRat (74453) 500000))⟩,
    ⟨67, true, ((mkRat (83983) 500000))⟩,
    ⟨367, true, ((mkRat (149113) 1000000))⟩,
    ⟨356, true, ((mkRat (25557) 200000))⟩,
    ⟨245, true, ((mkRat (34353) 250000))⟩,
    ⟨257, true, ((mkRat (132693) 1000000))⟩,
    ⟨359, true, ((mkRat (52479) 500000))⟩,
    ⟨89, true, ((mkRat (60471) 500000))⟩,
    ⟨345, false, ((mkRat (699477) 1000000))⟩,
    ⟨36, true, ((mkRat (62757) 200000))⟩,
    ⟨37, true, ((mkRat (167453) 500000))⟩,
    ⟨39, true, ((mkRat (145479) 500000))⟩,
    ⟨48, true, ((mkRat (167963) 500000))⟩,
    ⟨78, true, ((mkRat (153471) 500000))⟩,
    ⟨137, true, ((mkRat (335113) 1000000))⟩,
    ⟨345, true, ((mkRat (62757) 200000))⟩,
    ⟨357, true, ((mkRat (6007) 40000))⟩,
    ⟨468, true, ((mkRat (118461) 1000000))⟩,
    ⟨367, true, ((mkRat (37771) 250000))⟩,
    ⟨359, true, ((mkRat (123657) 1000000))⟩,
    ⟨45, false, ((mkRat (58223) 100000))⟩,
    ⟨678, true, ((mkRat (113117) 1000000))⟩,
    ⟨58, true, ((mkRat (23717) 200000))⟩,
    ⟨157, false, ((mkRat (12014) 15625))⟩,
    ⟨568, true, ((mkRat (117419) 1000000))⟩,
    ⟨569, true, ((mkRat (2871) 25000))⟩,
    ⟨16, true, ((mkRat (140963) 1000000))⟩,
    ⟨46, true, ((mkRat (7549) 50000))⟩,
    ⟨467, true, ((mkRat (64683) 500000))⟩,
    ⟨239, true, ((mkRat (51917) 500000))⟩,
    ⟨678, true, ((mkRat (122307) 1000000))⟩,
    ⟨39, true, ((mkRat (309657) 1000000))⟩,
    ⟨48, true, ((mkRat (362441) 1000000))⟩,
    ⟨137, true, ((mkRat (84271) 250000))⟩,
    ⟨458, true, ((mkRat (4111) 12500))⟩,
    ⟨459, true, ((mkRat (7521) 25000))⟩,
    ⟨357, true, ((mkRat (80487) 500000))⟩,
    ⟨367, true, ((mkRat (79679) 500000))⟩,
    ⟨356, true, ((mkRat (66129) 500000))⟩,
    ⟨67, true, ((mkRat (1069) 6250))⟩,
    ⟨17, true, ((mkRat (405003) 1000000))⟩,
    ⟨137, true, ((mkRat (172679) 500000))⟩,
    ⟨345, true, ((mkRat (159129) 500000))⟩,
    ⟨359, true, ((mkRat (32821) 250000))⟩,
    ⟨468, true, ((mkRat (3031) 25000))⟩,
    ⟨15, true, ((mkRat (5041) 50000))⟩,
    ⟨568, true, ((mkRat (29627) 250000))⟩,
    ⟨567, true, ((mkRat (7961) 40000))⟩,
    ⟨569, true, ((mkRat (29351) 250000))⟩,
    ⟨468, true, ((mkRat (12153) 100000))⟩,
    ⟨16, true, ((mkRat (140971) 1000000))⟩,
    ⟨17, true, ((mkRat (405011) 1000000))⟩,
    ⟨39, true, ((mkRat (79321) 250000))⟩,
    ⟨48, true, ((mkRat (36551) 100000))⟩,
    ⟨458, true, ((mkRat (166519) 500000))⟩,
    ⟨459, true, ((mkRat (75851) 250000))⟩,
    ⟨15, true, ((mkRat (100821) 1000000))⟩,
    ⟨139, true, ((mkRat (131443) 1000000))⟩,
    ⟨367, true, ((mkRat (20043) 125000))⟩,
    ⟨356, true, ((mkRat (132783) 1000000))⟩,
    ⟨137, true, ((mkRat (43293) 125000))⟩,
    ⟨345, true, ((mkRat (318783) 1000000))⟩,
    ⟨359, true, ((mkRat (132309) 1000000))⟩,
    ⟨468, true, ((mkRat (60781) 500000))⟩,
    ⟨569, true, ((mkRat (23541) 200000))⟩,
    ⟨468, true, ((mkRat (122033) 1000000))⟩,
    ⟨39, true, ((mkRat (318309) 1000000))⟩,
    ⟨458, true, ((mkRat (333541) 1000000))⟩,
    ⟨459, true, ((mkRat (60741) 200000))⟩,
    ⟨139, true, ((mkRat (32933) 250000))⟩,
    ⟨367, true, ((mkRat (160461) 1000000))⟩,
    ⟨356, true, ((mkRat (26569) 200000))⟩,
    ⟨137, true, ((mkRat (346461) 1000000))⟩,
    ⟨345, true, ((mkRat (63769) 200000))⟩,
    ⟨359, true, ((mkRat (8279) 62500))⟩,
    ⟨569, true, ((mkRat (117741) 1000000))⟩,
    ⟨468, true, ((mkRat (61047) 500000))⟩,
    ⟨39, true, ((mkRat (4976) 15625))⟩,
    ⟨459, true, ((mkRat (303741) 1000000))⟩,
    ⟨139, true, ((mkRat (2059) 15625))⟩,
    ⟨367, true, ((mkRat (6419) 40000))⟩,
    ⟨356, true, ((mkRat (33213) 250000))⟩,
    ⟨137, true, ((mkRat (13859) 40000))⟩,
    ⟨345, true, ((mkRat (79713) 250000))⟩,
    ⟨359, true, ((mkRat (16561) 125000))⟩,
    ⟨569, true, ((mkRat (23549) 200000))⟩,
    ⟨39, true, ((mkRat (39811) 125000))⟩,
    ⟨459, true, ((mkRat (60749) 200000))⟩,
    ⟨139, true, ((mkRat (65891) 500000))⟩,
    ⟨367, true, ((mkRat (160477) 1000000))⟩,
    ⟨356, true, ((mkRat (132853) 1000000))⟩,
    ⟨137, true, ((mkRat (346477) 1000000))⟩,
    ⟨345, true, ((mkRat (318853) 1000000))⟩,
    ⟨359, true, ((mkRat (132491) 1000000))⟩,
    ⟨45, false, ((mkRat (288581) 500000))⟩,
    ⟨39, true, ((mkRat (318491) 1000000))⟩,
    ⟨139, true, ((mkRat (131783) 1000000))⟩,
    ⟨357, true, ((mkRat (40801) 250000))⟩,
    ⟨37, true, ((mkRat (87301) 250000))⟩,
    ⟨359, true, ((mkRat (33123) 250000))⟩,
    ⟨36, true, ((mkRat (17031) 50000))⟩,
    ⟨39, true, ((mkRat (79623) 250000))⟩]
theorem bittt_node_rpmpmmpppmmmpppStage1Records_eq : bittt_node_rpmpmmpppmmmpppStage1Records = bittt_node_rpmpmmpppmmmpppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmpppStage1Area0_checked :
    bittt_node_rpmpmmpppmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmpppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Area1_checked :
    bittt_node_rpmpmmpppmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmpppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Area2_checked :
    bittt_node_rpmpmmpppmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmpppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Area3_checked :
    bittt_node_rpmpmmpppmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmpppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Area4_checked :
    bittt_node_rpmpmmpppmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmpppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Area5_checked :
    bittt_node_rpmpmmpppmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmpppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Area6_checked :
    bittt_node_rpmpmmpppmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmpppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Area7_checked :
    bittt_node_rpmpmmpppmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmpppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Area8_checked :
    bittt_node_rpmpmmpppmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmpppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Area9_checked :
    bittt_node_rpmpmmpppmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmpppStage1Records (108,1) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Area_checked :
    bittt_node_rpmpmmpppmmmpppStage1.area.check .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmpppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 1)] bittt_node_rpmpmmpppmmmpppStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmpppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpppStage1Area0_checked, bittt_node_rpmpmmpppmmmpppStage1Area1_checked, bittt_node_rpmpmmpppmmmpppStage1Area2_checked, bittt_node_rpmpmmpppmmmpppStage1Area3_checked, bittt_node_rpmpmmpppmmmpppStage1Area4_checked, bittt_node_rpmpmmpppmmmpppStage1Area5_checked, bittt_node_rpmpmmpppmmmpppStage1Area6_checked, bittt_node_rpmpmmpppmmmpppStage1Area7_checked, bittt_node_rpmpmmpppmmmpppStage1Area8_checked, bittt_node_rpmpmmpppmmmpppStage1Area9_checked]

theorem bittt_node_rpmpmmpppmmmpppStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppStage1.coordinate.factors (0,6)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Factors_checked : bittt_node_rpmpmmpppmmmpppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmpppStage1Records) = true := by
  apply list_all_of_slices [(0, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpppStage1Factors0_checked]

def bittt_node_rpmpmmpppmmmpppStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmmmpppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmpppStage1CutBox1 : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (309959) 500000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (238527) 1000000), (mkRat (130677) 200000)), ((mkRat (18281) 50000), (mkRat (198141) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (45129) 100000), (mkRat (880041) 1000000)), ((mkRat (96497) 200000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (117403) 250000), (mkRat (107611) 125000)), ((mkRat (91917) 250000), (mkRat (847227) 1000000))]
theorem bittt_node_rpmpmmpppmmmpppStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1CutData1 = some bittt_node_rpmpmmpppmmmpppStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppStage1CutData2 : List Cut := (bittt_node_rpmpmmpppmmmpppStage1.coordinate.updates.drop 5).take 1
def bittt_node_rpmpmmpppmmmpppStage1CutBox2 : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (309959) 500000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (238527) 1000000), (mkRat (130677) 200000)), ((mkRat (18281) 50000), (mkRat (198141) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (45129) 100000), (mkRat (880041) 1000000)), ((mkRat (96497) 200000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (117403) 250000), (mkRat (107611) 125000)), ((mkRat (367713) 1000000), (mkRat (847227) 1000000))]
theorem bittt_node_rpmpmmpppmmmpppStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpppStage1CutBox1 bittt_node_rpmpmmpppmmmpppStage1CutData2 = some bittt_node_rpmpmmpppmmmpppStage1CutBox2 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1.coordinate.updates = some bittt_node_rpmpmmpppmmmpppStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmpppStage1CutData1 ++ (bittt_node_rpmpmmpppmmmpppStage1CutData2)
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmpppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmpppStage1CutBox2 = bittt_node_rpmpmmpppmmmpppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpppStage1Input updates = some bittt_node_rpmpmmpppmmmpppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmpppStage1Cut1_checked (bittt_node_rpmpmmpppmmmpppStage1Cut2_checked)))

theorem bittt_node_rpmpmmpppmmmpppStage1Coordinate_checked :
    bittt_node_rpmpmmpppmmmpppStage1.coordinate.check .bittt bittt_node_rpmpmmpppmmmpppStage1Input bittt_node_rpmpmmpppmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmpppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmpppStage1Factors_checked bittt_node_rpmpmmpppmmmpppStage1Cuts_checked

theorem bittt_node_rpmpmmpppmmmpppStage1_checked : bittt_node_rpmpmmpppmmmpppStage1.check .bittt bittt_node_rpmpmmpppmmmpppStage1Input (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmpppStage1Signs_checked bittt_node_rpmpmmpppmmmpppStage1Area_checked (bittt_node_rpmpmmpppmmmpppStage1Records_eq ▸ bittt_node_rpmpmmpppmmmpppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
