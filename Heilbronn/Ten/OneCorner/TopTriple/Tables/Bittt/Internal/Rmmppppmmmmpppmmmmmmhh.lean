module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmpppmmmmmmHH in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmmmmHHStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-183559002571) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-1667889069) 20000000000)),
    .box (0, 3, 9) true ((mkRat (-312919708933) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-1120027369) 5000000000)),
    .box (0, 4, 9) false ((mkRat (-10328306257) 25000000000)),
    .box (1, 2, 9) true ((mkRat (-235974537867) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (-41217301429) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-71593016021) 2000000000000)),
    .box (1, 5, 6) true ((mkRat (147537913) 10000000000)),
    .box (1, 5, 7) true ((mkRat (-128636021607) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-64456245423) 500000000000)),
    .box (1, 5, 9) true ((mkRat (-21970841199) 250000000000)),
    .box (1, 6, 7) true ((mkRat (36395279) 1600000000)),
    .box (1, 6, 8) true ((mkRat (-161632313913) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (163999634147) 2000000000000)),
    .box (1, 8, 9) false ((mkRat (-108902747457) 2000000000000)),
    .box (2, 4, 5) true ((mkRat (-171667074261) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-72745087031) 1000000000000)),
    .box (2, 5, 6) false ((mkRat (17469635587) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-523053413137) 2000000000000)),
    .box (2, 5, 8) false ((mkRat (-670641531931) 2000000000000)),
    .box (2, 5, 9) false ((mkRat (-429126190133) 2000000000000)),
    .box (2, 7, 9) true ((mkRat (8200344833) 100000000000)),
    .box (3, 4, 5) true ((mkRat (-182952195159) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-210497903581) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-244124818959) 2000000000000)),
    .box (3, 6, 8) false ((mkRat (1445113097) 62500000000)),
    .box (3, 6, 9) false ((mkRat (131857860339) 2000000000000)),
    .box (4, 5, 7) true ((mkRat (-57856617071) 200000000000)),
    .box (4, 5, 9) true ((mkRat (-49164858929) 250000000000)),
    .box (4, 6, 7) true ((mkRat (-661413777) 200000000000)),
    .box (4, 6, 9) true ((mkRat (36267457359) 400000000000)),
    .box (5, 8, 9) false ((mkRat (162897757911) 2000000000000)),
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (339749446809) 500000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (444859899) 1000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (1277681) 2000000))),
    (.floor (0, 2, 6) true, ((mkRat (157478016293) 1000000000000))),
    (.floor (0, 2, 8) true, ((mkRat (1165591323551) 2000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (117354431629) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (145114918409) 200000000000))),
    (.floor (0, 3, 9) true, ((mkRat (312919708933) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (10328306257) 25000000000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (40533114497) 250000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (35813716941) 200000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (184820708589) 500000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (182952195159) 500000000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (111473) 125000))),
    (.cap (0, 1, 5) false .box, ((mkRat (22718085927) 125000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (111473) 125000))),
    (.cap (0, 1, 8) false .box, ((mkRat (19599294333) 25000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (839769) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (98845127053) 100000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (119944875683) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (393568717167) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (189631171877) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (156793763753) 200000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (915494918747) 2000000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (292843877949) 500000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (331783216457) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (949367172181) 2000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (66524398089) 80000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (38741) 50000))),
    (.cap (3, 4, 5) true .box, ((mkRat (175715412513) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (137802707319) 200000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (339749446809) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (385743414779) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (27641856807) 40000000000)))], #[⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [6, 17, 8, 13, 66], ⟨areaIndex (0, 2, 5), true, ((mkRat (144919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 11, 13, 66], ⟨areaIndex (0, 3, 5), true, ((mkRat (49361) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [14, 17, 13, 20, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (3607) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [25, 10, 27, 9, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (116581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 25, 12, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (1906) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [81, 79, 42, 9, 73], ⟨areaIndex (0, 3, 6), true, ((mkRat (39243) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [43, 27, 42, 28, 68], ⟨areaIndex (3, 6, 8), true, ((mkRat (168893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [33, 15, 41, 6, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (44179) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [37, 30, 50, 22, 72], ⟨areaIndex (1, 4, 7), true, ((mkRat (102759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [39, 17, 43, 13, 63], ⟨areaIndex (4, 5, 8), true, ((mkRat (4109) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [50, 3, 86, 20, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (24577) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 5, 9⟩), [32, 80, 3, 53, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (56721) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [52, 83, 47, 16, 43, 19, 75], ⟨areaIndex (0, 6, 8), true, ((mkRat (34433) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [26, 19, 42, 3, 27, 80, 64], ⟨areaIndex (1, 5, 6), true, ((mkRat (32149) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [39, 19, 42, 14, 81, 80, 64], ⟨areaIndex (4, 5, 6), true, ((mkRat (71161) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 36, 27, 6, 83, 22, 70], ⟨areaIndex (0, 1, 6), true, ((mkRat (62949) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 9), [19, 85, 55, 6, 89, 36, 71], ⟨areaIndex (0, 6, 9), true, ((mkRat (103897) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 9), [93, 41, 94, 25, 4, 81, 62], ⟨areaIndex (1, 6, 9), true, ((mkRat (100903) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [5, 92, 33, 16, 6, 42, 62], ⟨areaIndex (2, 5, 6), true, ((mkRat (99747) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [79, 56, 17, 48, 11, 53, 76], ⟨areaIndex (0, 7, 9), true, ((mkRat (122477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [32, 59, 97], ⟨areaIndex (0, 1, 9), false, ((mkRat (676307) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [62, 79, 13], ⟨areaIndex (3, 4, 5), false, ((mkRat (87251) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [45, 83, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (85743) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [87, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (7829) 20000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [97, 21, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (308477) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 7)), [35, 67, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (82313) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [42, 27, 91], ⟨areaIndex (1, 3, 5), true, ((mkRat (78649) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [32, 95, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (286903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 9, true⟩, [57, 104, 79, 2, 4, 82], ⟨areaIndex (1, 5, 9), true, ((mkRat (33931) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 104, 79, 2, 101, 30, 40], ⟨areaIndex (4, 5, 8), true, ((mkRat (217681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [57, 104, 79, 2, 15, 31, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (205933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 27, 83, 93, 9, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (64713) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 27, 83, 93, 101, 30, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (18977) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 27, 83, 93, 15, 31, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (25277) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [59, 32, 97, 4, 101, 30, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (124123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [98, 106, 18, 2, 19, 105, 55], ⟨areaIndex (5, 6, 7), true, ((mkRat (119663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [61, 38, 90, 7, 100, 35, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (120683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [64, 114, 19, 83, 17, 43, 52], ⟨areaIndex (5, 6, 8), true, ((mkRat (2011) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [66, 107, 17, 13, 14, 102], ⟨areaIndex (0, 5, 7), true, ((mkRat (118921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [66, 107, 17, 13, 59, 86, 88], ⟨areaIndex (1, 5, 7), false, ((mkRat (656353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 8, true⟩, [66, 107, 17, 13, 61, 72], ⟨areaIndex (2, 5, 8), false, ((mkRat (146489) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 4, true⟩, [70, 109, 36, 34, 6, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (358121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [70, 109, 36, 34, 23, 104, 29], ⟨areaIndex (1, 5, 6), true, ((mkRat (27283) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 5), 6, 1, 4, true⟩, [118, 115, 38, 96, 22, 29, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (5599) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [99, 92, 42, 109, 5, 6, 78], ⟨areaIndex (0, 2, 6), true, ((mkRat (21919) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [99, 92, 42, 109, 9, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (161697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [99, 92, 42, 109, 47, 50, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (1992) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [74, 51, 48, 41, 27, 121, 105], ⟨areaIndex (1, 6, 9), true, ((mkRat (60867) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [76, 115, 84, 42, 25, 29, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (23087) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [76, 54, 49, 44, 25, 29, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (827) 8000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [77, 53, 51, 108, 119, 16, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (128679) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (81874502409) 100000000000))⟩, ⟨.seed (.cost (1, 3, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (75826238463) 125000000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [43, 68], ⟨areaIndex (1, 3, 8), true, ((mkRat (37903) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [120, 2, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (64483) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [46, 123, 128], ⟨areaIndex (0, 3, 9), true, ((mkRat (23961) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [107, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (403681) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [42, 27, 120], ⟨areaIndex (1, 3, 5), true, ((mkRat (64483) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 125, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (153867) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [36, 38, 110], ⟨areaIndex (2, 4, 8), true, ((mkRat (37577) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 49, 112], ⟨areaIndex (3, 4, 8), true, ((mkRat (310123) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 114, 113], ⟨areaIndex (3, 5, 7), true, ((mkRat (166673) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [51, 111, 55], ⟨areaIndex (4, 6, 7), true, ((mkRat (62477) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [25, 79, 133, 9, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (5923) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [25, 123, 27, 9, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (1043) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [140, 79, 42, 9, 99], ⟨areaIndex (0, 3, 6), true, ((mkRat (32393) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [50, 3, 86, 102, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (101503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [137, 32, 103, 53, 117], ⟨areaIndex (3, 7, 9), true, ((mkRat (23471) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [133, 132, 43, 1, 129, 13, 62], ⟨areaIndex (1, 5, 8), true, ((mkRat (232631) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [139, 19, 42, 14, 140, 116, 64], ⟨areaIndex (4, 5, 6), true, ((mkRat (1831) 12500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [41, 2, 15, 133, 131, 29, 62], ⟨areaIndex (1, 5, 9), true, ((mkRat (22447) 125000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [19, 135, 124, 6, 102, 36, 71], ⟨areaIndex (0, 6, 8), true, ((mkRat (174467) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [79, 56, 17, 143, 11, 53, 76], ⟨areaIndex (0, 7, 9), true, ((mkRat (122583) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [114, 141, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (11739) 31250))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [148, 21, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (308583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 133, 79, 2, 132, 30, 136], ⟨areaIndex (4, 5, 8), true, ((mkRat (113983) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [57, 133, 79, 2, 15, 127, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (211037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 27, 141, 130, 9, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (130429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 27, 141, 130, 132, 30, 136], ⟨areaIndex (4, 6, 8), true, ((mkRat (203897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [59, 32, 148, 4, 132, 30, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (125399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [60, 144, 17, 2, 3, 150], ⟨areaIndex (0, 5, 7), true, ((mkRat (118933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [61, 38, 147, 122, 149, 35, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (124301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [64, 157, 19, 141, 17, 43, 52], ⟨areaIndex (5, 6, 8), true, ((mkRat (5057) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [66, 151, 17, 13, 59, 86, 142], ⟨areaIndex (1, 5, 7), false, ((mkRat (327987) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [66, 151, 17, 13, 19, 138, 124], ⟨areaIndex (5, 6, 7), true, ((mkRat (30779) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [159, 53, 32, 146, 58, 59], ⟨areaIndex (0, 1, 9), false, ((mkRat (41543) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [159, 53, 32, 146, 103, 137], ⟨areaIndex (3, 7, 9), true, ((mkRat (93939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 4, true⟩, [70, 153, 36, 34, 6, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (359471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [70, 153, 36, 34, 23, 133, 29], ⟨areaIndex (1, 5, 6), true, ((mkRat (68973) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [99, 145, 42, 153, 5, 6, 78], ⟨areaIndex (0, 2, 6), true, ((mkRat (175427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [99, 145, 42, 153, 9, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (161981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [99, 145, 42, 153, 136, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (170999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [99, 145, 42, 153, 47, 50, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (25551) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [74, 51, 162, 41, 27, 126, 134], ⟨areaIndex (1, 6, 9), true, ((mkRat (62521) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [76, 158, 167, 42, 25, 29, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (57783) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [77, 53, 51, 152, 163, 16, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (128861) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [164, 2, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (161973) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [157, 166, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (189641) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [46, 166, 171], ⟨areaIndex (0, 3, 9), true, ((mkRat (191921) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [151, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (206983) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [42, 27, 164], ⟨areaIndex (1, 3, 5), true, ((mkRat (161973) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 169, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (155521) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [36, 38, 154], ⟨areaIndex (2, 4, 8), true, ((mkRat (389897) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 49, 155], ⟨areaIndex (3, 4, 8), true, ((mkRat (311399) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 157, 160], ⟨areaIndex (3, 5, 7), true, ((mkRat (340417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [25, 79, 176, 9, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (95171) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [25, 166, 27, 9, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (2038) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [179, 42, 182, 43, 99], ⟨areaIndex (3, 6, 8), true, ((mkRat (42793) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [50, 3, 86, 150, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (50757) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [180, 32, 103, 53, 159], ⟨areaIndex (3, 7, 9), true, ((mkRat (94941) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [181, 19, 42, 14, 182, 156, 64], ⟨areaIndex (4, 5, 6), true, ((mkRat (146681) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [41, 2, 15, 176, 174, 29, 62], ⟨areaIndex (1, 5, 9), true, ((mkRat (9013) 50000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [19, 178, 168, 6, 150, 36, 71], ⟨areaIndex (0, 6, 8), true, ((mkRat (22033) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [79, 56, 17, 185, 11, 53, 76], ⟨areaIndex (0, 7, 9), true, ((mkRat (122711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [189, 21, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (308711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 176, 79, 2, 175, 30, 179], ⟨areaIndex (4, 5, 8), true, ((mkRat (14523) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 27, 166, 172, 175, 30, 179], ⟨areaIndex (4, 6, 8), true, ((mkRat (102903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [59, 32, 189, 4, 175, 30, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (15809) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [161, 187, 18, 2, 19, 177, 55], ⟨areaIndex (5, 6, 7), true, ((mkRat (123507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [61, 38, 188, 165, 173, 35, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (3897) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [64, 195, 19, 166, 17, 43, 52], ⟨areaIndex (5, 6, 8), true, ((mkRat (202283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [66, 191, 17, 13, 59, 86, 184], ⟨areaIndex (1, 5, 7), false, ((mkRat (655973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [197, 53, 32, 187, 58, 59], ⟨areaIndex (0, 1, 9), false, ((mkRat (664687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [70, 182, 36, 34, 23, 176, 29], ⟨areaIndex (1, 5, 6), true, ((mkRat (69123) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [99, 186, 42, 182, 47, 50, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (31939) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [74, 51, 185, 41, 27, 170, 177], ⟨areaIndex (1, 6, 9), true, ((mkRat (125539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [76, 196, 183, 42, 25, 29, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (115567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [199, 2, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (162123) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [195, 166, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (75937) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [191, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (6537) 15625))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [42, 27, 199], ⟨areaIndex (1, 3, 5), true, ((mkRat (162123) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 201, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (311539) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [36, 38, 192], ⟨areaIndex (2, 4, 8), true, ((mkRat (195903) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 49, 193], ⟨areaIndex (3, 4, 8), true, ((mkRat (39059) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 195, 194], ⟨areaIndex (3, 5, 7), true, ((mkRat (341211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [50, 3, 86, 190, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (12691) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [210, 32, 103, 53, 197], ⟨areaIndex (3, 7, 9), true, ((mkRat (47527) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [41, 2, 15, 206, 174, 29, 62], ⟨areaIndex (1, 5, 9), true, ((mkRat (90193) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [19, 208, 200, 6, 190, 36, 71], ⟨areaIndex (0, 6, 8), true, ((mkRat (176493) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [79, 56, 17, 212, 11, 53, 76], ⟨areaIndex (0, 7, 9), true, ((mkRat (4909) 40000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [215, 21, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (12349) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 206, 79, 2, 205, 30, 209], ⟨areaIndex (4, 5, 8), true, ((mkRat (234189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 27, 166, 203, 205, 30, 209], ⟨areaIndex (4, 6, 8), true, ((mkRat (206729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [59, 32, 215, 4, 205, 30, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (126931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [198, 213, 18, 2, 19, 207, 55], ⟨areaIndex (5, 6, 7), true, ((mkRat (15447) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [61, 38, 214, 165, 204, 35, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (31187) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [66, 217, 17, 13, 59, 86, 211], ⟨areaIndex (1, 5, 7), false, ((mkRat (655971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [70, 182, 36, 34, 23, 206, 29], ⟨areaIndex (1, 5, 6), true, ((mkRat (27661) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [74, 51, 212, 41, 27, 202, 207], ⟨areaIndex (1, 6, 9), true, ((mkRat (12561) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [221, 166, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (379729) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [217, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (420189) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [42, 27, 223], ⟨areaIndex (1, 3, 5), true, ((mkRat (64861) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 224, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (31161) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [36, 38, 218], ⟨areaIndex (2, 4, 8), true, ((mkRat (392729) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 49, 219], ⟨areaIndex (3, 4, 8), true, ((mkRat (312931) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 221, 220], ⟨areaIndex (3, 5, 7), true, ((mkRat (85331) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [231, 32, 103, 53, 222], ⟨areaIndex (3, 7, 9), true, ((mkRat (9507) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [41, 2, 15, 227, 174, 29, 62], ⟨areaIndex (1, 5, 9), true, ((mkRat (18041) 100000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [19, 229, 200, 6, 216, 36, 71], ⟨areaIndex (0, 6, 8), true, ((mkRat (176597) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [79, 56, 17, 232, 11, 53, 76], ⟨areaIndex (0, 7, 9), true, ((mkRat (61363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 227, 79, 2, 226, 30, 230], ⟨areaIndex (4, 5, 8), true, ((mkRat (5873) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [59, 32, 235, 4, 226, 30, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (127121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [198, 233, 18, 2, 19, 228, 55], ⟨areaIndex (5, 6, 7), true, ((mkRat (61793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [61, 38, 234, 165, 225, 35, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (124753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [70, 182, 36, 34, 23, 227, 29], ⟨areaIndex (1, 5, 6), true, ((mkRat (138317) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [236, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (10523) 25000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [42, 27, 240], ⟨areaIndex (1, 3, 5), true, ((mkRat (324317) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 49, 237], ⟨areaIndex (3, 4, 8), true, ((mkRat (313121) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 239, 238], ⟨areaIndex (3, 5, 7), true, ((mkRat (341339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [244, 32, 103, 53, 222], ⟨areaIndex (3, 7, 9), true, ((mkRat (2971) 31250))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [79, 56, 17, 245, 11, 53, 76], ⟨areaIndex (0, 7, 9), true, ((mkRat (122727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 242, 79, 2, 241, 30, 243], ⟨areaIndex (4, 5, 8), true, ((mkRat (23521) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [59, 32, 246, 4, 241, 30, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (127197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [70, 182, 36, 34, 23, 242, 29], ⟨areaIndex (1, 5, 6), true, ((mkRat (138319) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [247, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (42121) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [42, 27, 249], ⟨areaIndex (1, 3, 5), true, ((mkRat (324319) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 49, 248], ⟨areaIndex (3, 4, 8), true, ((mkRat (313197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 251, 79, 2, 250, 30, 252], ⟨areaIndex (4, 5, 8), true, ((mkRat (58831) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [59, 32, 246, 4, 250, 30, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (127227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [70, 182, 36, 34, 23, 251, 29], ⟨areaIndex (1, 5, 6), true, ((mkRat (1729) 12500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [253, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (105331) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [42, 27, 255], ⟨areaIndex (1, 3, 5), true, ((mkRat (2027) 6250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 49, 254], ⟨areaIndex (3, 4, 8), true, ((mkRat (313227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 257, 79, 2, 256, 30, 258], ⟨areaIndex (4, 5, 8), true, ((mkRat (235369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [59, 32, 246, 4, 256, 30, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (127239) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [259, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (421369) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 49, 260], ⟨areaIndex (3, 4, 8), true, ((mkRat (313239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 257, 79, 2, 261, 30, 262], ⟨areaIndex (4, 5, 8), true, ((mkRat (235387) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [263, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (421387) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 264 (0, 4, 8) false, [((mkRat (-421387) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 37 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 246 (0, 7, 9) true, [((mkRat (-122727) 1000000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 36 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 257 (1, 3, 5) false, [((mkRat (-2027) 6250), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 53 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 49 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 38 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 42 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩],
    [⟨0, 10, true, ((mkRat (516523) 1000000))⟩,
    ⟨1, 3, false, ((mkRat (130301) 500000))⟩,
    ⟨1, 8, true, ((mkRat (172489) 200000))⟩,
    ⟨1, 9, true, ((mkRat (622649) 1000000))⟩,
    ⟨2, 13, true, ((mkRat (10437) 20000))⟩,
    ⟨3, 6, true, ((mkRat (221383) 500000))⟩,
    ⟨4, 5, false, ((mkRat (30513) 62500))⟩,
    ⟨5, 13, true, ((mkRat (560991) 1000000))⟩,
    ⟨6, 12, false, ((mkRat (834207) 1000000))⟩,
    ⟨7, 7, false, ((mkRat (124491) 250000))⟩,
    ⟨3, 6, true, ((mkRat (465651) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (766357) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (246731) 1000000))⟩,
    ⟨7, 7, false, ((mkRat (96483) 200000))⟩,
    ⟨3, 6, true, ((mkRat (236981) 500000))⟩,
    ⟨8, 6, false, ((mkRat (382873) 500000))⟩],
    [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (1277681) 2000000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (30513) 62500)), ((mkRat (236981) 500000), (mkRat (382873) 500000)), ((mkRat (246731) 1000000), (mkRat (96483) 200000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (516523) 1000000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (834207) 1000000)), ((mkRat (560991) 1000000), (mkRat (158243) 200000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmmmHHStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-183559002571) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-42054378117) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-383829625203) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-34824368617) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-43481628857) 100000000000)),
    .box (0, 6, 8) true ((mkRat (-8288349127) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-293851417347) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (-43462301429) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-209433016021) 2000000000000)),
    .box (1, 5, 6) true ((mkRat (-6384612973) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-162943018991) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-2635169729) 20000000000)),
    .box (1, 5, 9) true ((mkRat (-104807320041) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-127843682479) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-212740678657) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-18211184117) 2000000000000)),
    .box (1, 8, 9) false ((mkRat (-108902747457) 2000000000000)),
    .box (2, 4, 5) true ((mkRat (-21758403557) 125000000000)),
    .box (2, 4, 9) false ((mkRat (-126146974497) 1000000000000)),
    .box (2, 5, 6) false ((mkRat (10838194893) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-643201199427) 2000000000000)),
    .box (2, 5, 8) false ((mkRat (-674318724413) 2000000000000)),
    .box (2, 5, 9) false ((mkRat (-489092310493) 2000000000000)),
    .box (2, 7, 9) true ((mkRat (23238761889) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-92481537667) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-423900234651) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (-357096908469) 2000000000000)),
    .box (3, 6, 8) false ((mkRat (-1613205469) 200000000000)),
    .box (3, 6, 9) false ((mkRat (55909637067) 2000000000000)),
    .box (4, 5, 7) true ((mkRat (-314836212731) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-206548617803) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-120888315611) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (49740127987) 2000000000000)),
    .box (5, 8, 9) false ((mkRat (162897757911) 2000000000000)),
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (339749446809) 500000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (82232407) 250000000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (444859899) 1000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 6) true, ((mkRat (315243510811) 2000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (472327846329) 500000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 7) true, ((mkRat (205139) 500000))),
    (.floor (0, 3, 8) true, ((mkRat (145114918409) 200000000000))),
    (.floor (0, 3, 9) true, ((mkRat (383829625203) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (43481628857) 100000000000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (40533114497) 250000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (35813716941) 200000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (371419440999) 1000000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 6) false, ((mkRat (93981317957) 1000000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (92481537667) 250000000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (111473) 125000))),
    (.cap (0, 1, 7) false .box, ((mkRat (111473) 125000))),
    (.cap (0, 1, 8) false .box, ((mkRat (19599294333) 25000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (839769) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (98845127053) 100000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (118822375683) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (78446611581) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (187013409807) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (156793763753) 200000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (915494918747) 2000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (949367172181) 2000000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (38741) 50000))),
    (.cap (3, 4, 5) true .box, ((mkRat (87459983533) 125000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (339749446809) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (385743414779) 500000000000)))], #[⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 17, 11, 13, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (99067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 17, 11, 13, 60], ⟨areaIndex (0, 4, 8), true, ((mkRat (163407) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [14, 17, 13, 20, 63], ⟨areaIndex (0, 5, 7), true, ((mkRat (3607) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [25, 9, 27, 8, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (117187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 25, 12, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (13483) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [73, 70, 42, 8, 67], ⟨areaIndex (0, 3, 6), true, ((mkRat (79373) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [37, 31, 48, 22, 66], ⟨areaIndex (1, 4, 7), true, ((mkRat (102759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [39, 17, 43, 13, 60], ⟨areaIndex (4, 5, 8), true, ((mkRat (104089) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [48, 4, 76, 20, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (24921) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [26, 71, 43, 1, 28, 13, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (24061) 125000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [50, 75, 45, 16, 43, 19, 68], ⟨areaIndex (0, 6, 8), true, ((mkRat (172893) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [26, 19, 42, 4, 27, 72, 61], ⟨areaIndex (1, 5, 6), true, ((mkRat (64517) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [39, 19, 42, 14, 73, 72, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (143373) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [41, 3, 15, 27, 12, 30, 59], ⟨areaIndex (1, 6, 9), true, ((mkRat (1693) 15625))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [70, 54, 17, 46, 11, 51, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (383) 3125))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [33, 56, 84], ⟨areaIndex (0, 1, 9), false, ((mkRat (10566) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [59, 70, 13], ⟨areaIndex (3, 4, 5), false, ((mkRat (348659) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [77, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (197089) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [84, 21, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (3857) 12500))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 7)), [35, 64, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (82313) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [42, 27, 81], ⟨areaIndex (1, 3, 5), true, ((mkRat (157517) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [33, 83, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (18397) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 9, true⟩, [55, 90, 70, 2, 5, 74], ⟨areaIndex (1, 5, 9), true, ((mkRat (171213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 90, 70, 2, 87, 31, 40], ⟨areaIndex (4, 5, 8), true, ((mkRat (27349) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [55, 27, 75, 3, 8, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (130389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [55, 27, 75, 3, 15, 32, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (64323) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 33, 84, 5, 87, 31, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (15551) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [57, 79, 17, 2, 4, 88], ⟨areaIndex (0, 5, 7), true, ((mkRat (11893) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [85, 92, 18, 2, 19, 91, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (120691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [58, 38, 80, 7, 10, 35, 45], ⟨areaIndex (3, 6, 7), true, ((mkRat (16017) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [63, 93, 17, 13, 56, 76, 78], ⟨areaIndex (1, 5, 7), false, ((mkRat (65619) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [65, 94, 36, 34, 23, 90, 29], ⟨areaIndex (1, 5, 6), true, ((mkRat (273) 2000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [86, 82, 42, 94, 8, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (32607) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [86, 82, 42, 94, 45, 48, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (127779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [69, 52, 47, 44, 25, 29, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (827) 8000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [93, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (50599) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [42, 27, 101], ⟨areaIndex (1, 3, 5), true, ((mkRat (129) 400))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 96], ⟨areaIndex (3, 4, 8), true, ((mkRat (38801) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 99, 98], ⟨areaIndex (3, 5, 7), true, ((mkRat (341827) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [49, 95, 53], ⟨areaIndex (4, 6, 7), true, ((mkRat (157323) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [25, 70, 106, 8, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (76281) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [25, 102, 27, 8, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (21) 160))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [111, 70, 42, 8, 86], ⟨areaIndex (0, 3, 6), true, ((mkRat (163279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [48, 4, 76, 88, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (102933) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [108, 33, 89, 51, 100], ⟨areaIndex (3, 7, 9), true, ((mkRat (9511) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [110, 19, 42, 14, 111, 97, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (147389) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [70, 54, 17, 114, 11, 51, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (61407) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [116, 21, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (154407) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 106, 70, 2, 105, 31, 107], ⟨areaIndex (4, 5, 8), true, ((mkRat (228427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [55, 27, 112, 3, 8, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (131299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [55, 27, 112, 3, 15, 104, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (65273) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 33, 116, 5, 105, 31, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (25103) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [63, 118, 17, 13, 56, 76, 113], ⟨areaIndex (1, 5, 7), false, ((mkRat (163951) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [63, 118, 17, 13, 19, 109, 103], ⟨areaIndex (5, 6, 7), true, ((mkRat (61709) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [65, 119, 36, 34, 23, 106, 29], ⟨areaIndex (1, 5, 6), true, ((mkRat (137963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [86, 115, 42, 119, 8, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (163293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [86, 115, 42, 119, 45, 48, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (64011) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [118, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (414427) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [42, 27, 124], ⟨areaIndex (1, 3, 5), true, ((mkRat (323963) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 121], ⟨areaIndex (3, 4, 8), true, ((mkRat (62303) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 99, 123], ⟨areaIndex (3, 5, 7), true, ((mkRat (172277) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [49, 120, 53], ⟨areaIndex (4, 6, 7), true, ((mkRat (158273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [25, 125, 27, 8, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (65651) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [48, 4, 76, 117, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (1287) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [130, 33, 89, 51, 122], ⟨areaIndex (3, 7, 9), true, ((mkRat (1493) 15625))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [70, 54, 17, 134, 11, 51, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (30717) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [34, 36, 132], ⟨areaIndex (2, 3, 4), true, ((mkRat (158651) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 128, 70, 2, 127, 31, 129], ⟨areaIndex (4, 5, 8), true, ((mkRat (116277) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 33, 135, 5, 127, 31, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (3163) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [63, 137, 17, 13, 56, 76, 133], ⟨areaIndex (1, 5, 7), false, ((mkRat (655801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [63, 137, 17, 13, 19, 131, 126], ⟨areaIndex (5, 6, 7), true, ((mkRat (123673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [65, 132, 36, 34, 23, 128, 29], ⟨areaIndex (1, 5, 6), true, ((mkRat (553) 4000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [137, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (209277) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [42, 27, 141], ⟨areaIndex (1, 3, 5), true, ((mkRat (1297) 4000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 138], ⟨areaIndex (3, 4, 8), true, ((mkRat (7813) 25000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [42, 99, 140], ⟨areaIndex (3, 5, 7), true, ((mkRat (344809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [145, 33, 89, 51, 139], ⟨areaIndex (3, 7, 9), true, ((mkRat (95589) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [70, 54, 17, 146, 11, 51, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (15359) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 143, 70, 2, 142, 31, 144], ⟨areaIndex (4, 5, 8), true, ((mkRat (234263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 33, 147, 5, 142, 31, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (2539) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [65, 132, 36, 34, 23, 143, 29], ⟨areaIndex (1, 5, 6), true, ((mkRat (69153) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [148, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (420263) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [42, 27, 150], ⟨areaIndex (1, 3, 5), true, ((mkRat (162153) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 149], ⟨areaIndex (3, 4, 8), true, ((mkRat (6259) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 152, 70, 2, 151, 31, 153], ⟨areaIndex (4, 5, 8), true, ((mkRat (234949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 33, 147, 5, 151, 31, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (15891) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [65, 132, 36, 34, 23, 152, 29], ⟨areaIndex (1, 5, 6), true, ((mkRat (138317) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [154, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (420949) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [42, 27, 156], ⟨areaIndex (1, 3, 5), true, ((mkRat (324317) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 155], ⟨areaIndex (3, 4, 8), true, ((mkRat (39141) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 158, 70, 2, 157, 31, 159], ⟨areaIndex (4, 5, 8), true, ((mkRat (117611) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 33, 147, 5, 157, 31, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (159) 1250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [65, 132, 36, 34, 23, 158, 29], ⟨areaIndex (1, 5, 6), true, ((mkRat (138319) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [160, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (210611) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [42, 27, 162], ⟨areaIndex (1, 3, 5), true, ((mkRat (324319) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 161], ⟨areaIndex (3, 4, 8), true, ((mkRat (783) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 164, 70, 2, 163, 31, 165], ⟨areaIndex (4, 5, 8), true, ((mkRat (235329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 33, 147, 5, 163, 31, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (31807) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [65, 132, 36, 34, 23, 164, 29], ⟨areaIndex (1, 5, 6), true, ((mkRat (1729) 12500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [166, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (421329) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [42, 27, 168], ⟨areaIndex (1, 3, 5), true, ((mkRat (2027) 6250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 167], ⟨areaIndex (3, 4, 8), true, ((mkRat (78307) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 170, 70, 2, 169, 31, 171], ⟨areaIndex (4, 5, 8), true, ((mkRat (235371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [56, 33, 147, 5, 169, 31, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (127239) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [172, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (421371) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 47, 173], ⟨areaIndex (3, 4, 8), true, ((mkRat (313239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [55, 170, 70, 2, 174, 31, 175], ⟨areaIndex (4, 5, 8), true, ((mkRat (58847) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [176, 13, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (105347) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 136 (2, 3, 4) true, [((mkRat (341349) 500000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 42 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 27 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 36 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 38 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 45 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 47 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 17 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 43 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 51 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 177 (0, 4, 8) false, [((mkRat (-105347) 250000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 31 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 33 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 170 (1, 3, 5) false, [((mkRat (-2027) 6250), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩],
    [⟨0, 1, false, ((mkRat (419329) 500000))⟩,
    ⟨1, 7, true, ((mkRat (246811) 1000000))⟩,
    ⟨2, 7, false, ((mkRat (476769) 1000000))⟩,
    ⟨3, 6, true, ((mkRat (476981) 1000000))⟩,
    ⟨4, 6, false, ((mkRat (382471) 500000))⟩,
    ⟨5, 2, true, ((mkRat (110891) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (879077) 1000000))⟩,
    ⟨7, 12, false, ((mkRat (417093) 500000))⟩,
    ⟨1, 7, true, ((mkRat (123513) 500000))⟩,
    ⟨8, 5, true, ((mkRat (226851) 1000000))⟩,
    ⟨2, 7, false, ((mkRat (474717) 1000000))⟩,
    ⟨3, 6, true, ((mkRat (478077) 1000000))⟩,
    ⟨4, 6, false, ((mkRat (382423) 500000))⟩,
    ⟨9, 4, false, ((mkRat (203673) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (456207) 500000))⟩,
    ⟨10, 13, true, ((mkRat (112201) 200000))⟩,
    ⟨11, 10, true, ((mkRat (516539) 1000000))⟩,
    ⟨12, 0, false, ((mkRat (891757) 1000000))⟩,
    ⟨1, 7, true, ((mkRat (123521) 500000))⟩,
    ⟨8, 5, true, ((mkRat (22687) 100000))⟩,
    ⟨2, 7, false, ((mkRat (473959) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (158241) 200000))⟩,
    ⟨3, 6, true, ((mkRat (478483) 1000000))⟩,
    ⟨4, 6, false, ((mkRat (152963) 200000))⟩,
    ⟨14, 5, false, ((mkRat (61023) 125000))⟩],
    [((mkRat (347) 500), (mkRat (891757) 1000000)), ((mkRat (1277681) 2000000), (mkRat (419329) 500000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203673) 1000000)), ((mkRat (22687) 100000), (mkRat (61023) 125000)), ((mkRat (478483) 1000000), (mkRat (152963) 200000)), ((mkRat (123521) 500000), (mkRat (473959) 1000000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (516539) 1000000), (mkRat (879077) 1000000)), ((mkRat (456207) 500000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (112201) 200000), (mkRat (158241) 200000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (1277681) 2000000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (36001) 125000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379753) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (838323) 1000000), 1), ((mkRat (497139) 1000000), (mkRat (35199) 40000)), ((mkRat (256953) 500000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (843577) 1000000)), ((mkRat (492071) 1000000), (mkRat (158243) 200000))]

def bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts0
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData1 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts1
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts1 bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData2 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts2
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts2 bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData3 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts3
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts3 bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData4 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts4
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts4 bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData5 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts0 bittt_node_rmmppppmmmmpppmmmmmmHHStage0.signs = some bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmHHStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHStage0Signs4_checked (bittt_node_rmmppppmmmmpppmmmmmmHHStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds9_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.seeds (72,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds_checked : bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds0_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds1_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds2_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds3_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds4_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds5_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds6_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds7_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds8_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds9_checked]

def bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (444859899) 1000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (1277681) 2000000))⟩,
    ⟨26, true, ((mkRat (157478016293) 1000000000000))⟩,
    ⟨28, true, ((mkRat (1165591323551) 2000000000000))⟩,
    ⟨34, true, ((mkRat (117354431629) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (145114918409) 200000000000))⟩,
    ⟨39, true, ((mkRat (312919708933) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (10328306257) 25000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (40533114497) 250000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (35813716941) 200000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (184820708589) 500000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (182952195159) 500000000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (111473) 125000))⟩,
    ⟨15, false, ((mkRat (22718085927) 125000000000))⟩,
    ⟨17, false, ((mkRat (111473) 125000))⟩,
    ⟨18, false, ((mkRat (19599294333) 25000000000))⟩,
    ⟨28, false, ((mkRat (839769) 1000000))⟩,
    ⟨34, false, ((mkRat (98845127053) 100000000000))⟩,
    ⟨35, false, ((mkRat (119944875683) 250000000000))⟩,
    ⟨37, false, ((mkRat (393568717167) 500000000000))⟩,
    ⟨47, false, ((mkRat (189631171877) 200000000000))⟩,
    ⟨48, false, ((mkRat (156793763753) 200000000000))⟩,
    ⟨123, false, ((mkRat (915494918747) 2000000000000))⟩,
    ⟨135, false, ((mkRat (292843877949) 500000000000))⟩,
    ⟨157, false, ((mkRat (331783216457) 500000000000))⟩,
    ⟨234, false, ((mkRat (949367172181) 2000000000000))⟩,
    ⟨247, false, ((mkRat (66524398089) 80000000000))⟩,
    ⟨248, false, ((mkRat (38741) 50000))⟩,
    ⟨345, false, ((mkRat (175715412513) 250000000000))⟩,
    ⟨347, false, ((mkRat (137802707319) 200000000000))⟩,
    ⟨357, false, ((mkRat (339749446809) 500000000000))⟩,
    ⟨358, false, ((mkRat (385743414779) 500000000000))⟩,
    ⟨457, false, ((mkRat (27641856807) 40000000000))⟩,
    ⟨25, true, ((mkRat (144919) 1000000))⟩,
    ⟨35, true, ((mkRat (49361) 250000))⟩,
    ⟨57, true, ((mkRat (3607) 31250))⟩,
    ⟨346, true, ((mkRat (116581) 1000000))⟩,
    ⟨139, true, ((mkRat (1906) 15625))⟩,
    ⟨36, true, ((mkRat (39243) 250000))⟩,
    ⟨368, true, ((mkRat (168893) 1000000))⟩,
    ⟨249, true, ((mkRat (44179) 250000))⟩,
    ⟨147, true, ((mkRat (102759) 1000000))⟩,
    ⟨458, true, ((mkRat (4109) 20000))⟩,
    ⟨178, true, ((mkRat (24577) 250000))⟩,
    ⟨79, true, ((mkRat (56721) 500000))⟩,
    ⟨68, true, ((mkRat (34433) 200000))⟩,
    ⟨156, true, ((mkRat (32149) 250000))⟩,
    ⟨456, true, ((mkRat (71161) 500000))⟩,
    ⟨16, true, ((mkRat (62949) 200000))⟩,
    ⟨69, true, ((mkRat (103897) 1000000))⟩,
    ⟨169, true, ((mkRat (100903) 1000000))⟩,
    ⟨256, true, ((mkRat (99747) 1000000))⟩,
    ⟨79, true, ((mkRat (122477) 1000000))⟩,
    ⟨19, false, ((mkRat (676307) 1000000))⟩,
    ⟨345, false, ((mkRat (87251) 125000))⟩,
    ⟨37, true, ((mkRat (85743) 250000))⟩,
    ⟨48, true, ((mkRat (7829) 20000))⟩,
    ⟨78, true, ((mkRat (308477) 1000000))⟩,
    ⟨137, true, ((mkRat (82313) 250000))⟩,
    ⟨135, true, ((mkRat (78649) 250000))⟩,
    ⟨167, true, ((mkRat (286903) 1000000))⟩,
    ⟨159, true, ((mkRat (33931) 200000))⟩,
    ⟨458, true, ((mkRat (217681) 1000000))⟩,
    ⟨459, true, ((mkRat (205933) 1000000))⟩,
    ⟨346, true, ((mkRat (64713) 500000))⟩,
    ⟨468, true, ((mkRat (18977) 100000))⟩,
    ⟨469, true, ((mkRat (25277) 200000))⟩,
    ⟨489, true, ((mkRat (124123) 1000000))⟩,
    ⟨567, true, ((mkRat (119663) 1000000))⟩,
    ⟨367, true, ((mkRat (120683) 1000000))⟩,
    ⟨568, true, ((mkRat (2011) 10000))⟩,
    ⟨57, true, ((mkRat (118921) 1000000))⟩,
    ⟨157, false, ((mkRat (656353) 1000000))⟩,
    ⟨258, false, ((mkRat (146489) 200000))⟩,
    ⟨46, true, ((mkRat (358121) 1000000))⟩,
    ⟨156, true, ((mkRat (27283) 200000))⟩,
    ⟨146, true, ((mkRat (5599) 50000))⟩,
    ⟨26, true, ((mkRat (21919) 125000))⟩,
    ⟨36, true, ((mkRat (161697) 1000000))⟩,
    ⟨678, true, ((mkRat (1992) 15625))⟩,
    ⟨169, true, ((mkRat (60867) 500000))⟩,
    ⟨146, true, ((mkRat (23087) 200000))⟩,
    ⟨149, true, ((mkRat (827) 8000))⟩,
    ⟨69, true, ((mkRat (128679) 1000000))⟩,
    ⟨138, true, ((mkRat (37903) 100000))⟩,
    ⟨16, true, ((mkRat (64483) 200000))⟩,
    ⟨39, true, ((mkRat (23961) 62500))⟩,
    ⟨48, true, ((mkRat (403681) 1000000))⟩,
    ⟨135, true, ((mkRat (64483) 200000))⟩,
    ⟨167, true, ((mkRat (153867) 500000))⟩,
    ⟨248, true, ((mkRat (37577) 100000))⟩,
    ⟨348, true, ((mkRat (310123) 1000000))⟩,
    ⟨357, true, ((mkRat (166673) 500000))⟩,
    ⟨467, true, ((mkRat (62477) 200000))⟩,
    ⟨345, true, ((mkRat (5923) 15625))⟩,
    ⟨346, true, ((mkRat (1043) 8000))⟩,
    ⟨36, true, ((mkRat (32393) 200000))⟩,
    ⟨178, true, ((mkRat (101503) 1000000))⟩,
    ⟨379, true, ((mkRat (23471) 250000))⟩,
    ⟨158, true, ((mkRat (232631) 1000000))⟩,
    ⟨456, true, ((mkRat (1831) 12500))⟩,
    ⟨159, true, ((mkRat (22447) 125000))⟩,
    ⟨68, true, ((mkRat (174467) 1000000))⟩,
    ⟨79, true, ((mkRat (122583) 1000000))⟩,
    ⟨37, true, ((mkRat (11739) 31250))⟩,
    ⟨78, true, ((mkRat (308583) 1000000))⟩,
    ⟨458, true, ((mkRat (113983) 500000))⟩,
    ⟨459, true, ((mkRat (211037) 1000000))⟩,
    ⟨346, true, ((mkRat (130429) 1000000))⟩,
    ⟨468, true, ((mkRat (203897) 1000000))⟩,
    ⟨489, true, ((mkRat (125399) 1000000))⟩,
    ⟨57, true, ((mkRat (118933) 1000000))⟩,
    ⟨367, true, ((mkRat (124301) 1000000))⟩,
    ⟨568, true, ((mkRat (5057) 25000))⟩,
    ⟨157, false, ((mkRat (327987) 500000))⟩,
    ⟨567, true, ((mkRat (30779) 250000))⟩,
    ⟨19, false, ((mkRat (41543) 62500))⟩,
    ⟨379, true, ((mkRat (93939) 1000000))⟩,
    ⟨46, true, ((mkRat (359471) 1000000))⟩,
    ⟨156, true, ((mkRat (68973) 500000))⟩,
    ⟨26, true, ((mkRat (175427) 1000000))⟩,
    ⟨36, true, ((mkRat (161981) 1000000))⟩,
    ⟨368, true, ((mkRat (170999) 1000000))⟩,
    ⟨678, true, ((mkRat (25551) 200000))⟩,
    ⟨169, true, ((mkRat (62521) 500000))⟩,
    ⟨146, true, ((mkRat (57783) 500000))⟩,
    ⟨69, true, ((mkRat (128861) 1000000))⟩,
    ⟨16, true, ((mkRat (161973) 500000))⟩,
    ⟨37, true, ((mkRat (189641) 500000))⟩,
    ⟨39, true, ((mkRat (191921) 500000))⟩,
    ⟨48, true, ((mkRat (206983) 500000))⟩,
    ⟨135, true, ((mkRat (161973) 500000))⟩,
    ⟨167, true, ((mkRat (155521) 500000))⟩,
    ⟨248, true, ((mkRat (389897) 1000000))⟩,
    ⟨348, true, ((mkRat (311399) 1000000))⟩,
    ⟨357, true, ((mkRat (340417) 1000000))⟩,
    ⟨345, true, ((mkRat (95171) 250000))⟩,
    ⟨346, true, ((mkRat (2038) 15625))⟩,
    ⟨368, true, ((mkRat (42793) 250000))⟩,
    ⟨178, true, ((mkRat (50757) 500000))⟩,
    ⟨379, true, ((mkRat (94941) 1000000))⟩,
    ⟨456, true, ((mkRat (146681) 1000000))⟩,
    ⟨159, true, ((mkRat (9013) 50000))⟩,
    ⟨68, true, ((mkRat (22033) 125000))⟩,
    ⟨79, true, ((mkRat (122711) 1000000))⟩,
    ⟨78, true, ((mkRat (308711) 1000000))⟩,
    ⟨458, true, ((mkRat (14523) 62500))⟩,
    ⟨468, true, ((mkRat (102903) 500000))⟩,
    ⟨489, true, ((mkRat (15809) 125000))⟩,
    ⟨567, true, ((mkRat (123507) 1000000))⟩,
    ⟨367, true, ((mkRat (3897) 31250))⟩,
    ⟨568, true, ((mkRat (202283) 1000000))⟩,
    ⟨157, false, ((mkRat (655973) 1000000))⟩,
    ⟨19, false, ((mkRat (664687) 1000000))⟩,
    ⟨156, true, ((mkRat (69123) 500000))⟩,
    ⟨678, true, ((mkRat (31939) 250000))⟩,
    ⟨169, true, ((mkRat (125539) 1000000))⟩,
    ⟨146, true, ((mkRat (115567) 1000000))⟩,
    ⟨16, true, ((mkRat (162123) 500000))⟩,
    ⟨37, true, ((mkRat (75937) 200000))⟩,
    ⟨48, true, ((mkRat (6537) 15625))⟩,
    ⟨135, true, ((mkRat (162123) 500000))⟩,
    ⟨167, true, ((mkRat (311539) 1000000))⟩,
    ⟨248, true, ((mkRat (195903) 500000))⟩,
    ⟨348, true, ((mkRat (39059) 125000))⟩,
    ⟨357, true, ((mkRat (341211) 1000000))⟩,
    ⟨178, true, ((mkRat (12691) 125000))⟩,
    ⟨379, true, ((mkRat (47527) 500000))⟩,
    ⟨159, true, ((mkRat (90193) 500000))⟩,
    ⟨68, true, ((mkRat (176493) 1000000))⟩,
    ⟨79, true, ((mkRat (4909) 40000))⟩,
    ⟨78, true, ((mkRat (12349) 40000))⟩,
    ⟨458, true, ((mkRat (234189) 1000000))⟩,
    ⟨468, true, ((mkRat (206729) 1000000))⟩,
    ⟨489, true, ((mkRat (126931) 1000000))⟩,
    ⟨567, true, ((mkRat (15447) 125000))⟩,
    ⟨367, true, ((mkRat (31187) 250000))⟩,
    ⟨157, false, ((mkRat (655971) 1000000))⟩,
    ⟨156, true, ((mkRat (27661) 200000))⟩,
    ⟨169, true, ((mkRat (12561) 100000))⟩,
    ⟨37, true, ((mkRat (379729) 1000000))⟩,
    ⟨48, true, ((mkRat (420189) 1000000))⟩,
    ⟨135, true, ((mkRat (64861) 200000))⟩,
    ⟨167, true, ((mkRat (31161) 100000))⟩,
    ⟨248, true, ((mkRat (392729) 1000000))⟩,
    ⟨348, true, ((mkRat (312931) 1000000))⟩,
    ⟨357, true, ((mkRat (85331) 250000))⟩,
    ⟨379, true, ((mkRat (9507) 100000))⟩,
    ⟨159, true, ((mkRat (18041) 100000))⟩,
    ⟨68, true, ((mkRat (176597) 1000000))⟩,
    ⟨79, true, ((mkRat (61363) 500000))⟩,
    ⟨458, true, ((mkRat (5873) 25000))⟩,
    ⟨489, true, ((mkRat (127121) 1000000))⟩,
    ⟨567, true, ((mkRat (61793) 500000))⟩,
    ⟨367, true, ((mkRat (124753) 1000000))⟩,
    ⟨156, true, ((mkRat (138317) 1000000))⟩,
    ⟨48, true, ((mkRat (10523) 25000))⟩,
    ⟨135, true, ((mkRat (324317) 1000000))⟩,
    ⟨348, true, ((mkRat (313121) 1000000))⟩,
    ⟨357, true, ((mkRat (341339) 1000000))⟩,
    ⟨379, true, ((mkRat (2971) 31250))⟩,
    ⟨79, true, ((mkRat (122727) 1000000))⟩,
    ⟨458, true, ((mkRat (23521) 100000))⟩,
    ⟨489, true, ((mkRat (127197) 1000000))⟩,
    ⟨156, true, ((mkRat (138319) 1000000))⟩,
    ⟨48, true, ((mkRat (42121) 100000))⟩,
    ⟨135, true, ((mkRat (324319) 1000000))⟩,
    ⟨348, true, ((mkRat (313197) 1000000))⟩,
    ⟨458, true, ((mkRat (58831) 250000))⟩,
    ⟨489, true, ((mkRat (127227) 1000000))⟩,
    ⟨156, true, ((mkRat (1729) 12500))⟩,
    ⟨48, true, ((mkRat (105331) 250000))⟩,
    ⟨135, true, ((mkRat (2027) 6250))⟩,
    ⟨348, true, ((mkRat (313227) 1000000))⟩,
    ⟨458, true, ((mkRat (235369) 1000000))⟩,
    ⟨489, true, ((mkRat (127239) 1000000))⟩,
    ⟨48, true, ((mkRat (421369) 1000000))⟩,
    ⟨348, true, ((mkRat (313239) 1000000))⟩,
    ⟨458, true, ((mkRat (235387) 1000000))⟩,
    ⟨48, true, ((mkRat (421387) 1000000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records_eq : bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records = bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area0_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area1_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area2_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area3_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area4_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area5_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area6_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area7_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area8_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area9_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area10_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area11_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area12_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area13_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area14_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area15_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records (180,7) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 7)] bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmmHHStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area0_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area1_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area2_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area3_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area4_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area5_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area6_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area7_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area8_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area9_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area10_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area11_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area12_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area13_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area14_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area15_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.factors (8,2)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Factors_checked : bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Factors0_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage0Factors1_checked]

def bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (1277681) 2000000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (246349) 500000)), ((mkRat (379753) 1000000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (21631) 40000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (516523) 1000000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (843577) 1000000)), ((mkRat (10437) 20000), (mkRat (158243) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutData1 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (1277681) 2000000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (30513) 62500)), ((mkRat (221383) 500000), (mkRat (15361) 20000)), ((mkRat (123253) 500000), (mkRat (124491) 250000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (516523) 1000000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (834207) 1000000)), ((mkRat (560991) 1000000), (mkRat (158243) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutBox1 bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutData2 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (1277681) 2000000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (30513) 62500)), ((mkRat (236981) 500000), (mkRat (766357) 1000000)), ((mkRat (246731) 1000000), (mkRat (96483) 200000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (516523) 1000000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (834207) 1000000)), ((mkRat (560991) 1000000), (mkRat (158243) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutBox2 bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutData3 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.updates.drop 15).take 1
def bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (1277681) 2000000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (30513) 62500)), ((mkRat (236981) 500000), (mkRat (382873) 500000)), ((mkRat (246731) 1000000), (mkRat (96483) 200000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (516523) 1000000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (834207) 1000000)), ((mkRat (560991) 1000000), (mkRat (158243) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutBox3 bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutData4 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutBox4 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutData4)))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmmmmHHStage0CutBox4 = bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input updates = some bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmHHStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmHHStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmHHStage0Cut3_checked (bittt_node_rmmppppmmmmpppmmmmmmHHStage0Cut4_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input bittt_node_rmmppppmmmmpppmmmmmmHHStage0Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmHHStage0Factors_checked bittt_node_rmmppppmmmmpppmmmmmmHHStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage0_checked : bittt_node_rmmppppmmmmpppmmmmmmHHStage0.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage0Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmHHStage0Signs_checked bittt_node_rmmppppmmmmpppmmmmmmHHStage0Area_checked (bittt_node_rmmppppmmmmpppmmmmmmHHStage0Records_eq ▸ bittt_node_rmmppppmmmmpppmmmmmmHHStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (1277681) 2000000), (mkRat (839769) 1000000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (30513) 62500)), ((mkRat (236981) 500000), (mkRat (382873) 500000)), ((mkRat (246731) 1000000), (mkRat (96483) 200000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (516523) 1000000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (834207) 1000000)), ((mkRat (560991) 1000000), (mkRat (158243) 200000))]

def bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts0
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts0 bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData1 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts1
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts1 bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData2 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts2
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts2 bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData3 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts3
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts3 bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData4 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts4
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts4 bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData5 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts0 bittt_node_rmmppppmmmmpppmmmmmmHHStage1.signs = some bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmHHStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHStage1Signs4_checked (bittt_node_rmmppppmmmmpppmmmmmmHHStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.seeds (64,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds_checked : bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds0_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds1_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds2_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds3_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds4_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds5_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds6_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds7_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds8_checked]

def bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (82232407) 250000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (444859899) 1000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (315243510811) 2000000000000))⟩,
    ⟨34, true, ((mkRat (472327846329) 500000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (205139) 500000))⟩,
    ⟨38, true, ((mkRat (145114918409) 200000000000))⟩,
    ⟨39, true, ((mkRat (383829625203) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (43481628857) 100000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (40533114497) 250000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (35813716941) 200000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (371419440999) 1000000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93981317957) 1000000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (92481537667) 250000000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (111473) 125000))⟩,
    ⟨17, false, ((mkRat (111473) 125000))⟩,
    ⟨18, false, ((mkRat (19599294333) 25000000000))⟩,
    ⟨28, false, ((mkRat (839769) 1000000))⟩,
    ⟨34, false, ((mkRat (98845127053) 100000000000))⟩,
    ⟨35, false, ((mkRat (118822375683) 250000000000))⟩,
    ⟨37, false, ((mkRat (78446611581) 100000000000))⟩,
    ⟨47, false, ((mkRat (187013409807) 200000000000))⟩,
    ⟨48, false, ((mkRat (156793763753) 200000000000))⟩,
    ⟨123, false, ((mkRat (915494918747) 2000000000000))⟩,
    ⟨234, false, ((mkRat (949367172181) 2000000000000))⟩,
    ⟨248, false, ((mkRat (38741) 50000))⟩,
    ⟨345, false, ((mkRat (87459983533) 125000000000))⟩,
    ⟨357, false, ((mkRat (339749446809) 500000000000))⟩,
    ⟨358, false, ((mkRat (385743414779) 500000000000))⟩,
    ⟨35, true, ((mkRat (99067) 500000))⟩,
    ⟨48, true, ((mkRat (163407) 500000))⟩,
    ⟨57, true, ((mkRat (3607) 31250))⟩,
    ⟨346, true, ((mkRat (117187) 1000000))⟩,
    ⟨139, true, ((mkRat (13483) 100000))⟩,
    ⟨36, true, ((mkRat (79373) 500000))⟩,
    ⟨147, true, ((mkRat (102759) 1000000))⟩,
    ⟨458, true, ((mkRat (104089) 500000))⟩,
    ⟨178, true, ((mkRat (24921) 250000))⟩,
    ⟨158, true, ((mkRat (24061) 125000))⟩,
    ⟨68, true, ((mkRat (172893) 1000000))⟩,
    ⟨156, true, ((mkRat (64517) 500000))⟩,
    ⟨456, true, ((mkRat (143373) 1000000))⟩,
    ⟨169, true, ((mkRat (1693) 15625))⟩,
    ⟨79, true, ((mkRat (383) 3125))⟩,
    ⟨19, false, ((mkRat (10566) 15625))⟩,
    ⟨345, false, ((mkRat (348659) 500000))⟩,
    ⟨48, true, ((mkRat (197089) 500000))⟩,
    ⟨78, true, ((mkRat (3857) 12500))⟩,
    ⟨137, true, ((mkRat (82313) 250000))⟩,
    ⟨135, true, ((mkRat (157517) 500000))⟩,
    ⟨167, true, ((mkRat (18397) 62500))⟩,
    ⟨159, true, ((mkRat (171213) 1000000))⟩,
    ⟨458, true, ((mkRat (27349) 125000))⟩,
    ⟨346, true, ((mkRat (130389) 1000000))⟩,
    ⟨469, true, ((mkRat (64323) 500000))⟩,
    ⟨489, true, ((mkRat (15551) 125000))⟩,
    ⟨57, true, ((mkRat (11893) 100000))⟩,
    ⟨567, true, ((mkRat (120691) 1000000))⟩,
    ⟨367, true, ((mkRat (16017) 125000))⟩,
    ⟨157, false, ((mkRat (65619) 100000))⟩,
    ⟨156, true, ((mkRat (273) 2000))⟩,
    ⟨36, true, ((mkRat (32607) 200000))⟩,
    ⟨678, true, ((mkRat (127779) 1000000))⟩,
    ⟨149, true, ((mkRat (827) 8000))⟩,
    ⟨48, true, ((mkRat (50599) 125000))⟩,
    ⟨135, true, ((mkRat (129) 400))⟩,
    ⟨348, true, ((mkRat (38801) 125000))⟩,
    ⟨357, true, ((mkRat (341827) 1000000))⟩,
    ⟨467, true, ((mkRat (157323) 500000))⟩,
    ⟨345, true, ((mkRat (76281) 200000))⟩,
    ⟨346, true, ((mkRat (21) 160))⟩,
    ⟨36, true, ((mkRat (163279) 1000000))⟩,
    ⟨178, true, ((mkRat (102933) 1000000))⟩,
    ⟨379, true, ((mkRat (9511) 100000))⟩,
    ⟨456, true, ((mkRat (147389) 1000000))⟩,
    ⟨79, true, ((mkRat (61407) 500000))⟩,
    ⟨78, true, ((mkRat (154407) 500000))⟩,
    ⟨458, true, ((mkRat (228427) 1000000))⟩,
    ⟨346, true, ((mkRat (131299) 1000000))⟩,
    ⟨469, true, ((mkRat (65273) 500000))⟩,
    ⟨489, true, ((mkRat (25103) 200000))⟩,
    ⟨157, false, ((mkRat (163951) 250000))⟩,
    ⟨567, true, ((mkRat (61709) 500000))⟩,
    ⟨156, true, ((mkRat (137963) 1000000))⟩,
    ⟨36, true, ((mkRat (163293) 1000000))⟩,
    ⟨678, true, ((mkRat (64011) 500000))⟩,
    ⟨48, true, ((mkRat (414427) 1000000))⟩,
    ⟨135, true, ((mkRat (323963) 1000000))⟩,
    ⟨348, true, ((mkRat (62303) 200000))⟩,
    ⟨357, true, ((mkRat (172277) 500000))⟩,
    ⟨467, true, ((mkRat (158273) 500000))⟩,
    ⟨346, true, ((mkRat (65651) 500000))⟩,
    ⟨178, true, ((mkRat (1287) 12500))⟩,
    ⟨379, true, ((mkRat (1493) 15625))⟩,
    ⟨79, true, ((mkRat (30717) 250000))⟩,
    ⟨234, true, ((mkRat (158651) 500000))⟩,
    ⟨458, true, ((mkRat (116277) 500000))⟩,
    ⟨489, true, ((mkRat (3163) 25000))⟩,
    ⟨157, false, ((mkRat (655801) 1000000))⟩,
    ⟨567, true, ((mkRat (123673) 1000000))⟩,
    ⟨156, true, ((mkRat (553) 4000))⟩,
    ⟨48, true, ((mkRat (209277) 500000))⟩,
    ⟨135, true, ((mkRat (1297) 4000))⟩,
    ⟨348, true, ((mkRat (7813) 25000))⟩,
    ⟨357, true, ((mkRat (344809) 1000000))⟩,
    ⟨379, true, ((mkRat (95589) 1000000))⟩,
    ⟨79, true, ((mkRat (15359) 125000))⟩,
    ⟨458, true, ((mkRat (234263) 1000000))⟩,
    ⟨489, true, ((mkRat (2539) 20000))⟩,
    ⟨156, true, ((mkRat (69153) 500000))⟩,
    ⟨48, true, ((mkRat (420263) 1000000))⟩,
    ⟨135, true, ((mkRat (162153) 500000))⟩,
    ⟨348, true, ((mkRat (6259) 20000))⟩,
    ⟨458, true, ((mkRat (234949) 1000000))⟩,
    ⟨489, true, ((mkRat (15891) 125000))⟩,
    ⟨156, true, ((mkRat (138317) 1000000))⟩,
    ⟨48, true, ((mkRat (420949) 1000000))⟩,
    ⟨135, true, ((mkRat (324317) 1000000))⟩,
    ⟨348, true, ((mkRat (39141) 125000))⟩,
    ⟨458, true, ((mkRat (117611) 500000))⟩,
    ⟨489, true, ((mkRat (159) 1250))⟩,
    ⟨156, true, ((mkRat (138319) 1000000))⟩,
    ⟨48, true, ((mkRat (210611) 500000))⟩,
    ⟨135, true, ((mkRat (324319) 1000000))⟩,
    ⟨348, true, ((mkRat (783) 2500))⟩,
    ⟨458, true, ((mkRat (235329) 1000000))⟩,
    ⟨489, true, ((mkRat (31807) 250000))⟩,
    ⟨156, true, ((mkRat (1729) 12500))⟩,
    ⟨48, true, ((mkRat (421329) 1000000))⟩,
    ⟨135, true, ((mkRat (2027) 6250))⟩,
    ⟨348, true, ((mkRat (78307) 250000))⟩,
    ⟨458, true, ((mkRat (235371) 1000000))⟩,
    ⟨489, true, ((mkRat (127239) 1000000))⟩,
    ⟨48, true, ((mkRat (421371) 1000000))⟩,
    ⟨348, true, ((mkRat (313239) 1000000))⟩,
    ⟨458, true, ((mkRat (58847) 250000))⟩,
    ⟨48, true, ((mkRat (105347) 250000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records_eq : bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records = bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area0_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area1_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area2_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area3_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area4_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area5_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area6_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area7_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area8_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage1.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12)] bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmmHHStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area0_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area1_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area2_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area3_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area4_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area5_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area6_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area7_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area8_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.factors (8,7)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Factors_checked : bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Factors0_checked, bittt_node_rmmppppmmmmpppmmmmmmHHStage1Factors1_checked]

def bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (1277681) 2000000), (mkRat (419329) 500000)), ((mkRat (55371) 500000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (5671) 25000), (mkRat (30513) 62500)), ((mkRat (476981) 1000000), (mkRat (382471) 500000)), ((mkRat (246811) 1000000), (mkRat (476769) 1000000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (516523) 1000000), (mkRat (175821) 200000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (834207) 1000000)), ((mkRat (560991) 1000000), (mkRat (158243) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutData1 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (1277681) 2000000), (mkRat (419329) 500000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203799) 1000000)), ((mkRat (226851) 1000000), (mkRat (30513) 62500)), ((mkRat (476981) 1000000), (mkRat (382471) 500000)), ((mkRat (123513) 500000), (mkRat (476769) 1000000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (516523) 1000000), (mkRat (879077) 1000000)), ((mkRat (912271) 1000000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (560991) 1000000), (mkRat (158243) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutBox1 bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutData2 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (111473) 125000)), ((mkRat (1277681) 2000000), (mkRat (419329) 500000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203673) 1000000)), ((mkRat (226851) 1000000), (mkRat (30513) 62500)), ((mkRat (478077) 1000000), (mkRat (382423) 500000)), ((mkRat (123513) 500000), (mkRat (474717) 1000000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (516523) 1000000), (mkRat (879077) 1000000)), ((mkRat (456207) 500000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (560991) 1000000), (mkRat (158243) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutBox2 bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutData3 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (891757) 1000000)), ((mkRat (1277681) 2000000), (mkRat (419329) 500000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203673) 1000000)), ((mkRat (22687) 100000), (mkRat (30513) 62500)), ((mkRat (478077) 1000000), (mkRat (382423) 500000)), ((mkRat (123521) 500000), (mkRat (474717) 1000000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (516539) 1000000), (mkRat (879077) 1000000)), ((mkRat (456207) 500000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (112201) 200000), (mkRat (158243) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutBox3 bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutData4 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (891757) 1000000)), ((mkRat (1277681) 2000000), (mkRat (419329) 500000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203673) 1000000)), ((mkRat (22687) 100000), (mkRat (61023) 125000)), ((mkRat (478483) 1000000), (mkRat (152963) 200000)), ((mkRat (123521) 500000), (mkRat (473959) 1000000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (516539) 1000000), (mkRat (879077) 1000000)), ((mkRat (456207) 500000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (112201) 200000), (mkRat (158241) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutBox4 bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutData5 = some bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutBox5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutData5))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmmmmHHStage1CutBox5 = bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input updates = some bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmHHStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmHHStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmHHStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmmmHHStage1Cut4_checked (bittt_node_rmmppppmmmmpppmmmmmmHHStage1Cut5_checked))))))

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input bittt_node_rmmppppmmmmpppmmmmmmHHStage1Facts5 bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmHHStage1Factors_checked bittt_node_rmmppppmmmmpppmmmmmmHHStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmmmHHStage1_checked : bittt_node_rmmppppmmmmpppmmmmmmHHStage1.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHStage1Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmHHStage1Signs_checked bittt_node_rmmppppmmmmpppmmmmmmHHStage1Area_checked (bittt_node_rmmppppmmmmpppmmmmmmHHStage1Records_eq ▸ bittt_node_rmmppppmmmmpppmmmmmmHHStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
