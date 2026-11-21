module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppmmmmpmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppmmmmpmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-1193766469) 6250000000)),
    .box (0, 3, 6) true ((mkRat (-18142920443) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-253341201) 1562500000)),
    .box (0, 4, 6) false ((mkRat (-28242199639) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-24407869919) 50000000000)),
    .box (0, 5, 7) false ((mkRat (-664630817) 200000000000)),
    .box (0, 5, 9) false ((mkRat (-44136335177) 1000000000000)),
    .box (0, 6, 9) false ((mkRat (809481603) 12500000000)),
    .box (0, 8, 9) false ((mkRat (-124322497289) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-5053694019) 31250000000)),
    .box (1, 3, 9) true ((mkRat (12687643879) 250000000000)),
    .box (1, 5, 6) true ((mkRat (16979147903) 500000000000)),
    .box (1, 5, 7) true ((mkRat (15321435037) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-16490579939) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (299155969) 5000000000)),
    .box (1, 6, 8) true ((mkRat (5269235497) 1000000000000)),
    .box (1, 7, 9) false ((mkRat (86644416199) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-87083116903) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-6384723723) 100000000000)),
    .box (2, 4, 9) false ((mkRat (-262880213) 31250000000)),
    .box (2, 5, 6) false ((mkRat (-12040347581) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-210693014979) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-15276402539) 62500000000)),
    .box (2, 5, 9) false ((mkRat (-147993247661) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-2062939003) 500000000000)),
    .box (2, 6, 9) false ((mkRat (1493353543) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-352437239061) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-107475915777) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-13373475813) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-43266257553) 500000000000)),
    .box (3, 6, 9) false ((mkRat (67688246427) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-110254887357) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-119539860457) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-1112927163) 100000000000)),
    .box (5, 8, 9) false ((mkRat (-98012533733) 1000000000000)),
    .box (6, 7, 9) false ((mkRat (75216471297) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (-1637708439) 200000000000)),
    .support ⟨(0, 5, 6), [], 7, ((0, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .support ⟨(3, 6, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true],
    ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (28654052951) 31250000000))),
    (.floor (0, 3, 5) true, ((mkRat (1193766469) 6250000000))),
    (.floor (0, 3, 6) true, ((mkRat (18142920443) 62500000000))),
    (.floor (0, 3, 8) true, ((mkRat (90394292313) 125000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (44638670859) 250000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (51399387219) 125000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 9) false, ((mkRat (107678117743) 1000000000000))),
    (.floor (3, 4, 5) true, ((mkRat (352437239061) 1000000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (5, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (223131) 250000))),
    (.cap (0, 1, 7) false .box, ((mkRat (223131) 250000))),
    (.cap (0, 1, 9) false .box, ((mkRat (4820298993) 6250000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989144235519) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (245352175143) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (159496217637) 200000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (469802218279) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (535853386661) 1000000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (55998447289) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (235709891777) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (196380703821) 250000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (828290069583) 1000000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (85248808857) 125000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (72210543877) 125000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (347558663247) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (193737625417) 250000000000))),
    (.cap (4, 6, 8) true .box, ((mkRat (22611261257) 50000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (43782717601) 125000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (53031435171) 100000000000)))], #[⟨.relation (.fan (0, 1, 3) 6), [47, 21, 2], ⟨areaIndex (0, 3, 6), false, ((mkRat (130131) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [47, 21, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (254619) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [50, 6, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (352571) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [3, 13, 1, 15, 67], ⟨areaIndex (0, 5, 7), true, ((mkRat (71863) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 9⟩), [4, 13, 1, 17, 67], ⟨areaIndex (0, 5, 9), true, ((mkRat (71863) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 13, 7, 9, 55], ⟨areaIndex (0, 3, 5), true, ((mkRat (200489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [20, 7, 21, 5, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (9601) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 8, 38, 5, 54], ⟨areaIndex (3, 4, 8), true, ((mkRat (71161) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 8, 38, 5, 61], ⟨areaIndex (0, 3, 9), true, ((mkRat (219427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [30, 32, 28, 38, 61], ⟨areaIndex (3, 5, 9), true, ((mkRat (140003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [39, 0, 26, 11, 57], ⟨areaIndex (1, 4, 7), true, ((mkRat (46587) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [28, 14, 32, 9, 51], ⟨areaIndex (4, 5, 8), true, ((mkRat (49581) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [31, 41, 32, 40, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (21329) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [78, 2, 21, 13, 66], ⟨areaIndex (1, 5, 6), true, ((mkRat (54037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [72, 13, 78, 10, 66], ⟨areaIndex (4, 5, 6), true, ((mkRat (14863) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [32, 16, 34, 14, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (19261) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [30, 4, 27, 74, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (106447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 19, 38, 12, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (42217) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [40, 8, 33, 14, 31, 16, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (34941) 200000))⟩⟩,
    ⟨.relation (.six 1 3 5 6 7 8), [40, 23, 43, 21, 81, 22, 60], ⟨areaIndex (6, 7, 8), true, ((mkRat (19703) 125000))⟩⟩,
    ⟨.relation (.six 1 3 5 6 8 9), [81, 82, 44, 21, 42, 23, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (64429) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [30, 2, 12, 21, 74, 25, 50], ⟨areaIndex (1, 6, 9), true, ((mkRat (7007) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [13, 29, 40, 5, 69, 72, 68], ⟨areaIndex (0, 6, 7), true, ((mkRat (2363) 12500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 9), [13, 30, 42, 5, 70, 72, 68], ⟨areaIndex (0, 6, 9), true, ((mkRat (41127) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [3, 38, 18, 23, 4, 36, 53], ⟨areaIndex (1, 7, 9), true, ((mkRat (1113) 6250))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [11, 38, 18, 73, 12, 36, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (82777) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 6), [21, 12, 7, 27, 2, 30, 47], ⟨areaIndex (4, 6, 9), true, ((mkRat (136407) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 7 9), [90, 13, 18, 79, 4, 40, 48], ⟨areaIndex (5, 6, 9), true, ((mkRat (10213) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [71, 46, 32, 18, 14, 37, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (97739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [79, 1, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (147037) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [48, 95, 88], ⟨areaIndex (1, 6, 7), false, ((mkRat (40941) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [87, 49, 89], ⟨areaIndex (0, 1, 6), false, ((mkRat (123657) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [37, 74, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (405427) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [80, 9, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (38113) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [77, 9, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (96081) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [56, 99, 88], ⟨areaIndex (4, 6, 7), false, ((mkRat (7014) 15625))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 89, 86], ⟨areaIndex (0, 8, 9), true, ((mkRat (193183) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [84, 21, 79], ⟨areaIndex (1, 3, 5), true, ((mkRat (375779) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [37, 82, 90], ⟨areaIndex (1, 3, 7), true, ((mkRat (377527) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [72, 84, 80], ⟨areaIndex (3, 4, 5), true, ((mkRat (17889) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 37, 91], ⟨areaIndex (3, 4, 7), true, ((mkRat (175777) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 38, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (88717) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [37, 75, 94], ⟨areaIndex (3, 5, 7), true, ((mkRat (165371) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [38, 35, 86], ⟨areaIndex (3, 6, 8), true, ((mkRat (157429) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [80, 92, 93], ⟨areaIndex (4, 5, 9), true, ((mkRat (357441) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [40, 81, 85], ⟨areaIndex (5, 7, 8), true, ((mkRat (346929) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [81, 93, 86], ⟨areaIndex (5, 8, 9), true, ((mkRat (327293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 103, 71, 1, 100, 26, 107], ⟨areaIndex (4, 5, 8), true, ((mkRat (121471) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 3, true⟩, [47, 21, 7, 95, 47], ⟨areaIndex (0, 3, 6), false, ((mkRat (10109) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 7, true⟩, [47, 21, 7, 95, 3, 104], ⟨areaIndex (1, 6, 7), true, ((mkRat (196703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [47, 21, 7, 95, 11, 76, 106], ⟨areaIndex (4, 6, 7), true, ((mkRat (240911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [47, 21, 7, 95, 12, 27, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (160397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 9, true⟩, [97, 79, 13, 1, 18, 90, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (27249) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 9, false⟩, [48, 115, 88, 95, 4, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (88817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 4, false⟩, [49, 87, 119, 95, 0, 58], ⟨areaIndex (0, 4, 6), false, ((mkRat (99139) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 6, true⟩, [52, 37, 18, 74, 13, 84, 40], ⟨areaIndex (5, 6, 9), true, ((mkRat (1602) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [53, 109, 16, 7, 14, 32], ⟨areaIndex (5, 6, 8), true, ((mkRat (49927) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [53, 38, 102, 74, 53], ⟨areaIndex (0, 3, 9), false, ((mkRat (460239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [53, 38, 102, 74, 100, 107], ⟨areaIndex (4, 8, 9), true, ((mkRat (183961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [120, 80, 13, 9, 5, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (56623) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [120, 80, 13, 9, 12, 119], ⟨areaIndex (0, 5, 9), true, ((mkRat (163531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 1, 7, false⟩, [120, 80, 13, 9, 48, 76, 96], ⟨areaIndex (1, 5, 7), false, ((mkRat (616953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [120, 80, 13, 9, 114, 72], ⟨areaIndex (3, 5, 6), false, ((mkRat (286969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 7, false⟩, [120, 80, 13, 9, 56, 101], ⟨areaIndex (4, 5, 7), false, ((mkRat (673277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [120, 80, 13, 9, 57, 63], ⟨areaIndex (4, 5, 8), false, ((mkRat (115123) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [58, 110, 126, 9, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (96283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [58, 110, 126, 9, 50, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (672353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 0, 9, false⟩, [127, 40, 115, 79, 4, 126, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (103041) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [61, 124, 38, 30, 105, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (38171) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [61, 124, 38, 30, 132, 130], ⟨areaIndex (4, 5, 9), false, ((mkRat (569457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [62, 122, 109, 84, 20, 24, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (104023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 3, 8, true⟩, [62, 122, 109, 84, 62], ⟨areaIndex (3, 6, 8), false, ((mkRat (62549) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [62, 112, 38, 134, 20, 24, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (129133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 6, false⟩, [137, 86, 38, 35, 114, 16], ⟨areaIndex (0, 6, 9), false, ((mkRat (150143) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [137, 86, 38, 35, 84, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (40363) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [129, 40, 116, 80, 5, 125, 98], ⟨areaIndex (0, 3, 6), true, ((mkRat (353463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [135, 121, 117, 80, 39, 111, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (164523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [65, 142, 122, 40, 108, 32], ⟨areaIndex (3, 5, 6), true, ((mkRat (183981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [65, 142, 122, 40, 62, 36], ⟨areaIndex (3, 6, 8), false, ((mkRat (237811) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 8, false⟩, [65, 142, 122, 40, 130, 64], ⟨areaIndex (4, 6, 8), false, ((mkRat (432239) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [47, 103, 131], ⟨areaIndex (0, 3, 5), false, ((mkRat (210231) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [47, 21, 141], ⟨areaIndex (0, 1, 6), false, ((mkRat (446061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [79, 131, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (297357) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [50, 125, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (669653) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [109, 141, 16], ⟨areaIndex (0, 3, 8), true, ((mkRat (761321) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [116, 99, 88], ⟨areaIndex (0, 4, 7), true, ((mkRat (146971) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [113, 9, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (214471) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [58, 117, 133], ⟨areaIndex (0, 4, 6), false, ((mkRat (115453) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [16, 133, 86], ⟨areaIndex (0, 8, 9), true, ((mkRat (21397) 50000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 6), [79, 115, 40], ⟨areaIndex (1, 5, 7), true, ((mkRat (397777) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [72, 143, 80], ⟨areaIndex (3, 4, 5), true, ((mkRat (456501) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 124], ⟨areaIndex (3, 4, 8), true, ((mkRat (369961) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [37, 140, 118], ⟨areaIndex (3, 5, 7), true, ((mkRat (45431) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 8, 9⟩), [152, 4, 0, 154, 58], ⟨areaIndex (0, 1, 8), true, ((mkRat (203723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 13, 141, 9, 153], ⟨areaIndex (0, 3, 5), true, ((mkRat (31979) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [20, 141, 21, 5, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (33251) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 150, 38, 5, 61], ⟨areaIndex (0, 3, 9), true, ((mkRat (224533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [38, 143, 32, 35, 144], ⟨areaIndex (3, 5, 9), true, ((mkRat (85837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [39, 0, 26, 151, 57], ⟨areaIndex (1, 4, 7), true, ((mkRat (98011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [156, 14, 32, 9, 146], ⟨areaIndex (4, 5, 8), true, ((mkRat (254473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [158, 13, 160, 40, 128], ⟨areaIndex (0, 5, 7), true, ((mkRat (100347) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [33, 13, 141, 40, 128], ⟨areaIndex (0, 6, 7), true, ((mkRat (102483) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [117, 13, 99, 121, 139], ⟨areaIndex (4, 5, 6), true, ((mkRat (7689) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [33, 122, 109, 40, 128], ⟨areaIndex (6, 7, 8), true, ((mkRat (199119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [30, 4, 138, 162, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (112927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 154, 38, 12, 123], ⟨areaIndex (4, 8, 9), true, ((mkRat (226709) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [21, 151, 33, 0, 104, 99, 50], ⟨areaIndex (1, 6, 7), true, ((mkRat (13231) 62500))⟩⟩,
    ⟨.relation (.six 0 8 1 5 6 7), [40, 159, 172, 14, 155, 16, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (8667) 62500))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [40, 150, 33, 14, 158, 16, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (7657) 40000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 8), [20, 154, 157, 4, 26, 162, 58], ⟨areaIndex (1, 3, 8), true, ((mkRat (427441) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [99, 104, 167, 20, 151, 21, 47], ⟨areaIndex (4, 6, 7), true, ((mkRat (123273) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [106, 148, 151, 21, 98, 136, 50], ⟨areaIndex (1, 6, 7), true, ((mkRat (54353) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [13, 106, 40, 5, 166, 161, 149], ⟨areaIndex (0, 6, 7), true, ((mkRat (22599) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [16, 30, 154, 161, 133, 157, 50], ⟨areaIndex (6, 8, 9), true, ((mkRat (631) 4000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [3, 38, 18, 175, 4, 36, 53], ⟨areaIndex (1, 7, 9), true, ((mkRat (22461) 125000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [151, 38, 18, 157, 12, 36, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (89021) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 7 9), [180, 13, 18, 173, 4, 40, 48], ⟨areaIndex (5, 6, 9), true, ((mkRat (52743) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [173, 131, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (65591) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [177, 183, 178], ⟨areaIndex (0, 1, 7), true, ((mkRat (771357) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [48, 183, 178], ⟨areaIndex (1, 6, 7), false, ((mkRat (338579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [37, 162, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (410533) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [168, 9, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (16989) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [165, 9, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (440473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [176, 187, 178], ⟨areaIndex (0, 4, 7), true, ((mkRat (203079) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [56, 187, 178], ⟨areaIndex (4, 6, 7), false, ((mkRat (37707) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [117, 187, 133], ⟨areaIndex (0, 4, 9), true, ((mkRat (706259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 133, 179], ⟨areaIndex (0, 8, 9), true, ((mkRat (7138) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [37, 170, 180], ⟨areaIndex (1, 3, 7), true, ((mkRat (77123) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 37, 181], ⟨areaIndex (3, 4, 7), true, ((mkRat (182021) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 38, 171], ⟨areaIndex (3, 4, 8), true, ((mkRat (412709) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [37, 163, 118], ⟨areaIndex (3, 5, 7), true, ((mkRat (37367) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [38, 35, 179], ⟨areaIndex (3, 6, 8), true, ((mkRat (11) 32))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [168, 176, 40], ⟨areaIndex (4, 5, 7), true, ((mkRat (246663) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [168, 117, 182], ⟨areaIndex (4, 5, 9), true, ((mkRat (419663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 3, true⟩, [47, 21, 141, 183, 47], ⟨areaIndex (0, 3, 6), false, ((mkRat (471569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 7, true⟩, [47, 21, 141, 183, 184, 193], ⟨areaIndex (1, 6, 7), true, ((mkRat (222067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [47, 21, 141, 183, 189, 164, 194], ⟨areaIndex (4, 6, 7), true, ((mkRat (16887) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [47, 21, 141, 183, 191, 138, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (17121) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 9, true⟩, [147, 173, 13, 131, 18, 180, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (111073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 4, false⟩, [48, 201, 178, 183, 0, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (55747) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 9, false⟩, [48, 201, 178, 183, 4, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (41979) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [53, 197, 16, 141, 14, 32], ⟨areaIndex (5, 6, 8), true, ((mkRat (51357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [53, 38, 192, 162, 188, 195], ⟨areaIndex (4, 8, 9), true, ((mkRat (122127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [205, 168, 13, 9, 5, 141], ⟨areaIndex (0, 3, 5), true, ((mkRat (66229) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [205, 168, 13, 9, 189, 178], ⟨areaIndex (0, 5, 7), true, ((mkRat (216519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [205, 168, 13, 9, 191, 206], ⟨areaIndex (0, 5, 9), true, ((mkRat (95523) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 1, 7, false⟩, [205, 168, 13, 9, 48, 164, 185], ⟨areaIndex (1, 5, 7), false, ((mkRat (142613) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [205, 168, 13, 9, 200, 161], ⟨areaIndex (3, 5, 6), false, ((mkRat (120113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 7, false⟩, [205, 168, 13, 9, 56, 190], ⟨areaIndex (4, 5, 7), false, ((mkRat (78531) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [205, 168, 13, 9, 57, 145], ⟨areaIndex (4, 5, 8), false, ((mkRat (274023) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [56, 198, 210, 9, 50, 194], ⟨areaIndex (3, 4, 5), false, ((mkRat (157129) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [58, 199, 211, 9, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (24843) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 0, 9, false⟩, [212, 40, 201, 173, 4, 211, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (229147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [61, 208, 38, 30, 216, 215], ⟨areaIndex (4, 5, 9), false, ((mkRat (533661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [62, 207, 197, 174, 20, 24, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (104339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 6, false⟩, [144, 179, 38, 35, 200, 16], ⟨areaIndex (0, 6, 9), false, ((mkRat (26897) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [144, 179, 38, 35, 174, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (17313) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [214, 40, 202, 168, 5, 209, 186], ⟨areaIndex (0, 3, 6), true, ((mkRat (397077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 8, false⟩, [219, 182, 203, 168, 195, 32, 38], ⟨areaIndex (3, 6, 8), true, ((mkRat (349009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [65, 169, 207, 40, 196, 32], ⟨areaIndex (3, 5, 6), true, ((mkRat (194079) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [21, 223, 183], ⟨areaIndex (0, 1, 3), true, ((mkRat (51127) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [47, 21, 223], ⟨areaIndex (0, 1, 6), false, ((mkRat (402447) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [173, 217, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (82761) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [227, 217, 13], ⟨areaIndex (1, 5, 6), false, ((mkRat (8403) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [224, 223, 16], ⟨areaIndex (0, 3, 8), true, ((mkRat (419543) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [53, 223, 16], ⟨areaIndex (3, 6, 8), false, ((mkRat (56191) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [203, 187, 218], ⟨areaIndex (0, 4, 9), true, ((mkRat (740137) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [225, 21, 173], ⟨areaIndex (1, 3, 5), true, ((mkRat (425751) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [37, 222, 204], ⟨areaIndex (3, 5, 7), true, ((mkRat (377203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [209, 0, 9, 226, 50], ⟨areaIndex (0, 1, 5), true, ((mkRat (101819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 6⟩), [223, 235, 226, 13, 227], ⟨areaIndex (0, 3, 5), true, ((mkRat (36187) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 9⟩), [4, 13, 235, 218, 227], ⟨areaIndex (0, 5, 9), true, ((mkRat (54587) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [56, 221, 187, 18, 232], ⟨areaIndex (0, 6, 7), false, ((mkRat (14997) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 6, 8, 9⟩), [38, 223, 35, 230, 231], ⟨areaIndex (0, 3, 9), true, ((mkRat (255741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [233, 9, 24, 236, 216], ⟨areaIndex (0, 1, 5), true, ((mkRat (105833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [234, 13, 236, 40, 213], ⟨areaIndex (0, 5, 7), true, ((mkRat (129051) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 4⟩), [21, 187, 220, 223, 227], ⟨areaIndex (3, 4, 6), true, ((mkRat (36293) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 7⟩), [33, 228, 21, 178, 200], ⟨areaIndex (1, 6, 7), true, ((mkRat (240427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 5, 7⟩), [243, 13, 228, 40, 238], ⟨areaIndex (1, 5, 6), true, ((mkRat (177191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 5, 7⟩), [243, 13, 228, 40, 229], ⟨areaIndex (0, 6, 7), true, ((mkRat (252989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [242, 245, 33, 187, 200], ⟨areaIndex (4, 6, 7), true, ((mkRat (298381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 7⟩), [33, 13, 223, 40, 238], ⟨areaIndex (3, 5, 6), true, ((mkRat (1677) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [246, 13, 187, 40, 238], ⟨areaIndex (4, 5, 6), true, ((mkRat (197869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 5⟩), [247, 220, 248, 21, 229], ⟨areaIndex (3, 4, 6), true, ((mkRat (191711) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 5 6 7), [247, 18, 40, 239, 33, 237, 221], ⟨areaIndex (3, 5, 7), true, ((mkRat (96849) 250000))⟩⟩,
    ⟨.relation (.six 5 7 0 3 4 6), [5, 40, 249, 241, 187, 250, 214], ⟨areaIndex (0, 3, 6), true, ((mkRat (106003) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [21, 251, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (46939) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [244, 252, 13], ⟨areaIndex (0, 1, 5), false, ((mkRat (105321) 1000000))⟩⟩]⟩, .interval 240 253⟩

def bittt_node_rmmppmmmmpmmEndInput : Box := [((mkRat (462143) 1000000), (mkRat (223131) 250000)), ((mkRat (220563) 500000), (mkRat (223131) 250000)), ((mkRat (104191) 1000000), (mkRat (26291) 125000)), ((mkRat (104191) 1000000), (mkRat (98739) 250000)), ((mkRat (58727) 500000), (mkRat (10391) 50000)), ((mkRat (234713) 1000000), (mkRat (251471) 500000)), ((mkRat (74483) 200000), (mkRat (301727) 500000)), ((mkRat (41721) 100000), (mkRat (656899) 1000000)), ((mkRat (158693) 200000), 1), ((mkRat (137153) 250000), (mkRat (880153) 1000000)), ((mkRat (289831) 500000), (mkRat (880157) 1000000)), ((mkRat (227069) 250000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (122379) 200000))]

def bittt_node_rmmppmmmmpmmEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmmppmmmmpmmEndSignData1 : List SignStep := (bittt_node_rmmppmmmmpmmEnd.signs.drop 0).take 8
def bittt_node_rmmppmmmmpmmEndFacts1 : List SFact := bittt_node_rmmppmmmmpmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmmEndFacts0
theorem bittt_node_rmmppmmmmpmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts0 bittt_node_rmmppmmmmpmmEndSignData1 = some bittt_node_rmmppmmmmpmmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppmmmmpmmEndSignData2 : List SignStep := (bittt_node_rmmppmmmmpmmEnd.signs.drop 8).take 8
def bittt_node_rmmppmmmmpmmEndFacts2 : List SFact := bittt_node_rmmppmmmmpmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmmEndFacts1
theorem bittt_node_rmmppmmmmpmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts1 bittt_node_rmmppmmmmpmmEndSignData2 = some bittt_node_rmmppmmmmpmmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppmmmmpmmEndSignData3 : List SignStep := (bittt_node_rmmppmmmmpmmEnd.signs.drop 16).take 8
def bittt_node_rmmppmmmmpmmEndFacts3 : List SFact := bittt_node_rmmppmmmmpmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmmEndFacts2
theorem bittt_node_rmmppmmmmpmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts2 bittt_node_rmmppmmmmpmmEndSignData3 = some bittt_node_rmmppmmmmpmmEndFacts3 := by
  decide +kernel

def bittt_node_rmmppmmmmpmmEndSignData4 : List SignStep := (bittt_node_rmmppmmmmpmmEnd.signs.drop 24).take 8
def bittt_node_rmmppmmmmpmmEndFacts4 : List SFact := bittt_node_rmmppmmmmpmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmmEndFacts3
theorem bittt_node_rmmppmmmmpmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts3 bittt_node_rmmppmmmmpmmEndSignData4 = some bittt_node_rmmppmmmmpmmEndFacts4 := by
  decide +kernel

def bittt_node_rmmppmmmmpmmEndSignData5 : List SignStep := (bittt_node_rmmppmmmmpmmEnd.signs.drop 32).take 8
def bittt_node_rmmppmmmmpmmEndFacts5 : List SFact := bittt_node_rmmppmmmmpmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmmEndFacts4
theorem bittt_node_rmmppmmmmpmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts4 bittt_node_rmmppmmmmpmmEndSignData5 = some bittt_node_rmmppmmmmpmmEndFacts5 := by
  decide +kernel

def bittt_node_rmmppmmmmpmmEndSignData6 : List SignStep := (bittt_node_rmmppmmmmpmmEnd.signs.drop 40).take 3
def bittt_node_rmmppmmmmpmmEndFacts6 : List SFact := bittt_node_rmmppmmmmpmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmmEndFacts5
theorem bittt_node_rmmppmmmmpmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts5 bittt_node_rmmppmmmmpmmEndSignData6 = some bittt_node_rmmppmmmmpmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts0 bittt_node_rmmppmmmmpmmEnd.signs = some bittt_node_rmmppmmmmpmmEndFacts6 := by
  let chunks := bittt_node_rmmppmmmmpmmEndSignData1 ++ (bittt_node_rmmppmmmmpmmEndSignData2 ++ (bittt_node_rmmppmmmmpmmEndSignData3 ++ (bittt_node_rmmppmmmmpmmEndSignData4 ++ (bittt_node_rmmppmmmmpmmEndSignData5 ++ (bittt_node_rmmppmmmmpmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmppmmmmpmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts0 steps = some bittt_node_rmmppmmmmpmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmppmmmmpmmEndSigns1_checked (replaySigns_compose bittt_node_rmmppmmmmpmmEndSigns2_checked (replaySigns_compose bittt_node_rmmppmmmmpmmEndSigns3_checked (replaySigns_compose bittt_node_rmmppmmmmpmmEndSigns4_checked (replaySigns_compose bittt_node_rmmppmmmmpmmEndSigns5_checked (bittt_node_rmmppmmmmpmmEndSigns6_checked))))))

theorem bittt_node_rmmppmmmmpmmEndSeeds0_checked :
    (listSlice bittt_node_rmmppmmmmpmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndSeeds1_checked :
    (listSlice bittt_node_rmmppmmmmpmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndSeeds2_checked :
    (listSlice bittt_node_rmmppmmmmpmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndSeeds3_checked :
    (listSlice bittt_node_rmmppmmmmpmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndSeeds4_checked :
    (listSlice bittt_node_rmmppmmmmpmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndSeeds5_checked :
    (listSlice bittt_node_rmmppmmmmpmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndSeeds6_checked :
    (listSlice bittt_node_rmmppmmmmpmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndSeeds7_checked :
    (listSlice bittt_node_rmmppmmmmpmmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndSeeds8_checked :
    (listSlice bittt_node_rmmppmmmmpmmEnd.area.seeds (64,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndSeeds_checked : bittt_node_rmmppmmmmpmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmmEndSeeds0_checked, bittt_node_rmmppmmmmpmmEndSeeds1_checked, bittt_node_rmmppmmmmpmmEndSeeds2_checked, bittt_node_rmmppmmmmpmmEndSeeds3_checked, bittt_node_rmmppmmmmpmmEndSeeds4_checked, bittt_node_rmmppmmmmpmmEndSeeds5_checked, bittt_node_rmmppmmmmpmmEndSeeds6_checked, bittt_node_rmmppmmmmpmmEndSeeds7_checked, bittt_node_rmmppmmmmpmmEndSeeds8_checked]

def bittt_node_rmmppmmmmpmmEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (28654052951) 31250000000))⟩,
    ⟨35, true, ((mkRat (1193766469) 6250000000))⟩,
    ⟨36, true, ((mkRat (18142920443) 62500000000))⟩,
    ⟨38, true, ((mkRat (90394292313) 125000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (44638670859) 250000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (51399387219) 125000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (107678117743) 1000000000000))⟩,
    ⟨345, true, ((mkRat (352437239061) 1000000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨589, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (223131) 250000))⟩,
    ⟨17, false, ((mkRat (223131) 250000))⟩,
    ⟨19, false, ((mkRat (4820298993) 6250000000))⟩,
    ⟨34, false, ((mkRat (989144235519) 1000000000000))⟩,
    ⟨35, false, ((mkRat (245352175143) 500000000000))⟩,
    ⟨37, false, ((mkRat (159496217637) 200000000000))⟩,
    ⟨38, false, ((mkRat (469802218279) 500000000000))⟩,
    ⟨39, false, ((mkRat (535853386661) 1000000000000))⟩,
    ⟨46, false, ((mkRat (55998447289) 100000000000))⟩,
    ⟨47, false, ((mkRat (235709891777) 250000000000))⟩,
    ⟨48, false, ((mkRat (196380703821) 250000000000))⟩,
    ⟨49, false, ((mkRat (828290069583) 1000000000000))⟩,
    ⟨78, false, ((mkRat (85248808857) 125000000000))⟩,
    ⟨135, false, ((mkRat (72210543877) 125000000000))⟩,
    ⟨348, false, ((mkRat (347558663247) 500000000000))⟩,
    ⟨358, false, ((mkRat (193737625417) 250000000000))⟩,
    ⟨468, false, ((mkRat (22611261257) 50000000000))⟩,
    ⟨478, false, ((mkRat (43782717601) 125000000000))⟩,
    ⟨578, false, ((mkRat (53031435171) 100000000000))⟩,
    ⟨36, false, ((mkRat (130131) 250000))⟩,
    ⟨16, false, ((mkRat (254619) 500000))⟩,
    ⟨345, false, ((mkRat (352571) 500000))⟩,
    ⟨57, true, ((mkRat (71863) 500000))⟩,
    ⟨59, true, ((mkRat (71863) 500000))⟩,
    ⟨35, true, ((mkRat (200489) 1000000))⟩,
    ⟨346, true, ((mkRat (9601) 62500))⟩,
    ⟨348, true, ((mkRat (71161) 250000))⟩,
    ⟨39, true, ((mkRat (219427) 1000000))⟩,
    ⟨359, true, ((mkRat (140003) 1000000))⟩,
    ⟨147, true, ((mkRat (46587) 500000))⟩,
    ⟨458, true, ((mkRat (49581) 250000))⟩,
    ⟨356, true, ((mkRat (21329) 125000))⟩,
    ⟨156, true, ((mkRat (54037) 500000))⟩,
    ⟨456, true, ((mkRat (14863) 125000))⟩,
    ⟨568, true, ((mkRat (19261) 200000))⟩,
    ⟨139, true, ((mkRat (106447) 1000000))⟩,
    ⟨489, true, ((mkRat (42217) 250000))⟩,
    ⟨356, true, ((mkRat (34941) 200000))⟩,
    ⟨678, true, ((mkRat (19703) 125000))⟩,
    ⟨689, true, ((mkRat (64429) 500000))⟩,
    ⟨169, true, ((mkRat (7007) 62500))⟩,
    ⟨67, true, ((mkRat (2363) 12500))⟩,
    ⟨69, true, ((mkRat (41127) 250000))⟩,
    ⟨179, true, ((mkRat (1113) 6250))⟩,
    ⟨479, true, ((mkRat (82777) 500000))⟩,
    ⟨469, true, ((mkRat (136407) 1000000))⟩,
    ⟨569, true, ((mkRat (10213) 100000))⟩,
    ⟨579, true, ((mkRat (97739) 1000000))⟩,
    ⟨16, true, ((mkRat (147037) 500000))⟩,
    ⟨167, false, ((mkRat (40941) 100000))⟩,
    ⟨16, false, ((mkRat (123657) 250000))⟩,
    ⟨37, true, ((mkRat (405427) 1000000))⟩,
    ⟨46, true, ((mkRat (38113) 125000))⟩,
    ⟨48, true, ((mkRat (96081) 250000))⟩,
    ⟨467, false, ((mkRat (7014) 15625))⟩,
    ⟨89, true, ((mkRat (193183) 500000))⟩,
    ⟨135, true, ((mkRat (375779) 1000000))⟩,
    ⟨137, true, ((mkRat (377527) 1000000))⟩,
    ⟨345, true, ((mkRat (17889) 40000))⟩,
    ⟨347, true, ((mkRat (175777) 500000))⟩,
    ⟨348, true, ((mkRat (88717) 250000))⟩,
    ⟨357, true, ((mkRat (165371) 500000))⟩,
    ⟨368, true, ((mkRat (157429) 500000))⟩,
    ⟨459, true, ((mkRat (357441) 1000000))⟩,
    ⟨578, true, ((mkRat (346929) 1000000))⟩,
    ⟨589, true, ((mkRat (327293) 1000000))⟩,
    ⟨458, true, ((mkRat (121471) 500000))⟩,
    ⟨36, false, ((mkRat (10109) 20000))⟩,
    ⟨167, true, ((mkRat (196703) 1000000))⟩,
    ⟨467, true, ((mkRat (240911) 1000000))⟩,
    ⟨469, true, ((mkRat (160397) 1000000))⟩,
    ⟨579, true, ((mkRat (27249) 250000))⟩,
    ⟨69, true, ((mkRat (88817) 500000))⟩,
    ⟨46, false, ((mkRat (99139) 200000))⟩,
    ⟨569, true, ((mkRat (1602) 15625))⟩,
    ⟨568, true, ((mkRat (49927) 500000))⟩,
    ⟨39, false, ((mkRat (460239) 1000000))⟩,
    ⟨489, true, ((mkRat (183961) 1000000))⟩,
    ⟨35, true, ((mkRat (56623) 250000))⟩,
    ⟨59, true, ((mkRat (163531) 1000000))⟩,
    ⟨157, false, ((mkRat (616953) 1000000))⟩,
    ⟨356, false, ((mkRat (286969) 1000000))⟩,
    ⟨457, false, ((mkRat (673277) 1000000))⟩,
    ⟨458, false, ((mkRat (115123) 200000))⟩,
    ⟨15, true, ((mkRat (96283) 1000000))⟩,
    ⟨345, false, ((mkRat (672353) 1000000))⟩,
    ⟨69, true, ((mkRat (103041) 500000))⟩,
    ⟨359, true, ((mkRat (38171) 250000))⟩,
    ⟨459, false, ((mkRat (569457) 1000000))⟩,
    ⟨146, true, ((mkRat (104023) 1000000))⟩,
    ⟨368, false, ((mkRat (62549) 125000))⟩,
    ⟨149, true, ((mkRat (129133) 1000000))⟩,
    ⟨69, false, ((mkRat (150143) 500000))⟩,
    ⟨359, true, ((mkRat (40363) 250000))⟩,
    ⟨36, true, ((mkRat (353463) 1000000))⟩,
    ⟨678, true, ((mkRat (164523) 1000000))⟩,
    ⟨356, true, ((mkRat (183981) 1000000))⟩,
    ⟨368, false, ((mkRat (237811) 500000))⟩,
    ⟨468, false, ((mkRat (432239) 1000000))⟩,
    ⟨35, false, ((mkRat (210231) 500000))⟩,
    ⟨16, false, ((mkRat (446061) 1000000))⟩,
    ⟨16, true, ((mkRat (297357) 1000000))⟩,
    ⟨345, false, ((mkRat (669653) 1000000))⟩,
    ⟨38, true, ((mkRat (761321) 1000000))⟩,
    ⟨47, true, ((mkRat (146971) 200000))⟩,
    ⟨48, true, ((mkRat (214471) 500000))⟩,
    ⟨46, false, ((mkRat (115453) 250000))⟩,
    ⟨89, true, ((mkRat (21397) 50000))⟩,
    ⟨157, true, ((mkRat (397777) 1000000))⟩,
    ⟨345, true, ((mkRat (456501) 1000000))⟩,
    ⟨348, true, ((mkRat (369961) 1000000))⟩,
    ⟨357, true, ((mkRat (45431) 125000))⟩,
    ⟨18, true, ((mkRat (203723) 500000))⟩,
    ⟨35, true, ((mkRat (31979) 125000))⟩,
    ⟨346, true, ((mkRat (33251) 200000))⟩,
    ⟨39, true, ((mkRat (224533) 1000000))⟩,
    ⟨359, true, ((mkRat (85837) 500000))⟩,
    ⟨147, true, ((mkRat (98011) 1000000))⟩,
    ⟨458, true, ((mkRat (254473) 1000000))⟩,
    ⟨57, true, ((mkRat (100347) 500000))⟩,
    ⟨67, true, ((mkRat (102483) 500000))⟩,
    ⟨456, true, ((mkRat (7689) 50000))⟩,
    ⟨678, true, ((mkRat (199119) 1000000))⟩,
    ⟨139, true, ((mkRat (112927) 1000000))⟩,
    ⟨489, true, ((mkRat (226709) 1000000))⟩,
    ⟨167, true, ((mkRat (13231) 62500))⟩,
    ⟨156, true, ((mkRat (8667) 62500))⟩,
    ⟨356, true, ((mkRat (7657) 40000))⟩,
    ⟨138, true, ((mkRat (427441) 1000000))⟩,
    ⟨467, true, ((mkRat (123273) 500000))⟩,
    ⟨167, true, ((mkRat (54353) 250000))⟩,
    ⟨67, true, ((mkRat (22599) 100000))⟩,
    ⟨689, true, ((mkRat (631) 4000))⟩,
    ⟨179, true, ((mkRat (22461) 125000))⟩,
    ⟨479, true, ((mkRat (89021) 500000))⟩,
    ⟨569, true, ((mkRat (52743) 500000))⟩,
    ⟨16, true, ((mkRat (65591) 200000))⟩,
    ⟨17, true, ((mkRat (771357) 1000000))⟩,
    ⟨167, false, ((mkRat (338579) 1000000))⟩,
    ⟨37, true, ((mkRat (410533) 1000000))⟩,
    ⟨46, true, ((mkRat (16989) 50000))⟩,
    ⟨48, true, ((mkRat (440473) 1000000))⟩,
    ⟨47, true, ((mkRat (203079) 250000))⟩,
    ⟨467, false, ((mkRat (37707) 100000))⟩,
    ⟨49, true, ((mkRat (706259) 1000000))⟩,
    ⟨89, true, ((mkRat (7138) 15625))⟩,
    ⟨137, true, ((mkRat (77123) 200000))⟩,
    ⟨347, true, ((mkRat (182021) 500000))⟩,
    ⟨348, true, ((mkRat (412709) 1000000))⟩,
    ⟨357, true, ((mkRat (37367) 100000))⟩,
    ⟨368, true, ((mkRat (11) 32))⟩,
    ⟨457, true, ((mkRat (246663) 500000))⟩,
    ⟨459, true, ((mkRat (419663) 1000000))⟩,
    ⟨36, false, ((mkRat (471569) 1000000))⟩,
    ⟨167, true, ((mkRat (222067) 1000000))⟩,
    ⟨467, true, ((mkRat (16887) 62500))⟩,
    ⟨469, true, ((mkRat (17121) 100000))⟩,
    ⟨579, true, ((mkRat (111073) 1000000))⟩,
    ⟨46, false, ((mkRat (55747) 125000))⟩,
    ⟨69, true, ((mkRat (41979) 200000))⟩,
    ⟨568, true, ((mkRat (51357) 500000))⟩,
    ⟨489, true, ((mkRat (122127) 500000))⟩,
    ⟨35, true, ((mkRat (66229) 250000))⟩,
    ⟨57, true, ((mkRat (216519) 1000000))⟩,
    ⟨59, true, ((mkRat (95523) 500000))⟩,
    ⟨157, false, ((mkRat (142613) 250000))⟩,
    ⟨356, false, ((mkRat (120113) 500000))⟩,
    ⟨457, false, ((mkRat (78531) 125000))⟩,
    ⟨458, false, ((mkRat (274023) 500000))⟩,
    ⟨345, false, ((mkRat (157129) 250000))⟩,
    ⟨15, true, ((mkRat (24843) 250000))⟩,
    ⟨69, true, ((mkRat (229147) 1000000))⟩,
    ⟨459, false, ((mkRat (533661) 1000000))⟩,
    ⟨146, true, ((mkRat (104339) 1000000))⟩,
    ⟨69, false, ((mkRat (26897) 100000))⟩,
    ⟨359, true, ((mkRat (17313) 100000))⟩,
    ⟨36, true, ((mkRat (397077) 1000000))⟩,
    ⟨368, true, ((mkRat (349009) 1000000))⟩,
    ⟨356, true, ((mkRat (194079) 1000000))⟩,
    ⟨13, true, ((mkRat (51127) 62500))⟩,
    ⟨16, false, ((mkRat (402447) 1000000))⟩,
    ⟨16, true, ((mkRat (82761) 250000))⟩,
    ⟨156, false, ((mkRat (8403) 40000))⟩,
    ⟨38, true, ((mkRat (419543) 500000))⟩,
    ⟨368, false, ((mkRat (56191) 125000))⟩,
    ⟨49, true, ((mkRat (740137) 1000000))⟩,
    ⟨135, true, ((mkRat (425751) 1000000))⟩,
    ⟨357, true, ((mkRat (377203) 1000000))⟩,
    ⟨15, true, ((mkRat (101819) 1000000))⟩,
    ⟨35, true, ((mkRat (36187) 125000))⟩,
    ⟨59, true, ((mkRat (54587) 250000))⟩,
    ⟨67, false, ((mkRat (14997) 50000))⟩,
    ⟨39, true, ((mkRat (255741) 1000000))⟩,
    ⟨15, true, ((mkRat (105833) 1000000))⟩,
    ⟨57, true, ((mkRat (129051) 500000))⟩,
    ⟨346, true, ((mkRat (36293) 200000))⟩,
    ⟨167, true, ((mkRat (240427) 1000000))⟩,
    ⟨156, true, ((mkRat (177191) 1000000))⟩,
    ⟨67, true, ((mkRat (252989) 1000000))⟩,
    ⟨467, true, ((mkRat (298381) 1000000))⟩,
    ⟨356, true, ((mkRat (1677) 8000))⟩,
    ⟨456, true, ((mkRat (197869) 1000000))⟩,
    ⟨346, true, ((mkRat (191711) 1000000))⟩,
    ⟨357, true, ((mkRat (96849) 250000))⟩,
    ⟨36, true, ((mkRat (106003) 250000))⟩,
    ⟨16, false, ((mkRat (46939) 125000))⟩,
    ⟨15, false, ((mkRat (105321) 1000000))⟩]
theorem bittt_node_rmmppmmmmpmmEndRecords_eq : bittt_node_rmmppmmmmpmmEndRecords = bittt_node_rmmppmmmmpmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmmmmpmmEndArea0_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea1_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea2_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea3_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea4_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea5_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea6_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea7_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea8_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea9_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea10_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea11_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea12_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea13_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea14_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea15_checked :
    bittt_node_rmmppmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 bittt_node_rmmppmmmmpmmEndRecords (180,8) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmmEndArea_checked :
    bittt_node_rmmppmmmmpmmEnd.area.check .bittt bittt_node_rmmppmmmmpmmEndInput bittt_node_rmmppmmmmpmmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmmmmpmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 8)] bittt_node_rmmppmmmmpmmEndRecords_eq (by decide +kernel) bittt_node_rmmppmmmmpmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmmEndArea0_checked, bittt_node_rmmppmmmmpmmEndArea1_checked, bittt_node_rmmppmmmmpmmEndArea2_checked, bittt_node_rmmppmmmmpmmEndArea3_checked, bittt_node_rmmppmmmmpmmEndArea4_checked, bittt_node_rmmppmmmmpmmEndArea5_checked, bittt_node_rmmppmmmmpmmEndArea6_checked, bittt_node_rmmppmmmmpmmEndArea7_checked, bittt_node_rmmppmmmmpmmEndArea8_checked, bittt_node_rmmppmmmmpmmEndArea9_checked, bittt_node_rmmppmmmmpmmEndArea10_checked, bittt_node_rmmppmmmmpmmEndArea11_checked, bittt_node_rmmppmmmmpmmEndArea12_checked, bittt_node_rmmppmmmmpmmEndArea13_checked, bittt_node_rmmppmmmmpmmEndArea14_checked, bittt_node_rmmppmmmmpmmEndArea15_checked]

theorem bittt_node_rmmppmmmmpmmEnd_checked : bittt_node_rmmppmmmmpmmEnd.check .bittt bittt_node_rmmppmmmmpmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmppmmmmpmmEndSigns_checked bittt_node_rmmppmmmmpmmEndArea_checked
  rw [← bittt_node_rmmppmmmmpmmEndRecords_eq]
  decide +kernel

def bittt_node_rmmppmmmmpmm : Branch :=
  .area bittt_node_rmmppmmmmpmmEnd

theorem bittt_node_rmmppmmmmpmm_checked : bittt_node_rmmppmmmmpmm.check .bittt [((mkRat (462143) 1000000), (mkRat (223131) 250000)), ((mkRat (220563) 500000), (mkRat (223131) 250000)), ((mkRat (104191) 1000000), (mkRat (26291) 125000)), ((mkRat (104191) 1000000), (mkRat (98739) 250000)), ((mkRat (58727) 500000), (mkRat (10391) 50000)), ((mkRat (234713) 1000000), (mkRat (251471) 500000)), ((mkRat (74483) 200000), (mkRat (301727) 500000)), ((mkRat (41721) 100000), (mkRat (656899) 1000000)), ((mkRat (158693) 200000), 1), ((mkRat (137153) 250000), (mkRat (880153) 1000000)), ((mkRat (289831) 500000), (mkRat (880157) 1000000)), ((mkRat (227069) 250000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (122379) 200000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  change bittt_node_rmmppmmmmpmmEnd.check .bittt bittt_node_rmmppmmmmpmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rmmppmmmmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
