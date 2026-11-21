module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppmmmmpmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppmmmmpmpStage0 : Stage :=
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
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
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
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (352437239061) 1000000000000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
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
    (.cost (4, 5, 7) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989144235519) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (245352175143) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (159496217637) 200000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (469802218279) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (535853386661) 1000000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (55998447289) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (235709891777) 250000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (828290069583) 1000000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (85248808857) 125000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (6663366863) 7812500000))),
    (.cap (3, 4, 8) false .box, ((mkRat (347558663247) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (193737625417) 250000000000))),
    (.cap (3, 6, 8) false .box, ((mkRat (32792697203) 62500000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (341980725711) 500000000000))),
    (.cap (4, 5, 9) true .box, ((mkRat (72052043501) 125000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (53031435171) 100000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [41, 4, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (352571) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [44, 28, 14], ⟨areaIndex (0, 3, 6), false, ((mkRat (113521) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [52, 28, 37], ⟨areaIndex (3, 5, 6), false, ((mkRat (402951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 5, 7, 46], ⟨areaIndex (0, 3, 5), true, ((mkRat (200489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 12, 6, 7, 42], ⟨areaIndex (0, 4, 8), true, ((mkRat (155417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [9, 11, 7, 13, 46], ⟨areaIndex (0, 5, 7), true, ((mkRat (130701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 15, 46], ⟨areaIndex (0, 5, 9), true, ((mkRat (130701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 6, 32, 3, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (71161) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 6, 32, 3, 51], ⟨areaIndex (0, 3, 9), true, ((mkRat (219427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [26, 19, 28, 18, 50], ⟨areaIndex (3, 5, 6), true, ((mkRat (53047) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [32, 66, 26, 29, 53], ⟨areaIndex (3, 5, 9), true, ((mkRat (17727) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [21, 12, 26, 7, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (49581) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [22, 13, 27, 8, 58], ⟨areaIndex (4, 6, 7), true, ((mkRat (152377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 37, 28, 36, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (8049) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [26, 14, 28, 12, 44], ⟨areaIndex (5, 6, 8), true, ((mkRat (19261) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 17, 32, 10, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (42217) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [36, 6, 27, 12, 25, 14, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (34941) 200000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [36, 61, 69, 12, 33, 14, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (25303) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 23, 36, 3, 62, 22, 57], ⟨areaIndex (0, 6, 7), true, ((mkRat (174967) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 32, 16, 64, 10, 30, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (82777) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 5 7 9), [62, 32, 16, 26, 63, 30, 44], ⟨areaIndex (5, 7, 9), true, ((mkRat (94563) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [8, 77, 34, 62, 10, 36, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (15071) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [60, 40, 26, 16, 12, 31, 44], ⟨areaIndex (5, 7, 9), true, ((mkRat (97739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 60, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (86957) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 65, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (405427) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [74, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (71803) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [68, 7, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (96081) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 78, 39], ⟨areaIndex (0, 8, 9), true, ((mkRat (33671) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 76], ⟨areaIndex (3, 4, 7), true, ((mkRat (175777) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 72], ⟨areaIndex (3, 4, 8), true, ((mkRat (88717) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [52, 73, 71], ⟨areaIndex (3, 6, 8), false, ((mkRat (503941) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [31, 67, 79], ⟨areaIndex (3, 5, 7), true, ((mkRat (66511) 200000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [36, 71, 70], ⟨areaIndex (5, 7, 8), true, ((mkRat (318089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [41, 22, 82, 5, 9, 85], ⟨areaIndex (4, 6, 7), true, ((mkRat (167329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 6, true⟩, [43, 31, 16, 65, 11, 73, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (1602) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [44, 32, 84, 65, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (101979) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [46, 74, 11, 7, 10, 78], ⟨areaIndex (0, 5, 9), true, ((mkRat (70143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [46, 74, 11, 7, 58, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (363629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [46, 74, 11, 7, 16, 76, 38], ⟨areaIndex (5, 7, 9), true, ((mkRat (105049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [87, 39, 32, 29, 73, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (32063) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [54, 36, 90, 74, 10, 93, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (186287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [55, 91, 34, 74, 3, 60, 65], ⟨areaIndex (0, 3, 6), true, ((mkRat (20703) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [55, 91, 34, 74, 35, 89, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (32329) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [56, 99, 71, 36, 88, 26], ⟨areaIndex (3, 5, 6), true, ((mkRat (182097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [56, 99, 71, 36, 52, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (48143) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [48, 34, 97], ⟨areaIndex (0, 4, 6), false, ((mkRat (137251) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [75, 14, 99], ⟨areaIndex (0, 7, 8), true, ((mkRat (397283) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 97, 39], ⟨areaIndex (0, 8, 9), true, ((mkRat (372287) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [22, 100, 74], ⟨areaIndex (3, 4, 5), true, ((mkRat (376309) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 96, 95], ⟨areaIndex (3, 5, 7), true, ((mkRat (89591) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [74, 90, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (361541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 98, 7, 102], ⟨areaIndex (0, 3, 5), true, ((mkRat (105719) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [9, 11, 7, 75, 102], ⟨areaIndex (0, 5, 7), true, ((mkRat (92) 625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 97, 102], ⟨areaIndex (0, 5, 9), true, ((mkRat (74559) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [32, 100, 26, 29, 101], ⟨areaIndex (3, 5, 9), true, ((mkRat (169239) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [105, 12, 26, 7, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (6339) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [106, 71, 26, 36, 56], ⟨areaIndex (3, 5, 6), true, ((mkRat (5837) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 71, 28, 36, 94], ⟨areaIndex (6, 7, 8), true, ((mkRat (145247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 104, 32, 10, 92], ⟨areaIndex (4, 8, 9), true, ((mkRat (2431) 12500))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [22, 103, 27, 83, 85, 14, 44], ⟨areaIndex (4, 6, 7), true, ((mkRat (47059) 250000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [36, 83, 116, 12, 107, 14, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (127379) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 85, 36, 3, 109, 22, 80], ⟨areaIndex (0, 6, 7), true, ((mkRat (94629) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [14, 24, 104, 22, 97, 86, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (110579) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 32, 16, 86, 10, 30, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (34501) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 108, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (684707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [117, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (313379) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [112, 7, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (24303) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [118, 14, 114], ⟨areaIndex (0, 7, 8), true, ((mkRat (85501) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 97, 119], ⟨areaIndex (0, 8, 9), true, ((mkRat (194933) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [22, 113, 117], ⟨areaIndex (3, 4, 5), true, ((mkRat (407163) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 120], ⟨areaIndex (3, 4, 7), true, ((mkRat (71701) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 115], ⟨areaIndex (3, 4, 8), true, ((mkRat (1189) 3125))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [31, 111, 95], ⟨areaIndex (3, 5, 7), true, ((mkRat (45911) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 119], ⟨areaIndex (3, 6, 8), true, ((mkRat (296579) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [117, 116, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (81723) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 126, 7, 108, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (244491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [41, 22, 122, 98, 10, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (47357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [44, 130, 14, 98, 44], ⟨areaIndex (0, 3, 6), false, ((mkRat (275013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [44, 130, 14, 98, 12, 26], ⟨areaIndex (5, 6, 8), true, ((mkRat (19609) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [44, 32, 125, 65, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (456739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [44, 32, 125, 65, 123, 128], ⟨areaIndex (4, 8, 9), true, ((mkRat (98179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [102, 117, 11, 7, 134, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (173963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [102, 117, 11, 7, 16, 120, 38], ⟨areaIndex (5, 7, 9), true, ((mkRat (106467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [101, 119, 32, 29, 113, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (34029) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [54, 36, 116, 117, 3, 108, 81], ⟨areaIndex (0, 3, 6), true, ((mkRat (343493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [54, 36, 116, 117, 10, 110, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (190163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [56, 114, 135, 36, 129, 26], ⟨areaIndex (3, 5, 6), true, ((mkRat (189609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [56, 114, 135, 36, 52, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (239291) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [130, 141, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (45817) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [48, 133, 142], ⟨areaIndex (0, 4, 6), false, ((mkRat (271707) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 142, 119], ⟨areaIndex (0, 8, 9), true, ((mkRat (196871) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [22, 143, 117], ⟨areaIndex (3, 4, 5), true, ((mkRat (102497) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 32, 137], ⟨areaIndex (3, 4, 8), true, ((mkRat (191179) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 140, 139], ⟨areaIndex (3, 5, 7), true, ((mkRat (92403) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 141, 7, 146], ⟨areaIndex (0, 3, 5), true, ((mkRat (215709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 142, 146], ⟨areaIndex (0, 5, 9), true, ((mkRat (30263) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 145, 32, 3, 51], ⟨areaIndex (0, 3, 9), true, ((mkRat (110377) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [32, 143, 26, 29, 144], ⟨areaIndex (3, 5, 9), true, ((mkRat (85853) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [148, 12, 26, 7, 132], ⟨areaIndex (4, 5, 8), true, ((mkRat (13123) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [150, 11, 151, 36, 138], ⟨areaIndex (0, 5, 7), true, ((mkRat (31291) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [150, 135, 26, 36, 56], ⟨areaIndex (3, 5, 6), true, ((mkRat (190039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 135, 130, 36, 138], ⟨areaIndex (6, 7, 8), true, ((mkRat (19737) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 147, 32, 10, 136], ⟨areaIndex (4, 8, 9), true, ((mkRat (221483) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [22, 124, 27, 123, 127, 14, 44], ⟨areaIndex (4, 6, 7), true, ((mkRat (193259) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [36, 123, 160, 12, 131, 14, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (1351) 10000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 127, 36, 3, 156, 22, 121], ⟨areaIndex (0, 6, 7), true, ((mkRat (38897) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [14, 24, 147, 22, 142, 149, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (14909) 125000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 32, 16, 149, 10, 30, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (87613) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 151, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (170109) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 153, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (203377) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [161, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (3211) 10000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [155, 7, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (6187) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [160, 167, 162], ⟨areaIndex (0, 4, 7), true, ((mkRat (177211) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 142, 163], ⟨areaIndex (0, 8, 9), true, ((mkRat (80487) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [22, 157, 161], ⟨areaIndex (3, 4, 5), true, ((mkRat (418139) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 164], ⟨areaIndex (3, 4, 7), true, ((mkRat (180613) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 159], ⟨areaIndex (3, 4, 8), true, ((mkRat (407483) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [31, 154, 139], ⟨areaIndex (3, 5, 7), true, ((mkRat (371173) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 163], ⟨areaIndex (3, 6, 8), true, ((mkRat (38159) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [161, 160, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (421359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 171, 7, 151, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (239003) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [41, 22, 167, 141, 10, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (1193) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [44, 175, 14, 141, 44], ⟨areaIndex (0, 3, 6), false, ((mkRat (541333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [44, 175, 14, 141, 12, 26], ⟨areaIndex (5, 6, 8), true, ((mkRat (19781) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [44, 32, 170, 153, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (44417) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [146, 161, 11, 7, 179, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (34013) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [146, 161, 11, 7, 16, 164, 38], ⟨areaIndex (5, 7, 9), true, ((mkRat (1673) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [144, 163, 32, 29, 157, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (17179) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [54, 36, 160, 161, 3, 151, 166], ⟨areaIndex (0, 3, 6), true, ((mkRat (43599) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [54, 36, 160, 161, 10, 152, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (47799) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [56, 158, 180, 36, 174, 26], ⟨areaIndex (3, 5, 6), true, ((mkRat (190929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [56, 158, 180, 36, 52, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (19087) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [175, 185, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (93383) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [48, 178, 186], ⟨areaIndex (0, 4, 6), false, ((mkRat (108331) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 186, 163], ⟨areaIndex (0, 8, 9), true, ((mkRat (100867) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [22, 187, 161], ⟨areaIndex (3, 4, 5), true, ((mkRat (419029) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 184, 183], ⟨areaIndex (3, 5, 7), true, ((mkRat (185931) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 185, 7, 190], ⟨areaIndex (0, 3, 5), true, ((mkRat (217319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 186, 190], ⟨areaIndex (0, 5, 9), true, ((mkRat (9499) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 189, 32, 3, 51], ⟨areaIndex (0, 3, 9), true, ((mkRat (111313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [192, 12, 26, 7, 177], ⟨areaIndex (4, 5, 8), true, ((mkRat (54137) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [193, 11, 194, 36, 182], ⟨areaIndex (0, 5, 7), true, ((mkRat (20137) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [193, 180, 26, 36, 56], ⟨areaIndex (3, 5, 6), true, ((mkRat (95529) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [22, 162, 27, 167, 179], ⟨areaIndex (4, 6, 7), true, ((mkRat (39781) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 180, 175, 36, 182], ⟨areaIndex (6, 7, 8), true, ((mkRat (82299) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 191, 32, 10, 181], ⟨areaIndex (4, 8, 9), true, ((mkRat (229787) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [36, 168, 200, 12, 176, 14, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (138579) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 172, 36, 3, 198, 22, 165], ⟨areaIndex (0, 6, 7), true, ((mkRat (24589) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [14, 24, 191, 22, 186, 173, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (62721) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [169, 32, 16, 173, 10, 30, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (89591) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 194, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (339413) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 196, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (204313) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [203, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (324579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [197, 7, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (100637) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [200, 209, 204], ⟨areaIndex (0, 4, 7), true, ((mkRat (180049) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 186, 205], ⟨areaIndex (0, 8, 9), true, ((mkRat (204819) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 206], ⟨areaIndex (3, 4, 7), true, ((mkRat (182591) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 202], ⟨areaIndex (3, 4, 8), true, ((mkRat (415787) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 205], ⟨areaIndex (3, 6, 8), true, ((mkRat (155721) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [203, 200, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (107621) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [41, 22, 209, 185, 10, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (95767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [44, 215, 14, 185, 44], ⟨areaIndex (0, 3, 6), false, ((mkRat (535163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [44, 215, 14, 185, 12, 26], ⟨areaIndex (5, 6, 8), true, ((mkRat (24879) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [44, 32, 212, 196, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (436967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [190, 203, 11, 7, 218, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (13417) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [190, 203, 11, 7, 16, 206, 38], ⟨areaIndex (5, 7, 9), true, ((mkRat (107797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [188, 205, 32, 29, 199, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (34499) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [54, 36, 200, 203, 3, 194, 208], ⟨areaIndex (0, 3, 6), true, ((mkRat (43901) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [54, 36, 200, 203, 10, 195, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (2998) 15625))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [56, 201, 219, 36, 52, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (19047) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [215, 224, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (15113) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [48, 217, 225], ⟨areaIndex (0, 4, 6), false, ((mkRat (135163) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 225, 205], ⟨areaIndex (0, 8, 9), true, ((mkRat (205157) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 223, 222], ⟨areaIndex (3, 5, 7), true, ((mkRat (93323) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 224, 7, 228], ⟨areaIndex (0, 3, 5), true, ((mkRat (109069) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 225, 228], ⟨areaIndex (0, 5, 9), true, ((mkRat (76191) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 227, 32, 3, 51], ⟨areaIndex (0, 3, 9), true, ((mkRat (8951) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [230, 11, 231, 36, 221], ⟨areaIndex (0, 5, 7), true, ((mkRat (163979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [22, 204, 27, 209, 218], ⟨areaIndex (4, 6, 7), true, ((mkRat (203399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 219, 215, 36, 221], ⟨areaIndex (6, 7, 8), true, ((mkRat (1353) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 229, 32, 10, 220], ⟨areaIndex (4, 8, 9), true, ((mkRat (235031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [32, 225, 29, 229, 220], ⟨areaIndex (6, 8, 9), true, ((mkRat (128163) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [36, 227, 27, 12, 230, 14, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (95997) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [36, 210, 235, 12, 216, 14, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (141333) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 213, 36, 3, 234, 22, 207], ⟨areaIndex (0, 6, 7), true, ((mkRat (49529) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [211, 32, 16, 214, 10, 30, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (181127) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [41, 231, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (678007) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 233, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (16391) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [240, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (327333) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [235, 245, 241], ⟨areaIndex (0, 4, 7), true, ((mkRat (45553) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 225, 238], ⟨areaIndex (0, 8, 9), true, ((mkRat (82607) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 242], ⟨areaIndex (3, 4, 7), true, ((mkRat (367127) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 237], ⟨areaIndex (3, 4, 8), true, ((mkRat (421031) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 238], ⟨areaIndex (3, 6, 8), true, ((mkRat (314163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [41, 22, 245, 224, 10, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (48013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [44, 250, 14, 224, 44], ⟨areaIndex (0, 3, 6), false, ((mkRat (266221) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [44, 250, 14, 224, 244, 49], ⟨areaIndex (0, 6, 7), false, ((mkRat (172951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [44, 250, 14, 224, 12, 26], ⟨areaIndex (5, 6, 8), true, ((mkRat (19957) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [44, 32, 247, 233, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (43357) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [228, 240, 11, 7, 252, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (33327) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [228, 240, 11, 7, 16, 242, 38], ⟨areaIndex (5, 7, 9), true, ((mkRat (108159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [226, 238, 32, 29, 239, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (2163) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [54, 36, 235, 240, 3, 231, 244], ⟨areaIndex (0, 3, 6), true, ((mkRat (176377) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [54, 36, 235, 240, 10, 232, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (96189) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [56, 236, 254, 36, 52, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (237867) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [250, 259, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (759917) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [48, 251, 260], ⟨areaIndex (0, 4, 6), false, ((mkRat (539887) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 260, 238], ⟨areaIndex (0, 8, 9), true, ((mkRat (413541) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 258, 257], ⟨areaIndex (3, 5, 7), true, ((mkRat (374199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 259, 7, 263], ⟨areaIndex (0, 3, 5), true, ((mkRat (218713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 262, 32, 3, 51], ⟨areaIndex (0, 3, 9), true, ((mkRat (44869) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [265, 11, 266, 36, 256], ⟨areaIndex (0, 5, 7), true, ((mkRat (165453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [22, 241, 27, 245, 252], ⟨areaIndex (4, 6, 7), true, ((mkRat (206127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [269, 11, 245, 36, 253], ⟨areaIndex (4, 5, 6), true, ((mkRat (143427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 254, 250, 36, 256], ⟨areaIndex (6, 7, 8), true, ((mkRat (42801) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 264, 32, 10, 255], ⟨areaIndex (4, 8, 9), true, ((mkRat (47513) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [32, 260, 29, 264, 255], ⟨areaIndex (6, 8, 9), true, ((mkRat (8123) 62500))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [36, 262, 27, 12, 265, 14, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (1927) 10000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 248, 36, 3, 268, 22, 243], ⟨areaIndex (0, 6, 7), true, ((mkRat (24853) 125000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [246, 32, 16, 249, 10, 30, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (182503) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 267, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (82069) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [270, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (329427) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [269, 47, 275], ⟨areaIndex (0, 4, 6), false, ((mkRat (537889) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [269, 278, 275], ⟨areaIndex (0, 4, 7), true, ((mkRat (367189) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 260, 273], ⟨areaIndex (0, 8, 9), true, ((mkRat (207673) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 276], ⟨areaIndex (3, 4, 7), true, ((mkRat (368503) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 272], ⟨areaIndex (3, 4, 8), true, ((mkRat (84713) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 273], ⟨areaIndex (3, 6, 8), true, ((mkRat (4937) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [44, 284, 14, 259, 44], ⟨areaIndex (0, 3, 6), false, ((mkRat (530637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [44, 284, 14, 259, 277, 49], ⟨areaIndex (0, 6, 7), false, ((mkRat (43067) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [44, 284, 14, 259, 12, 26], ⟨areaIndex (5, 6, 8), true, ((mkRat (24991) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [44, 32, 281, 267, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (431259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [279, 270, 11, 7, 3, 259], ⟨areaIndex (0, 3, 5), true, ((mkRat (8781) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [279, 270, 11, 7, 10, 260], ⟨areaIndex (0, 5, 9), true, ((mkRat (153253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [279, 270, 11, 7, 285, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (165533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [279, 270, 11, 7, 16, 276, 38], ⟨areaIndex (5, 7, 9), true, ((mkRat (54237) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [261, 273, 32, 29, 274, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (86669) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [54, 36, 269, 270, 3, 289, 277], ⟨areaIndex (0, 3, 6), true, ((mkRat (354367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [54, 36, 269, 270, 10, 290, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (96439) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [56, 271, 287, 36, 52, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (475441) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [41, 289, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (33831) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [284, 294, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (152667) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 295, 273], ⟨areaIndex (0, 8, 9), true, ((mkRat (207923) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 293, 292], ⟨areaIndex (3, 5, 7), true, ((mkRat (93703) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 294, 7, 279], ⟨areaIndex (0, 3, 5), true, ((mkRat (54951) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 298, 32, 3, 51], ⟨areaIndex (0, 3, 9), true, ((mkRat (224803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [300, 11, 301, 36, 291], ⟨areaIndex (0, 5, 7), true, ((mkRat (83517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [22, 275, 27, 278, 285], ⟨areaIndex (4, 6, 7), true, ((mkRat (208053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [304, 11, 278, 36, 286], ⟨areaIndex (4, 5, 6), true, ((mkRat (145081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 287, 284, 36, 291], ⟨areaIndex (6, 7, 8), true, ((mkRat (173001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 299, 32, 10, 288], ⟨areaIndex (4, 8, 9), true, ((mkRat (47867) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [32, 295, 29, 299, 288], ⟨areaIndex (6, 8, 9), true, ((mkRat (131269) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [36, 298, 27, 12, 300, 14, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (773) 4000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 282, 36, 3, 303, 22, 297], ⟨areaIndex (0, 6, 7), true, ((mkRat (99819) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [280, 32, 16, 283, 10, 30, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (183301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 302, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (410803) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [305, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (331081) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [47, 7, 303], ⟨areaIndex (4, 5, 7), false, ((mkRat (341403) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [304, 47, 310], ⟨areaIndex (0, 4, 6), false, ((mkRat (535149) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [304, 313, 310], ⟨areaIndex (0, 4, 7), true, ((mkRat (184693) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 295, 308], ⟨areaIndex (0, 8, 9), true, ((mkRat (417147) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 311], ⟨areaIndex (3, 4, 7), true, ((mkRat (369301) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 307], ⟨areaIndex (3, 4, 8), true, ((mkRat (85067) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 308], ⟨areaIndex (3, 6, 8), true, ((mkRat (317269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [44, 320, 14, 294, 44], ⟨areaIndex (0, 3, 6), false, ((mkRat (66167) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [44, 320, 14, 294, 312, 49], ⟨areaIndex (0, 6, 7), false, ((mkRat (171773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [44, 320, 14, 294, 12, 26], ⟨areaIndex (5, 6, 8), true, ((mkRat (100093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [44, 32, 317, 302, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (214729) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [315, 305, 11, 7, 3, 294], ⟨areaIndex (0, 3, 5), true, ((mkRat (22093) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [315, 305, 11, 7, 10, 295], ⟨areaIndex (0, 5, 9), true, ((mkRat (38531) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [315, 305, 11, 7, 321, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (65839) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [315, 305, 11, 7, 16, 311, 38], ⟨areaIndex (5, 7, 9), true, ((mkRat (27173) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [296, 308, 32, 29, 309, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (173553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [314, 36, 304, 305, 3, 325, 312], ⟨areaIndex (0, 3, 6), true, ((mkRat (35607) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [314, 36, 304, 305, 10, 326, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (96741) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [56, 306, 323, 36, 52, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (47523) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [41, 325, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (135043) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [320, 330, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (766339) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 331, 308], ⟨areaIndex (0, 8, 9), true, ((mkRat (417751) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 329, 328], ⟨areaIndex (3, 5, 7), true, ((mkRat (75049) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 330, 7, 315], ⟨areaIndex (0, 3, 5), true, ((mkRat (110613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 334, 32, 3, 51], ⟨areaIndex (0, 3, 9), true, ((mkRat (45041) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [336, 11, 337, 36, 327], ⟨areaIndex (0, 5, 7), true, ((mkRat (168507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [22, 310, 27, 313, 321], ⟨areaIndex (4, 6, 7), true, ((mkRat (209579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [340, 11, 313, 36, 322], ⟨areaIndex (4, 5, 6), true, ((mkRat (146359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 323, 320, 36, 327], ⟨areaIndex (6, 7, 8), true, ((mkRat (174461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 335, 32, 10, 324], ⟨areaIndex (4, 8, 9), true, ((mkRat (240751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [32, 331, 29, 335, 324], ⟨areaIndex (6, 8, 9), true, ((mkRat (132363) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [36, 334, 27, 12, 336, 14, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (96859) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 318, 36, 3, 339, 22, 333], ⟨areaIndex (0, 6, 7), true, ((mkRat (100183) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [316, 32, 16, 319, 10, 30, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (183911) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 338, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (82241) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [341, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (332359) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [47, 7, 339], ⟨areaIndex (4, 5, 7), false, ((mkRat (681333) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [340, 47, 346], ⟨areaIndex (0, 4, 6), false, ((mkRat (106579) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [340, 349, 346], ⟨areaIndex (0, 4, 7), true, ((mkRat (23197) 31250))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 331, 344], ⟨areaIndex (0, 8, 9), true, ((mkRat (83769) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 347], ⟨areaIndex (3, 4, 7), true, ((mkRat (369911) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 343], ⟨areaIndex (3, 4, 8), true, ((mkRat (426751) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 344], ⟨areaIndex (3, 6, 8), true, ((mkRat (318363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [44, 356, 14, 330, 44], ⟨areaIndex (0, 3, 6), false, ((mkRat (264121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [44, 356, 14, 330, 348, 49], ⟨areaIndex (0, 6, 7), false, ((mkRat (42839) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [44, 356, 14, 330, 12, 26], ⟨areaIndex (5, 6, 8), true, ((mkRat (100201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [44, 32, 353, 338, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (5347) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [351, 341, 11, 7, 3, 330], ⟨areaIndex (0, 3, 5), true, ((mkRat (222161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [351, 341, 11, 7, 10, 331], ⟨areaIndex (0, 5, 9), true, ((mkRat (154881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [351, 341, 11, 7, 357, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (81909) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [351, 341, 11, 7, 16, 347, 38], ⟨areaIndex (5, 7, 9), true, ((mkRat (21773) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [332, 344, 32, 29, 345, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (173721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [350, 36, 340, 341, 3, 361, 348], ⟨areaIndex (0, 3, 6), true, ((mkRat (357603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [350, 36, 340, 341, 10, 362, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (194069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [56, 342, 359, 36, 52, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (237527) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [41, 361, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (10531) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [356, 366, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (384483) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 367, 344], ⟨areaIndex (0, 8, 9), true, ((mkRat (52429) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 365, 364], ⟨areaIndex (3, 5, 7), true, ((mkRat (187793) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 366, 7, 351], ⟨areaIndex (0, 3, 5), true, ((mkRat (222429) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 370, 32, 3, 51], ⟨areaIndex (0, 3, 9), true, ((mkRat (56389) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [372, 11, 373, 36, 363], ⟨areaIndex (0, 5, 7), true, ((mkRat (169747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [22, 346, 27, 349, 357], ⟨areaIndex (4, 6, 7), true, ((mkRat (3294) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [376, 11, 349, 36, 358], ⟨areaIndex (4, 5, 6), true, ((mkRat (73699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [32, 367, 29, 371, 360], ⟨areaIndex (6, 8, 9), true, ((mkRat (66691) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [36, 370, 27, 12, 372, 14, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (194123) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 354, 36, 3, 375, 22, 369], ⟨areaIndex (0, 6, 7), true, ((mkRat (200987) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [352, 32, 16, 355, 10, 30, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (184401) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 374, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (102889) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [377, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (166699) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [47, 7, 375], ⟨areaIndex (4, 5, 7), false, ((mkRat (680093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [376, 47, 380], ⟨areaIndex (0, 4, 6), false, ((mkRat (531037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 367, 378], ⟨areaIndex (0, 8, 9), true, ((mkRat (420451) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 381], ⟨areaIndex (3, 4, 7), true, ((mkRat (370401) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 378], ⟨areaIndex (3, 6, 8), true, ((mkRat (159691) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [44, 388, 14, 366, 44], ⟨areaIndex (0, 3, 6), false, ((mkRat (527223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [44, 388, 14, 366, 382, 49], ⟨areaIndex (0, 6, 7), false, ((mkRat (170969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [44, 32, 386, 374, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (213077) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [385, 377, 11, 7, 3, 366], ⟨areaIndex (0, 3, 5), true, ((mkRat (223207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [385, 377, 11, 7, 10, 367], ⟨areaIndex (0, 5, 9), true, ((mkRat (77763) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [385, 377, 11, 7, 389, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (5098) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [385, 377, 11, 7, 16, 381, 38], ⟨areaIndex (5, 7, 9), true, ((mkRat (54503) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [368, 378, 32, 29, 379, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (34773) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [384, 36, 376, 377, 3, 392, 382], ⟨areaIndex (0, 3, 6), true, ((mkRat (89723) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [384, 36, 376, 377, 10, 393, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (97283) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [41, 392, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (336469) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [388, 397, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (385637) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 398, 378], ⟨areaIndex (0, 8, 9), true, ((mkRat (105237) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 396, 395], ⟨areaIndex (3, 5, 7), true, ((mkRat (375871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 397, 7, 385], ⟨areaIndex (0, 3, 5), true, ((mkRat (223433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 400, 32, 3, 51], ⟨areaIndex (0, 3, 9), true, ((mkRat (45173) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [402, 11, 403, 36, 394], ⟨areaIndex (0, 5, 7), true, ((mkRat (21353) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [22, 380, 27, 383, 389], ⟨areaIndex (4, 6, 7), true, ((mkRat (211883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [406, 11, 383, 36, 390], ⟨areaIndex (4, 5, 6), true, ((mkRat (29661) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 401, 32, 10, 391], ⟨areaIndex (4, 8, 9), true, ((mkRat (60829) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [32, 398, 29, 401, 391], ⟨areaIndex (6, 8, 9), true, ((mkRat (33581) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 387, 36, 3, 405, 22, 399], ⟨areaIndex (0, 6, 7), true, ((mkRat (50379) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [407, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (66861) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [406, 47, 410], ⟨areaIndex (0, 4, 6), false, ((mkRat (529441) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [406, 411, 410], ⟨areaIndex (0, 4, 7), true, ((mkRat (93463) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 398, 409], ⟨areaIndex (0, 8, 9), true, ((mkRat (42189) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 408], ⟨areaIndex (3, 4, 8), true, ((mkRat (107329) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 409], ⟨areaIndex (3, 6, 8), true, ((mkRat (80081) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [407, 406, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (113297) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [44, 416, 14, 397, 44], ⟨areaIndex (0, 3, 6), false, ((mkRat (526281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [44, 32, 414, 404, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (84943) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [412, 407, 11, 7, 3, 397], ⟨areaIndex (0, 3, 5), true, ((mkRat (112053) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 413 (0, 4, 7) false, [((mkRat (-93463) 125000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 415 (3, 4, 8) false, [((mkRat (-357329) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 20 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 27 (3, 6, 7) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 11 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 36 (5, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 7 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 420 (0, 3, 5) true, [((mkRat (-112053) 500000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 418 (0, 3, 6) true, [((mkRat (526281) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 419 (0, 3, 9) true, [((mkRat (84943) 200000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.endpoint 411 (0, 4, 6) false, [((mkRat (-66861) 200000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 26 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 416 (3, 6, 8) false, [((mkRat (-80081) 250000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 417 (4, 5, 7) true, [((mkRat (-113297) 250000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 30 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 24 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩],
    [⟨0, 1, true, ((mkRat (221083) 500000))⟩,
    ⟨1, 8, true, ((mkRat (12576) 15625))⟩,
    ⟨2, 10, true, ((mkRat (7293) 12500))⟩,
    ⟨3, 0, false, ((mkRat (446233) 500000))⟩,
    ⟨4, 9, true, ((mkRat (34297) 62500))⟩,
    ⟨5, 0, true, ((mkRat (231169) 500000))⟩,
    ⟨6, 5, true, ((mkRat (58829) 250000))⟩,
    ⟨7, 7, true, ((mkRat (417837) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (117517) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (4727) 20000))⟩,
    ⟨10, 7, false, ((mkRat (130641) 200000))⟩,
    ⟨11, 13, false, ((mkRat (9476) 15625))⟩,
    ⟨12, 6, true, ((mkRat (377839) 1000000))⟩,
    ⟨13, 2, false, ((mkRat (42001) 200000))⟩,
    ⟨13, 4, false, ((mkRat (207601) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (181711) 200000))⟩,
    ⟨14, 6, false, ((mkRat (30023) 50000))⟩,
    ⟨15, 5, false, ((mkRat (3077) 6250))⟩,
    ⟨16, 1, false, ((mkRat (446233) 500000))⟩,
    ⟨0, 1, true, ((mkRat (221423) 500000))⟩,
    ⟨0, 2, true, ((mkRat (20841) 200000))⟩,
    ⟨1, 8, true, ((mkRat (804879) 1000000))⟩,
    ⟨17, 3, true, ((mkRat (20841) 200000))⟩,
    ⟨18, 10, false, ((mkRat (880147) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (583461) 1000000))⟩,
    ⟨3, 0, false, ((mkRat (892427) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (552641) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (464643) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (343903) 1000000))⟩,
    ⟨6, 5, true, ((mkRat (14791) 62500))⟩,
    ⟨7, 7, true, ((mkRat (210953) 500000))⟩,
    ⟨8, 4, true, ((mkRat (5883) 50000))⟩,
    ⟨10, 7, false, ((mkRat (652381) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (121237) 200000))⟩,
    ⟨12, 6, true, ((mkRat (378269) 1000000))⟩,
    ⟨13, 2, false, ((mkRat (209809) 1000000))⟩,
    ⟨13, 4, false, ((mkRat (51887) 250000))⟩,
    ⟨13, 11, true, ((mkRat (908741) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (599907) 1000000))⟩,
    ⟨15, 5, false, ((mkRat (246147) 500000))⟩,
    ⟨16, 1, false, ((mkRat (892427) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (22163) 50000))⟩,
    ⟨1, 8, true, ((mkRat (805291) 1000000))⟩,
    ⟨3, 0, false, ((mkRat (446201) 500000))⟩,
    ⟨4, 9, true, ((mkRat (69119) 125000))⟩,
    ⟨5, 0, true, ((mkRat (29067) 62500))⟩,
    ⟨6, 5, true, ((mkRat (59443) 250000))⟩,
    ⟨7, 7, true, ((mkRat (423029) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (117777) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (652147) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (9469) 15625))⟩,
    ⟨12, 6, true, ((mkRat (189193) 500000))⟩,
    ⟨13, 2, false, ((mkRat (26189) 125000))⟩,
    ⟨13, 4, false, ((mkRat (207399) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (908999) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (599757) 1000000))⟩,
    ⟨15, 5, false, ((mkRat (492279) 1000000))⟩,
    ⟨16, 1, false, ((mkRat (446201) 500000))⟩],
    [((mkRat (29067) 62500), (mkRat (446201) 500000)), ((mkRat (22163) 50000), (mkRat (446201) 500000)), ((mkRat (20841) 200000), (mkRat (26189) 125000)), ((mkRat (20841) 200000), (mkRat (98739) 250000)), ((mkRat (117777) 1000000), (mkRat (207399) 1000000)), ((mkRat (59443) 250000), (mkRat (492279) 1000000)), ((mkRat (189193) 500000), (mkRat (599757) 1000000)), ((mkRat (423029) 1000000), (mkRat (652147) 1000000)), ((mkRat (805291) 1000000), 1), ((mkRat (69119) 125000), (mkRat (880153) 1000000)), ((mkRat (583461) 1000000), (mkRat (880147) 1000000)), ((mkRat (908999) 1000000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343903) 1000000), (mkRat (9469) 15625))]⟩⟩

def bittt_node_rmmppmmmmpmpStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-24289927589) 125000000000)),
    .box (0, 3, 6) true ((mkRat (-37171588927) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-127233977) 781250000)),
    .box (0, 4, 6) false ((mkRat (-30204157367) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-7663739761) 15625000000)),
    .box (0, 5, 7) false ((mkRat (-1786559921) 200000000000)),
    .box (0, 5, 9) false ((mkRat (-11961447151) 250000000000)),
    .box (0, 6, 9) false ((mkRat (54723506071) 1000000000000)),
    .box (0, 8, 9) false ((mkRat (-130030666819) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-8090962733) 50000000000)),
    .box (1, 3, 9) true ((mkRat (5010607419) 100000000000)),
    .box (1, 5, 6) true ((mkRat (3129658107) 125000000000)),
    .box (1, 5, 7) true ((mkRat (421418931) 25000000000)),
    .box (1, 5, 8) true ((mkRat (-566764617) 20000000000)),
    .box (1, 5, 9) true ((mkRat (48640442271) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-3322261797) 1000000000000)),
    .box (1, 7, 9) false ((mkRat (1920165687) 25000000000)),
    .box (1, 8, 9) false ((mkRat (-179208033859) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-13790268731) 200000000000)),
    .box (2, 4, 9) false ((mkRat (-4250085869) 500000000000)),
    .box (2, 5, 6) false ((mkRat (-36736851623) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-54125161651) 250000000000)),
    .box (2, 5, 8) false ((mkRat (-247733285311) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-149251389751) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-7704153929) 500000000000)),
    .box (2, 6, 9) false ((mkRat (1345000199) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-72474652793) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-218315306137) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-15061498917) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-23468488051) 250000000000)),
    .box (3, 6, 9) false ((mkRat (16449520893) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-115406920157) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-243916511521) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-11169668931) 500000000000)),
    .box (5, 8, 9) false ((mkRat (-51466853549) 500000000000)),
    .box (6, 7, 9) false ((mkRat (68086752129) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (-1190336491) 100000000000)),
    .support ⟨(0, 5, 6), [], 7, ((0, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (28664124329) 31250000000))),
    (.floor (0, 3, 5) true, ((mkRat (24289927589) 125000000000))),
    (.floor (0, 3, 6) true, ((mkRat (37171588927) 125000000000))),
    (.floor (0, 3, 8) true, ((mkRat (90574705217) 125000000000))),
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
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (72474652793) 200000000000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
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
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (39565652719) 40000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (96001209543) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (159247530269) 200000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (187840089299) 200000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (105992833811) 200000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (111135052611) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (23559490921) 25000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (165656717577) 200000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (84671759141) 125000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (852544007449) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (69508496389) 100000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (387141273317) 500000000000))),
    (.cap (3, 6, 8) false .box, ((mkRat (259313350129) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (5321667717) 7812500000))),
    (.cap (4, 5, 9) true .box, ((mkRat (143470334943) 250000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (131420197431) 250000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [40, 4, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (350911) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [43, 28, 14], ⟨areaIndex (0, 3, 6), false, ((mkRat (567201) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [51, 28, 36], ⟨areaIndex (3, 5, 6), false, ((mkRat (402283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 5, 7, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (50821) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 12, 6, 7, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (39763) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [9, 11, 7, 13, 45], ⟨areaIndex (0, 5, 7), true, ((mkRat (26343) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 15, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (26343) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 6, 32, 3, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (288117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 6, 32, 3, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (219673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [26, 19, 28, 18, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (106139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [32, 65, 26, 29, 52], ⟨areaIndex (3, 5, 9), true, ((mkRat (3587) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [21, 12, 26, 7, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (204669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [25, 36, 26, 35, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (21517) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 36, 28, 35, 58], ⟨areaIndex (6, 7, 8), true, ((mkRat (64499) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [26, 14, 28, 12, 43], ⟨areaIndex (5, 6, 8), true, ((mkRat (48173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 17, 32, 10, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (34149) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [21, 14, 68, 60, 22, 12, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (103393) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [35, 6, 27, 12, 25, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (88047) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 23, 35, 3, 61, 22, 56], ⟨areaIndex (0, 6, 7), true, ((mkRat (175971) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 32, 16, 63, 10, 30, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (165969) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 5 7 9), [61, 32, 16, 26, 62, 30, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (18961) 200000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [8, 76, 33, 61, 10, 35, 53], ⟨areaIndex (0, 6, 9), true, ((mkRat (30313) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [59, 39, 26, 16, 12, 31, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (49029) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 59, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (346429) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 64, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (405673) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [72, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (289393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [67, 7, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (390669) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 77, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (67513) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 75], ⟨areaIndex (3, 4, 7), true, ((mkRat (351969) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 71], ⟨areaIndex (3, 4, 8), true, ((mkRat (71349) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [51, 73, 70], ⟨areaIndex (3, 6, 8), false, ((mkRat (501843) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [31, 66, 78], ⟨areaIndex (3, 5, 7), true, ((mkRat (167269) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [35, 70, 69], ⟨areaIndex (5, 7, 8), true, ((mkRat (39793) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [40, 22, 81, 5, 9, 84], ⟨areaIndex (4, 6, 7), true, ((mkRat (84113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 6, true⟩, [42, 31, 16, 64, 11, 73, 35], ⟨areaIndex (5, 6, 9), true, ((mkRat (20541) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 32, 83, 64, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (127159) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [45, 72, 11, 7, 10, 77], ⟨areaIndex (0, 5, 9), true, ((mkRat (141517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [45, 72, 11, 7, 57, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (361779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [45, 72, 11, 7, 16, 75, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (26303) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [86, 38, 32, 29, 73, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (161243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [53, 35, 89, 72, 10, 92, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (37407) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [54, 90, 33, 72, 3, 59, 64], ⟨areaIndex (0, 3, 6), true, ((mkRat (83503) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [54, 90, 33, 72, 34, 88, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (129517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [55, 98, 70, 35, 87, 26], ⟨areaIndex (3, 5, 6), true, ((mkRat (184091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [55, 98, 70, 35, 51, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (119587) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 33, 96], ⟨areaIndex (0, 4, 6), false, ((mkRat (548249) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [74, 14, 98], ⟨areaIndex (0, 7, 8), true, ((mkRat (49811) 125000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 96, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (74607) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [22, 99, 72], ⟨areaIndex (3, 4, 5), true, ((mkRat (95121) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 95, 94], ⟨areaIndex (3, 5, 7), true, ((mkRat (71891) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [72, 89, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (364619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 97, 7, 101], ⟨areaIndex (0, 3, 5), true, ((mkRat (212253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 7⟩), [9, 11, 7, 74, 101], ⟨areaIndex (0, 5, 7), true, ((mkRat (73787) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 96, 101], ⟨areaIndex (0, 5, 9), true, ((mkRat (2989) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [32, 99, 26, 29, 100], ⟨areaIndex (3, 5, 9), true, ((mkRat (170717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [104, 12, 26, 7, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (104089) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [105, 70, 26, 35, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (94329) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 70, 28, 35, 93], ⟨areaIndex (6, 7, 8), true, ((mkRat (146021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 103, 32, 10, 91], ⟨areaIndex (4, 8, 9), true, ((mkRat (97549) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [22, 102, 27, 82, 84, 14, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (190363) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [35, 82, 115, 12, 106, 14, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 84, 35, 3, 108, 22, 79], ⟨areaIndex (0, 6, 7), true, ((mkRat (190171) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [14, 24, 103, 22, 96, 85, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (111273) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [9, 32, 16, 85, 10, 30, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (34553) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 107, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (683889) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [116, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (315833) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [111, 7, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (197089) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [115, 121, 117], ⟨areaIndex (0, 4, 7), true, ((mkRat (696367) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [117, 14, 113], ⟨areaIndex (0, 7, 8), true, ((mkRat (53649) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 96, 118], ⟨areaIndex (0, 8, 9), true, ((mkRat (97827) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 119], ⟨areaIndex (3, 4, 7), true, ((mkRat (71753) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 114], ⟨areaIndex (3, 4, 8), true, ((mkRat (190549) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [31, 110, 94], ⟨areaIndex (3, 5, 7), true, ((mkRat (368929) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 118], ⟨areaIndex (3, 6, 8), true, ((mkRat (297273) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [116, 115, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (103299) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 22, 121, 97, 10, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (18989) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 129, 14, 97, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (8577) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 129, 14, 97, 12, 26], ⟨areaIndex (5, 6, 8), true, ((mkRat (24539) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 32, 125, 64, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (454893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [43, 32, 125, 64, 122, 127], ⟨areaIndex (4, 8, 9), true, ((mkRat (49453) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [101, 116, 11, 7, 132, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (173461) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [101, 116, 11, 7, 16, 119, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (10653) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [100, 118, 32, 29, 112, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (34321) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [53, 35, 115, 116, 3, 107, 80], ⟨areaIndex (0, 3, 6), true, ((mkRat (86343) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [53, 35, 115, 116, 10, 109, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (190829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [55, 113, 133, 35, 128, 26], ⟨areaIndex (3, 5, 6), true, ((mkRat (11979) 62500))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [55, 113, 133, 35, 51, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (237681) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [129, 139, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (147129) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 131, 140], ⟨areaIndex (0, 4, 6), false, ((mkRat (54251) 100000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 140, 118], ⟨areaIndex (0, 8, 9), true, ((mkRat (197551) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [22, 141, 116], ⟨areaIndex (3, 4, 5), true, ((mkRat (414497) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 32, 135], ⟨areaIndex (3, 4, 8), true, ((mkRat (95953) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 138, 137], ⟨areaIndex (3, 5, 7), true, ((mkRat (74227) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 139, 7, 144], ⟨areaIndex (0, 3, 5), true, ((mkRat (43289) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 140, 144], ⟨areaIndex (0, 5, 9), true, ((mkRat (75841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 143, 32, 3, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (221151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [146, 12, 26, 7, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (13423) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [148, 11, 149, 35, 136], ⟨areaIndex (0, 5, 7), true, ((mkRat (157513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [148, 133, 26, 35, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (48019) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 133, 129, 35, 136], ⟨areaIndex (6, 7, 8), true, ((mkRat (158629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 145, 32, 10, 134], ⟨areaIndex (4, 8, 9), true, ((mkRat (11133) 50000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [22, 124, 27, 122, 126, 14, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (97559) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [35, 122, 157, 12, 130, 14, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (137637) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 126, 35, 3, 153, 22, 120], ⟨areaIndex (0, 6, 7), true, ((mkRat (194941) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [14, 24, 145, 22, 140, 147, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (59969) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [123, 32, 16, 147, 10, 30, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (175679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 149, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (679697) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 151, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (407151) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [158, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (323637) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [152, 7, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (6262) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [157, 164, 159], ⟨areaIndex (0, 4, 7), true, ((mkRat (22303) 31250))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 140, 160], ⟨areaIndex (0, 8, 9), true, ((mkRat (403767) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 161], ⟨areaIndex (3, 4, 7), true, ((mkRat (361679) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 156], ⟨areaIndex (3, 4, 8), true, ((mkRat (20433) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 160], ⟨areaIndex (3, 6, 8), true, ((mkRat (152969) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [158, 157, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (85151) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 22, 164, 139, 10, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (95679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 170, 14, 139, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (540263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 170, 14, 139, 12, 26], ⟨areaIndex (5, 6, 8), true, ((mkRat (49507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 32, 167, 151, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (221217) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [144, 158, 11, 7, 173, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (339091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [144, 158, 11, 7, 16, 161, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (107173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [142, 160, 32, 29, 154, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (21669) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [53, 35, 157, 158, 3, 149, 163], ⟨areaIndex (0, 3, 6), true, ((mkRat (350659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [53, 35, 157, 158, 10, 150, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (191863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [55, 155, 174, 35, 51, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (236973) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [170, 179, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (749597) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 172, 180], ⟨areaIndex (0, 4, 6), false, ((mkRat (270371) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 180, 160], ⟨areaIndex (0, 8, 9), true, ((mkRat (404801) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 178, 177], ⟨areaIndex (3, 5, 7), true, ((mkRat (14941) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 179, 7, 183], ⟨areaIndex (0, 3, 5), true, ((mkRat (109031) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [10, 11, 7, 180, 183], ⟨areaIndex (0, 5, 9), true, ((mkRat (30471) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 182, 32, 3, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (111509) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [185, 11, 186, 35, 176], ⟨areaIndex (0, 5, 7), true, ((mkRat (649) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [185, 174, 26, 35, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (48283) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [22, 159, 27, 164, 173], ⟨areaIndex (4, 6, 7), true, ((mkRat (200687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 174, 170, 35, 176], ⟨areaIndex (6, 7, 8), true, ((mkRat (82687) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 184, 32, 10, 175], ⟨areaIndex (4, 8, 9), true, ((mkRat (28871) 125000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [35, 165, 191, 12, 171, 14, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (14103) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 168, 35, 3, 189, 22, 162], ⟨areaIndex (0, 6, 7), true, ((mkRat (19719) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [14, 24, 184, 22, 180, 169, 40], ⟨areaIndex (6, 8, 9), true, ((mkRat (126071) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [166, 32, 16, 169, 10, 30, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (11241) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [40, 186, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (2119) 3125))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 188, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (204509) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [194, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (32703) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [191, 200, 195], ⟨areaIndex (0, 4, 7), true, ((mkRat (724907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 180, 196], ⟨areaIndex (0, 8, 9), true, ((mkRat (205467) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 197], ⟨areaIndex (3, 4, 7), true, ((mkRat (11433) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 193], ⟨areaIndex (3, 4, 8), true, ((mkRat (52121) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 196], ⟨areaIndex (3, 6, 8), true, ((mkRat (312071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 22, 200, 179, 10, 24], ⟨areaIndex (4, 6, 9), true, ((mkRat (47999) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 205, 14, 179, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (53413) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [43, 205, 14, 179, 199, 48], ⟨areaIndex (0, 6, 7), false, ((mkRat (172363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 205, 14, 179, 12, 26], ⟨areaIndex (5, 6, 8), true, ((mkRat (99621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 32, 202, 188, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (435267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [183, 194, 11, 7, 207, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (33441) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [183, 194, 11, 7, 16, 197, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (53969) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [181, 196, 32, 29, 190, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (174077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [53, 35, 191, 194, 3, 186, 199], ⟨areaIndex (0, 3, 6), true, ((mkRat (353057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [53, 35, 191, 194, 10, 187, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (192541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [55, 192, 209, 35, 51, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (94589) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [205, 214, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (47383) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [47, 206, 215], ⟨areaIndex (0, 4, 6), false, ((mkRat (107949) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 215, 196], ⟨areaIndex (0, 8, 9), true, ((mkRat (102903) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 213, 212], ⟨areaIndex (3, 5, 7), true, ((mkRat (75003) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 214, 7, 218], ⟨areaIndex (0, 3, 5), true, ((mkRat (109439) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 217, 32, 3, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (1401) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [220, 11, 221, 35, 211], ⟨areaIndex (0, 5, 7), true, ((mkRat (82581) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [22, 195, 27, 200, 207], ⟨areaIndex (4, 6, 7), true, ((mkRat (51289) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [224, 11, 200, 35, 208], ⟨areaIndex (4, 5, 6), true, ((mkRat (35893) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 209, 205, 35, 211], ⟨areaIndex (6, 7, 8), true, ((mkRat (169901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 219, 32, 10, 210], ⟨areaIndex (4, 8, 9), true, ((mkRat (236227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [32, 215, 29, 219, 210], ⟨areaIndex (6, 8, 9), true, ((mkRat (32271) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [35, 217, 27, 12, 220, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (4847) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 203, 35, 3, 223, 22, 198], ⟨areaIndex (0, 6, 7), true, ((mkRat (198633) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [201, 32, 16, 204, 10, 30, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (181789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 222, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (5127) 12500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [225, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (82393) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [224, 46, 230], ⟨areaIndex (0, 4, 6), false, ((mkRat (538591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [224, 233, 230], ⟨areaIndex (0, 4, 7), true, ((mkRat (733361) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 215, 228], ⟨areaIndex (0, 8, 9), true, ((mkRat (3317) 8000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 231], ⟨areaIndex (3, 4, 7), true, ((mkRat (367789) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 227], ⟨areaIndex (3, 4, 8), true, ((mkRat (422227) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 228], ⟨areaIndex (3, 6, 8), true, ((mkRat (78771) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 239, 14, 214, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (531117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [43, 239, 14, 214, 232, 48], ⟨areaIndex (0, 6, 7), false, ((mkRat (8561) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 239, 14, 214, 12, 26], ⟨areaIndex (5, 6, 8), true, ((mkRat (99919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 32, 236, 222, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (53947) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [234, 225, 11, 7, 3, 214], ⟨areaIndex (0, 3, 5), true, ((mkRat (219347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [234, 225, 11, 7, 10, 215], ⟨areaIndex (0, 5, 9), true, ((mkRat (153081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [234, 225, 11, 7, 240, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (8291) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [234, 225, 11, 7, 16, 231, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (108331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [216, 228, 32, 29, 229, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (2728) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [53, 35, 224, 225, 3, 244, 232], ⟨areaIndex (0, 3, 6), true, ((mkRat (354849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [53, 35, 224, 225, 10, 245, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (193149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [55, 226, 242, 35, 51, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (472453) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [40, 244, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (135359) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [239, 249, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (762933) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 250, 228], ⟨areaIndex (0, 8, 9), true, ((mkRat (415233) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 248, 247], ⟨areaIndex (3, 5, 7), true, ((mkRat (375923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 249, 7, 234], ⟨areaIndex (0, 3, 5), true, ((mkRat (219657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 253, 32, 3, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (224803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [255, 11, 256, 35, 246], ⟨areaIndex (0, 5, 7), true, ((mkRat (33403) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [22, 230, 27, 233, 240], ⟨areaIndex (4, 6, 7), true, ((mkRat (207907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [259, 11, 233, 35, 241], ⟨areaIndex (4, 5, 6), true, ((mkRat (9123) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 242, 239, 35, 246], ⟨areaIndex (6, 7, 8), true, ((mkRat (2694) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 254, 32, 10, 243], ⟨areaIndex (4, 8, 9), true, ((mkRat (239027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [32, 250, 29, 254, 243], ⟨areaIndex (6, 8, 9), true, ((mkRat (131099) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [35, 253, 27, 12, 255, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (24333) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 237, 35, 3, 258, 22, 252], ⟨areaIndex (0, 6, 7), true, ((mkRat (19953) 100000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [235, 32, 16, 238, 10, 30, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (91573) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 257, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (410803) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [260, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (5187) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [259, 46, 265], ⟨areaIndex (0, 4, 6), false, ((mkRat (534943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [259, 268, 265], ⟨areaIndex (0, 4, 7), true, ((mkRat (147881) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 250, 263], ⟨areaIndex (0, 8, 9), true, ((mkRat (13039) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 266], ⟨areaIndex (3, 4, 7), true, ((mkRat (184573) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 262], ⟨areaIndex (3, 4, 8), true, ((mkRat (425027) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 263], ⟨areaIndex (3, 6, 8), true, ((mkRat (317099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 274, 14, 249, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (264551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [43, 274, 14, 249, 267, 48], ⟨areaIndex (0, 6, 7), false, ((mkRat (340923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 274, 14, 249, 12, 26], ⟨areaIndex (5, 6, 8), true, ((mkRat (100119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 32, 271, 257, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (428953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [269, 260, 11, 7, 3, 249], ⟨areaIndex (0, 3, 5), true, ((mkRat (44231) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [269, 260, 11, 7, 10, 250], ⟨areaIndex (0, 5, 9), true, ((mkRat (154231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [269, 260, 11, 7, 275, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (65793) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [269, 260, 11, 7, 16, 266, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (108671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [251, 263, 32, 29, 264, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (174929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [53, 35, 259, 260, 3, 279, 267], ⟨areaIndex (0, 3, 6), true, ((mkRat (356831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [53, 35, 259, 260, 10, 280, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (96871) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [55, 261, 277, 35, 51, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (472123) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [40, 279, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (674987) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [274, 284, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (76693) 100000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 285, 263], ⟨areaIndex (0, 8, 9), true, ((mkRat (417841) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 283, 282], ⟨areaIndex (3, 5, 7), true, ((mkRat (1883) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 284, 7, 269], ⟨areaIndex (0, 3, 5), true, ((mkRat (221499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 288, 32, 3, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (225337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [290, 11, 291, 35, 281], ⟨areaIndex (0, 5, 7), true, ((mkRat (33817) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [22, 265, 27, 268, 275], ⟨areaIndex (4, 6, 7), true, ((mkRat (5253) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [294, 11, 268, 35, 276], ⟨areaIndex (4, 5, 6), true, ((mkRat (1183) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 277, 274, 35, 281], ⟨areaIndex (6, 7, 8), true, ((mkRat (174557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 289, 32, 10, 278], ⟨areaIndex (4, 8, 9), true, ((mkRat (120527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [32, 285, 29, 289, 278], ⟨areaIndex (6, 8, 9), true, ((mkRat (26519) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [35, 288, 27, 12, 290, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (97653) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 272, 35, 3, 293, 22, 287], ⟨areaIndex (0, 6, 7), true, ((mkRat (200537) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [270, 32, 16, 273, 10, 30, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (92011) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 292, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (411337) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [295, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (2671) 8000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [46, 7, 293], ⟨areaIndex (4, 5, 7), false, ((mkRat (136059) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [294, 46, 300], ⟨areaIndex (0, 4, 6), false, ((mkRat (531723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [294, 303, 300], ⟨areaIndex (0, 4, 7), true, ((mkRat (186133) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 285, 298], ⟨areaIndex (0, 8, 9), true, ((mkRat (419337) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 301], ⟨areaIndex (3, 4, 7), true, ((mkRat (185011) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 297], ⟨areaIndex (3, 4, 8), true, ((mkRat (213527) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 298], ⟨areaIndex (3, 6, 8), true, ((mkRat (63719) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 310, 14, 284, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (263803) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [43, 310, 14, 284, 302, 48], ⟨areaIndex (0, 6, 7), false, ((mkRat (21237) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 310, 14, 284, 12, 26], ⟨areaIndex (5, 6, 8), true, ((mkRat (100267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 32, 307, 292, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (26679) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [305, 295, 11, 7, 3, 284], ⟨areaIndex (0, 3, 5), true, ((mkRat (222841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [305, 295, 11, 7, 10, 285], ⟨areaIndex (0, 5, 9), true, ((mkRat (38817) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [305, 295, 11, 7, 311, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (326781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [305, 295, 11, 7, 16, 301, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (2723) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [286, 298, 32, 29, 299, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (175177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [304, 35, 294, 295, 3, 315, 302], ⟨areaIndex (0, 3, 6), true, ((mkRat (358743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [304, 35, 294, 295, 10, 316, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (24299) 125000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [55, 296, 313, 35, 51, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (471879) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [40, 315, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (673301) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [310, 320, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (385169) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 321, 298], ⟨areaIndex (0, 8, 9), true, ((mkRat (419987) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 319, 318], ⟨areaIndex (3, 5, 7), true, ((mkRat (377097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 320, 7, 305], ⟨areaIndex (0, 3, 5), true, ((mkRat (8927) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 324, 32, 3, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (225793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [326, 11, 327, 35, 317], ⟨areaIndex (0, 5, 7), true, ((mkRat (170833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [22, 300, 27, 303, 311], ⟨areaIndex (4, 6, 7), true, ((mkRat (105951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [330, 11, 303, 35, 312], ⟨areaIndex (4, 5, 6), true, ((mkRat (149377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 313, 310, 35, 317], ⟨areaIndex (6, 7, 8), true, ((mkRat (44069) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 325, 32, 10, 314], ⟨areaIndex (4, 8, 9), true, ((mkRat (121351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [32, 321, 29, 325, 314], ⟨areaIndex (6, 8, 9), true, ((mkRat (133853) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [35, 324, 27, 12, 326, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (97921) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 308, 35, 3, 329, 22, 323], ⟨areaIndex (0, 6, 7), true, ((mkRat (201401) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [306, 32, 16, 309, 10, 30, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (184731) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 328, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (411793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [331, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (335377) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [46, 7, 329], ⟨areaIndex (4, 5, 7), false, ((mkRat (678547) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [330, 46, 336], ⟨areaIndex (0, 4, 6), false, ((mkRat (529077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [330, 339, 336], ⟨areaIndex (0, 4, 7), true, ((mkRat (18717) 25000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 321, 334], ⟨areaIndex (0, 8, 9), true, ((mkRat (84249) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 337], ⟨areaIndex (3, 4, 7), true, ((mkRat (370731) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 333], ⟨areaIndex (3, 4, 8), true, ((mkRat (214351) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 334], ⟨areaIndex (3, 6, 8), true, ((mkRat (319853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 346, 14, 320, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (131587) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [43, 346, 14, 320, 338, 48], ⟨areaIndex (0, 6, 7), false, ((mkRat (338839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 346, 14, 320, 12, 26], ⟨areaIndex (5, 6, 8), true, ((mkRat (12549) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 32, 343, 328, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (106239) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [341, 331, 11, 7, 3, 320], ⟨areaIndex (0, 3, 5), true, ((mkRat (224291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [341, 331, 11, 7, 10, 321], ⟨areaIndex (0, 5, 9), true, ((mkRat (156159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [341, 331, 11, 7, 347, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (324961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [341, 331, 11, 7, 16, 337, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (27281) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [322, 334, 32, 29, 335, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (175373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [340, 35, 330, 331, 3, 351, 338], ⟨areaIndex (0, 3, 6), true, ((mkRat (360543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [340, 35, 330, 331, 10, 352, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (39019) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [55, 332, 349, 35, 51, 30], ⟨areaIndex (3, 6, 8), false, ((mkRat (471673) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [40, 351, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (671851) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [346, 356, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (193349) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 357, 334], ⟨areaIndex (0, 8, 9), true, ((mkRat (105487) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 355, 354], ⟨areaIndex (3, 5, 7), true, ((mkRat (377497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 356, 7, 341], ⟨areaIndex (0, 3, 5), true, ((mkRat (7019) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 360, 32, 3, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (113101) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [362, 11, 363, 35, 353], ⟨areaIndex (0, 5, 7), true, ((mkRat (34463) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [22, 336, 27, 339, 347], ⟨areaIndex (4, 6, 7), true, ((mkRat (213357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [366, 11, 339, 35, 348], ⟨areaIndex (4, 5, 6), true, ((mkRat (150609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [32, 357, 29, 361, 350], ⟨areaIndex (6, 8, 9), true, ((mkRat (135037) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [35, 360, 27, 12, 362, 14, 48], ⟨areaIndex (3, 5, 6), true, ((mkRat (196317) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 344, 35, 3, 365, 22, 359], ⟨areaIndex (0, 6, 7), true, ((mkRat (202139) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [342, 32, 16, 345, 10, 30, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (23163) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [31, 364, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (206101) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [367, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (336609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [46, 7, 365], ⟨areaIndex (4, 5, 7), false, ((mkRat (135413) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [366, 46, 370], ⟨areaIndex (0, 4, 6), false, ((mkRat (131721) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 357, 368], ⟨areaIndex (0, 8, 9), true, ((mkRat (105783) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 31, 371], ⟨areaIndex (3, 4, 7), true, ((mkRat (46413) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 368], ⟨areaIndex (3, 6, 8), true, ((mkRat (321037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 378, 14, 356, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (131291) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [43, 378, 14, 356, 372, 48], ⟨areaIndex (0, 6, 7), false, ((mkRat (67589) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [43, 378, 14, 356, 12, 26], ⟨areaIndex (5, 6, 8), true, ((mkRat (100509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 32, 376, 364, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (423069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [375, 367, 11, 7, 3, 356], ⟨areaIndex (0, 3, 5), true, ((mkRat (112771) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [375, 367, 11, 7, 10, 357], ⟨areaIndex (0, 5, 9), true, ((mkRat (156933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [375, 367, 11, 7, 379, 22], ⟨areaIndex (3, 5, 6), false, ((mkRat (80839) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [375, 367, 11, 7, 16, 371, 37], ⟨areaIndex (5, 7, 9), true, ((mkRat (27323) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [358, 368, 32, 29, 369, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (21943) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [374, 35, 366, 367, 3, 383, 372], ⟨areaIndex (0, 3, 6), true, ((mkRat (181037) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [374, 35, 366, 367, 10, 384, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (97849) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [40, 383, 7], ⟨areaIndex (3, 4, 5), false, ((mkRat (3353) 5000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [378, 388, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (776111) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [14, 389, 368], ⟨areaIndex (0, 8, 9), true, ((mkRat (84747) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [31, 387, 386], ⟨areaIndex (3, 5, 7), true, ((mkRat (94459) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 11, 388, 7, 375], ⟨areaIndex (0, 3, 5), true, ((mkRat (225813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 391, 32, 3, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (113283) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [393, 11, 394, 35, 385], ⟨areaIndex (0, 5, 7), true, ((mkRat (86807) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [22, 370, 27, 373, 379], ⟨areaIndex (4, 6, 7), true, ((mkRat (6707) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [397, 11, 373, 35, 380], ⟨areaIndex (4, 5, 6), true, ((mkRat (30339) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [27, 381, 378, 35, 385], ⟨areaIndex (6, 7, 8), true, ((mkRat (89527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [24, 392, 32, 10, 382], ⟨areaIndex (4, 8, 9), true, ((mkRat (245703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [32, 389, 29, 392, 382], ⟨areaIndex (6, 8, 9), true, ((mkRat (27233) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [11, 377, 35, 3, 396, 22, 390], ⟨areaIndex (0, 6, 7), true, ((mkRat (25347) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [398, 7, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (67539) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [397, 46, 402], ⟨areaIndex (0, 4, 6), false, ((mkRat (26249) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [397, 403, 402], ⟨areaIndex (0, 4, 7), true, ((mkRat (151019) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [14, 389, 401], ⟨areaIndex (0, 8, 9), true, ((mkRat (424863) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 32, 400], ⟨areaIndex (3, 4, 8), true, ((mkRat (431703) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 29, 401], ⟨areaIndex (3, 6, 8), true, ((mkRat (64433) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [398, 397, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (459319) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [35, 381, 399], ⟨areaIndex (5, 7, 8), true, ((mkRat (372563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [43, 408, 14, 388, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (131009) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [43, 32, 406, 395, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (210669) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [404, 398, 11, 7, 3, 388], ⟨areaIndex (0, 3, 5), true, ((mkRat (28329) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 405 (0, 4, 7) false, [((mkRat (-151019) 200000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 407 (3, 4, 8) false, [((mkRat (-1431703) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 20 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 410 (5, 7, 8) true, [((mkRat (-372563) 1000000), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 27 (3, 6, 7) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 11 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 35 (5, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 7 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 413 (0, 3, 5) true, [((mkRat (-28329) 125000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 411 (0, 3, 6) true, [((mkRat (131009) 250000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 412 (0, 3, 9) true, [((mkRat (210669) 500000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.endpoint 403 (0, 4, 6) false, [((mkRat (-67539) 200000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 26 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 408 (3, 6, 8) false, [((mkRat (-64433) 200000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 409 (4, 5, 7) true, [((mkRat (-459319) 1000000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 30 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 24 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 32 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 10 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 396 (0, 5, 7) false, [((mkRat (-86807) 500000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (27743) 62500))⟩,
    ⟨1, 8, true, ((mkRat (162543) 200000))⟩,
    ⟨2, 10, true, ((mkRat (293063) 500000))⟩,
    ⟨3, 0, false, ((mkRat (892367) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (87809) 100000))⟩,
    ⟨5, 9, true, ((mkRat (138259) 250000))⟩,
    ⟨6, 0, true, ((mkRat (116297) 250000))⟩,
    ⟨7, 5, true, ((mkRat (119067) 500000))⟩,
    ⟨8, 7, true, ((mkRat (211701) 500000))⟩,
    ⟨9, 4, true, ((mkRat (58907) 500000))⟩,
    ⟨10, 5, true, ((mkRat (59727) 250000))⟩,
    ⟨11, 7, false, ((mkRat (649693) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (301191) 500000))⟩,
    ⟨13, 6, true, ((mkRat (76363) 200000))⟩,
    ⟨14, 2, false, ((mkRat (41859) 200000))⟩,
    ⟨14, 4, false, ((mkRat (207247) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (909187) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (149413) 250000))⟩,
    ⟨16, 5, false, ((mkRat (242699) 500000))⟩,
    ⟨17, 1, false, ((mkRat (892367) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (111087) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104217) 1000000))⟩,
    ⟨18, 3, true, ((mkRat (104217) 1000000))⟩,
    ⟨19, 10, false, ((mkRat (439913) 500000))⟩,
    ⟨2, 10, true, ((mkRat (117229) 200000))⟩,
    ⟨3, 0, false, ((mkRat (892297) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (877051) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (277769) 500000))⟩,
    ⟨6, 0, true, ((mkRat (233413) 500000))⟩,
    ⟨20, 13, true, ((mkRat (85979) 250000))⟩,
    ⟨21, 12, false, ((mkRat (108003) 125000))⟩,
    ⟨7, 5, true, ((mkRat (239073) 1000000))⟩,
    ⟨8, 7, true, ((mkRat (53259) 125000))⟩,
    ⟨9, 4, true, ((mkRat (23583) 200000))⟩,
    ⟨11, 7, false, ((mkRat (324561) 500000))⟩,
    ⟨12, 13, false, ((mkRat (301087) 500000))⟩,
    ⟨13, 6, true, ((mkRat (191049) 500000))⟩,
    ⟨22, 12, true, ((mkRat (729841) 1000000))⟩,
    ⟨23, 5, true, ((mkRat (2989) 12500))⟩,
    ⟨14, 2, false, ((mkRat (26143) 125000))⟩,
    ⟨14, 4, false, ((mkRat (207161) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (113671) 125000))⟩,
    ⟨15, 6, false, ((mkRat (74647) 125000))⟩,
    ⟨16, 5, false, ((mkRat (485363) 1000000))⟩,
    ⟨17, 1, false, ((mkRat (892297) 1000000))⟩,
    ⟨24, 3, false, ((mkRat (394939) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (444669) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (812991) 1000000))⟩,
    ⟨19, 10, false, ((mkRat (54979) 62500))⟩,
    ⟨3, 0, false, ((mkRat (3569) 4000))⟩,
    ⟨4, 9, false, ((mkRat (876837) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (17367) 31250))⟩,
    ⟨6, 0, true, ((mkRat (233599) 500000))⟩,
    ⟨20, 13, true, ((mkRat (86003) 250000))⟩,
    ⟨21, 12, false, ((mkRat (26999) 31250))⟩,
    ⟨7, 5, true, ((mkRat (119931) 500000))⟩,
    ⟨8, 7, true, ((mkRat (21343) 50000))⟩,
    ⟨9, 4, true, ((mkRat (117997) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (162233) 250000))⟩,
    ⟨12, 13, false, ((mkRat (37627) 62500))⟩,
    ⟨13, 6, true, ((mkRat (382181) 1000000))⟩,
    ⟨22, 12, true, ((mkRat (729851) 1000000))⟩,
    ⟨14, 2, false, ((mkRat (26117) 125000))⟩,
    ⟨14, 4, false, ((mkRat (207037) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (909569) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (149253) 250000))⟩,
    ⟨16, 5, false, ((mkRat (485349) 1000000))⟩,
    ⟨17, 1, false, ((mkRat (3569) 4000))⟩],
    [((mkRat (233599) 500000), (mkRat (3569) 4000)), ((mkRat (444669) 1000000), (mkRat (3569) 4000)), ((mkRat (104217) 1000000), (mkRat (26117) 125000)), ((mkRat (104217) 1000000), (mkRat (394939) 1000000)), ((mkRat (117997) 1000000), (mkRat (207037) 1000000)), ((mkRat (119931) 500000), (mkRat (485349) 1000000)), ((mkRat (382181) 1000000), (mkRat (149253) 250000)), ((mkRat (21343) 50000), (mkRat (162233) 250000)), ((mkRat (812991) 1000000), 1), ((mkRat (17367) 31250), (mkRat (876837) 1000000)), ((mkRat (117229) 200000), (mkRat (54979) 62500)), ((mkRat (909569) 1000000), 1), ((mkRat (729851) 1000000), (mkRat (26999) 31250)), ((mkRat (86003) 250000), (mkRat (37627) 62500))]⟩⟩

def bittt_node_rmmppmmmmpmpStage0Input : Box := [((mkRat (462143) 1000000), (mkRat (223131) 250000)), ((mkRat (220563) 500000), (mkRat (223131) 250000)), ((mkRat (104191) 1000000), (mkRat (26291) 125000)), ((mkRat (104191) 1000000), (mkRat (98739) 250000)), ((mkRat (58727) 500000), (mkRat (10391) 50000)), ((mkRat (234713) 1000000), (mkRat (251471) 500000)), ((mkRat (74483) 200000), (mkRat (301727) 500000)), ((mkRat (41721) 100000), (mkRat (656899) 1000000)), ((mkRat (158693) 200000), 1), ((mkRat (137153) 250000), (mkRat (880153) 1000000)), ((mkRat (289831) 500000), (mkRat (880157) 1000000)), ((mkRat (227069) 250000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (122379) 200000))]

def bittt_node_rmmppmmmmpmpStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmmppmmmmpmpStage0SignData1 : List SignStep := (bittt_node_rmmppmmmmpmpStage0.signs.drop 0).take 8
def bittt_node_rmmppmmmmpmpStage0Facts1 : List SFact := bittt_node_rmmppmmmmpmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpStage0Facts0
theorem bittt_node_rmmppmmmmpmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts0 bittt_node_rmmppmmmmpmpStage0SignData1 = some bittt_node_rmmppmmmmpmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0SignData2 : List SignStep := (bittt_node_rmmppmmmmpmpStage0.signs.drop 8).take 8
def bittt_node_rmmppmmmmpmpStage0Facts2 : List SFact := bittt_node_rmmppmmmmpmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpStage0Facts1
theorem bittt_node_rmmppmmmmpmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts1 bittt_node_rmmppmmmmpmpStage0SignData2 = some bittt_node_rmmppmmmmpmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0SignData3 : List SignStep := (bittt_node_rmmppmmmmpmpStage0.signs.drop 16).take 8
def bittt_node_rmmppmmmmpmpStage0Facts3 : List SFact := bittt_node_rmmppmmmmpmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpStage0Facts2
theorem bittt_node_rmmppmmmmpmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts2 bittt_node_rmmppmmmmpmpStage0SignData3 = some bittt_node_rmmppmmmmpmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0SignData4 : List SignStep := (bittt_node_rmmppmmmmpmpStage0.signs.drop 24).take 8
def bittt_node_rmmppmmmmpmpStage0Facts4 : List SFact := bittt_node_rmmppmmmmpmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpStage0Facts3
theorem bittt_node_rmmppmmmmpmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts3 bittt_node_rmmppmmmmpmpStage0SignData4 = some bittt_node_rmmppmmmmpmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0SignData5 : List SignStep := (bittt_node_rmmppmmmmpmpStage0.signs.drop 32).take 8
def bittt_node_rmmppmmmmpmpStage0Facts5 : List SFact := bittt_node_rmmppmmmmpmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpStage0Facts4
theorem bittt_node_rmmppmmmmpmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts4 bittt_node_rmmppmmmmpmpStage0SignData5 = some bittt_node_rmmppmmmmpmpStage0Facts5 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0SignData6 : List SignStep := (bittt_node_rmmppmmmmpmpStage0.signs.drop 40).take 1
def bittt_node_rmmppmmmmpmpStage0Facts6 : List SFact := bittt_node_rmmppmmmmpmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpStage0Facts5
theorem bittt_node_rmmppmmmmpmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts5 bittt_node_rmmppmmmmpmpStage0SignData6 = some bittt_node_rmmppmmmmpmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts0 bittt_node_rmmppmmmmpmpStage0.signs = some bittt_node_rmmppmmmmpmpStage0Facts6 := by
  let chunks := bittt_node_rmmppmmmmpmpStage0SignData1 ++ (bittt_node_rmmppmmmmpmpStage0SignData2 ++ (bittt_node_rmmppmmmmpmpStage0SignData3 ++ (bittt_node_rmmppmmmmpmpStage0SignData4 ++ (bittt_node_rmmppmmmmpmpStage0SignData5 ++ (bittt_node_rmmppmmmmpmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmmppmmmmpmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts0 steps = some bittt_node_rmmppmmmmpmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmmppmmmmpmpStage0Signs1_checked (replaySigns_compose bittt_node_rmmppmmmmpmpStage0Signs2_checked (replaySigns_compose bittt_node_rmmppmmmmpmpStage0Signs3_checked (replaySigns_compose bittt_node_rmmppmmmmpmpStage0Signs4_checked (replaySigns_compose bittt_node_rmmppmmmmpmpStage0Signs5_checked (bittt_node_rmmppmmmmpmpStage0Signs6_checked))))))

theorem bittt_node_rmmppmmmmpmpStage0Seeds0_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Seeds1_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Seeds2_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Seeds3_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Seeds4_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Seeds5_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Seeds6_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Seeds7_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage0.area.seeds (56,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Seeds_checked : bittt_node_rmmppmmmmpmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmpStage0Seeds0_checked, bittt_node_rmmppmmmmpmpStage0Seeds1_checked, bittt_node_rmmppmmmmpmpStage0Seeds2_checked, bittt_node_rmmppmmmmpmpStage0Seeds3_checked, bittt_node_rmmppmmmmpmpStage0Seeds4_checked, bittt_node_rmmppmmmmpmpStage0Seeds5_checked, bittt_node_rmmppmmmmpmpStage0Seeds6_checked, bittt_node_rmmppmmmmpmpStage0Seeds7_checked]

def bittt_node_rmmppmmmmpmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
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
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (352437239061) 1000000000000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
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
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (989144235519) 1000000000000))⟩,
    ⟨35, false, ((mkRat (245352175143) 500000000000))⟩,
    ⟨37, false, ((mkRat (159496217637) 200000000000))⟩,
    ⟨38, false, ((mkRat (469802218279) 500000000000))⟩,
    ⟨39, false, ((mkRat (535853386661) 1000000000000))⟩,
    ⟨46, false, ((mkRat (55998447289) 100000000000))⟩,
    ⟨47, false, ((mkRat (235709891777) 250000000000))⟩,
    ⟨49, false, ((mkRat (828290069583) 1000000000000))⟩,
    ⟨78, false, ((mkRat (85248808857) 125000000000))⟩,
    ⟨138, false, ((mkRat (6663366863) 7812500000))⟩,
    ⟨348, false, ((mkRat (347558663247) 500000000000))⟩,
    ⟨358, false, ((mkRat (193737625417) 250000000000))⟩,
    ⟨368, false, ((mkRat (32792697203) 62500000000))⟩,
    ⟨457, false, ((mkRat (341980725711) 500000000000))⟩,
    ⟨459, false, ((mkRat (72052043501) 125000000000))⟩,
    ⟨578, false, ((mkRat (53031435171) 100000000000))⟩,
    ⟨345, false, ((mkRat (352571) 500000))⟩,
    ⟨36, false, ((mkRat (113521) 200000))⟩,
    ⟨356, false, ((mkRat (402951) 1000000))⟩,
    ⟨35, true, ((mkRat (200489) 1000000))⟩,
    ⟨48, true, ((mkRat (155417) 500000))⟩,
    ⟨57, true, ((mkRat (130701) 1000000))⟩,
    ⟨59, true, ((mkRat (130701) 1000000))⟩,
    ⟨348, true, ((mkRat (71161) 250000))⟩,
    ⟨39, true, ((mkRat (219427) 1000000))⟩,
    ⟨356, true, ((mkRat (53047) 500000))⟩,
    ⟨359, true, ((mkRat (17727) 125000))⟩,
    ⟨458, true, ((mkRat (49581) 250000))⟩,
    ⟨467, true, ((mkRat (152377) 1000000))⟩,
    ⟨678, true, ((mkRat (8049) 62500))⟩,
    ⟨568, true, ((mkRat (19261) 200000))⟩,
    ⟨489, true, ((mkRat (42217) 250000))⟩,
    ⟨356, true, ((mkRat (34941) 200000))⟩,
    ⟨456, true, ((mkRat (25303) 250000))⟩,
    ⟨67, true, ((mkRat (174967) 1000000))⟩,
    ⟨479, true, ((mkRat (82777) 500000))⟩,
    ⟨579, true, ((mkRat (94563) 1000000))⟩,
    ⟨69, true, ((mkRat (15071) 100000))⟩,
    ⟨579, true, ((mkRat (97739) 1000000))⟩,
    ⟨345, false, ((mkRat (86957) 125000))⟩,
    ⟨37, true, ((mkRat (405427) 1000000))⟩,
    ⟨46, true, ((mkRat (71803) 250000))⟩,
    ⟨48, true, ((mkRat (96081) 250000))⟩,
    ⟨89, true, ((mkRat (33671) 100000))⟩,
    ⟨347, true, ((mkRat (175777) 500000))⟩,
    ⟨348, true, ((mkRat (88717) 250000))⟩,
    ⟨368, false, ((mkRat (503941) 1000000))⟩,
    ⟨357, true, ((mkRat (66511) 200000))⟩,
    ⟨578, true, ((mkRat (318089) 1000000))⟩,
    ⟨467, true, ((mkRat (167329) 1000000))⟩,
    ⟨569, true, ((mkRat (1602) 15625))⟩,
    ⟨39, false, ((mkRat (101979) 200000))⟩,
    ⟨59, true, ((mkRat (70143) 500000))⟩,
    ⟨356, false, ((mkRat (363629) 1000000))⟩,
    ⟨579, true, ((mkRat (105049) 1000000))⟩,
    ⟨359, true, ((mkRat (32063) 200000))⟩,
    ⟨69, true, ((mkRat (186287) 1000000))⟩,
    ⟨36, true, ((mkRat (20703) 62500))⟩,
    ⟨678, true, ((mkRat (32329) 250000))⟩,
    ⟨356, true, ((mkRat (182097) 1000000))⟩,
    ⟨368, false, ((mkRat (48143) 100000))⟩,
    ⟨46, false, ((mkRat (137251) 250000))⟩,
    ⟨78, true, ((mkRat (397283) 1000000))⟩,
    ⟨89, true, ((mkRat (372287) 1000000))⟩,
    ⟨345, true, ((mkRat (376309) 1000000))⟩,
    ⟨357, true, ((mkRat (89591) 250000))⟩,
    ⟨457, true, ((mkRat (361541) 1000000))⟩,
    ⟨35, true, ((mkRat (105719) 500000))⟩,
    ⟨57, true, ((mkRat (92) 625))⟩,
    ⟨59, true, ((mkRat (74559) 500000))⟩,
    ⟨359, true, ((mkRat (169239) 1000000))⟩,
    ⟨458, true, ((mkRat (6339) 31250))⟩,
    ⟨356, true, ((mkRat (5837) 31250))⟩,
    ⟨678, true, ((mkRat (145247) 1000000))⟩,
    ⟨489, true, ((mkRat (2431) 12500))⟩,
    ⟨467, true, ((mkRat (47059) 250000))⟩,
    ⟨456, true, ((mkRat (127379) 1000000))⟩,
    ⟨67, true, ((mkRat (94629) 500000))⟩,
    ⟨689, true, ((mkRat (110579) 1000000))⟩,
    ⟨479, true, ((mkRat (34501) 200000))⟩,
    ⟨345, false, ((mkRat (684707) 1000000))⟩,
    ⟨46, true, ((mkRat (313379) 1000000))⟩,
    ⟨48, true, ((mkRat (24303) 62500))⟩,
    ⟨78, true, ((mkRat (85501) 200000))⟩,
    ⟨89, true, ((mkRat (194933) 500000))⟩,
    ⟨345, true, ((mkRat (407163) 1000000))⟩,
    ⟨347, true, ((mkRat (71701) 200000))⟩,
    ⟨348, true, ((mkRat (1189) 3125))⟩,
    ⟨357, true, ((mkRat (45911) 125000))⟩,
    ⟨368, true, ((mkRat (296579) 1000000))⟩,
    ⟨457, true, ((mkRat (81723) 200000))⟩,
    ⟨35, false, ((mkRat (244491) 500000))⟩,
    ⟨469, true, ((mkRat (47357) 500000))⟩,
    ⟨36, false, ((mkRat (275013) 500000))⟩,
    ⟨568, true, ((mkRat (19609) 200000))⟩,
    ⟨39, false, ((mkRat (456739) 1000000))⟩,
    ⟨489, true, ((mkRat (98179) 500000))⟩,
    ⟨356, false, ((mkRat (173963) 500000))⟩,
    ⟨579, true, ((mkRat (106467) 1000000))⟩,
    ⟨359, true, ((mkRat (34029) 200000))⟩,
    ⟨36, true, ((mkRat (343493) 1000000))⟩,
    ⟨69, true, ((mkRat (190163) 1000000))⟩,
    ⟨356, true, ((mkRat (189609) 1000000))⟩,
    ⟨368, false, ((mkRat (239291) 500000))⟩,
    ⟨38, true, ((mkRat (45817) 62500))⟩,
    ⟨46, false, ((mkRat (271707) 500000))⟩,
    ⟨89, true, ((mkRat (196871) 500000))⟩,
    ⟨345, true, ((mkRat (102497) 250000))⟩,
    ⟨348, true, ((mkRat (191179) 500000))⟩,
    ⟨357, true, ((mkRat (92403) 250000))⟩,
    ⟨35, true, ((mkRat (215709) 1000000))⟩,
    ⟨59, true, ((mkRat (30263) 200000))⟩,
    ⟨39, true, ((mkRat (110377) 500000))⟩,
    ⟨359, true, ((mkRat (85853) 500000))⟩,
    ⟨458, true, ((mkRat (13123) 62500))⟩,
    ⟨57, true, ((mkRat (31291) 200000))⟩,
    ⟨356, true, ((mkRat (190039) 1000000))⟩,
    ⟨678, true, ((mkRat (19737) 125000))⟩,
    ⟨489, true, ((mkRat (221483) 1000000))⟩,
    ⟨467, true, ((mkRat (193259) 1000000))⟩,
    ⟨456, true, ((mkRat (1351) 10000))⟩,
    ⟨67, true, ((mkRat (38897) 200000))⟩,
    ⟨689, true, ((mkRat (14909) 125000))⟩,
    ⟨479, true, ((mkRat (87613) 500000))⟩,
    ⟨345, false, ((mkRat (170109) 250000))⟩,
    ⟨37, true, ((mkRat (203377) 500000))⟩,
    ⟨46, true, ((mkRat (3211) 10000))⟩,
    ⟨48, true, ((mkRat (6187) 15625))⟩,
    ⟨47, true, ((mkRat (177211) 250000))⟩,
    ⟨89, true, ((mkRat (80487) 200000))⟩,
    ⟨345, true, ((mkRat (418139) 1000000))⟩,
    ⟨347, true, ((mkRat (180613) 500000))⟩,
    ⟨348, true, ((mkRat (407483) 1000000))⟩,
    ⟨357, true, ((mkRat (371173) 1000000))⟩,
    ⟨368, true, ((mkRat (38159) 125000))⟩,
    ⟨457, true, ((mkRat (421359) 1000000))⟩,
    ⟨35, false, ((mkRat (239003) 500000))⟩,
    ⟨469, true, ((mkRat (1193) 12500))⟩,
    ⟨36, false, ((mkRat (541333) 1000000))⟩,
    ⟨568, true, ((mkRat (19781) 200000))⟩,
    ⟨39, false, ((mkRat (44417) 100000))⟩,
    ⟨356, false, ((mkRat (34013) 100000))⟩,
    ⟨579, true, ((mkRat (1673) 15625))⟩,
    ⟨359, true, ((mkRat (17179) 100000))⟩,
    ⟨36, true, ((mkRat (43599) 125000))⟩,
    ⟨69, true, ((mkRat (47799) 250000))⟩,
    ⟨356, true, ((mkRat (190929) 1000000))⟩,
    ⟨368, false, ((mkRat (19087) 40000))⟩,
    ⟨38, true, ((mkRat (93383) 125000))⟩,
    ⟨46, false, ((mkRat (108331) 200000))⟩,
    ⟨89, true, ((mkRat (100867) 250000))⟩,
    ⟨345, true, ((mkRat (419029) 1000000))⟩,
    ⟨357, true, ((mkRat (185931) 500000))⟩,
    ⟨35, true, ((mkRat (217319) 1000000))⟩,
    ⟨59, true, ((mkRat (9499) 62500))⟩,
    ⟨39, true, ((mkRat (111313) 500000))⟩,
    ⟨458, true, ((mkRat (54137) 250000))⟩,
    ⟨57, true, ((mkRat (20137) 125000))⟩,
    ⟨356, true, ((mkRat (95529) 500000))⟩,
    ⟨467, true, ((mkRat (39781) 200000))⟩,
    ⟨678, true, ((mkRat (82299) 500000))⟩,
    ⟨489, true, ((mkRat (229787) 1000000))⟩,
    ⟨456, true, ((mkRat (138579) 1000000))⟩,
    ⟨67, true, ((mkRat (24589) 125000))⟩,
    ⟨689, true, ((mkRat (62721) 500000))⟩,
    ⟨479, true, ((mkRat (89591) 500000))⟩,
    ⟨345, false, ((mkRat (339413) 500000))⟩,
    ⟨37, true, ((mkRat (204313) 500000))⟩,
    ⟨46, true, ((mkRat (324579) 1000000))⟩,
    ⟨48, true, ((mkRat (100637) 250000))⟩,
    ⟨47, true, ((mkRat (180049) 250000))⟩,
    ⟨89, true, ((mkRat (204819) 500000))⟩,
    ⟨347, true, ((mkRat (182591) 500000))⟩,
    ⟨348, true, ((mkRat (415787) 1000000))⟩,
    ⟨368, true, ((mkRat (155721) 500000))⟩,
    ⟨457, true, ((mkRat (107621) 250000))⟩,
    ⟨469, true, ((mkRat (95767) 1000000))⟩,
    ⟨36, false, ((mkRat (535163) 1000000))⟩,
    ⟨568, true, ((mkRat (24879) 250000))⟩,
    ⟨39, false, ((mkRat (436967) 1000000))⟩,
    ⟨356, false, ((mkRat (13417) 40000))⟩,
    ⟨579, true, ((mkRat (107797) 1000000))⟩,
    ⟨359, true, ((mkRat (34499) 200000))⟩,
    ⟨36, true, ((mkRat (43901) 125000))⟩,
    ⟨69, true, ((mkRat (2998) 15625))⟩,
    ⟨368, false, ((mkRat (19047) 40000))⟩,
    ⟨38, true, ((mkRat (15113) 20000))⟩,
    ⟨46, false, ((mkRat (135163) 250000))⟩,
    ⟨89, true, ((mkRat (205157) 500000))⟩,
    ⟨357, true, ((mkRat (93323) 250000))⟩,
    ⟨35, true, ((mkRat (109069) 500000))⟩,
    ⟨59, true, ((mkRat (76191) 500000))⟩,
    ⟨39, true, ((mkRat (8951) 40000))⟩,
    ⟨57, true, ((mkRat (163979) 1000000))⟩,
    ⟨467, true, ((mkRat (203399) 1000000))⟩,
    ⟨678, true, ((mkRat (1353) 8000))⟩,
    ⟨489, true, ((mkRat (235031) 1000000))⟩,
    ⟨689, true, ((mkRat (128163) 1000000))⟩,
    ⟨356, true, ((mkRat (95997) 500000))⟩,
    ⟨456, true, ((mkRat (141333) 1000000))⟩,
    ⟨67, true, ((mkRat (49529) 250000))⟩,
    ⟨479, true, ((mkRat (181127) 1000000))⟩,
    ⟨345, false, ((mkRat (678007) 1000000))⟩,
    ⟨37, true, ((mkRat (16391) 40000))⟩,
    ⟨46, true, ((mkRat (327333) 1000000))⟩,
    ⟨47, true, ((mkRat (45553) 62500))⟩,
    ⟨89, true, ((mkRat (82607) 200000))⟩,
    ⟨347, true, ((mkRat (367127) 1000000))⟩,
    ⟨348, true, ((mkRat (421031) 1000000))⟩,
    ⟨368, true, ((mkRat (314163) 1000000))⟩,
    ⟨469, true, ((mkRat (48013) 500000))⟩,
    ⟨36, false, ((mkRat (266221) 500000))⟩,
    ⟨67, false, ((mkRat (172951) 500000))⟩,
    ⟨568, true, ((mkRat (19957) 200000))⟩,
    ⟨39, false, ((mkRat (43357) 100000))⟩,
    ⟨356, false, ((mkRat (33327) 100000))⟩,
    ⟨579, true, ((mkRat (108159) 1000000))⟩,
    ⟨359, true, ((mkRat (2163) 12500))⟩,
    ⟨36, true, ((mkRat (176377) 500000))⟩,
    ⟨69, true, ((mkRat (96189) 500000))⟩,
    ⟨368, false, ((mkRat (237867) 500000))⟩,
    ⟨38, true, ((mkRat (759917) 1000000))⟩,
    ⟨46, false, ((mkRat (539887) 1000000))⟩,
    ⟨89, true, ((mkRat (413541) 1000000))⟩,
    ⟨357, true, ((mkRat (374199) 1000000))⟩,
    ⟨35, true, ((mkRat (218713) 1000000))⟩,
    ⟨39, true, ((mkRat (44869) 200000))⟩,
    ⟨57, true, ((mkRat (165453) 1000000))⟩,
    ⟨467, true, ((mkRat (206127) 1000000))⟩,
    ⟨456, true, ((mkRat (143427) 1000000))⟩,
    ⟨678, true, ((mkRat (42801) 250000))⟩,
    ⟨489, true, ((mkRat (47513) 200000))⟩,
    ⟨689, true, ((mkRat (8123) 62500))⟩,
    ⟨356, true, ((mkRat (1927) 10000))⟩,
    ⟨67, true, ((mkRat (24853) 125000))⟩,
    ⟨479, true, ((mkRat (182503) 1000000))⟩,
    ⟨37, true, ((mkRat (82069) 200000))⟩,
    ⟨46, true, ((mkRat (329427) 1000000))⟩,
    ⟨46, false, ((mkRat (537889) 1000000))⟩,
    ⟨47, true, ((mkRat (367189) 500000))⟩,
    ⟨89, true, ((mkRat (207673) 500000))⟩,
    ⟨347, true, ((mkRat (368503) 1000000))⟩,
    ⟨348, true, ((mkRat (84713) 200000))⟩,
    ⟨368, true, ((mkRat (4937) 15625))⟩,
    ⟨36, false, ((mkRat (530637) 1000000))⟩,
    ⟨67, false, ((mkRat (43067) 125000))⟩,
    ⟨568, true, ((mkRat (24991) 250000))⟩,
    ⟨39, false, ((mkRat (431259) 1000000))⟩,
    ⟨35, true, ((mkRat (8781) 40000))⟩,
    ⟨59, true, ((mkRat (153253) 1000000))⟩,
    ⟨356, false, ((mkRat (165533) 500000))⟩,
    ⟨579, true, ((mkRat (54237) 500000))⟩,
    ⟨359, true, ((mkRat (86669) 500000))⟩,
    ⟨36, true, ((mkRat (354367) 1000000))⟩,
    ⟨69, true, ((mkRat (96439) 500000))⟩,
    ⟨368, false, ((mkRat (475441) 1000000))⟩,
    ⟨345, false, ((mkRat (33831) 50000))⟩,
    ⟨38, true, ((mkRat (152667) 200000))⟩,
    ⟨89, true, ((mkRat (207923) 500000))⟩,
    ⟨357, true, ((mkRat (93703) 250000))⟩,
    ⟨35, true, ((mkRat (54951) 250000))⟩,
    ⟨39, true, ((mkRat (224803) 1000000))⟩,
    ⟨57, true, ((mkRat (83517) 500000))⟩,
    ⟨467, true, ((mkRat (208053) 1000000))⟩,
    ⟨456, true, ((mkRat (145081) 1000000))⟩,
    ⟨678, true, ((mkRat (173001) 1000000))⟩,
    ⟨489, true, ((mkRat (47867) 200000))⟩,
    ⟨689, true, ((mkRat (131269) 1000000))⟩,
    ⟨356, true, ((mkRat (773) 4000))⟩,
    ⟨67, true, ((mkRat (99819) 500000))⟩,
    ⟨479, true, ((mkRat (183301) 1000000))⟩,
    ⟨37, true, ((mkRat (410803) 1000000))⟩,
    ⟨46, true, ((mkRat (331081) 1000000))⟩,
    ⟨457, false, ((mkRat (341403) 500000))⟩,
    ⟨46, false, ((mkRat (535149) 1000000))⟩,
    ⟨47, true, ((mkRat (184693) 250000))⟩,
    ⟨89, true, ((mkRat (417147) 1000000))⟩,
    ⟨347, true, ((mkRat (369301) 1000000))⟩,
    ⟨348, true, ((mkRat (85067) 200000))⟩,
    ⟨368, true, ((mkRat (317269) 1000000))⟩,
    ⟨36, false, ((mkRat (66167) 125000))⟩,
    ⟨67, false, ((mkRat (171773) 500000))⟩,
    ⟨568, true, ((mkRat (100093) 1000000))⟩,
    ⟨39, false, ((mkRat (214729) 500000))⟩,
    ⟨35, true, ((mkRat (22093) 100000))⟩,
    ⟨59, true, ((mkRat (38531) 250000))⟩,
    ⟨356, false, ((mkRat (65839) 200000))⟩,
    ⟨579, true, ((mkRat (27173) 250000))⟩,
    ⟨359, true, ((mkRat (173553) 1000000))⟩,
    ⟨36, true, ((mkRat (35607) 100000))⟩,
    ⟨69, true, ((mkRat (96741) 500000))⟩,
    ⟨368, false, ((mkRat (47523) 100000))⟩,
    ⟨345, false, ((mkRat (135043) 200000))⟩,
    ⟨38, true, ((mkRat (766339) 1000000))⟩,
    ⟨89, true, ((mkRat (417751) 1000000))⟩,
    ⟨357, true, ((mkRat (75049) 200000))⟩,
    ⟨35, true, ((mkRat (110613) 500000))⟩,
    ⟨39, true, ((mkRat (45041) 200000))⟩,
    ⟨57, true, ((mkRat (168507) 1000000))⟩,
    ⟨467, true, ((mkRat (209579) 1000000))⟩,
    ⟨456, true, ((mkRat (146359) 1000000))⟩,
    ⟨678, true, ((mkRat (174461) 1000000))⟩,
    ⟨489, true, ((mkRat (240751) 1000000))⟩,
    ⟨689, true, ((mkRat (132363) 1000000))⟩,
    ⟨356, true, ((mkRat (96859) 500000))⟩,
    ⟨67, true, ((mkRat (100183) 500000))⟩,
    ⟨479, true, ((mkRat (183911) 1000000))⟩,
    ⟨37, true, ((mkRat (82241) 200000))⟩,
    ⟨46, true, ((mkRat (332359) 1000000))⟩,
    ⟨457, false, ((mkRat (681333) 1000000))⟩,
    ⟨46, false, ((mkRat (106579) 200000))⟩,
    ⟨47, true, ((mkRat (23197) 31250))⟩,
    ⟨89, true, ((mkRat (83769) 200000))⟩,
    ⟨347, true, ((mkRat (369911) 1000000))⟩,
    ⟨348, true, ((mkRat (426751) 1000000))⟩,
    ⟨368, true, ((mkRat (318363) 1000000))⟩,
    ⟨36, false, ((mkRat (264121) 500000))⟩,
    ⟨67, false, ((mkRat (42839) 125000))⟩,
    ⟨568, true, ((mkRat (100201) 1000000))⟩,
    ⟨39, false, ((mkRat (5347) 12500))⟩,
    ⟨35, true, ((mkRat (222161) 1000000))⟩,
    ⟨59, true, ((mkRat (154881) 1000000))⟩,
    ⟨356, false, ((mkRat (81909) 250000))⟩,
    ⟨579, true, ((mkRat (21773) 200000))⟩,
    ⟨359, true, ((mkRat (173721) 1000000))⟩,
    ⟨36, true, ((mkRat (357603) 1000000))⟩,
    ⟨69, true, ((mkRat (194069) 1000000))⟩,
    ⟨368, false, ((mkRat (237527) 500000))⟩,
    ⟨345, false, ((mkRat (10531) 15625))⟩,
    ⟨38, true, ((mkRat (384483) 500000))⟩,
    ⟨89, true, ((mkRat (52429) 125000))⟩,
    ⟨357, true, ((mkRat (187793) 500000))⟩,
    ⟨35, true, ((mkRat (222429) 1000000))⟩,
    ⟨39, true, ((mkRat (56389) 250000))⟩,
    ⟨57, true, ((mkRat (169747) 1000000))⟩,
    ⟨467, true, ((mkRat (3294) 15625))⟩,
    ⟨456, true, ((mkRat (73699) 500000))⟩,
    ⟨689, true, ((mkRat (66691) 500000))⟩,
    ⟨356, true, ((mkRat (194123) 1000000))⟩,
    ⟨67, true, ((mkRat (200987) 1000000))⟩,
    ⟨479, true, ((mkRat (184401) 1000000))⟩,
    ⟨37, true, ((mkRat (102889) 250000))⟩,
    ⟨46, true, ((mkRat (166699) 500000))⟩,
    ⟨457, false, ((mkRat (680093) 1000000))⟩,
    ⟨46, false, ((mkRat (531037) 1000000))⟩,
    ⟨89, true, ((mkRat (420451) 1000000))⟩,
    ⟨347, true, ((mkRat (370401) 1000000))⟩,
    ⟨368, true, ((mkRat (159691) 500000))⟩,
    ⟨36, false, ((mkRat (527223) 1000000))⟩,
    ⟨67, false, ((mkRat (170969) 500000))⟩,
    ⟨39, false, ((mkRat (213077) 500000))⟩,
    ⟨35, true, ((mkRat (223207) 1000000))⟩,
    ⟨59, true, ((mkRat (77763) 500000))⟩,
    ⟨356, false, ((mkRat (5098) 15625))⟩,
    ⟨579, true, ((mkRat (54503) 500000))⟩,
    ⟨359, true, ((mkRat (34773) 200000))⟩,
    ⟨36, true, ((mkRat (89723) 250000))⟩,
    ⟨69, true, ((mkRat (97283) 500000))⟩,
    ⟨345, false, ((mkRat (336469) 500000))⟩,
    ⟨38, true, ((mkRat (385637) 500000))⟩,
    ⟨89, true, ((mkRat (105237) 250000))⟩,
    ⟨357, true, ((mkRat (375871) 1000000))⟩,
    ⟨35, true, ((mkRat (223433) 1000000))⟩,
    ⟨39, true, ((mkRat (45173) 200000))⟩,
    ⟨57, true, ((mkRat (21353) 125000))⟩,
    ⟨467, true, ((mkRat (211883) 1000000))⟩,
    ⟨456, true, ((mkRat (29661) 200000))⟩,
    ⟨489, true, ((mkRat (60829) 250000))⟩,
    ⟨689, true, ((mkRat (33581) 250000))⟩,
    ⟨67, true, ((mkRat (50379) 250000))⟩,
    ⟨46, true, ((mkRat (66861) 200000))⟩,
    ⟨46, false, ((mkRat (529441) 1000000))⟩,
    ⟨47, true, ((mkRat (93463) 125000))⟩,
    ⟨89, true, ((mkRat (42189) 100000))⟩,
    ⟨348, true, ((mkRat (107329) 250000))⟩,
    ⟨368, true, ((mkRat (80081) 250000))⟩,
    ⟨457, true, ((mkRat (113297) 250000))⟩,
    ⟨36, false, ((mkRat (526281) 1000000))⟩,
    ⟨39, false, ((mkRat (84943) 200000))⟩,
    ⟨35, true, ((mkRat (112053) 500000))⟩]
theorem bittt_node_rmmppmmmmpmpStage0Records_eq : bittt_node_rmmppmmmmpmpStage0Records = bittt_node_rmmppmmmmpmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmmmmpmpStage0Area0_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area1_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area2_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area3_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area4_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area5_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area6_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area7_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area8_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area9_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area10_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area11_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area12_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area13_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area14_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area15_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area16_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area17_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area18_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area19_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area20_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area21_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area22_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area23_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area24_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area25_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area26_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area27_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area28_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area29_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area30_checked :
    bittt_node_rmmppmmmmpmpStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records (360,4) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Area_checked :
    bittt_node_rmmppmmmmpmpStage0.area.check .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmmmmpmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 4)] bittt_node_rmmppmmmmpmpStage0Records_eq (by decide +kernel) bittt_node_rmmppmmmmpmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmpStage0Area0_checked, bittt_node_rmmppmmmmpmpStage0Area1_checked, bittt_node_rmmppmmmmpmpStage0Area2_checked, bittt_node_rmmppmmmmpmpStage0Area3_checked, bittt_node_rmmppmmmmpmpStage0Area4_checked, bittt_node_rmmppmmmmpmpStage0Area5_checked, bittt_node_rmmppmmmmpmpStage0Area6_checked, bittt_node_rmmppmmmmpmpStage0Area7_checked, bittt_node_rmmppmmmmpmpStage0Area8_checked, bittt_node_rmmppmmmmpmpStage0Area9_checked, bittt_node_rmmppmmmmpmpStage0Area10_checked, bittt_node_rmmppmmmmpmpStage0Area11_checked, bittt_node_rmmppmmmmpmpStage0Area12_checked, bittt_node_rmmppmmmmpmpStage0Area13_checked, bittt_node_rmmppmmmmpmpStage0Area14_checked, bittt_node_rmmppmmmmpmpStage0Area15_checked, bittt_node_rmmppmmmmpmpStage0Area16_checked, bittt_node_rmmppmmmmpmpStage0Area17_checked, bittt_node_rmmppmmmmpmpStage0Area18_checked, bittt_node_rmmppmmmmpmpStage0Area19_checked, bittt_node_rmmppmmmmpmpStage0Area20_checked, bittt_node_rmmppmmmmpmpStage0Area21_checked, bittt_node_rmmppmmmmpmpStage0Area22_checked, bittt_node_rmmppmmmmpmpStage0Area23_checked, bittt_node_rmmppmmmmpmpStage0Area24_checked, bittt_node_rmmppmmmmpmpStage0Area25_checked, bittt_node_rmmppmmmmpmpStage0Area26_checked, bittt_node_rmmppmmmmpmpStage0Area27_checked, bittt_node_rmmppmmmmpmpStage0Area28_checked, bittt_node_rmmppmmmmpmpStage0Area29_checked, bittt_node_rmmppmmmmpmpStage0Area30_checked]

theorem bittt_node_rmmppmmmmpmpStage0Factors0_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Factors1_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Factors2_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage0.coordinate.factors (16,4)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Factors_checked : bittt_node_rmmppmmmmpmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmpStage0Factors0_checked, bittt_node_rmmppmmmmpmpStage0Factors1_checked, bittt_node_rmmppmmmmpmpStage0Factors2_checked]

def bittt_node_rmmppmmmmpmpStage0CutData1 : List Cut := (bittt_node_rmmppmmmmpmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppmmmmpmpStage0CutBox1 : Box := [((mkRat (462143) 1000000), (mkRat (446233) 500000)), ((mkRat (221083) 500000), (mkRat (223131) 250000)), ((mkRat (104191) 1000000), (mkRat (26291) 125000)), ((mkRat (104191) 1000000), (mkRat (98739) 250000)), ((mkRat (58727) 500000), (mkRat (10391) 50000)), ((mkRat (234713) 1000000), (mkRat (251471) 500000)), ((mkRat (74483) 200000), (mkRat (301727) 500000)), ((mkRat (41721) 100000), (mkRat (656899) 1000000)), ((mkRat (12576) 15625), 1), ((mkRat (34297) 62500), (mkRat (880153) 1000000)), ((mkRat (7293) 12500), (mkRat (880157) 1000000)), ((mkRat (227069) 250000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (122379) 200000))]
theorem bittt_node_rmmppmmmmpmpStage0Cut1_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0CutData1 = some bittt_node_rmmppmmmmpmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0CutData2 : List Cut := (bittt_node_rmmppmmmmpmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppmmmmpmpStage0CutBox2 : Box := [((mkRat (231169) 500000), (mkRat (446233) 500000)), ((mkRat (221083) 500000), (mkRat (223131) 250000)), ((mkRat (104191) 1000000), (mkRat (26291) 125000)), ((mkRat (104191) 1000000), (mkRat (98739) 250000)), ((mkRat (117517) 1000000), (mkRat (10391) 50000)), ((mkRat (4727) 20000), (mkRat (251471) 500000)), ((mkRat (74483) 200000), (mkRat (301727) 500000)), ((mkRat (417837) 1000000), (mkRat (656899) 1000000)), ((mkRat (12576) 15625), 1), ((mkRat (34297) 62500), (mkRat (880153) 1000000)), ((mkRat (7293) 12500), (mkRat (880157) 1000000)), ((mkRat (227069) 250000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (122379) 200000))]
theorem bittt_node_rmmppmmmmpmpStage0Cut2_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage0CutBox1 bittt_node_rmmppmmmmpmpStage0CutData2 = some bittt_node_rmmppmmmmpmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0CutData3 : List Cut := (bittt_node_rmmppmmmmpmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppmmmmpmpStage0CutBox3 : Box := [((mkRat (231169) 500000), (mkRat (446233) 500000)), ((mkRat (221083) 500000), (mkRat (223131) 250000)), ((mkRat (104191) 1000000), (mkRat (42001) 200000)), ((mkRat (104191) 1000000), (mkRat (98739) 250000)), ((mkRat (117517) 1000000), (mkRat (207601) 1000000)), ((mkRat (4727) 20000), (mkRat (251471) 500000)), ((mkRat (377839) 1000000), (mkRat (301727) 500000)), ((mkRat (417837) 1000000), (mkRat (130641) 200000)), ((mkRat (12576) 15625), 1), ((mkRat (34297) 62500), (mkRat (880153) 1000000)), ((mkRat (7293) 12500), (mkRat (880157) 1000000)), ((mkRat (227069) 250000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (9476) 15625))]
theorem bittt_node_rmmppmmmmpmpStage0Cut3_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage0CutBox2 bittt_node_rmmppmmmmpmpStage0CutData3 = some bittt_node_rmmppmmmmpmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0CutData4 : List Cut := (bittt_node_rmmppmmmmpmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppmmmmpmpStage0CutBox4 : Box := [((mkRat (231169) 500000), (mkRat (446233) 500000)), ((mkRat (221423) 500000), (mkRat (446233) 500000)), ((mkRat (104191) 1000000), (mkRat (42001) 200000)), ((mkRat (104191) 1000000), (mkRat (98739) 250000)), ((mkRat (117517) 1000000), (mkRat (207601) 1000000)), ((mkRat (4727) 20000), (mkRat (3077) 6250)), ((mkRat (377839) 1000000), (mkRat (30023) 50000)), ((mkRat (417837) 1000000), (mkRat (130641) 200000)), ((mkRat (12576) 15625), 1), ((mkRat (34297) 62500), (mkRat (880153) 1000000)), ((mkRat (7293) 12500), (mkRat (880157) 1000000)), ((mkRat (181711) 200000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (9476) 15625))]
theorem bittt_node_rmmppmmmmpmpStage0Cut4_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage0CutBox3 bittt_node_rmmppmmmmpmpStage0CutData4 = some bittt_node_rmmppmmmmpmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0CutData5 : List Cut := (bittt_node_rmmppmmmmpmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppmmmmpmpStage0CutBox5 : Box := [((mkRat (231169) 500000), (mkRat (446233) 500000)), ((mkRat (221423) 500000), (mkRat (446233) 500000)), ((mkRat (20841) 200000), (mkRat (42001) 200000)), ((mkRat (20841) 200000), (mkRat (98739) 250000)), ((mkRat (117517) 1000000), (mkRat (207601) 1000000)), ((mkRat (4727) 20000), (mkRat (3077) 6250)), ((mkRat (377839) 1000000), (mkRat (30023) 50000)), ((mkRat (417837) 1000000), (mkRat (130641) 200000)), ((mkRat (804879) 1000000), 1), ((mkRat (34297) 62500), (mkRat (880153) 1000000)), ((mkRat (583461) 1000000), (mkRat (880147) 1000000)), ((mkRat (181711) 200000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343887) 1000000), (mkRat (9476) 15625))]
theorem bittt_node_rmmppmmmmpmpStage0Cut5_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage0CutBox4 bittt_node_rmmppmmmmpmpStage0CutData5 = some bittt_node_rmmppmmmmpmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0CutData6 : List Cut := (bittt_node_rmmppmmmmpmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppmmmmpmpStage0CutBox6 : Box := [((mkRat (464643) 1000000), (mkRat (892427) 1000000)), ((mkRat (221423) 500000), (mkRat (446233) 500000)), ((mkRat (20841) 200000), (mkRat (42001) 200000)), ((mkRat (20841) 200000), (mkRat (98739) 250000)), ((mkRat (117517) 1000000), (mkRat (207601) 1000000)), ((mkRat (14791) 62500), (mkRat (3077) 6250)), ((mkRat (377839) 1000000), (mkRat (30023) 50000)), ((mkRat (417837) 1000000), (mkRat (130641) 200000)), ((mkRat (804879) 1000000), 1), ((mkRat (552641) 1000000), (mkRat (880153) 1000000)), ((mkRat (583461) 1000000), (mkRat (880147) 1000000)), ((mkRat (181711) 200000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343903) 1000000), (mkRat (9476) 15625))]
theorem bittt_node_rmmppmmmmpmpStage0Cut6_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage0CutBox5 bittt_node_rmmppmmmmpmpStage0CutData6 = some bittt_node_rmmppmmmmpmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0CutData7 : List Cut := (bittt_node_rmmppmmmmpmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppmmmmpmpStage0CutBox7 : Box := [((mkRat (464643) 1000000), (mkRat (892427) 1000000)), ((mkRat (221423) 500000), (mkRat (446233) 500000)), ((mkRat (20841) 200000), (mkRat (42001) 200000)), ((mkRat (20841) 200000), (mkRat (98739) 250000)), ((mkRat (5883) 50000), (mkRat (207601) 1000000)), ((mkRat (14791) 62500), (mkRat (3077) 6250)), ((mkRat (378269) 1000000), (mkRat (30023) 50000)), ((mkRat (210953) 500000), (mkRat (652381) 1000000)), ((mkRat (804879) 1000000), 1), ((mkRat (552641) 1000000), (mkRat (880153) 1000000)), ((mkRat (583461) 1000000), (mkRat (880147) 1000000)), ((mkRat (181711) 200000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343903) 1000000), (mkRat (121237) 200000))]
theorem bittt_node_rmmppmmmmpmpStage0Cut7_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage0CutBox6 bittt_node_rmmppmmmmpmpStage0CutData7 = some bittt_node_rmmppmmmmpmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0CutData8 : List Cut := (bittt_node_rmmppmmmmpmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppmmmmpmpStage0CutBox8 : Box := [((mkRat (464643) 1000000), (mkRat (892427) 1000000)), ((mkRat (221423) 500000), (mkRat (446233) 500000)), ((mkRat (20841) 200000), (mkRat (209809) 1000000)), ((mkRat (20841) 200000), (mkRat (98739) 250000)), ((mkRat (5883) 50000), (mkRat (51887) 250000)), ((mkRat (14791) 62500), (mkRat (246147) 500000)), ((mkRat (378269) 1000000), (mkRat (599907) 1000000)), ((mkRat (210953) 500000), (mkRat (652381) 1000000)), ((mkRat (804879) 1000000), 1), ((mkRat (552641) 1000000), (mkRat (880153) 1000000)), ((mkRat (583461) 1000000), (mkRat (880147) 1000000)), ((mkRat (908741) 1000000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343903) 1000000), (mkRat (121237) 200000))]
theorem bittt_node_rmmppmmmmpmpStage0Cut8_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage0CutBox7 bittt_node_rmmppmmmmpmpStage0CutData8 = some bittt_node_rmmppmmmmpmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0CutData9 : List Cut := (bittt_node_rmmppmmmmpmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppmmmmpmpStage0CutBox9 : Box := [((mkRat (464643) 1000000), (mkRat (446201) 500000)), ((mkRat (22163) 50000), (mkRat (892427) 1000000)), ((mkRat (20841) 200000), (mkRat (209809) 1000000)), ((mkRat (20841) 200000), (mkRat (98739) 250000)), ((mkRat (5883) 50000), (mkRat (51887) 250000)), ((mkRat (14791) 62500), (mkRat (246147) 500000)), ((mkRat (378269) 1000000), (mkRat (599907) 1000000)), ((mkRat (210953) 500000), (mkRat (652381) 1000000)), ((mkRat (805291) 1000000), 1), ((mkRat (69119) 125000), (mkRat (880153) 1000000)), ((mkRat (583461) 1000000), (mkRat (880147) 1000000)), ((mkRat (908741) 1000000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343903) 1000000), (mkRat (121237) 200000))]
theorem bittt_node_rmmppmmmmpmpStage0Cut9_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage0CutBox8 bittt_node_rmmppmmmmpmpStage0CutData9 = some bittt_node_rmmppmmmmpmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0CutData10 : List Cut := (bittt_node_rmmppmmmmpmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppmmmmpmpStage0CutBox10 : Box := [((mkRat (29067) 62500), (mkRat (446201) 500000)), ((mkRat (22163) 50000), (mkRat (892427) 1000000)), ((mkRat (20841) 200000), (mkRat (209809) 1000000)), ((mkRat (20841) 200000), (mkRat (98739) 250000)), ((mkRat (117777) 1000000), (mkRat (51887) 250000)), ((mkRat (59443) 250000), (mkRat (246147) 500000)), ((mkRat (378269) 1000000), (mkRat (599907) 1000000)), ((mkRat (423029) 1000000), (mkRat (652147) 1000000)), ((mkRat (805291) 1000000), 1), ((mkRat (69119) 125000), (mkRat (880153) 1000000)), ((mkRat (583461) 1000000), (mkRat (880147) 1000000)), ((mkRat (908741) 1000000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343903) 1000000), (mkRat (121237) 200000))]
theorem bittt_node_rmmppmmmmpmpStage0Cut10_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage0CutBox9 bittt_node_rmmppmmmmpmpStage0CutData10 = some bittt_node_rmmppmmmmpmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0CutData11 : List Cut := (bittt_node_rmmppmmmmpmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppmmmmpmpStage0CutBox11 : Box := [((mkRat (29067) 62500), (mkRat (446201) 500000)), ((mkRat (22163) 50000), (mkRat (892427) 1000000)), ((mkRat (20841) 200000), (mkRat (26189) 125000)), ((mkRat (20841) 200000), (mkRat (98739) 250000)), ((mkRat (117777) 1000000), (mkRat (207399) 1000000)), ((mkRat (59443) 250000), (mkRat (246147) 500000)), ((mkRat (189193) 500000), (mkRat (599907) 1000000)), ((mkRat (423029) 1000000), (mkRat (652147) 1000000)), ((mkRat (805291) 1000000), 1), ((mkRat (69119) 125000), (mkRat (880153) 1000000)), ((mkRat (583461) 1000000), (mkRat (880147) 1000000)), ((mkRat (908999) 1000000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343903) 1000000), (mkRat (9469) 15625))]
theorem bittt_node_rmmppmmmmpmpStage0Cut11_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage0CutBox10 bittt_node_rmmppmmmmpmpStage0CutData11 = some bittt_node_rmmppmmmmpmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage0CutData12 : List Cut := (bittt_node_rmmppmmmmpmpStage0.coordinate.updates.drop 55).take 3
def bittt_node_rmmppmmmmpmpStage0CutBox12 : Box := [((mkRat (29067) 62500), (mkRat (446201) 500000)), ((mkRat (22163) 50000), (mkRat (446201) 500000)), ((mkRat (20841) 200000), (mkRat (26189) 125000)), ((mkRat (20841) 200000), (mkRat (98739) 250000)), ((mkRat (117777) 1000000), (mkRat (207399) 1000000)), ((mkRat (59443) 250000), (mkRat (492279) 1000000)), ((mkRat (189193) 500000), (mkRat (599757) 1000000)), ((mkRat (423029) 1000000), (mkRat (652147) 1000000)), ((mkRat (805291) 1000000), 1), ((mkRat (69119) 125000), (mkRat (880153) 1000000)), ((mkRat (583461) 1000000), (mkRat (880147) 1000000)), ((mkRat (908999) 1000000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343903) 1000000), (mkRat (9469) 15625))]
theorem bittt_node_rmmppmmmmpmpStage0Cut12_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage0CutBox11 bittt_node_rmmppmmmmpmpStage0CutData12 = some bittt_node_rmmppmmmmpmpStage0CutBox12 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppmmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0.coordinate.updates = some bittt_node_rmmppmmmmpmpStage0.coordinate.final := by
  let chunks := bittt_node_rmmppmmmmpmpStage0CutData1 ++ (bittt_node_rmmppmmmmpmpStage0CutData2 ++ (bittt_node_rmmppmmmmpmpStage0CutData3 ++ (bittt_node_rmmppmmmmpmpStage0CutData4 ++ (bittt_node_rmmppmmmmpmpStage0CutData5 ++ (bittt_node_rmmppmmmmpmpStage0CutData6 ++ (bittt_node_rmmppmmmmpmpStage0CutData7 ++ (bittt_node_rmmppmmmmpmpStage0CutData8 ++ (bittt_node_rmmppmmmmpmpStage0CutData9 ++ (bittt_node_rmmppmmmmpmpStage0CutData10 ++ (bittt_node_rmmppmmmmpmpStage0CutData11 ++ (bittt_node_rmmppmmmmpmpStage0CutData12)))))))))))
  have hUpdates : chunks = bittt_node_rmmppmmmmpmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppmmmmpmpStage0CutBox12 = bittt_node_rmmppmmmmpmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppmmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage0Input updates = some bittt_node_rmmppmmmmpmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppmmmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage0Cut11_checked (bittt_node_rmmppmmmmpmpStage0Cut12_checked)))))))))))))

theorem bittt_node_rmmppmmmmpmpStage0Coordinate_checked :
    bittt_node_rmmppmmmmpmpStage0.coordinate.check .bittt bittt_node_rmmppmmmmpmpStage0Input bittt_node_rmmppmmmmpmpStage0Facts6 bittt_node_rmmppmmmmpmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppmmmmpmpStage0Factors_checked bittt_node_rmmppmmmmpmpStage0Cuts_checked

theorem bittt_node_rmmppmmmmpmpStage0_checked : bittt_node_rmmppmmmmpmpStage0.check .bittt bittt_node_rmmppmmmmpmpStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppmmmmpmpStage0Signs_checked bittt_node_rmmppmmmmpmpStage0Area_checked (bittt_node_rmmppmmmmpmpStage0Records_eq ▸ bittt_node_rmmppmmmmpmpStage0Coordinate_checked)

def bittt_node_rmmppmmmmpmpStage1Input : Box := [((mkRat (29067) 62500), (mkRat (446201) 500000)), ((mkRat (22163) 50000), (mkRat (446201) 500000)), ((mkRat (20841) 200000), (mkRat (26189) 125000)), ((mkRat (20841) 200000), (mkRat (98739) 250000)), ((mkRat (117777) 1000000), (mkRat (207399) 1000000)), ((mkRat (59443) 250000), (mkRat (492279) 1000000)), ((mkRat (189193) 500000), (mkRat (599757) 1000000)), ((mkRat (423029) 1000000), (mkRat (652147) 1000000)), ((mkRat (805291) 1000000), 1), ((mkRat (69119) 125000), (mkRat (880153) 1000000)), ((mkRat (583461) 1000000), (mkRat (880147) 1000000)), ((mkRat (908999) 1000000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343903) 1000000), (mkRat (9469) 15625))]

def bittt_node_rmmppmmmmpmpStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmmppmmmmpmpStage1SignData1 : List SignStep := (bittt_node_rmmppmmmmpmpStage1.signs.drop 0).take 8
def bittt_node_rmmppmmmmpmpStage1Facts1 : List SFact := bittt_node_rmmppmmmmpmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpStage1Facts0
theorem bittt_node_rmmppmmmmpmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts0 bittt_node_rmmppmmmmpmpStage1SignData1 = some bittt_node_rmmppmmmmpmpStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1SignData2 : List SignStep := (bittt_node_rmmppmmmmpmpStage1.signs.drop 8).take 8
def bittt_node_rmmppmmmmpmpStage1Facts2 : List SFact := bittt_node_rmmppmmmmpmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpStage1Facts1
theorem bittt_node_rmmppmmmmpmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts1 bittt_node_rmmppmmmmpmpStage1SignData2 = some bittt_node_rmmppmmmmpmpStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1SignData3 : List SignStep := (bittt_node_rmmppmmmmpmpStage1.signs.drop 16).take 8
def bittt_node_rmmppmmmmpmpStage1Facts3 : List SFact := bittt_node_rmmppmmmmpmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpStage1Facts2
theorem bittt_node_rmmppmmmmpmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts2 bittt_node_rmmppmmmmpmpStage1SignData3 = some bittt_node_rmmppmmmmpmpStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1SignData4 : List SignStep := (bittt_node_rmmppmmmmpmpStage1.signs.drop 24).take 8
def bittt_node_rmmppmmmmpmpStage1Facts4 : List SFact := bittt_node_rmmppmmmmpmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpStage1Facts3
theorem bittt_node_rmmppmmmmpmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts3 bittt_node_rmmppmmmmpmpStage1SignData4 = some bittt_node_rmmppmmmmpmpStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1SignData5 : List SignStep := (bittt_node_rmmppmmmmpmpStage1.signs.drop 32).take 8
def bittt_node_rmmppmmmmpmpStage1Facts5 : List SFact := bittt_node_rmmppmmmmpmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpStage1Facts4
theorem bittt_node_rmmppmmmmpmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts4 bittt_node_rmmppmmmmpmpStage1SignData5 = some bittt_node_rmmppmmmmpmpStage1Facts5 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1SignData6 : List SignStep := (bittt_node_rmmppmmmmpmpStage1.signs.drop 40).take 1
def bittt_node_rmmppmmmmpmpStage1Facts6 : List SFact := bittt_node_rmmppmmmmpmpStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpStage1Facts5
theorem bittt_node_rmmppmmmmpmpStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts5 bittt_node_rmmppmmmmpmpStage1SignData6 = some bittt_node_rmmppmmmmpmpStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts0 bittt_node_rmmppmmmmpmpStage1.signs = some bittt_node_rmmppmmmmpmpStage1Facts6 := by
  let chunks := bittt_node_rmmppmmmmpmpStage1SignData1 ++ (bittt_node_rmmppmmmmpmpStage1SignData2 ++ (bittt_node_rmmppmmmmpmpStage1SignData3 ++ (bittt_node_rmmppmmmmpmpStage1SignData4 ++ (bittt_node_rmmppmmmmpmpStage1SignData5 ++ (bittt_node_rmmppmmmmpmpStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmmppmmmmpmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts0 steps = some bittt_node_rmmppmmmmpmpStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmmppmmmmpmpStage1Signs1_checked (replaySigns_compose bittt_node_rmmppmmmmpmpStage1Signs2_checked (replaySigns_compose bittt_node_rmmppmmmmpmpStage1Signs3_checked (replaySigns_compose bittt_node_rmmppmmmmpmpStage1Signs4_checked (replaySigns_compose bittt_node_rmmppmmmmpmpStage1Signs5_checked (bittt_node_rmmppmmmmpmpStage1Signs6_checked))))))

theorem bittt_node_rmmppmmmmpmpStage1Seeds0_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Seeds1_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Seeds2_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Seeds3_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Seeds4_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Seeds5_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Seeds6_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Seeds_checked : bittt_node_rmmppmmmmpmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmpStage1Seeds0_checked, bittt_node_rmmppmmmmpmpStage1Seeds1_checked, bittt_node_rmmppmmmmpmpStage1Seeds2_checked, bittt_node_rmmppmmmmpmpStage1Seeds3_checked, bittt_node_rmmppmmmmpmpStage1Seeds4_checked, bittt_node_rmmppmmmmpmpStage1Seeds5_checked, bittt_node_rmmppmmmmpmpStage1Seeds6_checked]

def bittt_node_rmmppmmmmpmpStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (28664124329) 31250000000))⟩,
    ⟨35, true, ((mkRat (24289927589) 125000000000))⟩,
    ⟨36, true, ((mkRat (37171588927) 125000000000))⟩,
    ⟨38, true, ((mkRat (90574705217) 125000000000))⟩,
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
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (72474652793) 200000000000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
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
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (39565652719) 40000000000))⟩,
    ⟨35, false, ((mkRat (96001209543) 200000000000))⟩,
    ⟨37, false, ((mkRat (159247530269) 200000000000))⟩,
    ⟨38, false, ((mkRat (187840089299) 200000000000))⟩,
    ⟨39, false, ((mkRat (105992833811) 200000000000))⟩,
    ⟨46, false, ((mkRat (111135052611) 200000000000))⟩,
    ⟨47, false, ((mkRat (23559490921) 25000000000))⟩,
    ⟨49, false, ((mkRat (165656717577) 200000000000))⟩,
    ⟨78, false, ((mkRat (84671759141) 125000000000))⟩,
    ⟨138, false, ((mkRat (852544007449) 1000000000000))⟩,
    ⟨348, false, ((mkRat (69508496389) 100000000000))⟩,
    ⟨358, false, ((mkRat (387141273317) 500000000000))⟩,
    ⟨368, false, ((mkRat (259313350129) 500000000000))⟩,
    ⟨457, false, ((mkRat (5321667717) 7812500000))⟩,
    ⟨459, false, ((mkRat (143470334943) 250000000000))⟩,
    ⟨578, false, ((mkRat (131420197431) 250000000000))⟩,
    ⟨345, false, ((mkRat (350911) 500000))⟩,
    ⟨36, false, ((mkRat (567201) 1000000))⟩,
    ⟨356, false, ((mkRat (402283) 1000000))⟩,
    ⟨35, true, ((mkRat (50821) 250000))⟩,
    ⟨48, true, ((mkRat (39763) 125000))⟩,
    ⟨57, true, ((mkRat (26343) 200000))⟩,
    ⟨59, true, ((mkRat (26343) 200000))⟩,
    ⟨348, true, ((mkRat (288117) 1000000))⟩,
    ⟨39, true, ((mkRat (219673) 1000000))⟩,
    ⟨356, true, ((mkRat (106139) 1000000))⟩,
    ⟨359, true, ((mkRat (3587) 25000))⟩,
    ⟨458, true, ((mkRat (204669) 1000000))⟩,
    ⟨356, true, ((mkRat (21517) 125000))⟩,
    ⟨678, true, ((mkRat (64499) 500000))⟩,
    ⟨568, true, ((mkRat (48173) 500000))⟩,
    ⟨489, true, ((mkRat (34149) 200000))⟩,
    ⟨456, true, ((mkRat (103393) 1000000))⟩,
    ⟨356, true, ((mkRat (88047) 500000))⟩,
    ⟨67, true, ((mkRat (175971) 1000000))⟩,
    ⟨479, true, ((mkRat (165969) 1000000))⟩,
    ⟨579, true, ((mkRat (18961) 200000))⟩,
    ⟨69, true, ((mkRat (30313) 200000))⟩,
    ⟨579, true, ((mkRat (49029) 500000))⟩,
    ⟨345, false, ((mkRat (346429) 500000))⟩,
    ⟨37, true, ((mkRat (405673) 1000000))⟩,
    ⟨46, true, ((mkRat (289393) 1000000))⟩,
    ⟨48, true, ((mkRat (390669) 1000000))⟩,
    ⟨89, true, ((mkRat (67513) 200000))⟩,
    ⟨347, true, ((mkRat (351969) 1000000))⟩,
    ⟨348, true, ((mkRat (71349) 200000))⟩,
    ⟨368, false, ((mkRat (501843) 1000000))⟩,
    ⟨357, true, ((mkRat (167269) 500000))⟩,
    ⟨578, true, ((mkRat (39793) 125000))⟩,
    ⟨467, true, ((mkRat (84113) 500000))⟩,
    ⟨569, true, ((mkRat (20541) 200000))⟩,
    ⟨39, false, ((mkRat (127159) 250000))⟩,
    ⟨59, true, ((mkRat (141517) 1000000))⟩,
    ⟨356, false, ((mkRat (361779) 1000000))⟩,
    ⟨579, true, ((mkRat (26303) 250000))⟩,
    ⟨359, true, ((mkRat (161243) 1000000))⟩,
    ⟨69, true, ((mkRat (37407) 200000))⟩,
    ⟨36, true, ((mkRat (83503) 250000))⟩,
    ⟨678, true, ((mkRat (129517) 1000000))⟩,
    ⟨356, true, ((mkRat (184091) 1000000))⟩,
    ⟨368, false, ((mkRat (119587) 250000))⟩,
    ⟨46, false, ((mkRat (548249) 1000000))⟩,
    ⟨78, true, ((mkRat (49811) 125000))⟩,
    ⟨89, true, ((mkRat (74607) 200000))⟩,
    ⟨345, true, ((mkRat (95121) 250000))⟩,
    ⟨357, true, ((mkRat (71891) 200000))⟩,
    ⟨457, true, ((mkRat (364619) 1000000))⟩,
    ⟨35, true, ((mkRat (212253) 1000000))⟩,
    ⟨57, true, ((mkRat (73787) 500000))⟩,
    ⟨59, true, ((mkRat (2989) 20000))⟩,
    ⟨359, true, ((mkRat (170717) 1000000))⟩,
    ⟨458, true, ((mkRat (104089) 500000))⟩,
    ⟨356, true, ((mkRat (94329) 500000))⟩,
    ⟨678, true, ((mkRat (146021) 1000000))⟩,
    ⟨489, true, ((mkRat (97549) 500000))⟩,
    ⟨467, true, ((mkRat (190363) 1000000))⟩,
    ⟨456, true, ((mkRat (129833) 1000000))⟩,
    ⟨67, true, ((mkRat (190171) 1000000))⟩,
    ⟨689, true, ((mkRat (111273) 1000000))⟩,
    ⟨479, true, ((mkRat (34553) 200000))⟩,
    ⟨345, false, ((mkRat (683889) 1000000))⟩,
    ⟨46, true, ((mkRat (315833) 1000000))⟩,
    ⟨48, true, ((mkRat (197089) 500000))⟩,
    ⟨47, true, ((mkRat (696367) 1000000))⟩,
    ⟨78, true, ((mkRat (53649) 125000))⟩,
    ⟨89, true, ((mkRat (97827) 250000))⟩,
    ⟨347, true, ((mkRat (71753) 200000))⟩,
    ⟨348, true, ((mkRat (190549) 500000))⟩,
    ⟨357, true, ((mkRat (368929) 1000000))⟩,
    ⟨368, true, ((mkRat (297273) 1000000))⟩,
    ⟨457, true, ((mkRat (103299) 250000))⟩,
    ⟨469, true, ((mkRat (18989) 200000))⟩,
    ⟨36, false, ((mkRat (8577) 15625))⟩,
    ⟨568, true, ((mkRat (24539) 250000))⟩,
    ⟨39, false, ((mkRat (454893) 1000000))⟩,
    ⟨489, true, ((mkRat (49453) 250000))⟩,
    ⟨356, false, ((mkRat (173461) 500000))⟩,
    ⟨579, true, ((mkRat (10653) 100000))⟩,
    ⟨359, true, ((mkRat (34321) 200000))⟩,
    ⟨36, true, ((mkRat (86343) 250000))⟩,
    ⟨69, true, ((mkRat (190829) 1000000))⟩,
    ⟨356, true, ((mkRat (11979) 62500))⟩,
    ⟨368, false, ((mkRat (237681) 500000))⟩,
    ⟨38, true, ((mkRat (147129) 200000))⟩,
    ⟨46, false, ((mkRat (54251) 100000))⟩,
    ⟨89, true, ((mkRat (197551) 500000))⟩,
    ⟨345, true, ((mkRat (414497) 1000000))⟩,
    ⟨348, true, ((mkRat (95953) 250000))⟩,
    ⟨357, true, ((mkRat (74227) 200000))⟩,
    ⟨35, true, ((mkRat (43289) 200000))⟩,
    ⟨59, true, ((mkRat (75841) 500000))⟩,
    ⟨39, true, ((mkRat (221151) 1000000))⟩,
    ⟨458, true, ((mkRat (13423) 62500))⟩,
    ⟨57, true, ((mkRat (157513) 1000000))⟩,
    ⟨356, true, ((mkRat (48019) 250000))⟩,
    ⟨678, true, ((mkRat (158629) 1000000))⟩,
    ⟨489, true, ((mkRat (11133) 50000))⟩,
    ⟨467, true, ((mkRat (97559) 500000))⟩,
    ⟨456, true, ((mkRat (137637) 1000000))⟩,
    ⟨67, true, ((mkRat (194941) 1000000))⟩,
    ⟨689, true, ((mkRat (59969) 500000))⟩,
    ⟨479, true, ((mkRat (175679) 1000000))⟩,
    ⟨345, false, ((mkRat (679697) 1000000))⟩,
    ⟨37, true, ((mkRat (407151) 1000000))⟩,
    ⟨46, true, ((mkRat (323637) 1000000))⟩,
    ⟨48, true, ((mkRat (6262) 15625))⟩,
    ⟨47, true, ((mkRat (22303) 31250))⟩,
    ⟨89, true, ((mkRat (403767) 1000000))⟩,
    ⟨347, true, ((mkRat (361679) 1000000))⟩,
    ⟨348, true, ((mkRat (20433) 50000))⟩,
    ⟨368, true, ((mkRat (152969) 500000))⟩,
    ⟨457, true, ((mkRat (85151) 200000))⟩,
    ⟨469, true, ((mkRat (95679) 1000000))⟩,
    ⟨36, false, ((mkRat (540263) 1000000))⟩,
    ⟨568, true, ((mkRat (49507) 500000))⟩,
    ⟨39, false, ((mkRat (221217) 500000))⟩,
    ⟨356, false, ((mkRat (339091) 1000000))⟩,
    ⟨579, true, ((mkRat (107173) 1000000))⟩,
    ⟨359, true, ((mkRat (21669) 125000))⟩,
    ⟨36, true, ((mkRat (350659) 1000000))⟩,
    ⟨69, true, ((mkRat (191863) 1000000))⟩,
    ⟨368, false, ((mkRat (236973) 500000))⟩,
    ⟨38, true, ((mkRat (749597) 1000000))⟩,
    ⟨46, false, ((mkRat (270371) 500000))⟩,
    ⟨89, true, ((mkRat (404801) 1000000))⟩,
    ⟨357, true, ((mkRat (14941) 40000))⟩,
    ⟨35, true, ((mkRat (109031) 500000))⟩,
    ⟨59, true, ((mkRat (30471) 200000))⟩,
    ⟨39, true, ((mkRat (111509) 500000))⟩,
    ⟨57, true, ((mkRat (649) 4000))⟩,
    ⟨356, true, ((mkRat (48283) 250000))⟩,
    ⟨467, true, ((mkRat (200687) 1000000))⟩,
    ⟨678, true, ((mkRat (82687) 500000))⟩,
    ⟨489, true, ((mkRat (28871) 125000))⟩,
    ⟨456, true, ((mkRat (14103) 100000))⟩,
    ⟨67, true, ((mkRat (19719) 100000))⟩,
    ⟨689, true, ((mkRat (126071) 1000000))⟩,
    ⟨479, true, ((mkRat (11241) 62500))⟩,
    ⟨345, false, ((mkRat (2119) 3125))⟩,
    ⟨37, true, ((mkRat (204509) 500000))⟩,
    ⟨46, true, ((mkRat (32703) 100000))⟩,
    ⟨47, true, ((mkRat (724907) 1000000))⟩,
    ⟨89, true, ((mkRat (205467) 500000))⟩,
    ⟨347, true, ((mkRat (11433) 31250))⟩,
    ⟨348, true, ((mkRat (52121) 125000))⟩,
    ⟨368, true, ((mkRat (312071) 1000000))⟩,
    ⟨469, true, ((mkRat (47999) 500000))⟩,
    ⟨36, false, ((mkRat (53413) 100000))⟩,
    ⟨67, false, ((mkRat (172363) 500000))⟩,
    ⟨568, true, ((mkRat (99621) 1000000))⟩,
    ⟨39, false, ((mkRat (435267) 1000000))⟩,
    ⟨356, false, ((mkRat (33441) 100000))⟩,
    ⟨579, true, ((mkRat (53969) 500000))⟩,
    ⟨359, true, ((mkRat (174077) 1000000))⟩,
    ⟨36, true, ((mkRat (353057) 1000000))⟩,
    ⟨69, true, ((mkRat (192541) 1000000))⟩,
    ⟨368, false, ((mkRat (94589) 200000))⟩,
    ⟨38, true, ((mkRat (47383) 62500))⟩,
    ⟨46, false, ((mkRat (107949) 200000))⟩,
    ⟨89, true, ((mkRat (102903) 250000))⟩,
    ⟨357, true, ((mkRat (75003) 200000))⟩,
    ⟨35, true, ((mkRat (109439) 500000))⟩,
    ⟨39, true, ((mkRat (1401) 6250))⟩,
    ⟨57, true, ((mkRat (82581) 500000))⟩,
    ⟨467, true, ((mkRat (51289) 250000))⟩,
    ⟨456, true, ((mkRat (35893) 250000))⟩,
    ⟨678, true, ((mkRat (169901) 1000000))⟩,
    ⟨489, true, ((mkRat (236227) 1000000))⟩,
    ⟨689, true, ((mkRat (32271) 250000))⟩,
    ⟨356, true, ((mkRat (4847) 25000))⟩,
    ⟨67, true, ((mkRat (198633) 1000000))⟩,
    ⟨479, true, ((mkRat (181789) 1000000))⟩,
    ⟨37, true, ((mkRat (5127) 12500))⟩,
    ⟨46, true, ((mkRat (82393) 250000))⟩,
    ⟨46, false, ((mkRat (538591) 1000000))⟩,
    ⟨47, true, ((mkRat (733361) 1000000))⟩,
    ⟨89, true, ((mkRat (3317) 8000))⟩,
    ⟨347, true, ((mkRat (367789) 1000000))⟩,
    ⟨348, true, ((mkRat (422227) 1000000))⟩,
    ⟨368, true, ((mkRat (78771) 250000))⟩,
    ⟨36, false, ((mkRat (531117) 1000000))⟩,
    ⟨67, false, ((mkRat (8561) 25000))⟩,
    ⟨568, true, ((mkRat (99919) 1000000))⟩,
    ⟨39, false, ((mkRat (53947) 125000))⟩,
    ⟨35, true, ((mkRat (219347) 1000000))⟩,
    ⟨59, true, ((mkRat (153081) 1000000))⟩,
    ⟨356, false, ((mkRat (8291) 25000))⟩,
    ⟨579, true, ((mkRat (108331) 1000000))⟩,
    ⟨359, true, ((mkRat (2728) 15625))⟩,
    ⟨36, true, ((mkRat (354849) 1000000))⟩,
    ⟨69, true, ((mkRat (193149) 1000000))⟩,
    ⟨368, false, ((mkRat (472453) 1000000))⟩,
    ⟨345, false, ((mkRat (135359) 200000))⟩,
    ⟨38, true, ((mkRat (762933) 1000000))⟩,
    ⟨89, true, ((mkRat (415233) 1000000))⟩,
    ⟨357, true, ((mkRat (375923) 1000000))⟩,
    ⟨35, true, ((mkRat (219657) 1000000))⟩,
    ⟨39, true, ((mkRat (224803) 1000000))⟩,
    ⟨57, true, ((mkRat (33403) 200000))⟩,
    ⟨467, true, ((mkRat (207907) 1000000))⟩,
    ⟨456, true, ((mkRat (9123) 62500))⟩,
    ⟨678, true, ((mkRat (2694) 15625))⟩,
    ⟨489, true, ((mkRat (239027) 1000000))⟩,
    ⟨689, true, ((mkRat (131099) 1000000))⟩,
    ⟨356, true, ((mkRat (24333) 125000))⟩,
    ⟨67, true, ((mkRat (19953) 100000))⟩,
    ⟨479, true, ((mkRat (91573) 500000))⟩,
    ⟨37, true, ((mkRat (410803) 1000000))⟩,
    ⟨46, true, ((mkRat (5187) 15625))⟩,
    ⟨46, false, ((mkRat (534943) 1000000))⟩,
    ⟨47, true, ((mkRat (147881) 200000))⟩,
    ⟨89, true, ((mkRat (13039) 31250))⟩,
    ⟨347, true, ((mkRat (184573) 500000))⟩,
    ⟨348, true, ((mkRat (425027) 1000000))⟩,
    ⟨368, true, ((mkRat (317099) 1000000))⟩,
    ⟨36, false, ((mkRat (264551) 500000))⟩,
    ⟨67, false, ((mkRat (340923) 1000000))⟩,
    ⟨568, true, ((mkRat (100119) 1000000))⟩,
    ⟨39, false, ((mkRat (428953) 1000000))⟩,
    ⟨35, true, ((mkRat (44231) 200000))⟩,
    ⟨59, true, ((mkRat (154231) 1000000))⟩,
    ⟨356, false, ((mkRat (65793) 200000))⟩,
    ⟨579, true, ((mkRat (108671) 1000000))⟩,
    ⟨359, true, ((mkRat (174929) 1000000))⟩,
    ⟨36, true, ((mkRat (356831) 1000000))⟩,
    ⟨69, true, ((mkRat (96871) 500000))⟩,
    ⟨368, false, ((mkRat (472123) 1000000))⟩,
    ⟨345, false, ((mkRat (674987) 1000000))⟩,
    ⟨38, true, ((mkRat (76693) 100000))⟩,
    ⟨89, true, ((mkRat (417841) 1000000))⟩,
    ⟨357, true, ((mkRat (1883) 5000))⟩,
    ⟨35, true, ((mkRat (221499) 1000000))⟩,
    ⟨39, true, ((mkRat (225337) 1000000))⟩,
    ⟨57, true, ((mkRat (33817) 200000))⟩,
    ⟨467, true, ((mkRat (5253) 25000))⟩,
    ⟨456, true, ((mkRat (1183) 8000))⟩,
    ⟨678, true, ((mkRat (174557) 1000000))⟩,
    ⟨489, true, ((mkRat (120527) 500000))⟩,
    ⟨689, true, ((mkRat (26519) 200000))⟩,
    ⟨356, true, ((mkRat (97653) 500000))⟩,
    ⟨67, true, ((mkRat (200537) 1000000))⟩,
    ⟨479, true, ((mkRat (92011) 500000))⟩,
    ⟨37, true, ((mkRat (411337) 1000000))⟩,
    ⟨46, true, ((mkRat (2671) 8000))⟩,
    ⟨457, false, ((mkRat (136059) 200000))⟩,
    ⟨46, false, ((mkRat (531723) 1000000))⟩,
    ⟨47, true, ((mkRat (186133) 250000))⟩,
    ⟨89, true, ((mkRat (419337) 1000000))⟩,
    ⟨347, true, ((mkRat (185011) 500000))⟩,
    ⟨348, true, ((mkRat (213527) 500000))⟩,
    ⟨368, true, ((mkRat (63719) 200000))⟩,
    ⟨36, false, ((mkRat (263803) 500000))⟩,
    ⟨67, false, ((mkRat (21237) 62500))⟩,
    ⟨568, true, ((mkRat (100267) 1000000))⟩,
    ⟨39, false, ((mkRat (26679) 62500))⟩,
    ⟨35, true, ((mkRat (222841) 1000000))⟩,
    ⟨59, true, ((mkRat (38817) 250000))⟩,
    ⟨356, false, ((mkRat (326781) 1000000))⟩,
    ⟨579, true, ((mkRat (2723) 25000))⟩,
    ⟨359, true, ((mkRat (175177) 1000000))⟩,
    ⟨36, true, ((mkRat (358743) 1000000))⟩,
    ⟨69, true, ((mkRat (24299) 125000))⟩,
    ⟨368, false, ((mkRat (471879) 1000000))⟩,
    ⟨345, false, ((mkRat (673301) 1000000))⟩,
    ⟨38, true, ((mkRat (385169) 500000))⟩,
    ⟨89, true, ((mkRat (419987) 1000000))⟩,
    ⟨357, true, ((mkRat (377097) 1000000))⟩,
    ⟨35, true, ((mkRat (8927) 40000))⟩,
    ⟨39, true, ((mkRat (225793) 1000000))⟩,
    ⟨57, true, ((mkRat (170833) 1000000))⟩,
    ⟨467, true, ((mkRat (105951) 500000))⟩,
    ⟨456, true, ((mkRat (149377) 1000000))⟩,
    ⟨678, true, ((mkRat (44069) 250000))⟩,
    ⟨489, true, ((mkRat (121351) 500000))⟩,
    ⟨689, true, ((mkRat (133853) 1000000))⟩,
    ⟨356, true, ((mkRat (97921) 500000))⟩,
    ⟨67, true, ((mkRat (201401) 1000000))⟩,
    ⟨479, true, ((mkRat (184731) 1000000))⟩,
    ⟨37, true, ((mkRat (411793) 1000000))⟩,
    ⟨46, true, ((mkRat (335377) 1000000))⟩,
    ⟨457, false, ((mkRat (678547) 1000000))⟩,
    ⟨46, false, ((mkRat (529077) 1000000))⟩,
    ⟨47, true, ((mkRat (18717) 25000))⟩,
    ⟨89, true, ((mkRat (84249) 200000))⟩,
    ⟨347, true, ((mkRat (370731) 1000000))⟩,
    ⟨348, true, ((mkRat (214351) 500000))⟩,
    ⟨368, true, ((mkRat (319853) 1000000))⟩,
    ⟨36, false, ((mkRat (131587) 250000))⟩,
    ⟨67, false, ((mkRat (338839) 1000000))⟩,
    ⟨568, true, ((mkRat (12549) 125000))⟩,
    ⟨39, false, ((mkRat (106239) 250000))⟩,
    ⟨35, true, ((mkRat (224291) 1000000))⟩,
    ⟨59, true, ((mkRat (156159) 1000000))⟩,
    ⟨356, false, ((mkRat (324961) 1000000))⟩,
    ⟨579, true, ((mkRat (27281) 250000))⟩,
    ⟨359, true, ((mkRat (175373) 1000000))⟩,
    ⟨36, true, ((mkRat (360543) 1000000))⟩,
    ⟨69, true, ((mkRat (39019) 200000))⟩,
    ⟨368, false, ((mkRat (471673) 1000000))⟩,
    ⟨345, false, ((mkRat (671851) 1000000))⟩,
    ⟨38, true, ((mkRat (193349) 250000))⟩,
    ⟨89, true, ((mkRat (105487) 250000))⟩,
    ⟨357, true, ((mkRat (377497) 1000000))⟩,
    ⟨35, true, ((mkRat (7019) 31250))⟩,
    ⟨39, true, ((mkRat (113101) 500000))⟩,
    ⟨57, true, ((mkRat (34463) 200000))⟩,
    ⟨467, true, ((mkRat (213357) 1000000))⟩,
    ⟨456, true, ((mkRat (150609) 1000000))⟩,
    ⟨689, true, ((mkRat (135037) 1000000))⟩,
    ⟨356, true, ((mkRat (196317) 1000000))⟩,
    ⟨67, true, ((mkRat (202139) 1000000))⟩,
    ⟨479, true, ((mkRat (23163) 125000))⟩,
    ⟨37, true, ((mkRat (206101) 500000))⟩,
    ⟨46, true, ((mkRat (336609) 1000000))⟩,
    ⟨457, false, ((mkRat (135413) 200000))⟩,
    ⟨46, false, ((mkRat (131721) 250000))⟩,
    ⟨89, true, ((mkRat (105783) 250000))⟩,
    ⟨347, true, ((mkRat (46413) 125000))⟩,
    ⟨368, true, ((mkRat (321037) 1000000))⟩,
    ⟨36, false, ((mkRat (131291) 250000))⟩,
    ⟨67, false, ((mkRat (67589) 200000))⟩,
    ⟨568, true, ((mkRat (100509) 1000000))⟩,
    ⟨39, false, ((mkRat (423069) 1000000))⟩,
    ⟨35, true, ((mkRat (112771) 500000))⟩,
    ⟨59, true, ((mkRat (156933) 1000000))⟩,
    ⟨356, false, ((mkRat (80839) 250000))⟩,
    ⟨579, true, ((mkRat (27323) 250000))⟩,
    ⟨359, true, ((mkRat (21943) 125000))⟩,
    ⟨36, true, ((mkRat (181037) 500000))⟩,
    ⟨69, true, ((mkRat (97849) 500000))⟩,
    ⟨345, false, ((mkRat (3353) 5000))⟩,
    ⟨38, true, ((mkRat (776111) 1000000))⟩,
    ⟨89, true, ((mkRat (84747) 200000))⟩,
    ⟨357, true, ((mkRat (94459) 250000))⟩,
    ⟨35, true, ((mkRat (225813) 1000000))⟩,
    ⟨39, true, ((mkRat (113283) 500000))⟩,
    ⟨57, true, ((mkRat (86807) 500000))⟩,
    ⟨467, true, ((mkRat (6707) 31250))⟩,
    ⟨456, true, ((mkRat (30339) 200000))⟩,
    ⟨678, true, ((mkRat (89527) 500000))⟩,
    ⟨489, true, ((mkRat (245703) 1000000))⟩,
    ⟨689, true, ((mkRat (27233) 200000))⟩,
    ⟨67, true, ((mkRat (25347) 125000))⟩,
    ⟨46, true, ((mkRat (67539) 200000))⟩,
    ⟨46, false, ((mkRat (26249) 50000))⟩,
    ⟨47, true, ((mkRat (151019) 200000))⟩,
    ⟨89, true, ((mkRat (424863) 1000000))⟩,
    ⟨348, true, ((mkRat (431703) 1000000))⟩,
    ⟨368, true, ((mkRat (64433) 200000))⟩,
    ⟨457, true, ((mkRat (459319) 1000000))⟩,
    ⟨578, true, ((mkRat (372563) 1000000))⟩,
    ⟨36, false, ((mkRat (131009) 250000))⟩,
    ⟨39, false, ((mkRat (210669) 500000))⟩,
    ⟨35, true, ((mkRat (28329) 125000))⟩]
theorem bittt_node_rmmppmmmmpmpStage1Records_eq : bittt_node_rmmppmmmmpmpStage1Records = bittt_node_rmmppmmmmpmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmmmmpmpStage1Area0_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area1_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area2_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area3_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area4_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area5_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area6_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area7_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area8_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area9_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area10_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area11_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area12_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area13_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area14_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area15_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area16_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area17_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area18_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area19_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area20_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area21_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area22_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area23_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area24_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area25_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area26_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area27_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area28_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area29_checked :
    bittt_node_rmmppmmmmpmpStage1.area.checkSlice .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records (348,10) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Area_checked :
    bittt_node_rmmppmmmmpmpStage1.area.check .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmmmmpmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 10)] bittt_node_rmmppmmmmpmpStage1Records_eq (by decide +kernel) bittt_node_rmmppmmmmpmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmpStage1Area0_checked, bittt_node_rmmppmmmmpmpStage1Area1_checked, bittt_node_rmmppmmmmpmpStage1Area2_checked, bittt_node_rmmppmmmmpmpStage1Area3_checked, bittt_node_rmmppmmmmpmpStage1Area4_checked, bittt_node_rmmppmmmmpmpStage1Area5_checked, bittt_node_rmmppmmmmpmpStage1Area6_checked, bittt_node_rmmppmmmmpmpStage1Area7_checked, bittt_node_rmmppmmmmpmpStage1Area8_checked, bittt_node_rmmppmmmmpmpStage1Area9_checked, bittt_node_rmmppmmmmpmpStage1Area10_checked, bittt_node_rmmppmmmmpmpStage1Area11_checked, bittt_node_rmmppmmmmpmpStage1Area12_checked, bittt_node_rmmppmmmmpmpStage1Area13_checked, bittt_node_rmmppmmmmpmpStage1Area14_checked, bittt_node_rmmppmmmmpmpStage1Area15_checked, bittt_node_rmmppmmmmpmpStage1Area16_checked, bittt_node_rmmppmmmmpmpStage1Area17_checked, bittt_node_rmmppmmmmpmpStage1Area18_checked, bittt_node_rmmppmmmmpmpStage1Area19_checked, bittt_node_rmmppmmmmpmpStage1Area20_checked, bittt_node_rmmppmmmmpmpStage1Area21_checked, bittt_node_rmmppmmmmpmpStage1Area22_checked, bittt_node_rmmppmmmmpmpStage1Area23_checked, bittt_node_rmmppmmmmpmpStage1Area24_checked, bittt_node_rmmppmmmmpmpStage1Area25_checked, bittt_node_rmmppmmmmpmpStage1Area26_checked, bittt_node_rmmppmmmmpmpStage1Area27_checked, bittt_node_rmmppmmmmpmpStage1Area28_checked, bittt_node_rmmppmmmmpmpStage1Area29_checked]

theorem bittt_node_rmmppmmmmpmpStage1Factors0_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Factors1_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Factors2_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Factors3_checked :
    (listSlice bittt_node_rmmppmmmmpmpStage1.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Factors_checked : bittt_node_rmmppmmmmpmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmpStage1Factors0_checked, bittt_node_rmmppmmmmpmpStage1Factors1_checked, bittt_node_rmmppmmmmpmpStage1Factors2_checked, bittt_node_rmmppmmmmpmpStage1Factors3_checked]

def bittt_node_rmmppmmmmpmpStage1CutData1 : List Cut := (bittt_node_rmmppmmmmpmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppmmmmpmpStage1CutBox1 : Box := [((mkRat (29067) 62500), (mkRat (892367) 1000000)), ((mkRat (27743) 62500), (mkRat (446201) 500000)), ((mkRat (20841) 200000), (mkRat (26189) 125000)), ((mkRat (20841) 200000), (mkRat (98739) 250000)), ((mkRat (117777) 1000000), (mkRat (207399) 1000000)), ((mkRat (59443) 250000), (mkRat (492279) 1000000)), ((mkRat (189193) 500000), (mkRat (599757) 1000000)), ((mkRat (423029) 1000000), (mkRat (652147) 1000000)), ((mkRat (162543) 200000), 1), ((mkRat (69119) 125000), (mkRat (87809) 100000)), ((mkRat (293063) 500000), (mkRat (880147) 1000000)), ((mkRat (908999) 1000000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343903) 1000000), (mkRat (9469) 15625))]
theorem bittt_node_rmmppmmmmpmpStage1Cut1_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1CutData1 = some bittt_node_rmmppmmmmpmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1CutData2 : List Cut := (bittt_node_rmmppmmmmpmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppmmmmpmpStage1CutBox2 : Box := [((mkRat (116297) 250000), (mkRat (892367) 1000000)), ((mkRat (27743) 62500), (mkRat (446201) 500000)), ((mkRat (20841) 200000), (mkRat (26189) 125000)), ((mkRat (20841) 200000), (mkRat (98739) 250000)), ((mkRat (58907) 500000), (mkRat (207399) 1000000)), ((mkRat (119067) 500000), (mkRat (492279) 1000000)), ((mkRat (189193) 500000), (mkRat (599757) 1000000)), ((mkRat (211701) 500000), (mkRat (652147) 1000000)), ((mkRat (162543) 200000), 1), ((mkRat (138259) 250000), (mkRat (87809) 100000)), ((mkRat (293063) 500000), (mkRat (880147) 1000000)), ((mkRat (908999) 1000000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343903) 1000000), (mkRat (9469) 15625))]
theorem bittt_node_rmmppmmmmpmpStage1Cut2_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1CutBox1 bittt_node_rmmppmmmmpmpStage1CutData2 = some bittt_node_rmmppmmmmpmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1CutData3 : List Cut := (bittt_node_rmmppmmmmpmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppmmmmpmpStage1CutBox3 : Box := [((mkRat (116297) 250000), (mkRat (892367) 1000000)), ((mkRat (27743) 62500), (mkRat (446201) 500000)), ((mkRat (20841) 200000), (mkRat (41859) 200000)), ((mkRat (20841) 200000), (mkRat (98739) 250000)), ((mkRat (58907) 500000), (mkRat (207399) 1000000)), ((mkRat (59727) 250000), (mkRat (492279) 1000000)), ((mkRat (76363) 200000), (mkRat (599757) 1000000)), ((mkRat (211701) 500000), (mkRat (649693) 1000000)), ((mkRat (162543) 200000), 1), ((mkRat (138259) 250000), (mkRat (87809) 100000)), ((mkRat (293063) 500000), (mkRat (880147) 1000000)), ((mkRat (908999) 1000000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343903) 1000000), (mkRat (301191) 500000))]
theorem bittt_node_rmmppmmmmpmpStage1Cut3_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1CutBox2 bittt_node_rmmppmmmmpmpStage1CutData3 = some bittt_node_rmmppmmmmpmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1CutData4 : List Cut := (bittt_node_rmmppmmmmpmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppmmmmpmpStage1CutBox4 : Box := [((mkRat (116297) 250000), (mkRat (892367) 1000000)), ((mkRat (27743) 62500), (mkRat (892367) 1000000)), ((mkRat (20841) 200000), (mkRat (41859) 200000)), ((mkRat (20841) 200000), (mkRat (98739) 250000)), ((mkRat (58907) 500000), (mkRat (207247) 1000000)), ((mkRat (59727) 250000), (mkRat (242699) 500000)), ((mkRat (76363) 200000), (mkRat (149413) 250000)), ((mkRat (211701) 500000), (mkRat (649693) 1000000)), ((mkRat (162543) 200000), 1), ((mkRat (138259) 250000), (mkRat (87809) 100000)), ((mkRat (293063) 500000), (mkRat (880147) 1000000)), ((mkRat (909187) 1000000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343903) 1000000), (mkRat (301191) 500000))]
theorem bittt_node_rmmppmmmmpmpStage1Cut4_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1CutBox3 bittt_node_rmmppmmmmpmpStage1CutData4 = some bittt_node_rmmppmmmmpmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1CutData5 : List Cut := (bittt_node_rmmppmmmmpmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppmmmmpmpStage1CutBox5 : Box := [((mkRat (116297) 250000), (mkRat (892367) 1000000)), ((mkRat (111087) 250000), (mkRat (892367) 1000000)), ((mkRat (104217) 1000000), (mkRat (41859) 200000)), ((mkRat (104217) 1000000), (mkRat (98739) 250000)), ((mkRat (58907) 500000), (mkRat (207247) 1000000)), ((mkRat (59727) 250000), (mkRat (242699) 500000)), ((mkRat (76363) 200000), (mkRat (149413) 250000)), ((mkRat (211701) 500000), (mkRat (649693) 1000000)), ((mkRat (162543) 200000), 1), ((mkRat (138259) 250000), (mkRat (87809) 100000)), ((mkRat (117229) 200000), (mkRat (439913) 500000)), ((mkRat (909187) 1000000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (343903) 1000000), (mkRat (301191) 500000))]
theorem bittt_node_rmmppmmmmpmpStage1Cut5_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1CutBox4 bittt_node_rmmppmmmmpmpStage1CutData5 = some bittt_node_rmmppmmmmpmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1CutData6 : List Cut := (bittt_node_rmmppmmmmpmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppmmmmpmpStage1CutBox6 : Box := [((mkRat (233413) 500000), (mkRat (892297) 1000000)), ((mkRat (111087) 250000), (mkRat (892367) 1000000)), ((mkRat (104217) 1000000), (mkRat (41859) 200000)), ((mkRat (104217) 1000000), (mkRat (98739) 250000)), ((mkRat (58907) 500000), (mkRat (207247) 1000000)), ((mkRat (59727) 250000), (mkRat (242699) 500000)), ((mkRat (76363) 200000), (mkRat (149413) 250000)), ((mkRat (211701) 500000), (mkRat (649693) 1000000)), ((mkRat (162543) 200000), 1), ((mkRat (277769) 500000), (mkRat (877051) 1000000)), ((mkRat (117229) 200000), (mkRat (439913) 500000)), ((mkRat (909187) 1000000), 1), ((mkRat (729829) 1000000), (mkRat (21603) 25000)), ((mkRat (85979) 250000), (mkRat (301191) 500000))]
theorem bittt_node_rmmppmmmmpmpStage1Cut6_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1CutBox5 bittt_node_rmmppmmmmpmpStage1CutData6 = some bittt_node_rmmppmmmmpmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1CutData7 : List Cut := (bittt_node_rmmppmmmmpmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppmmmmpmpStage1CutBox7 : Box := [((mkRat (233413) 500000), (mkRat (892297) 1000000)), ((mkRat (111087) 250000), (mkRat (892367) 1000000)), ((mkRat (104217) 1000000), (mkRat (41859) 200000)), ((mkRat (104217) 1000000), (mkRat (98739) 250000)), ((mkRat (23583) 200000), (mkRat (207247) 1000000)), ((mkRat (239073) 1000000), (mkRat (242699) 500000)), ((mkRat (76363) 200000), (mkRat (149413) 250000)), ((mkRat (53259) 125000), (mkRat (324561) 500000)), ((mkRat (162543) 200000), 1), ((mkRat (277769) 500000), (mkRat (877051) 1000000)), ((mkRat (117229) 200000), (mkRat (439913) 500000)), ((mkRat (909187) 1000000), 1), ((mkRat (729829) 1000000), (mkRat (108003) 125000)), ((mkRat (85979) 250000), (mkRat (301191) 500000))]
theorem bittt_node_rmmppmmmmpmpStage1Cut7_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1CutBox6 bittt_node_rmmppmmmmpmpStage1CutData7 = some bittt_node_rmmppmmmmpmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1CutData8 : List Cut := (bittt_node_rmmppmmmmpmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppmmmmpmpStage1CutBox8 : Box := [((mkRat (233413) 500000), (mkRat (892297) 1000000)), ((mkRat (111087) 250000), (mkRat (892367) 1000000)), ((mkRat (104217) 1000000), (mkRat (26143) 125000)), ((mkRat (104217) 1000000), (mkRat (98739) 250000)), ((mkRat (23583) 200000), (mkRat (207247) 1000000)), ((mkRat (2989) 12500), (mkRat (242699) 500000)), ((mkRat (191049) 500000), (mkRat (149413) 250000)), ((mkRat (53259) 125000), (mkRat (324561) 500000)), ((mkRat (162543) 200000), 1), ((mkRat (277769) 500000), (mkRat (877051) 1000000)), ((mkRat (117229) 200000), (mkRat (439913) 500000)), ((mkRat (909187) 1000000), 1), ((mkRat (729841) 1000000), (mkRat (108003) 125000)), ((mkRat (85979) 250000), (mkRat (301087) 500000))]
theorem bittt_node_rmmppmmmmpmpStage1Cut8_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1CutBox7 bittt_node_rmmppmmmmpmpStage1CutData8 = some bittt_node_rmmppmmmmpmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1CutData9 : List Cut := (bittt_node_rmmppmmmmpmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppmmmmpmpStage1CutBox9 : Box := [((mkRat (233413) 500000), (mkRat (892297) 1000000)), ((mkRat (111087) 250000), (mkRat (892297) 1000000)), ((mkRat (104217) 1000000), (mkRat (26143) 125000)), ((mkRat (104217) 1000000), (mkRat (98739) 250000)), ((mkRat (23583) 200000), (mkRat (207161) 1000000)), ((mkRat (2989) 12500), (mkRat (485363) 1000000)), ((mkRat (191049) 500000), (mkRat (74647) 125000)), ((mkRat (53259) 125000), (mkRat (324561) 500000)), ((mkRat (162543) 200000), 1), ((mkRat (277769) 500000), (mkRat (877051) 1000000)), ((mkRat (117229) 200000), (mkRat (439913) 500000)), ((mkRat (113671) 125000), 1), ((mkRat (729841) 1000000), (mkRat (108003) 125000)), ((mkRat (85979) 250000), (mkRat (301087) 500000))]
theorem bittt_node_rmmppmmmmpmpStage1Cut9_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1CutBox8 bittt_node_rmmppmmmmpmpStage1CutData9 = some bittt_node_rmmppmmmmpmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1CutData10 : List Cut := (bittt_node_rmmppmmmmpmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppmmmmpmpStage1CutBox10 : Box := [((mkRat (233413) 500000), (mkRat (3569) 4000)), ((mkRat (444669) 1000000), (mkRat (892297) 1000000)), ((mkRat (104217) 1000000), (mkRat (26143) 125000)), ((mkRat (104217) 1000000), (mkRat (394939) 1000000)), ((mkRat (23583) 200000), (mkRat (207161) 1000000)), ((mkRat (2989) 12500), (mkRat (485363) 1000000)), ((mkRat (191049) 500000), (mkRat (74647) 125000)), ((mkRat (53259) 125000), (mkRat (324561) 500000)), ((mkRat (812991) 1000000), 1), ((mkRat (277769) 500000), (mkRat (877051) 1000000)), ((mkRat (117229) 200000), (mkRat (54979) 62500)), ((mkRat (113671) 125000), 1), ((mkRat (729841) 1000000), (mkRat (108003) 125000)), ((mkRat (85979) 250000), (mkRat (301087) 500000))]
theorem bittt_node_rmmppmmmmpmpStage1Cut10_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1CutBox9 bittt_node_rmmppmmmmpmpStage1CutData10 = some bittt_node_rmmppmmmmpmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1CutData11 : List Cut := (bittt_node_rmmppmmmmpmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppmmmmpmpStage1CutBox11 : Box := [((mkRat (233599) 500000), (mkRat (3569) 4000)), ((mkRat (444669) 1000000), (mkRat (892297) 1000000)), ((mkRat (104217) 1000000), (mkRat (26143) 125000)), ((mkRat (104217) 1000000), (mkRat (394939) 1000000)), ((mkRat (23583) 200000), (mkRat (207161) 1000000)), ((mkRat (2989) 12500), (mkRat (485363) 1000000)), ((mkRat (191049) 500000), (mkRat (74647) 125000)), ((mkRat (53259) 125000), (mkRat (324561) 500000)), ((mkRat (812991) 1000000), 1), ((mkRat (17367) 31250), (mkRat (876837) 1000000)), ((mkRat (117229) 200000), (mkRat (54979) 62500)), ((mkRat (113671) 125000), 1), ((mkRat (729841) 1000000), (mkRat (26999) 31250)), ((mkRat (86003) 250000), (mkRat (301087) 500000))]
theorem bittt_node_rmmppmmmmpmpStage1Cut11_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1CutBox10 bittt_node_rmmppmmmmpmpStage1CutData11 = some bittt_node_rmmppmmmmpmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1CutData12 : List Cut := (bittt_node_rmmppmmmmpmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppmmmmpmpStage1CutBox12 : Box := [((mkRat (233599) 500000), (mkRat (3569) 4000)), ((mkRat (444669) 1000000), (mkRat (892297) 1000000)), ((mkRat (104217) 1000000), (mkRat (26143) 125000)), ((mkRat (104217) 1000000), (mkRat (394939) 1000000)), ((mkRat (117997) 1000000), (mkRat (207161) 1000000)), ((mkRat (119931) 500000), (mkRat (485363) 1000000)), ((mkRat (191049) 500000), (mkRat (74647) 125000)), ((mkRat (21343) 50000), (mkRat (162233) 250000)), ((mkRat (812991) 1000000), 1), ((mkRat (17367) 31250), (mkRat (876837) 1000000)), ((mkRat (117229) 200000), (mkRat (54979) 62500)), ((mkRat (113671) 125000), 1), ((mkRat (729841) 1000000), (mkRat (26999) 31250)), ((mkRat (86003) 250000), (mkRat (37627) 62500))]
theorem bittt_node_rmmppmmmmpmpStage1Cut12_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1CutBox11 bittt_node_rmmppmmmmpmpStage1CutData12 = some bittt_node_rmmppmmmmpmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1CutData13 : List Cut := (bittt_node_rmmppmmmmpmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmmppmmmmpmpStage1CutBox13 : Box := [((mkRat (233599) 500000), (mkRat (3569) 4000)), ((mkRat (444669) 1000000), (mkRat (892297) 1000000)), ((mkRat (104217) 1000000), (mkRat (26117) 125000)), ((mkRat (104217) 1000000), (mkRat (394939) 1000000)), ((mkRat (117997) 1000000), (mkRat (207037) 1000000)), ((mkRat (119931) 500000), (mkRat (485363) 1000000)), ((mkRat (382181) 1000000), (mkRat (74647) 125000)), ((mkRat (21343) 50000), (mkRat (162233) 250000)), ((mkRat (812991) 1000000), 1), ((mkRat (17367) 31250), (mkRat (876837) 1000000)), ((mkRat (117229) 200000), (mkRat (54979) 62500)), ((mkRat (909569) 1000000), 1), ((mkRat (729851) 1000000), (mkRat (26999) 31250)), ((mkRat (86003) 250000), (mkRat (37627) 62500))]
theorem bittt_node_rmmppmmmmpmpStage1Cut13_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1CutBox12 bittt_node_rmmppmmmmpmpStage1CutData13 = some bittt_node_rmmppmmmmpmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpStage1CutData14 : List Cut := (bittt_node_rmmppmmmmpmpStage1.coordinate.updates.drop 65).take 3
def bittt_node_rmmppmmmmpmpStage1CutBox14 : Box := [((mkRat (233599) 500000), (mkRat (3569) 4000)), ((mkRat (444669) 1000000), (mkRat (3569) 4000)), ((mkRat (104217) 1000000), (mkRat (26117) 125000)), ((mkRat (104217) 1000000), (mkRat (394939) 1000000)), ((mkRat (117997) 1000000), (mkRat (207037) 1000000)), ((mkRat (119931) 500000), (mkRat (485349) 1000000)), ((mkRat (382181) 1000000), (mkRat (149253) 250000)), ((mkRat (21343) 50000), (mkRat (162233) 250000)), ((mkRat (812991) 1000000), 1), ((mkRat (17367) 31250), (mkRat (876837) 1000000)), ((mkRat (117229) 200000), (mkRat (54979) 62500)), ((mkRat (909569) 1000000), 1), ((mkRat (729851) 1000000), (mkRat (26999) 31250)), ((mkRat (86003) 250000), (mkRat (37627) 62500))]
theorem bittt_node_rmmppmmmmpmpStage1Cut14_checked : fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1CutBox13 bittt_node_rmmppmmmmpmpStage1CutData14 = some bittt_node_rmmppmmmmpmpStage1CutBox14 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1.coordinate.updates = some bittt_node_rmmppmmmmpmpStage1.coordinate.final := by
  let chunks := bittt_node_rmmppmmmmpmpStage1CutData1 ++ (bittt_node_rmmppmmmmpmpStage1CutData2 ++ (bittt_node_rmmppmmmmpmpStage1CutData3 ++ (bittt_node_rmmppmmmmpmpStage1CutData4 ++ (bittt_node_rmmppmmmmpmpStage1CutData5 ++ (bittt_node_rmmppmmmmpmpStage1CutData6 ++ (bittt_node_rmmppmmmmpmpStage1CutData7 ++ (bittt_node_rmmppmmmmpmpStage1CutData8 ++ (bittt_node_rmmppmmmmpmpStage1CutData9 ++ (bittt_node_rmmppmmmmpmpStage1CutData10 ++ (bittt_node_rmmppmmmmpmpStage1CutData11 ++ (bittt_node_rmmppmmmmpmpStage1CutData12 ++ (bittt_node_rmmppmmmmpmpStage1CutData13 ++ (bittt_node_rmmppmmmmpmpStage1CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rmmppmmmmpmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppmmmmpmpStage1CutBox14 = bittt_node_rmmppmmmmpmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1Input updates = some bittt_node_rmmppmmmmpmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppmmmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmpStage1Cut13_checked (bittt_node_rmmppmmmmpmpStage1Cut14_checked)))))))))))))))

theorem bittt_node_rmmppmmmmpmpStage1Coordinate_checked :
    bittt_node_rmmppmmmmpmpStage1.coordinate.check .bittt bittt_node_rmmppmmmmpmpStage1Input bittt_node_rmmppmmmmpmpStage1Facts6 bittt_node_rmmppmmmmpmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppmmmmpmpStage1Factors_checked bittt_node_rmmppmmmmpmpStage1Cuts_checked

theorem bittt_node_rmmppmmmmpmpStage1_checked : bittt_node_rmmppmmmmpmpStage1.check .bittt bittt_node_rmmppmmmmpmpStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppmmmmpmpStage1Signs_checked bittt_node_rmmppmmmmpmpStage1Area_checked (bittt_node_rmmppmmmmpmpStage1Records_eq ▸ bittt_node_rmmppmmmmpmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
