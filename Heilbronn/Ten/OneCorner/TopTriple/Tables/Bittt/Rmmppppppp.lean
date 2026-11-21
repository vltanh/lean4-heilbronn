module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpppppppStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-422802584609) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-16566374709) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-403209100407) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-17376372143) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-25539439923) 125000000000)),
    .box (0, 5, 7) false ((mkRat (-110548759967) 500000000000)),
    .box (0, 5, 8) false ((mkRat (-942594229) 10000000000)),
    .box (0, 5, 9) false ((mkRat (-49698298209) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-20562563739) 125000000000)),
    .box (1, 3, 9) true ((mkRat (-2289800711) 500000000000)),
    .box (1, 5, 6) true ((mkRat (73514759141) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (602015807) 31250000000)),
    .box (1, 5, 8) true ((mkRat (-485712951) 40000000000)),
    .box (1, 5, 9) true ((mkRat (2198629847) 200000000000)),
    .box (1, 6, 7) true ((mkRat (26121545969) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-19728332529) 500000000000)),
    .box (1, 8, 9) false ((mkRat (11337253583) 125000000000)),
    .box (2, 4, 5) true ((mkRat (-12730788847) 100000000000)),
    .box (2, 4, 9) false ((mkRat (9596275207) 125000000000)),
    .box (2, 5, 7) false ((mkRat (-37995613571) 125000000000)),
    .box (2, 5, 8) false ((mkRat (-61706365737) 250000000000)),
    .box (2, 5, 9) false ((mkRat (-44480886653) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-296941690391) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-7366258647) 31250000000)),
    .box (3, 5, 9) false ((mkRat (-3421802029) 40000000000)),
    .box (3, 6, 8) false ((mkRat (22424023149) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-39604587477) 250000000000)),
    .box (4, 5, 9) true ((mkRat (-40185245233) 500000000000)),
    .box (4, 6, 7) true ((mkRat (19332080969) 500000000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 2, ((2, 7, 9), true)⟩ 0 2 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (168626719) 250000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (701731) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (561197437823) 1000000000000))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (185642234319) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (225323601383) 250000000000))),
    (.floor (0, 3, 5) true, ((mkRat (422802584609) 1000000000000))),
    (.floor (0, 3, 7) true, ((mkRat (295431) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (270343515547) 500000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (99397) 250000))),
    (.cap (0, 2, 4) true .box, ((mkRat (463671) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (486011219) 500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (381875187113) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (190956277689) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (212077483) 250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (331745671) 500000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (74329517837) 125000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (134046157) 250000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (134046431753) 250000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (168626719) 250000000)))], #[⟨.relation (.fan (3, 4, 8) 9), [46, 21, 32], ⟨areaIndex (3, 8, 9), false, ((mkRat (175093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 7, 20, 6, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (143721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [19, 8, 22, 7, 44], ⟨areaIndex (0, 3, 6), true, ((mkRat (103543) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [20, 11, 27, 7, 42], ⟨areaIndex (3, 4, 5), true, ((mkRat (81753) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [20, 11, 27, 7, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (466517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [21, 52, 31, 7, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (237243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [21, 27, 51, 31, 45], ⟨areaIndex (4, 5, 9), true, ((mkRat (105111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [26, 13, 10, 35, 48], ⟨areaIndex (0, 7, 8), true, ((mkRat (16829) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [20, 13, 31, 10, 21, 55, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (69241) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 15, 49, 2, 7, 14, 38], ⟨areaIndex (1, 3, 5), true, ((mkRat (114127) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [55, 21, 35, 7, 13, 20, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (58477) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [28, 8, 12, 51, 52, 22, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (35537) 125000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 23, 34, 8, 58, 22, 47], ⟨areaIndex (0, 6, 9), true, ((mkRat (64507) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 35, 20, 13, 9, 32, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (161783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [24, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (196543) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 53, 58], ⟨areaIndex (0, 4, 7), true, ((mkRat (564151) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 56, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (162241) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 61, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (347783) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [31, 54, 33], ⟨areaIndex (4, 5, 7), true, ((mkRat (291111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [36, 57, 8, 2, 53, 17, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (54731) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [37, 15, 11, 2, 3, 63], ⟨areaIndex (0, 5, 7), true, ((mkRat (26323) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 9, false⟩, [37, 15, 11, 2, 5, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (7117) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [39, 19, 59, 50, 62, 64], ⟨areaIndex (3, 6, 7), true, ((mkRat (53369) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [40, 70, 12, 50, 11, 51, 66], ⟨areaIndex (4, 5, 6), true, ((mkRat (175211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [40, 70, 12, 50, 69, 23, 33], ⟨areaIndex (5, 6, 9), true, ((mkRat (7659) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [41, 25, 60, 50, 55, 26, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (51083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [43, 32, 13, 53, 62, 64, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (41877) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [43, 32, 13, 53, 12, 28, 73], ⟨areaIndex (6, 7, 9), true, ((mkRat (30587) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [45, 31, 74, 21, 7, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (127089) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [45, 31, 74, 21, 8, 11, 68], ⟨areaIndex (0, 5, 9), true, ((mkRat (179729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 8, true⟩, [45, 31, 74, 21, 46, 26], ⟨areaIndex (3, 8, 9), false, ((mkRat (66811) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [70, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (50853) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [31, 76, 58], ⟨areaIndex (0, 4, 7), true, ((mkRat (290543) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [19, 22, 71], ⟨areaIndex (3, 4, 5), true, ((mkRat (361211) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [21, 74, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (88377) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [22, 25, 72], ⟨areaIndex (3, 5, 9), true, ((mkRat (4821) 15625))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [31, 67, 33], ⟨areaIndex (4, 5, 7), true, ((mkRat (147731) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [31, 29, 75], ⟨areaIndex (4, 6, 7), true, ((mkRat (77087) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [79, 11, 8, 80, 39], ⟨areaIndex (0, 5, 7), true, ((mkRat (291679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [82, 50, 19, 79, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (114237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [65, 1, 16, 7, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (4259) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [21, 80, 31, 7, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (51423) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [21, 84, 81, 31, 45], ⟨areaIndex (4, 5, 9), true, ((mkRat (56949) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [26, 13, 10, 35, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (5513) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [91, 21, 35, 7, 13, 82, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (248241) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [85, 8, 12, 81, 80, 22, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (80801) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 83, 75, 8, 92, 22, 47], ⟨areaIndex (0, 6, 9), true, ((mkRat (7673) 50000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 85, 88, 12, 1, 87, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (281473) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 5), [81, 12, 11, 87, 8, 85, 39], ⟨areaIndex (5, 6, 7), true, ((mkRat (44903) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 35, 82, 13, 79, 32, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (182163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [65, 7, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (292793) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [87, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (414323) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 89, 92], ⟨areaIndex (0, 4, 7), true, ((mkRat (149589) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 97, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (368163) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 87, 96], ⟨areaIndex (3, 5, 7), true, ((mkRat (386849) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [31, 90, 33], ⟨areaIndex (4, 5, 7), true, ((mkRat (149949) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [37, 15, 11, 2, 12, 95, 85], ⟨areaIndex (5, 6, 7), true, ((mkRat (187457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [39, 19, 93, 50, 99, 82], ⟨areaIndex (3, 6, 7), true, ((mkRat (57477) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [40, 105, 12, 50, 11, 81, 103], ⟨areaIndex (4, 5, 6), true, ((mkRat (90879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [40, 105, 12, 50, 77, 83, 33], ⟨areaIndex (5, 6, 9), true, ((mkRat (1323) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [41, 25, 94, 50, 91, 26, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (25789) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [43, 32, 13, 89, 99, 82, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (174553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [43, 32, 13, 89, 12, 85, 108], ⟨areaIndex (6, 7, 9), true, ((mkRat (1589) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [44, 106, 22, 19, 82, 102], ⟨areaIndex (3, 6, 7), true, ((mkRat (11579) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [45, 31, 109, 21, 7, 100], ⟨areaIndex (0, 4, 9), true, ((mkRat (26011) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [45, 31, 109, 21, 8, 11, 86], ⟨areaIndex (0, 5, 9), true, ((mkRat (184663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [45, 31, 109, 21, 81, 103], ⟨areaIndex (4, 5, 9), true, ((mkRat (114667) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [111, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (103969) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [31, 112, 92], ⟨areaIndex (0, 4, 7), true, ((mkRat (601351) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [19, 22, 106], ⟨areaIndex (3, 4, 5), true, ((mkRat (183879) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [21, 109, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (360553) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [22, 111, 104], ⟨areaIndex (3, 5, 7), true, ((mkRat (396247) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [22, 25, 107], ⟨areaIndex (3, 5, 9), true, ((mkRat (3183) 10000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [31, 114, 33], ⟨areaIndex (4, 5, 7), true, ((mkRat (300667) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [31, 29, 110], ⟨areaIndex (4, 6, 7), true, ((mkRat (1957) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [115, 11, 8, 116, 39], ⟨areaIndex (0, 5, 7), true, ((mkRat (3767) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [118, 22, 19, 119, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (59181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [101, 1, 16, 7, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (56229) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [21, 116, 31, 7, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (26063) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [21, 121, 117, 31, 45], ⟨areaIndex (4, 5, 9), true, ((mkRat (3623) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [26, 13, 98, 35, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (47229) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [128, 21, 35, 7, 13, 118, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (251631) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 120, 110, 8, 129, 22, 47], ⟨areaIndex (0, 6, 9), true, ((mkRat (19783) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 122, 125, 12, 1, 124, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (143461) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 35, 118, 13, 115, 32, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (22991) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [101, 7, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (302983) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [124, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (26153) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 126, 129], ⟨areaIndex (0, 4, 7), true, ((mkRat (605261) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 132, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (46241) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 124, 104], ⟨areaIndex (3, 5, 7), true, ((mkRat (398819) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [31, 127, 33], ⟨areaIndex (4, 5, 7), true, ((mkRat (18871) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [37, 15, 11, 2, 12, 131, 122], ⟨areaIndex (5, 6, 7), true, ((mkRat (23731) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [40, 124, 12, 50, 11, 117, 138], ⟨areaIndex (4, 5, 6), true, ((mkRat (45777) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [40, 124, 12, 50, 113, 120, 33], ⟨areaIndex (5, 6, 9), true, ((mkRat (134639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [41, 25, 130, 50, 128, 26, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (52339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [43, 32, 13, 126, 134, 118, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (176119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [43, 32, 13, 126, 12, 122, 142], ⟨areaIndex (6, 7, 9), true, ((mkRat (128441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [44, 140, 22, 19, 118, 137], ⟨areaIndex (3, 6, 7), true, ((mkRat (29691) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [45, 31, 143, 21, 7, 135], ⟨areaIndex (0, 4, 9), true, ((mkRat (65327) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [45, 31, 143, 21, 8, 11, 123], ⟨areaIndex (0, 5, 9), true, ((mkRat (186343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [45, 31, 143, 21, 117, 138], ⟨areaIndex (4, 5, 9), true, ((mkRat (29039) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [145, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (8377) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [31, 146, 129], ⟨areaIndex (0, 4, 7), true, ((mkRat (605939) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [19, 22, 140], ⟨areaIndex (3, 4, 5), true, ((mkRat (92277) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [21, 143, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (362119) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [22, 145, 139], ⟨areaIndex (3, 5, 7), true, ((mkRat (100403) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [22, 25, 141], ⟨areaIndex (3, 5, 9), true, ((mkRat (320639) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [31, 148, 33], ⟨areaIndex (4, 5, 7), true, ((mkRat (75539) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [31, 29, 144], ⟨areaIndex (4, 6, 7), true, ((mkRat (314441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [149, 11, 8, 150, 39], ⟨areaIndex (0, 5, 7), true, ((mkRat (7591) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [152, 22, 19, 153, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (59723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [136, 1, 16, 7, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (8809) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [21, 150, 31, 7, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (130713) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [21, 155, 151, 31, 45], ⟨areaIndex (4, 5, 9), true, ((mkRat (116429) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [26, 13, 133, 35, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (19459) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [162, 21, 35, 7, 13, 152, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (126443) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 154, 144, 8, 163, 22, 47], ⟨areaIndex (0, 6, 9), true, ((mkRat (159587) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 156, 159, 12, 1, 158, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (144129) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 35, 152, 13, 149, 32, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (92213) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [136, 7, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (607731) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [158, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (104883) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 160, 163], ⟨areaIndex (0, 4, 7), true, ((mkRat (37957) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 166, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (185213) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 158, 139], ⟨areaIndex (3, 5, 7), true, ((mkRat (201147) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [31, 161, 33], ⟨areaIndex (4, 5, 7), true, ((mkRat (302429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [37, 15, 11, 2, 12, 165, 156], ⟨areaIndex (5, 6, 7), true, ((mkRat (19047) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [40, 158, 12, 50, 11, 151, 172], ⟨areaIndex (4, 5, 6), true, ((mkRat (91703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [40, 158, 12, 50, 147, 154, 33], ⟨areaIndex (5, 6, 9), true, ((mkRat (135317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [41, 25, 164, 50, 162, 26, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (105369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [43, 32, 13, 160, 168, 152, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (17649) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [43, 32, 13, 160, 12, 156, 176], ⟨areaIndex (6, 7, 9), true, ((mkRat (8057) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [44, 174, 22, 19, 152, 171], ⟨areaIndex (3, 6, 7), true, ((mkRat (1868) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [45, 31, 177, 21, 7, 169], ⟨areaIndex (0, 4, 9), true, ((mkRat (8177) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [45, 31, 177, 21, 8, 11, 157], ⟨areaIndex (0, 5, 9), true, ((mkRat (93369) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [45, 31, 177, 21, 151, 172], ⟨areaIndex (4, 5, 9), true, ((mkRat (29119) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [179, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (209819) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [31, 180, 163], ⟨areaIndex (0, 4, 7), true, ((mkRat (12151) 20000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [19, 22, 174], ⟨areaIndex (3, 4, 5), true, ((mkRat (184703) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [21, 177, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (36249) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [22, 179, 173], ⟨areaIndex (3, 5, 7), true, ((mkRat (201511) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [22, 25, 175], ⟨areaIndex (3, 5, 9), true, ((mkRat (321317) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [31, 182, 33], ⟨areaIndex (4, 5, 7), true, ((mkRat (75619) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [31, 29, 178], ⟨areaIndex (4, 6, 7), true, ((mkRat (9841) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [183, 11, 8, 184, 39], ⟨areaIndex (0, 5, 7), true, ((mkRat (9513) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [186, 22, 19, 187, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (29931) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [170, 1, 16, 7, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (282097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [21, 184, 31, 7, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (52341) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [21, 189, 185, 31, 45], ⟨areaIndex (4, 5, 9), true, ((mkRat (14567) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [26, 13, 167, 35, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (195081) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [196, 21, 35, 7, 13, 186, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (63259) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 188, 178, 8, 197, 22, 47], ⟨areaIndex (0, 6, 9), true, ((mkRat (159997) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 190, 193, 12, 1, 192, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (144349) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 35, 186, 13, 183, 32, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (184553) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [170, 7, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (608229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [192, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (41981) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 194, 197], ⟨areaIndex (0, 4, 7), true, ((mkRat (607741) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 200, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (370553) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 192, 173], ⟨areaIndex (3, 5, 7), true, ((mkRat (201597) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [31, 195, 33], ⟨areaIndex (4, 5, 7), true, ((mkRat (37817) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [37, 15, 11, 2, 12, 199, 190], ⟨areaIndex (5, 6, 7), true, ((mkRat (190683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [40, 192, 12, 50, 11, 185, 206], ⟨areaIndex (4, 5, 6), true, ((mkRat (183471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [40, 192, 12, 50, 181, 188, 33], ⟨areaIndex (5, 6, 9), true, ((mkRat (27099) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [41, 25, 198, 50, 196, 26, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (26357) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [43, 32, 13, 194, 202, 186, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (176581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [43, 32, 13, 194, 12, 190, 210], ⟨areaIndex (6, 7, 9), true, ((mkRat (64503) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [44, 208, 22, 19, 186, 205], ⟨areaIndex (3, 6, 7), true, ((mkRat (119751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [45, 31, 211, 21, 7, 203], ⟨areaIndex (0, 4, 9), true, ((mkRat (130869) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [45, 31, 211, 21, 8, 11, 191], ⟨areaIndex (0, 5, 9), true, ((mkRat (186873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [45, 31, 211, 21, 185, 206], ⟨areaIndex (4, 5, 9), true, ((mkRat (58273) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [213, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (419837) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [31, 214, 197], ⟨areaIndex (0, 4, 7), true, ((mkRat (303887) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [19, 22, 208], ⟨areaIndex (3, 4, 5), true, ((mkRat (369471) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [21, 211, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (362581) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [22, 213, 207], ⟨areaIndex (3, 5, 7), true, ((mkRat (201717) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [22, 25, 209], ⟨areaIndex (3, 5, 9), true, ((mkRat (64299) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [31, 216, 33], ⟨areaIndex (4, 5, 7), true, ((mkRat (151273) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [31, 29, 212], ⟨areaIndex (4, 6, 7), true, ((mkRat (157503) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [217, 11, 8, 218, 39], ⟨areaIndex (0, 5, 7), true, ((mkRat (304533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [220, 22, 19, 221, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (119803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [204, 1, 16, 7, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (5643) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [21, 218, 31, 7, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (16359) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [21, 223, 219, 31, 45], ⟨areaIndex (4, 5, 9), true, ((mkRat (116559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [26, 13, 201, 35, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (9761) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [230, 21, 35, 7, 13, 220, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (63269) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 222, 212, 8, 231, 22, 47], ⟨areaIndex (0, 6, 9), true, ((mkRat (80043) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 224, 227, 12, 1, 226, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (144397) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 35, 220, 13, 217, 32, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (23073) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [204, 7, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (152089) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [226, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (419889) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 228, 231], ⟨areaIndex (0, 4, 7), true, ((mkRat (30391) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 234, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (46323) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 226, 207], ⟨areaIndex (3, 5, 7), true, ((mkRat (201743) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [31, 229, 33], ⟨areaIndex (4, 5, 7), true, ((mkRat (302559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [37, 15, 11, 2, 12, 233, 224], ⟨areaIndex (5, 6, 7), true, ((mkRat (190727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [40, 226, 12, 50, 11, 219, 240], ⟨areaIndex (4, 5, 6), true, ((mkRat (36697) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [40, 226, 12, 50, 215, 222, 33], ⟨areaIndex (5, 6, 9), true, ((mkRat (33887) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [41, 25, 232, 50, 230, 26, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (21089) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [43, 32, 13, 228, 236, 220, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (35321) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [43, 32, 13, 228, 12, 224, 244], ⟨areaIndex (6, 7, 9), true, ((mkRat (129027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [44, 242, 22, 19, 220, 239], ⟨areaIndex (3, 6, 7), true, ((mkRat (119811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [45, 31, 245, 21, 7, 237], ⟨areaIndex (0, 4, 9), true, ((mkRat (32719) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [45, 31, 245, 21, 8, 11, 225], ⟨areaIndex (0, 5, 9), true, ((mkRat (186893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [45, 31, 245, 21, 219, 240], ⟨areaIndex (4, 5, 9), true, ((mkRat (58281) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [247, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (419897) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [31, 248, 231], ⟨areaIndex (0, 4, 7), true, ((mkRat (151957) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [19, 22, 242], ⟨areaIndex (3, 4, 5), true, ((mkRat (73897) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [21, 245, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (72521) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [22, 247, 241], ⟨areaIndex (3, 5, 7), true, ((mkRat (201769) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [22, 25, 243], ⟨areaIndex (3, 5, 9), true, ((mkRat (80387) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [31, 250, 33], ⟨areaIndex (4, 5, 7), true, ((mkRat (151281) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [31, 29, 246], ⟨areaIndex (4, 6, 7), true, ((mkRat (315027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [254, 22, 19, 255, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (119823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [238, 1, 16, 7, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (282163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [21, 252, 31, 7, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (261753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [21, 257, 253, 31, 45], ⟨areaIndex (4, 5, 9), true, ((mkRat (23313) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [26, 13, 235, 35, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (39051) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [263, 21, 35, 7, 13, 254, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (126543) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 256, 246, 8, 264, 22, 47], ⟨areaIndex (0, 6, 9), true, ((mkRat (160107) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 258, 260, 12, 1, 259, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (18051) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 35, 254, 13, 251, 32, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (92297) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [238, 7, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (608387) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [259, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (419909) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 261, 264], ⟨areaIndex (0, 4, 7), true, ((mkRat (607839) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 267, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (185297) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 259, 241], ⟨areaIndex (3, 5, 7), true, ((mkRat (8071) 20000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [31, 262, 33], ⟨areaIndex (4, 5, 7), true, ((mkRat (60513) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [37, 15, 11, 2, 12, 266, 258], ⟨areaIndex (5, 6, 7), true, ((mkRat (190737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [40, 259, 12, 50, 11, 253, 273], ⟨areaIndex (4, 5, 6), true, ((mkRat (183489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [40, 259, 12, 50, 249, 256, 33], ⟨areaIndex (5, 6, 9), true, ((mkRat (3389) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [40, 259, 12, 50, 13, 267, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (104153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [41, 25, 265, 50, 263, 26, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (2109) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [43, 32, 13, 261, 269, 254, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (176611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [43, 32, 13, 261, 12, 258, 278], ⟨areaIndex (6, 7, 9), true, ((mkRat (16129) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [44, 275, 22, 19, 254, 272], ⟨areaIndex (3, 6, 7), true, ((mkRat (4793) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [45, 31, 279, 21, 7, 270], ⟨areaIndex (0, 4, 9), true, ((mkRat (52351) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [281, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (419911) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [31, 282, 264], ⟨areaIndex (0, 4, 7), true, ((mkRat (607841) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [19, 22, 275], ⟨areaIndex (3, 4, 5), true, ((mkRat (369489) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [21, 279, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (362611) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [22, 281, 274], ⟨areaIndex (3, 5, 7), true, ((mkRat (201781) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [22, 25, 276], ⟨areaIndex (3, 5, 9), true, ((mkRat (8039) 25000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [31, 29, 280], ⟨areaIndex (4, 6, 7), true, ((mkRat (39379) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [32, 29, 277], ⟨areaIndex (4, 6, 8), true, ((mkRat (290153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [286, 22, 19, 287, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (29957) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [271, 1, 16, 7, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (35271) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [21, 284, 31, 7, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (65439) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [26, 13, 268, 35, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (3051) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [294, 21, 35, 7, 13, 286, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (253089) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [12, 288, 280, 8, 295, 22, 47], ⟨areaIndex (0, 6, 9), true, ((mkRat (160113) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 289, 292, 12, 1, 291, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (288821) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 35, 286, 13, 283, 32, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (46149) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [291, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (209957) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [31, 293, 295], ⟨areaIndex (0, 4, 7), true, ((mkRat (121569) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [32, 293, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (111939) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 298, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (92649) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [37, 15, 11, 2, 12, 297, 289], ⟨areaIndex (5, 6, 7), true, ((mkRat (9537) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [41, 25, 296, 50, 294, 26, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (105451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [43, 32, 13, 293, 299, 286, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (176613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [43, 32, 13, 293, 12, 289, 304], ⟨areaIndex (6, 7, 9), true, ((mkRat (129033) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [21, 305, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (362613) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [22, 291, 303], ⟨areaIndex (3, 5, 7), true, ((mkRat (25223) 62500))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [31, 29, 306], ⟨areaIndex (4, 6, 7), true, ((mkRat (315033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [307, 22, 19, 308, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (119829) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [309, 8, 12, 285, 300, 22, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (166113) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [302, 7, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (608399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [310, 50, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (83983) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 35, 307, 13, 313, 32, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (184597) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [21, 314, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (370597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [39, 19, 311, 50, 312, 315], ⟨areaIndex (3, 6, 8), true, ((mkRat (34291) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 301 (0, 4, 8) false, [((mkRat (-111939) 250000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 4 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 307 (3, 4, 7) false, [((mkRat (-1362613) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 315 (3, 4, 8) false, [((mkRat (-1370597) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 16 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 290 (4, 6, 8) true, [((mkRat (-290153) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 305 (3, 7, 9) true, [((mkRat (-176613) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 35 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 21 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 314 (3, 8, 9) true, [((mkRat (-184597) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 22 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 11 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 311 (0, 4, 6) false, [((mkRat (-166113) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 316 (3, 6, 8) false, [((mkRat (-34291) 250000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 33 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 277 (6, 8, 9) true, [((mkRat (-104153) 1000000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 18 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 26 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 30 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 31 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 25 (3, 6, 9) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 12]), (-1, [6, 13]), (-1, [7]), (1, [7, 12]), (1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 14 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩],
    [⟨0, 10, true, ((mkRat (65921) 100000))⟩,
    ⟨1, 0, true, ((mkRat (793191) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (347) 500))⟩,
    ⟨2, 8, true, ((mkRat (807083) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (75401) 125000))⟩,
    ⟨3, 11, true, ((mkRat (385167) 500000))⟩,
    ⟨4, 0, false, ((mkRat (199293) 200000))⟩,
    ⟨5, 4, true, ((mkRat (93329) 1000000))⟩,
    ⟨6, 7, false, ((mkRat (256561) 500000))⟩,
    ⟨7, 12, false, ((mkRat (762511) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (12526) 15625))⟩,
    ⟨9, 12, true, ((mkRat (132277) 250000))⟩,
    ⟨10, 12, false, ((mkRat (362211) 500000))⟩,
    ⟨11, 7, true, ((mkRat (272201) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (58581) 125000))⟩,
    ⟨13, 6, true, ((mkRat (40817) 100000))⟩,
    ⟨14, 6, false, ((mkRat (823653) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (127179) 200000))⟩,
    ⟨16, 12, false, ((mkRat (359467) 500000))⟩,
    ⟨17, 5, false, ((mkRat (167663) 250000))⟩,
    ⟨1, 10, true, ((mkRat (696461) 1000000))⟩,
    ⟨18, 3, true, ((mkRat (279989) 1000000))⟩,
    ⟨19, 1, false, ((mkRat (924279) 1000000))⟩,
    ⟨20, 8, true, ((mkRat (810757) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (603899) 1000000))⟩,
    ⟨21, 9, false, ((mkRat (843687) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (970371) 1000000))⟩,
    ⟨5, 4, true, ((mkRat (95839) 1000000))⟩,
    ⟨6, 7, false, ((mkRat (512313) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (809893) 1000000))⟩,
    ⟨9, 12, true, ((mkRat (66237) 125000))⟩,
    ⟨22, 13, false, ((mkRat (816581) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (137491) 500000))⟩,
    ⟨12, 3, true, ((mkRat (11263) 40000))⟩,
    ⟨12, 4, false, ((mkRat (43411) 250000))⟩,
    ⟨12, 5, true, ((mkRat (474961) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (204827) 500000))⟩,
    ⟨14, 6, false, ((mkRat (823267) 1000000))⟩,
    ⟨23, 6, false, ((mkRat (164629) 200000))⟩,
    ⟨15, 13, true, ((mkRat (639717) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (359093) 500000))⟩,
    ⟨24, 2, false, ((mkRat (245567) 1000000))⟩,
    ⟨17, 5, false, ((mkRat (661583) 1000000))⟩,
    ⟨25, 1, true, ((mkRat (75743) 200000))⟩,
    ⟨25, 2, true, ((mkRat (50309) 500000))⟩,
    ⟨1, 10, true, ((mkRat (71519) 100000))⟩,
    ⟨18, 3, true, ((mkRat (143759) 500000))⟩,
    ⟨19, 1, false, ((mkRat (92221) 100000))⟩,
    ⟨20, 8, true, ((mkRat (832739) 1000000))⟩,
    ⟨20, 10, false, ((mkRat (218711) 250000))⟩,
    ⟨2, 9, true, ((mkRat (609561) 1000000))⟩,
    ⟨21, 9, false, ((mkRat (105207) 125000))⟩,
    ⟨4, 0, false, ((mkRat (963509) 1000000))⟩,
    ⟨5, 4, true, ((mkRat (48261) 500000))⟩,
    ⟨26, 1, true, ((mkRat (380719) 1000000))⟩,
    ⟨6, 7, false, ((mkRat (505977) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (407709) 500000))⟩,
    ⟨9, 12, true, ((mkRat (21449) 40000))⟩,
    ⟨22, 13, false, ((mkRat (407099) 500000))⟩,
    ⟨11, 7, true, ((mkRat (27683) 100000))⟩,
    ⟨12, 4, false, ((mkRat (85019) 500000))⟩,
    ⟨12, 5, true, ((mkRat (476679) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (411819) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (82297) 100000))⟩,
    ⟨23, 6, false, ((mkRat (205239) 250000))⟩,
    ⟨15, 13, true, ((mkRat (128857) 200000))⟩,
    ⟨16, 12, false, ((mkRat (44811) 62500))⟩,
    ⟨24, 2, false, ((mkRat (119637) 500000))⟩,
    ⟨24, 3, false, ((mkRat (4967) 12500))⟩,
    ⟨17, 5, false, ((mkRat (328741) 500000))⟩],
    [((mkRat (793191) 1000000), (mkRat (963509) 1000000)), ((mkRat (380719) 1000000), (mkRat (92221) 100000)), ((mkRat (50309) 500000), (mkRat (119637) 500000)), ((mkRat (143759) 500000), (mkRat (4967) 12500)), ((mkRat (48261) 500000), (mkRat (85019) 500000)), ((mkRat (476679) 1000000), (mkRat (328741) 500000)), ((mkRat (411819) 1000000), (mkRat (205239) 250000)), ((mkRat (27683) 100000), (mkRat (505977) 1000000)), ((mkRat (832739) 1000000), 1), ((mkRat (609561) 1000000), (mkRat (105207) 125000)), ((mkRat (71519) 100000), (mkRat (218711) 250000)), ((mkRat (407709) 500000), 1), ((mkRat (21449) 40000), (mkRat (44811) 62500)), ((mkRat (128857) 200000), (mkRat (407099) 500000))]⟩⟩

def bittt_node_rmmpppppppStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-108998331897) 250000000000)),
    .box (0, 3, 6) true ((mkRat (-10049571757) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-14772852643) 31250000000)),
    .box (0, 4, 6) false ((mkRat (-2634549741) 12500000000)),
    .box (0, 4, 9) false ((mkRat (-1329345517) 6250000000)),
    .box (0, 5, 7) false ((mkRat (-253835690853) 1000000000000)),
    .box (0, 5, 8) false ((mkRat (-17087805401) 100000000000)),
    .box (0, 5, 9) false ((mkRat (-117162597251) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (66925905641) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-44453209697) 200000000000)),
    .box (1, 3, 5) false ((mkRat (-8972636113) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-553031303) 8000000000)),
    .box (1, 5, 6) true ((mkRat (31913447047) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-81786099011) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-24800778551) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-47450880097) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-44211074433) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-51411529021) 250000000000)),
    .box (1, 6, 9) true ((mkRat (4182190361) 250000000000)),
    .box (1, 8, 9) false ((mkRat (6459174833) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-74701510059) 500000000000)),
    .box (2, 4, 9) false ((mkRat (191328071) 4000000000)),
    .box (2, 5, 7) false ((mkRat (-343891362621) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-331228381467) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-209865052659) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-2054246027) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-83352000039) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-11220868939) 31250000000)),
    .box (3, 5, 9) false ((mkRat (-71094662191) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-1253035441) 100000000000)),
    .box (3, 6, 9) false ((mkRat (90655055877) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-18512021909) 100000000000)),
    .box (4, 5, 9) true ((mkRat (-44900322157) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-49698841073) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (16415389449) 200000000000)),
    .box (6, 7, 9) true ((mkRat (44218193243) 1000000000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (167377882541) 250000000000)),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (793191) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (660521080149) 1000000000000))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (17013153759) 40000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (5655763021) 6250000000))),
    (.floor (0, 3, 5) true, ((mkRat (108998331897) 250000000000))),
    (.floor (0, 3, 7) true, ((mkRat (370287) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (75761322093) 125000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (1557183037) 3125000000))),
    (.floor (0, 4, 9) false, ((mkRat (1329345517) 6250000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (4785749203) 12500000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (242767628469) 250000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (161942537351) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (378933733649) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (15204882259) 20000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (412370120201) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (160099161869) 250000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (146485612389) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (131994059079) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (132057608133) 250000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (167377882541) 250000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [40, 31, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (454397) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 22, 31], ⟨areaIndex (3, 8, 9), false, ((mkRat (342231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [13, 2, 11, 5, 34], ⟨areaIndex (0, 5, 9), true, ((mkRat (154981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [20, 8, 23, 7, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (53207) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [21, 48, 20, 9, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (9661) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [21, 11, 26, 7, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (67517) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [22, 12, 30, 7, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (35899) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [22, 12, 30, 7, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (247169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [22, 26, 50, 30, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (108607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [25, 15, 10, 33, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (7599) 40000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [51, 15, 30, 10, 22, 54, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (157313) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [54, 22, 33, 7, 15, 51, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (243329) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [27, 8, 14, 50, 12, 23, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (148899) 500000))⟩⟩,
    ⟨.relation (.six 5 9 0 4 6 7), [57, 32, 27, 47, 14, 53, 39], ⟨areaIndex (5, 6, 9), true, ((mkRat (19651) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 33, 51, 15, 9, 31, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (8809) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [7, 36, 11], ⟨areaIndex (3, 4, 5), true, ((mkRat (350151) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [22, 7, 45], ⟨areaIndex (0, 3, 9), true, ((mkRat (21741) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [49, 48, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (201219) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [30, 52, 56], ⟨areaIndex (0, 4, 7), true, ((mkRat (291749) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [22, 55, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (343313) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 59, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (18109) 50000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [23, 24, 58], ⟨areaIndex (3, 5, 9), true, ((mkRat (56851) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [30, 53, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (294607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [34, 17, 11, 2, 3, 63], ⟨areaIndex (0, 5, 7), true, ((mkRat (302183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 9, false⟩, [34, 17, 11, 2, 5, 52], ⟨areaIndex (0, 5, 9), true, ((mkRat (32671) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [35, 20, 57, 48, 62, 64], ⟨areaIndex (3, 6, 7), true, ((mkRat (22757) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 9, true⟩, [37, 70, 14, 48, 61, 56], ⟨areaIndex (0, 6, 9), true, ((mkRat (13503) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [37, 70, 14, 48, 69, 66, 32], ⟨areaIndex (5, 6, 9), true, ((mkRat (15879) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [38, 24, 71, 48, 54, 25, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (52431) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [40, 31, 15, 52, 62, 64, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (10893) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [40, 31, 15, 52, 14, 27, 73], ⟨areaIndex (6, 7, 9), true, ((mkRat (124589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [42, 30, 74, 22, 7, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (8193) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [42, 30, 74, 22, 8, 11, 68], ⟨areaIndex (0, 5, 9), true, ((mkRat (95131) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 8, true⟩, [42, 30, 74, 22, 43, 25], ⟨areaIndex (3, 8, 9), false, ((mkRat (1018) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [42, 30, 74, 22, 60, 67], ⟨areaIndex (4, 5, 9), true, ((mkRat (11357) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [70, 48, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (419613) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [30, 76, 56], ⟨areaIndex (0, 4, 7), true, ((mkRat (119701) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [22, 74, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (11259) 31250))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [23, 24, 72], ⟨areaIndex (3, 5, 9), true, ((mkRat (39129) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [30, 79, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (29957) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [30, 28, 75], ⟨areaIndex (4, 6, 7), true, ((mkRat (310589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [82, 48, 20, 80, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (2383) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [65, 1, 18, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (57841) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [82, 11, 84, 7, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (369321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [22, 81, 30, 7, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (13241) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [22, 84, 88, 30, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (117821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [25, 15, 10, 33, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (9979) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [91, 22, 33, 7, 15, 82, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (25789) 100000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [85, 8, 14, 88, 81, 23, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (336697) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [14, 83, 75, 8, 92, 23, 44], ⟨areaIndex (0, 6, 9), true, ((mkRat (80219) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 85, 87, 14, 1, 86, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (157813) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 33, 82, 15, 80, 31, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (37997) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [82, 7, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (440469) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [65, 7, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (125341) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [30, 89, 92], ⟨areaIndex (0, 4, 7), true, ((mkRat (61571) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 96, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (75197) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [30, 90, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (303821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [34, 17, 11, 2, 3, 99], ⟨areaIndex (0, 5, 7), true, ((mkRat (310007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [34, 17, 11, 2, 14, 95, 85], ⟨areaIndex (5, 6, 7), true, ((mkRat (49983) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [35, 20, 93, 48, 97, 82], ⟨areaIndex (3, 6, 7), true, ((mkRat (121147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [37, 104, 14, 48, 77, 83, 32], ⟨areaIndex (5, 6, 9), true, ((mkRat (33887) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [38, 24, 94, 48, 91, 25, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (106037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [40, 31, 15, 89, 97, 82, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (45569) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [40, 31, 15, 89, 14, 85, 106], ⟨areaIndex (6, 7, 9), true, ((mkRat (129989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [42, 30, 107, 22, 7, 99], ⟨areaIndex (0, 4, 9), true, ((mkRat (5357) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [42, 30, 107, 22, 8, 11, 102], ⟨areaIndex (0, 5, 9), true, ((mkRat (4791) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [42, 30, 107, 22, 88, 101], ⟨areaIndex (4, 5, 9), true, ((mkRat (11857) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [30, 109, 92], ⟨areaIndex (0, 4, 7), true, ((mkRat (30937) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [22, 107, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (92069) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [23, 104, 103], ⟨areaIndex (3, 5, 7), true, ((mkRat (414079) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [23, 24, 105], ⟨areaIndex (3, 5, 9), true, ((mkRat (80387) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [30, 111, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (30457) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [30, 28, 108], ⟨areaIndex (4, 6, 7), true, ((mkRat (315989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [97, 11, 8, 112, 35], ⟨areaIndex (0, 5, 7), true, ((mkRat (319987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [113, 23, 20, 114, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (62087) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [100, 1, 18, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (295219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [113, 11, 116, 7, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (93927) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [22, 112, 30, 7, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (8387) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [22, 116, 121, 30, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (119827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [25, 15, 98, 33, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (41093) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [124, 22, 33, 7, 15, 113, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (65083) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [14, 115, 108, 8, 125, 23, 44], ⟨areaIndex (0, 6, 9), true, ((mkRat (165477) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 117, 120, 14, 1, 119, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (40257) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 33, 113, 15, 97, 31, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (193237) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [113, 7, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (448457) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [100, 7, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (64051) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [30, 122, 125], ⟨areaIndex (0, 4, 7), true, ((mkRat (155429) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 128, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (379237) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [23, 119, 103], ⟨areaIndex (3, 5, 7), true, ((mkRat (208553) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [30, 123, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (305827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [34, 17, 11, 2, 14, 127, 117], ⟨areaIndex (5, 6, 7), true, ((mkRat (40561) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [37, 119, 14, 48, 11, 121, 134], ⟨areaIndex (4, 5, 6), true, ((mkRat (93729) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [37, 119, 14, 48, 110, 115, 32], ⟨areaIndex (5, 6, 9), true, ((mkRat (137207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [38, 24, 126, 48, 124, 25, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (106757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [40, 31, 15, 122, 129, 113, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (46149) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [40, 31, 15, 122, 14, 117, 138], ⟨areaIndex (6, 7, 9), true, ((mkRat (32787) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [41, 136, 23, 20, 113, 133], ⟨areaIndex (3, 6, 7), true, ((mkRat (62327) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [42, 30, 139, 22, 7, 131], ⟨areaIndex (0, 4, 9), true, ((mkRat (67227) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [42, 30, 139, 22, 8, 11, 118], ⟨areaIndex (0, 5, 9), true, ((mkRat (96699) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [42, 30, 139, 22, 121, 134], ⟨areaIndex (4, 5, 9), true, ((mkRat (7503) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [30, 142, 125], ⟨areaIndex (0, 4, 7), true, ((mkRat (3889) 6250))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [22, 139, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (92649) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [23, 141, 135], ⟨areaIndex (3, 5, 7), true, ((mkRat (420459) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [23, 24, 137], ⟨areaIndex (3, 5, 9), true, ((mkRat (323207) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [30, 144, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (4782) 15625))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [30, 28, 140], ⟨areaIndex (4, 6, 7), true, ((mkRat (79287) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [129, 11, 8, 145, 35], ⟨areaIndex (0, 5, 7), true, ((mkRat (322323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [146, 23, 20, 147, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (25111) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [132, 1, 18, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (74159) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [146, 11, 149, 7, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (377591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [22, 145, 30, 7, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (269) 1000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [22, 149, 154, 30, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (120419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [25, 15, 130, 33, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (209407) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [157, 22, 33, 7, 15, 146, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (52287) 200000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [14, 148, 140, 8, 158, 23, 44], ⟨areaIndex (0, 6, 9), true, ((mkRat (20827) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 150, 153, 14, 1, 152, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (64707) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 33, 146, 15, 129, 31, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (243) 1250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [146, 7, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (450777) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [132, 7, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (321881) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [30, 155, 158], ⟨areaIndex (0, 4, 7), true, ((mkRat (124687) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 161, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (951) 2500))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [23, 152, 135], ⟨areaIndex (3, 5, 7), true, ((mkRat (5267) 12500))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [30, 156, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (306419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [34, 17, 11, 2, 14, 160, 150], ⟨areaIndex (5, 6, 7), true, ((mkRat (101723) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [37, 152, 14, 48, 11, 154, 167], ⟨areaIndex (4, 5, 6), true, ((mkRat (11741) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [37, 152, 14, 48, 143, 148, 32], ⟨areaIndex (5, 6, 9), true, ((mkRat (68941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [38, 24, 159, 48, 157, 25, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (107239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [40, 31, 15, 155, 162, 146, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (18527) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [40, 31, 15, 155, 14, 150, 171], ⟨areaIndex (6, 7, 9), true, ((mkRat (32883) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [41, 169, 23, 20, 146, 166], ⟨areaIndex (3, 6, 7), true, ((mkRat (62849) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [42, 30, 172, 22, 7, 164], ⟨areaIndex (0, 4, 9), true, ((mkRat (269211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [42, 30, 172, 22, 8, 11, 151], ⟨areaIndex (0, 5, 9), true, ((mkRat (19381) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [42, 30, 172, 22, 154, 167], ⟨areaIndex (4, 5, 9), true, ((mkRat (30121) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [30, 175, 158], ⟨areaIndex (0, 4, 7), true, ((mkRat (311823) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [22, 172, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (37127) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [23, 174, 168], ⟨areaIndex (3, 5, 7), true, ((mkRat (6596) 15625))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [23, 24, 170], ⟨areaIndex (3, 5, 9), true, ((mkRat (161941) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [30, 177, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (76621) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [30, 28, 173], ⟨areaIndex (4, 6, 7), true, ((mkRat (79383) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [162, 11, 8, 178, 35], ⟨areaIndex (0, 5, 7), true, ((mkRat (323177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [179, 23, 20, 180, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (125929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [165, 1, 18, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (148571) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [179, 11, 182, 7, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (189073) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [22, 178, 30, 7, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (4207) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [22, 182, 187, 30, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (120593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [25, 15, 163, 33, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (42067) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [190, 22, 33, 7, 15, 179, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (261717) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [14, 181, 173, 8, 191, 23, 44], ⟨areaIndex (0, 6, 9), true, ((mkRat (166999) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 183, 186, 14, 1, 185, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (64801) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 33, 179, 15, 162, 31, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (194737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [179, 7, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (451451) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [165, 7, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (25797) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [30, 188, 191], ⟨areaIndex (0, 4, 7), true, ((mkRat (124793) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 194, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (380737) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [23, 185, 168], ⟨areaIndex (3, 5, 7), true, ((mkRat (3379) 8000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [30, 189, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (306593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [34, 17, 11, 2, 14, 193, 183], ⟨areaIndex (5, 6, 7), true, ((mkRat (203653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [37, 185, 14, 48, 11, 187, 200], ⟨areaIndex (4, 5, 6), true, ((mkRat (187973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [37, 185, 14, 48, 176, 181, 32], ⟨areaIndex (5, 6, 9), true, ((mkRat (69041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [38, 24, 192, 48, 190, 25, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (107353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [40, 31, 15, 188, 195, 179, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (92733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [40, 31, 15, 188, 14, 183, 204], ⟨areaIndex (6, 7, 9), true, ((mkRat (131641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [41, 202, 23, 20, 179, 199], ⟨areaIndex (3, 6, 7), true, ((mkRat (62983) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [42, 30, 205, 22, 7, 197], ⟨areaIndex (0, 4, 9), true, ((mkRat (33663) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [42, 30, 205, 22, 8, 11, 184], ⟨areaIndex (0, 5, 9), true, ((mkRat (4849) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [42, 30, 205, 22, 187, 200], ⟨areaIndex (4, 5, 9), true, ((mkRat (30153) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [30, 208, 191], ⟨areaIndex (0, 4, 7), true, ((mkRat (624021) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [22, 205, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (185733) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [23, 207, 201], ⟨areaIndex (3, 5, 7), true, ((mkRat (422619) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [23, 24, 203], ⟨areaIndex (3, 5, 9), true, ((mkRat (162041) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [30, 210, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (76653) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [30, 28, 206], ⟨areaIndex (4, 6, 7), true, ((mkRat (317641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [195, 11, 8, 211, 35], ⟨areaIndex (0, 5, 7), true, ((mkRat (32341) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [212, 23, 20, 213, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (31509) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [198, 1, 18, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (297289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [212, 11, 215, 7, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (94577) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [22, 211, 30, 7, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (134657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [22, 215, 220, 30, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (30161) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [25, 15, 196, 33, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (210667) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [223, 22, 33, 7, 15, 212, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (26181) 100000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [14, 214, 206, 8, 224, 23, 44], ⟨areaIndex (0, 6, 9), true, ((mkRat (16711) 100000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 216, 219, 14, 1, 218, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (324139) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 33, 212, 15, 195, 31, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (38967) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [212, 7, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (451647) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [198, 7, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (322631) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [30, 221, 224], ⟨areaIndex (0, 4, 7), true, ((mkRat (156031) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 227, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (76167) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [23, 218, 201], ⟨areaIndex (3, 5, 7), true, ((mkRat (422689) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [30, 222, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (76661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [34, 17, 11, 2, 14, 226, 216], ⟨areaIndex (5, 6, 7), true, ((mkRat (3183) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [37, 218, 14, 48, 11, 220, 233], ⟨areaIndex (4, 5, 6), true, ((mkRat (188007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [37, 218, 14, 48, 209, 214, 32], ⟨areaIndex (5, 6, 9), true, ((mkRat (69073) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [38, 24, 225, 48, 223, 25, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (53697) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [40, 31, 15, 221, 228, 212, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (185523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [40, 31, 15, 221, 14, 216, 237], ⟨areaIndex (6, 7, 9), true, ((mkRat (32919) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [41, 235, 23, 20, 212, 232], ⟨areaIndex (3, 6, 7), true, ((mkRat (126047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [42, 30, 238, 22, 7, 230], ⟨areaIndex (0, 4, 9), true, ((mkRat (67333) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [42, 30, 238, 22, 8, 11, 217], ⟨areaIndex (0, 5, 9), true, ((mkRat (194001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [42, 30, 238, 22, 220, 233], ⟨areaIndex (4, 5, 9), true, ((mkRat (2413) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [30, 241, 224], ⟨areaIndex (0, 4, 7), true, ((mkRat (312071) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [22, 238, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (371523) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [23, 240, 234], ⟨areaIndex (3, 5, 7), true, ((mkRat (422759) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [23, 24, 236], ⟨areaIndex (3, 5, 9), true, ((mkRat (162073) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [30, 243, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (6133) 20000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [30, 28, 239], ⟨areaIndex (4, 6, 7), true, ((mkRat (79419) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [228, 11, 8, 244, 35], ⟨areaIndex (0, 5, 7), true, ((mkRat (323483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [245, 23, 20, 246, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (126067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [231, 1, 18, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (74333) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [245, 11, 248, 7, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (94589) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [22, 244, 30, 7, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (53867) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [22, 248, 253, 30, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (120659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [25, 15, 229, 33, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (210763) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [256, 22, 33, 7, 15, 245, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (261837) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [14, 247, 239, 8, 257, 23, 44], ⟨areaIndex (0, 6, 9), true, ((mkRat (83573) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 249, 252, 14, 1, 251, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (16209) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 33, 245, 15, 228, 31, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (12179) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [245, 7, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (56463) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [231, 7, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (8067) 12500))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [30, 254, 257], ⟨areaIndex (0, 4, 7), true, ((mkRat (156043) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 260, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (5951) 15625))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [23, 251, 234], ⟨areaIndex (3, 5, 7), true, ((mkRat (422779) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [30, 255, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (306659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [34, 17, 11, 2, 14, 259, 249], ⟨areaIndex (5, 6, 7), true, ((mkRat (203731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [37, 251, 14, 48, 11, 253, 266], ⟨areaIndex (4, 5, 6), true, ((mkRat (188017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [37, 251, 14, 48, 242, 247, 32], ⟨areaIndex (5, 6, 9), true, ((mkRat (27633) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [38, 24, 258, 48, 256, 25, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (21481) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [40, 31, 15, 254, 261, 245, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (185539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [40, 31, 15, 254, 14, 249, 270], ⟨areaIndex (6, 7, 9), true, ((mkRat (65843) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [41, 268, 23, 20, 245, 265], ⟨areaIndex (3, 6, 7), true, ((mkRat (12607) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [42, 30, 271, 22, 7, 263], ⟨areaIndex (0, 4, 9), true, ((mkRat (269341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [42, 30, 271, 22, 8, 11, 250], ⟨areaIndex (0, 5, 9), true, ((mkRat (97007) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [42, 30, 271, 22, 253, 266], ⟨areaIndex (4, 5, 9), true, ((mkRat (120661) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [30, 274, 257], ⟨areaIndex (0, 4, 7), true, ((mkRat (312089) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [22, 271, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (371539) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [23, 273, 267], ⟨areaIndex (3, 5, 7), true, ((mkRat (422801) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [23, 24, 269], ⟨areaIndex (3, 5, 9), true, ((mkRat (64833) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [30, 276, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (306661) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [30, 28, 272], ⟨areaIndex (4, 6, 7), true, ((mkRat (158843) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [278, 23, 20, 279, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (31519) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [264, 1, 18, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (59469) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [278, 11, 281, 7, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (37837) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [22, 277, 30, 7, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (134671) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [22, 281, 285, 30, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (15083) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [25, 15, 262, 33, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (210791) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [288, 22, 33, 7, 15, 278, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (65461) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [14, 280, 272, 8, 289, 23, 44], ⟨areaIndex (0, 6, 9), true, ((mkRat (41789) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 282, 284, 14, 1, 283, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (10131) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [278, 7, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (11293) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [264, 7, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (645389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [30, 286, 289], ⟨areaIndex (0, 4, 7), true, ((mkRat (312093) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [23, 283, 267], ⟨areaIndex (3, 5, 7), true, ((mkRat (422807) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [30, 287, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (38333) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [34, 17, 11, 2, 14, 291, 282], ⟨areaIndex (5, 6, 7), true, ((mkRat (25467) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [37, 283, 14, 48, 11, 285, 296], ⟨areaIndex (4, 5, 6), true, ((mkRat (9401) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [37, 283, 14, 48, 275, 280, 32], ⟨areaIndex (5, 6, 9), true, ((mkRat (138171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [38, 24, 290, 48, 288, 25, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (107409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [40, 31, 15, 286, 292, 278, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (23193) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [40, 31, 15, 286, 14, 282, 300], ⟨areaIndex (6, 7, 9), true, ((mkRat (131689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [41, 298, 23, 20, 278, 295], ⟨areaIndex (3, 6, 7), true, ((mkRat (126077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [42, 30, 301, 22, 7, 294], ⟨areaIndex (0, 4, 9), true, ((mkRat (269343) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [22, 301, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (46443) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [23, 303, 297], ⟨areaIndex (3, 5, 7), true, ((mkRat (422813) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [23, 24, 299], ⟨areaIndex (3, 5, 9), true, ((mkRat (324171) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [30, 28, 302], ⟨areaIndex (4, 6, 7), true, ((mkRat (317689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [305, 23, 20, 306, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (126079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [305, 11, 296, 7, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (189187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 9⟩), [22, 296, 310, 30, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (24133) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [25, 15, 293, 33, 78], ⟨areaIndex (0, 7, 8), true, ((mkRat (210799) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [312, 22, 33, 7, 15, 305, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (261847) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [14, 307, 302, 8, 313, 23, 44], ⟨areaIndex (0, 6, 9), true, ((mkRat (167159) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 33, 305, 15, 292, 31, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (1559) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [305, 7, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (18069) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [30, 304, 313], ⟨areaIndex (0, 4, 7), true, ((mkRat (62419) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 315, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (3047) 8000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [30, 311, 32], ⟨areaIndex (4, 5, 7), true, ((mkRat (61333) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [37, 309, 14, 48, 15, 315, 33], ⟨areaIndex (6, 8, 9), true, ((mkRat (105501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [38, 24, 314, 48, 312, 25, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (10741) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [40, 31, 15, 304, 316, 305, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (37109) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [40, 31, 15, 304, 14, 308, 321], ⟨areaIndex (6, 7, 9), true, ((mkRat (13169) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [42, 30, 322, 22, 7, 317], ⟨areaIndex (0, 4, 9), true, ((mkRat (8417) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [30, 324, 313], ⟨areaIndex (0, 4, 7), true, ((mkRat (624191) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [22, 322, 30], ⟨areaIndex (3, 4, 7), true, ((mkRat (74309) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [30, 28, 323], ⟨areaIndex (4, 6, 7), true, ((mkRat (31769) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [31, 28, 320], ⟨areaIndex (4, 6, 8), true, ((mkRat (291501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [326, 11, 319, 7, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (3027) 8000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [327, 8, 14, 329, 325, 23, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (173073) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [318, 7, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (3227) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [35, 20, 330, 48, 331, 318], ⟨areaIndex (3, 6, 8), true, ((mkRat (72643) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 4 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 19 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 25 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 326 (3, 4, 7) false, [((mkRat (-274309) 200000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 29 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 328 (4, 6, 8) true, [((mkRat (-291501) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 33 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 22 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 30 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 315 (3, 8, 9) true, [((mkRat (-1559) 8000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 23 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 11 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 330 (0, 4, 6) false, [((mkRat (-173073) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 332 (3, 6, 8) false, [((mkRat (-72643) 500000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 32 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 16 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩],
    [⟨0, 1, true, ((mkRat (15547) 40000))⟩,
    ⟨0, 2, true, ((mkRat (25211) 250000))⟩,
    ⟨1, 0, true, ((mkRat (198321) 250000))⟩,
    ⟨1, 10, true, ((mkRat (720283) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (144783) 500000))⟩,
    ⟨3, 1, false, ((mkRat (228013) 250000))⟩,
    ⟨4, 8, true, ((mkRat (840159) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (874463) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (623827) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (420499) 500000))⟩,
    ⟨7, 0, false, ((mkRat (191761) 200000))⟩,
    ⟨8, 4, true, ((mkRat (19399) 200000))⟩,
    ⟨9, 7, false, ((mkRat (25081) 50000))⟩,
    ⟨10, 11, true, ((mkRat (207473) 250000))⟩,
    ⟨11, 12, true, ((mkRat (2699) 5000))⟩,
    ⟨12, 13, false, ((mkRat (81309) 100000))⟩,
    ⟨13, 12, false, ((mkRat (176849) 250000))⟩,
    ⟨14, 7, true, ((mkRat (17397) 62500))⟩,
    ⟨15, 4, false, ((mkRat (84129) 500000))⟩,
    ⟨15, 5, true, ((mkRat (478143) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (426747) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (813637) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (652571) 1000000))⟩,
    ⟨19, 2, false, ((mkRat (237081) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (397209) 1000000))⟩,
    ⟨20, 5, false, ((mkRat (325783) 500000))⟩,
    ⟨0, 1, true, ((mkRat (39227) 100000))⟩,
    ⟨0, 2, true, ((mkRat (101967) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (793629) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (723817) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (290987) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (181751) 200000))⟩,
    ⟨4, 8, true, ((mkRat (847363) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (10927) 12500))⟩,
    ⟨5, 9, true, ((mkRat (312999) 500000))⟩,
    ⟨6, 9, false, ((mkRat (52533) 62500))⟩,
    ⟨7, 0, false, ((mkRat (946679) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (49119) 500000))⟩,
    ⟨21, 1, true, ((mkRat (19849) 50000))⟩,
    ⟨9, 7, false, ((mkRat (500147) 1000000))⟩,
    ⟨10, 11, true, ((mkRat (16707) 20000))⟩,
    ⟨11, 12, true, ((mkRat (108423) 200000))⟩,
    ⟨12, 13, false, ((mkRat (203087) 250000))⟩,
    ⟨13, 12, false, ((mkRat (705843) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (7071) 25000))⟩,
    ⟨15, 3, true, ((mkRat (58701) 200000))⟩,
    ⟨15, 4, false, ((mkRat (10363) 62500))⟩,
    ⟨15, 5, true, ((mkRat (240727) 500000))⟩,
    ⟨16, 6, true, ((mkRat (10729) 25000))⟩,
    ⟨17, 6, false, ((mkRat (812873) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (327867) 500000))⟩,
    ⟨19, 2, false, ((mkRat (232827) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (79291) 200000))⟩,
    ⟨20, 5, false, ((mkRat (646633) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (199719) 500000))⟩,
    ⟨0, 2, true, ((mkRat (102337) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (158781) 200000))⟩,
    ⟨1, 10, true, ((mkRat (733089) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (147357) 500000))⟩,
    ⟨3, 1, false, ((mkRat (226361) 250000))⟩,
    ⟨4, 8, true, ((mkRat (858077) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (874017) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (629137) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (839463) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (235487) 250000))⟩,
    ⟨8, 4, true, ((mkRat (98731) 1000000))⟩,
    ⟨21, 1, true, ((mkRat (50489) 125000))⟩,
    ⟨9, 7, false, ((mkRat (62101) 125000))⟩,
    ⟨10, 11, true, ((mkRat (419781) 500000))⟩,
    ⟨11, 12, true, ((mkRat (68219) 125000))⟩,
    ⟨12, 13, false, ((mkRat (405499) 500000))⟩,
    ⟨13, 12, false, ((mkRat (352621) 500000))⟩,
    ⟨14, 7, true, ((mkRat (284239) 1000000))⟩,
    ⟨15, 3, true, ((mkRat (148253) 500000))⟩,
    ⟨15, 4, false, ((mkRat (163361) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (483613) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (53803) 125000))⟩,
    ⟨17, 6, false, ((mkRat (406311) 500000))⟩,
    ⟨18, 13, true, ((mkRat (658979) 1000000))⟩,
    ⟨19, 2, false, ((mkRat (45911) 200000))⟩,
    ⟨19, 3, false, ((mkRat (198103) 500000))⟩,
    ⟨20, 5, false, ((mkRat (322027) 500000))⟩],
    [((mkRat (158781) 200000), (mkRat (235487) 250000)), ((mkRat (50489) 125000), (mkRat (226361) 250000)), ((mkRat (102337) 1000000), (mkRat (45911) 200000)), ((mkRat (148253) 500000), (mkRat (198103) 500000)), ((mkRat (98731) 1000000), (mkRat (163361) 1000000)), ((mkRat (483613) 1000000), (mkRat (322027) 500000)), ((mkRat (53803) 125000), (mkRat (406311) 500000)), ((mkRat (284239) 1000000), (mkRat (62101) 125000)), ((mkRat (858077) 1000000), 1), ((mkRat (629137) 1000000), (mkRat (839463) 1000000)), ((mkRat (733089) 1000000), (mkRat (874017) 1000000)), ((mkRat (419781) 500000), 1), ((mkRat (68219) 125000), (mkRat (352621) 500000)), ((mkRat (658979) 1000000), (mkRat (405499) 500000))]⟩⟩

def bittt_node_rmmpppppppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-89222533129) 200000000000)),
    .box (0, 3, 6) true ((mkRat (-9769755679) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-49708717269) 100000000000)),
    .box (0, 4, 6) false ((mkRat (-14599105597) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-56107431603) 250000000000)),
    .box (0, 5, 7) false ((mkRat (-138920838529) 500000000000)),
    .box (0, 5, 8) false ((mkRat (-191170370557) 1000000000000)),
    .box (0, 5, 9) false ((mkRat (-65723658849) 500000000000)),
    .box (0, 6, 8) true ((mkRat (9106375431) 125000000000)),
    .box (0, 6, 9) true ((mkRat (1668237261) 25000000000)),
    .box (0, 7, 9) true ((mkRat (26569841663) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-12892871083) 50000000000)),
    .box (1, 3, 5) false ((mkRat (-2304734997) 62500000000)),
    .box (1, 3, 9) true ((mkRat (-13227613067) 125000000000)),
    .box (1, 5, 6) true ((mkRat (9380040301) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-101667031279) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-57180940503) 500000000000)),
    .box (1, 5, 9) true ((mkRat (-29869918333) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-121038000773) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-237450411201) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-6494605281) 500000000000)),
    .box (1, 8, 9) false ((mkRat (-9977826483) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-42843934019) 250000000000)),
    .box (2, 4, 9) false ((mkRat (12057425999) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-46372454079) 125000000000)),
    .box (2, 5, 8) false ((mkRat (-361151755163) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-227113725349) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-9265962349) 200000000000)),
    .box (2, 8, 9) true ((mkRat (84409269717) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-352986774849) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-99930325971) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-21373440523) 125000000000)),
    .box (3, 6, 8) false ((mkRat (-32851096969) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (18721299533) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-201781372731) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-48619235603) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-9747063153) 125000000000)),
    .box (4, 6, 9) true ((mkRat (4172265619) 62500000000)),
    .box (6, 7, 9) true ((mkRat (24814847127) 1000000000000)),
    .box (6, 8, 9) true ((mkRat (89202733341) 1000000000000)),
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .capacity ⟨(1, 4, 7), [], 9, ((1, 7, 9), false)⟩ false ((mkRat (2120133361) 7812500000)),
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (332174406447) 500000000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (158781) 200000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (10831881039) 25000000000))),
    (.floor (0, 3, 4) true, ((mkRat (90904893167) 100000000000))),
    (.floor (0, 3, 5) true, ((mkRat (89222533129) 200000000000))),
    (.floor (0, 3, 7) true, ((mkRat (199791) 500000))),
    (.floor (0, 3, 8) true, ((mkRat (127785405513) 200000000000))),
    (.floor (0, 3, 9) true, ((mkRat (49708717269) 100000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (262738361311) 500000000000))),
    (.floor (0, 4, 9) false, ((mkRat (56107431603) 250000000000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (134640399429) 500000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (46650681161) 125000000000))),
    (.cap (0, 1, 5) false .box, ((mkRat (38469391807) 250000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (235487) 250000))),
    (.cap (0, 1, 8) false .box, ((mkRat (205819641279) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (484828232739) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (406728552339) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (156270457407) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (368563) 500000))),
    (.cap (1, 5, 7) true .box, ((mkRat (89643310693) 200000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (129640929561) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (518410256793) 1000000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (436622586003) 1000000000000)))], #[⟨.relation (.fan (0, 1, 7) 9), [31, 18, 5], ⟨areaIndex (0, 7, 9), false, ((mkRat (415673) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [32, 19, 14], ⟨areaIndex (0, 1, 9), false, ((mkRat (637279) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [26, 13, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (410429) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [35, 26, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (219541) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 9), [37, 18, 27], ⟨areaIndex (1, 5, 9), false, ((mkRat (262217) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 21, 25], ⟨areaIndex (3, 7, 9), false, ((mkRat (83141) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 21, 26], ⟨areaIndex (3, 8, 9), false, ((mkRat (332411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [12, 2, 11, 3, 29], ⟨areaIndex (0, 5, 7), true, ((mkRat (75971) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [13, 2, 11, 5, 29], ⟨areaIndex (0, 5, 9), true, ((mkRat (32779) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [20, 0, 15, 8, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (339397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [21, 0, 15, 10, 33], ⟨areaIndex (1, 3, 9), true, ((mkRat (53547) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [24, 1, 16, 12, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (11969) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 5, 9⟩), [18, 48, 3, 27, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (207049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 53, 8, 28, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (169641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [24, 4, 16, 54, 35], ⟨areaIndex (1, 7, 8), true, ((mkRat (32123) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [23, 14, 9, 28, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (102387) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 5, 7⟩), [18, 49, 5, 27, 45], ⟨areaIndex (0, 7, 9), true, ((mkRat (211797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [22, 18, 51, 27, 45], ⟨areaIndex (3, 7, 9), true, ((mkRat (87459) 500000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 5), [6, 17, 11, 50, 7, 52, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (7189) 20000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [6, 18, 21, 3, 10, 52, 36], ⟨areaIndex (0, 4, 9), true, ((mkRat (282963) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [6, 18, 21, 3, 10, 52, 44], ⟨areaIndex (1, 3, 7), true, ((mkRat (118759) 250000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 8 9), [9, 18, 14, 61, 10, 55, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (177791) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [3, 21, 18, 6, 57, 15, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (323431) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [56, 21, 28, 6, 14, 63, 39], ⟨areaIndex (0, 7, 9), true, ((mkRat (51567) 200000))⟩⟩,
    ⟨.relation (.six 3 4 1 5 7 9), [17, 21, 27, 15, 18, 59, 38], ⟨areaIndex (1, 5, 9), true, ((mkRat (162793) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 62, 16, 10, 4, 21, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (128283) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 7 9), [18, 43, 64, 16, 5, 24, 31], ⟨areaIndex (4, 8, 9), true, ((mkRat (27189) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 5), [0, 27, 7, 18, 30, 46, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (77161) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 5), [1, 27, 11, 18, 2, 25, 41], ⟨areaIndex (1, 4, 5), true, ((mkRat (26009) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 28, 16, 64, 43, 18, 32], ⟨areaIndex (4, 7, 9), true, ((mkRat (21401) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 28, 63, 14, 8, 67, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (24291) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [69, 11, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (72509) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [18, 5, 64], ⟨areaIndex (0, 1, 7), true, ((mkRat (78411) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [63, 6, 34], ⟨areaIndex (0, 3, 7), true, ((mkRat (209511) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [21, 6, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (281483) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [70, 60, 64], ⟨areaIndex (0, 4, 7), true, ((mkRat (647803) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [67, 60, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (484719) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [18, 65, 27], ⟨areaIndex (1, 5, 7), true, ((mkRat (348793) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 58, 70], ⟨areaIndex (3, 4, 7), true, ((mkRat (374923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [29, 69, 11, 2, 73, 76], ⟨areaIndex (0, 5, 7), true, ((mkRat (356821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 8, false⟩, [29, 69, 11, 2, 4, 77], ⟨areaIndex (0, 5, 8), true, ((mkRat (293727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 7, false⟩, [29, 69, 11, 2, 31, 52], ⟨areaIndex (1, 5, 7), false, ((mkRat (44267) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 8, true⟩, [31, 78, 80, 2, 32, 56], ⟨areaIndex (0, 5, 8), false, ((mkRat (416927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 1, 4, true⟩, [31, 78, 80, 2, 72, 52], ⟨areaIndex (1, 4, 5), true, ((mkRat (59607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [31, 18, 64, 5, 77, 16, 24], ⟨areaIndex (4, 8, 9), true, ((mkRat (5267) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [35, 85, 14, 60, 74, 79, 23], ⟨areaIndex (3, 7, 9), true, ((mkRat (203621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [82, 27, 18, 65, 30, 31], ⟨areaIndex (0, 1, 9), false, ((mkRat (578491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 4, false⟩, [82, 27, 18, 65, 72, 11, 34], ⟨areaIndex (0, 4, 9), false, ((mkRat (39119) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [38, 70, 86, 21, 68, 84, 78], ⟨areaIndex (1, 5, 9), true, ((mkRat (167631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [39, 85, 71, 21, 0, 72, 4], ⟨areaIndex (0, 1, 9), true, ((mkRat (245243) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [39, 85, 71, 21, 6, 77], ⟨areaIndex (0, 4, 9), true, ((mkRat (79463) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, true⟩, [39, 85, 71, 21, 7, 11, 81], ⟨areaIndex (0, 5, 9), true, ((mkRat (218699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 8, true⟩, [39, 85, 71, 21, 39], ⟨areaIndex (3, 8, 9), false, ((mkRat (36717) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [84, 11, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (152607) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [18, 90, 64], ⟨areaIndex (0, 1, 7), true, ((mkRat (841321) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [31, 18, 90], ⟨areaIndex (0, 7, 9), false, ((mkRat (179231) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [70, 91, 64], ⟨areaIndex (0, 4, 7), true, ((mkRat (170673) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [85, 91, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (542527) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [86, 66, 18], ⟨areaIndex (1, 3, 7), true, ((mkRat (553187) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 9), [18, 89, 27], ⟨areaIndex (1, 5, 7), true, ((mkRat (353631) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [21, 71, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (419003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [101, 94, 16, 6, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (169919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [24, 94, 16, 97, 35], ⟨areaIndex (1, 4, 7), true, ((mkRat (146981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [38, 88, 21, 97, 6], ⟨areaIndex (4, 7, 9), false, ((mkRat (153311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [21, 98, 85, 6, 88], ⟨areaIndex (3, 4, 8), true, ((mkRat (86993) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [21, 98, 85, 6, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (164111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [103, 64, 18, 97, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (21527) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 4, 8, 9⟩), [24, 18, 103, 28, 104], ⟨areaIndex (1, 7, 8), true, ((mkRat (72787) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [23, 14, 9, 28, 93], ⟨areaIndex (0, 7, 8), true, ((mkRat (28967) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 64, 107, 75, 88], ⟨areaIndex (3, 7, 9), true, ((mkRat (43239) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 7 8 9), [108, 106, 28, 94, 18, 98, 34], ⟨areaIndex (1, 8, 9), true, ((mkRat (155657) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 8 9), [16, 92, 85, 2, 111, 11, 83], ⟨areaIndex (1, 4, 9), true, ((mkRat (903) 8000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [103, 14, 18, 98, 112, 109, 32], ⟨areaIndex (4, 7, 9), true, ((mkRat (5483) 50000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 5), [6, 100, 11, 99, 7, 103, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (116377) 250000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [6, 18, 21, 95, 75, 103, 36], ⟨areaIndex (0, 4, 9), true, ((mkRat (33309) 100000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [6, 18, 21, 95, 75, 103, 88], ⟨areaIndex (1, 3, 7), true, ((mkRat (9807) 15625))⟩⟩,
    ⟨.relation (.six 1 7 0 4 5 9), [11, 18, 92, 103, 115, 100, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (84179) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [95, 21, 18, 6, 64, 102, 87], ⟨areaIndex (3, 4, 7), true, ((mkRat (432861) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [109, 21, 28, 6, 14, 118, 39], ⟨areaIndex (0, 7, 9), true, ((mkRat (282303) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 5 7 9), [100, 21, 27, 102, 18, 114, 38], ⟨areaIndex (1, 5, 9), true, ((mkRat (51963) 250000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [108, 21, 28, 102, 18, 105, 38], ⟨areaIndex (1, 8, 9), true, ((mkRat (165061) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 5), [94, 27, 11, 18, 2, 113, 96], ⟨areaIndex (1, 4, 5), true, ((mkRat (131763) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [94, 28, 16, 119, 98, 18, 32], ⟨areaIndex (4, 7, 9), true, ((mkRat (127653) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [122, 11, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (317763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [120, 2, 92], ⟨areaIndex (0, 1, 9), true, ((mkRat (519551) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [18, 125, 119], ⟨areaIndex (0, 1, 7), true, ((mkRat (447427) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [121, 32, 14], ⟨areaIndex (0, 1, 9), false, ((mkRat (282609) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [118, 6, 34], ⟨areaIndex (0, 3, 7), true, ((mkRat (132113) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [21, 6, 88], ⟨areaIndex (0, 3, 9), true, ((mkRat (305429) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [123, 115, 119], ⟨areaIndex (0, 4, 7), true, ((mkRat (371523) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [18, 120, 27], ⟨areaIndex (1, 5, 7), true, ((mkRat (98463) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 110, 123], ⟨areaIndex (3, 4, 7), true, ((mkRat (27303) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 21, 123], ⟨areaIndex (3, 7, 9), false, ((mkRat (297911) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [123, 117, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (389011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [29, 122, 11, 2, 126, 130], ⟨areaIndex (0, 5, 7), true, ((mkRat (51019) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 7, false⟩, [29, 122, 11, 2, 31, 103], ⟨areaIndex (1, 5, 7), false, ((mkRat (435869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [29, 122, 11, 2, 128, 116, 132], ⟨areaIndex (3, 5, 7), true, ((mkRat (103347) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 7, true⟩, [31, 131, 135, 2, 31], ⟨areaIndex (0, 5, 7), false, ((mkRat (56887) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 1, 3, true⟩, [31, 131, 135, 2, 0, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (222437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 1, 4, true⟩, [31, 131, 135, 2, 124, 103], ⟨areaIndex (1, 4, 5), true, ((mkRat (9211) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 5, false⟩, [136, 27, 18, 120, 2, 138], ⟨areaIndex (0, 5, 9), false, ((mkRat (241049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [136, 27, 18, 120, 116, 137], ⟨areaIndex (3, 7, 9), true, ((mkRat (244173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [38, 123, 142, 21, 0, 124, 126], ⟨areaIndex (0, 1, 9), true, ((mkRat (538469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [38, 123, 142, 21, 6, 130], ⟨areaIndex (0, 4, 9), true, ((mkRat (89259) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [38, 123, 142, 21, 7, 11, 135], ⟨areaIndex (0, 5, 9), true, ((mkRat (59111) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [38, 123, 142, 21, 139, 140, 131], ⟨areaIndex (1, 5, 9), true, ((mkRat (26257) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 5, false⟩, [38, 123, 142, 21, 114, 134], ⟨areaIndex (4, 5, 9), true, ((mkRat (92179) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 4, false⟩, [40, 27, 123, 147, 11, 34], ⟨areaIndex (0, 4, 9), false, ((mkRat (46897) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [18, 143, 119], ⟨areaIndex (0, 1, 7), true, ((mkRat (228443) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [31, 18, 143], ⟨areaIndex (0, 7, 9), false, ((mkRat (310479) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [32, 143, 14], ⟨areaIndex (1, 8, 9), false, ((mkRat (19181) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [146, 2, 145], ⟨areaIndex (0, 1, 9), true, ((mkRat (1079) 2000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [127, 2, 145], ⟨areaIndex (1, 5, 9), false, ((mkRat (117887) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [123, 144, 119], ⟨areaIndex (0, 4, 7), true, ((mkRat (47937) 62500))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 9), [18, 146, 27], ⟨areaIndex (1, 5, 7), true, ((mkRat (49507) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [144, 2, 11, 152, 141], ⟨areaIndex (0, 1, 4), true, ((mkRat (69179) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 8, 9⟩), [16, 152, 121, 156, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (32573) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [21, 154, 123, 6, 38], ⟨areaIndex (0, 4, 9), true, ((mkRat (36133) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [38, 148, 21, 154, 6], ⟨areaIndex (4, 7, 9), false, ((mkRat (135551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 7, 9⟩), [155, 145, 2, 27, 153], ⟨areaIndex (0, 5, 7), true, ((mkRat (54233) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 7, 9⟩), [153, 138, 2, 27, 145], ⟨areaIndex (1, 5, 7), false, ((mkRat (417227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 5, 9⟩), [18, 160, 149, 27, 161], ⟨areaIndex (0, 7, 9), true, ((mkRat (75097) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [157, 162, 18, 158, 127], ⟨areaIndex (4, 7, 9), true, ((mkRat (16087) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 7, 8⟩), [18, 14, 152, 28, 151], ⟨areaIndex (0, 7, 9), true, ((mkRat (30667) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [21, 164, 163, 129, 148], ⟨areaIndex (3, 7, 9), true, ((mkRat (7139) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [165, 14, 129, 28, 150], ⟨areaIndex (3, 8, 9), true, ((mkRat (26851) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [163, 14, 158, 28, 150], ⟨areaIndex (4, 8, 9), true, ((mkRat (7339) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [167, 18, 157, 28, 151], ⟨areaIndex (4, 7, 9), true, ((mkRat (134339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [159, 151, 157, 28, 18], ⟨areaIndex (4, 8, 9), false, ((mkRat (149279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [21, 28, 166, 168, 169], ⟨areaIndex (3, 7, 9), true, ((mkRat (11983) 40000))⟩⟩]⟩, .interval 170 133⟩

def bittt_node_rmmpppppppStage0Input : Box := [((mkRat (701731) 1000000), 1), ((mkRat (74921) 200000), (mkRat (463671) 500000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93) 1000), (mkRat (181331) 1000000)), ((mkRat (23391) 50000), (mkRat (344993) 500000)), ((mkRat (374527) 1000000), (mkRat (207231) 250000)), ((mkRat (54411) 200000), (mkRat (296181) 500000)), ((mkRat (799733) 1000000), 1), ((mkRat (135923) 250000), (mkRat (421973) 500000)), ((mkRat (117819) 200000), (mkRat (437473) 500000)), ((mkRat (378951) 500000), 1), ((mkRat (264549) 500000), (mkRat (820213) 1000000)), ((mkRat (151709) 250000), (mkRat (408441) 500000))]

def bittt_node_rmmpppppppStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmpppppppStage0SignData1 : List SignStep := (bittt_node_rmmpppppppStage0.signs.drop 0).take 8
def bittt_node_rmmpppppppStage0Facts1 : List SFact := bittt_node_rmmpppppppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppStage0Facts0
theorem bittt_node_rmmpppppppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts0 bittt_node_rmmpppppppStage0SignData1 = some bittt_node_rmmpppppppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmpppppppStage0SignData2 : List SignStep := (bittt_node_rmmpppppppStage0.signs.drop 8).take 8
def bittt_node_rmmpppppppStage0Facts2 : List SFact := bittt_node_rmmpppppppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppStage0Facts1
theorem bittt_node_rmmpppppppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts1 bittt_node_rmmpppppppStage0SignData2 = some bittt_node_rmmpppppppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmpppppppStage0SignData3 : List SignStep := (bittt_node_rmmpppppppStage0.signs.drop 16).take 8
def bittt_node_rmmpppppppStage0Facts3 : List SFact := bittt_node_rmmpppppppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppStage0Facts2
theorem bittt_node_rmmpppppppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts2 bittt_node_rmmpppppppStage0SignData3 = some bittt_node_rmmpppppppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmpppppppStage0SignData4 : List SignStep := (bittt_node_rmmpppppppStage0.signs.drop 24).take 8
def bittt_node_rmmpppppppStage0Facts4 : List SFact := bittt_node_rmmpppppppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppStage0Facts3
theorem bittt_node_rmmpppppppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts3 bittt_node_rmmpppppppStage0SignData4 = some bittt_node_rmmpppppppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmpppppppStage0SignData5 : List SignStep := (bittt_node_rmmpppppppStage0.signs.drop 32).take 8
def bittt_node_rmmpppppppStage0Facts5 : List SFact := bittt_node_rmmpppppppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppStage0Facts4
theorem bittt_node_rmmpppppppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts4 bittt_node_rmmpppppppStage0SignData5 = some bittt_node_rmmpppppppStage0Facts5 := by
  decide +kernel

def bittt_node_rmmpppppppStage0SignData6 : List SignStep := (bittt_node_rmmpppppppStage0.signs.drop 40).take 2
def bittt_node_rmmpppppppStage0Facts6 : List SFact := bittt_node_rmmpppppppStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppStage0Facts5
theorem bittt_node_rmmpppppppStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts5 bittt_node_rmmpppppppStage0SignData6 = some bittt_node_rmmpppppppStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts0 bittt_node_rmmpppppppStage0.signs = some bittt_node_rmmpppppppStage0Facts6 := by
  let chunks := bittt_node_rmmpppppppStage0SignData1 ++ (bittt_node_rmmpppppppStage0SignData2 ++ (bittt_node_rmmpppppppStage0SignData3 ++ (bittt_node_rmmpppppppStage0SignData4 ++ (bittt_node_rmmpppppppStage0SignData5 ++ (bittt_node_rmmpppppppStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmmpppppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts0 steps = some bittt_node_rmmpppppppStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmmpppppppStage0Signs1_checked (replaySigns_compose bittt_node_rmmpppppppStage0Signs2_checked (replaySigns_compose bittt_node_rmmpppppppStage0Signs3_checked (replaySigns_compose bittt_node_rmmpppppppStage0Signs4_checked (replaySigns_compose bittt_node_rmmpppppppStage0Signs5_checked (bittt_node_rmmpppppppStage0Signs6_checked))))))

theorem bittt_node_rmmpppppppStage0Seeds0_checked :
    (listSlice bittt_node_rmmpppppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Seeds1_checked :
    (listSlice bittt_node_rmmpppppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Seeds2_checked :
    (listSlice bittt_node_rmmpppppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Seeds3_checked :
    (listSlice bittt_node_rmmpppppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Seeds4_checked :
    (listSlice bittt_node_rmmpppppppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Seeds5_checked :
    (listSlice bittt_node_rmmpppppppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Seeds_checked : bittt_node_rmmpppppppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppppStage0Seeds0_checked, bittt_node_rmmpppppppStage0Seeds1_checked, bittt_node_rmmpppppppStage0Seeds2_checked, bittt_node_rmmpppppppStage0Seeds3_checked, bittt_node_rmmpppppppStage0Seeds4_checked, bittt_node_rmmpppppppStage0Seeds5_checked]

def bittt_node_rmmpppppppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (701731) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (561197437823) 1000000000000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (185642234319) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (225323601383) 250000000000))⟩,
    ⟨35, true, ((mkRat (422802584609) 1000000000000))⟩,
    ⟨37, true, ((mkRat (295431) 1000000))⟩,
    ⟨38, true, ((mkRat (270343515547) 500000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (99397) 250000))⟩,
    ⟨24, false, ((mkRat (463671) 500000))⟩,
    ⟨34, false, ((mkRat (486011219) 500000000))⟩,
    ⟨37, false, ((mkRat (381875187113) 500000000000))⟩,
    ⟨39, false, ((mkRat (190956277689) 250000000000))⟩,
    ⟨47, false, ((mkRat (212077483) 250000000))⟩,
    ⟨48, false, ((mkRat (331745671) 500000000))⟩,
    ⟨345, false, ((mkRat (74329517837) 125000000000))⟩,
    ⟨347, false, ((mkRat (134046157) 250000000))⟩,
    ⟨348, false, ((mkRat (134046431753) 250000000000))⟩,
    ⟨357, false, ((mkRat (168626719) 250000000))⟩,
    ⟨389, false, ((mkRat (175093) 500000))⟩,
    ⟨234, true, ((mkRat (143721) 1000000))⟩,
    ⟨36, true, ((mkRat (103543) 500000))⟩,
    ⟨345, true, ((mkRat (81753) 250000))⟩,
    ⟨47, true, ((mkRat (466517) 1000000))⟩,
    ⟨49, true, ((mkRat (237243) 1000000))⟩,
    ⟨459, true, ((mkRat (105111) 1000000))⟩,
    ⟨78, true, ((mkRat (16829) 100000))⟩,
    ⟨379, true, ((mkRat (69241) 500000))⟩,
    ⟨135, true, ((mkRat (114127) 1000000))⟩,
    ⟨79, true, ((mkRat (58477) 250000))⟩,
    ⟨46, true, ((mkRat (35537) 125000))⟩,
    ⟨69, true, ((mkRat (64507) 500000))⟩,
    ⟨389, true, ((mkRat (161783) 1000000))⟩,
    ⟨37, true, ((mkRat (196543) 500000))⟩,
    ⟨47, true, ((mkRat (564151) 1000000))⟩,
    ⟨347, true, ((mkRat (162241) 500000))⟩,
    ⟨348, true, ((mkRat (347783) 1000000))⟩,
    ⟨457, true, ((mkRat (291111) 1000000))⟩,
    ⟨459, true, ((mkRat (54731) 500000))⟩,
    ⟨57, true, ((mkRat (26323) 100000))⟩,
    ⟨59, true, ((mkRat (7117) 50000))⟩,
    ⟨367, true, ((mkRat (53369) 500000))⟩,
    ⟨456, true, ((mkRat (175211) 1000000))⟩,
    ⟨569, true, ((mkRat (7659) 62500))⟩,
    ⟨678, true, ((mkRat (51083) 500000))⟩,
    ⟨379, true, ((mkRat (41877) 250000))⟩,
    ⟨679, true, ((mkRat (30587) 250000))⟩,
    ⟨49, true, ((mkRat (127089) 500000))⟩,
    ⟨59, true, ((mkRat (179729) 1000000))⟩,
    ⟨389, false, ((mkRat (66811) 200000))⟩,
    ⟨37, true, ((mkRat (50853) 125000))⟩,
    ⟨47, true, ((mkRat (290543) 500000))⟩,
    ⟨345, true, ((mkRat (361211) 1000000))⟩,
    ⟨347, true, ((mkRat (88377) 250000))⟩,
    ⟨359, true, ((mkRat (4821) 15625))⟩,
    ⟨457, true, ((mkRat (147731) 500000))⟩,
    ⟨467, true, ((mkRat (77087) 250000))⟩,
    ⟨57, true, ((mkRat (291679) 1000000))⟩,
    ⟨367, true, ((mkRat (114237) 1000000))⟩,
    ⟨134, true, ((mkRat (4259) 15625))⟩,
    ⟨49, true, ((mkRat (51423) 200000))⟩,
    ⟨459, true, ((mkRat (56949) 500000))⟩,
    ⟨78, true, ((mkRat (5513) 31250))⟩,
    ⟨79, true, ((mkRat (248241) 1000000))⟩,
    ⟨46, true, ((mkRat (80801) 250000))⟩,
    ⟨69, true, ((mkRat (7673) 50000))⟩,
    ⟨167, true, ((mkRat (281473) 1000000))⟩,
    ⟨567, true, ((mkRat (44903) 250000))⟩,
    ⟨389, true, ((mkRat (182163) 1000000))⟩,
    ⟨38, true, ((mkRat (292793) 500000))⟩,
    ⟨37, true, ((mkRat (414323) 1000000))⟩,
    ⟨47, true, ((mkRat (149589) 250000))⟩,
    ⟨348, true, ((mkRat (368163) 1000000))⟩,
    ⟨357, true, ((mkRat (386849) 1000000))⟩,
    ⟨457, true, ((mkRat (149949) 500000))⟩,
    ⟨567, true, ((mkRat (187457) 1000000))⟩,
    ⟨367, true, ((mkRat (57477) 500000))⟩,
    ⟨456, true, ((mkRat (90879) 500000))⟩,
    ⟨569, true, ((mkRat (1323) 10000))⟩,
    ⟨678, true, ((mkRat (25789) 250000))⟩,
    ⟨379, true, ((mkRat (174553) 1000000))⟩,
    ⟨679, true, ((mkRat (1589) 12500))⟩,
    ⟨367, true, ((mkRat (11579) 100000))⟩,
    ⟨49, true, ((mkRat (26011) 100000))⟩,
    ⟨59, true, ((mkRat (184663) 1000000))⟩,
    ⟨459, true, ((mkRat (114667) 1000000))⟩,
    ⟨37, true, ((mkRat (103969) 250000))⟩,
    ⟨47, true, ((mkRat (601351) 1000000))⟩,
    ⟨345, true, ((mkRat (183879) 500000))⟩,
    ⟨347, true, ((mkRat (360553) 1000000))⟩,
    ⟨357, true, ((mkRat (396247) 1000000))⟩,
    ⟨359, true, ((mkRat (3183) 10000))⟩,
    ⟨457, true, ((mkRat (300667) 1000000))⟩,
    ⟨467, true, ((mkRat (1957) 6250))⟩,
    ⟨57, true, ((mkRat (3767) 12500))⟩,
    ⟨367, true, ((mkRat (59181) 500000))⟩,
    ⟨134, true, ((mkRat (56229) 200000))⟩,
    ⟨49, true, ((mkRat (26063) 100000))⟩,
    ⟨459, true, ((mkRat (3623) 31250))⟩,
    ⟨78, true, ((mkRat (47229) 250000))⟩,
    ⟨79, true, ((mkRat (251631) 1000000))⟩,
    ⟨69, true, ((mkRat (19783) 125000))⟩,
    ⟨167, true, ((mkRat (143461) 500000))⟩,
    ⟨389, true, ((mkRat (22991) 125000))⟩,
    ⟨38, true, ((mkRat (302983) 500000))⟩,
    ⟨37, true, ((mkRat (26153) 62500))⟩,
    ⟨47, true, ((mkRat (605261) 1000000))⟩,
    ⟨348, true, ((mkRat (46241) 125000))⟩,
    ⟨357, true, ((mkRat (398819) 1000000))⟩,
    ⟨457, true, ((mkRat (18871) 62500))⟩,
    ⟨567, true, ((mkRat (23731) 125000))⟩,
    ⟨456, true, ((mkRat (45777) 250000))⟩,
    ⟨569, true, ((mkRat (134639) 1000000))⟩,
    ⟨678, true, ((mkRat (52339) 500000))⟩,
    ⟨379, true, ((mkRat (176119) 1000000))⟩,
    ⟨679, true, ((mkRat (128441) 1000000))⟩,
    ⟨367, true, ((mkRat (29691) 250000))⟩,
    ⟨49, true, ((mkRat (65327) 250000))⟩,
    ⟨59, true, ((mkRat (186343) 1000000))⟩,
    ⟨459, true, ((mkRat (29039) 250000))⟩,
    ⟨37, true, ((mkRat (8377) 20000))⟩,
    ⟨47, true, ((mkRat (605939) 1000000))⟩,
    ⟨345, true, ((mkRat (92277) 250000))⟩,
    ⟨347, true, ((mkRat (362119) 1000000))⟩,
    ⟨357, true, ((mkRat (100403) 250000))⟩,
    ⟨359, true, ((mkRat (320639) 1000000))⟩,
    ⟨457, true, ((mkRat (75539) 250000))⟩,
    ⟨467, true, ((mkRat (314441) 1000000))⟩,
    ⟨57, true, ((mkRat (7591) 25000))⟩,
    ⟨367, true, ((mkRat (59723) 500000))⟩,
    ⟨134, true, ((mkRat (8809) 31250))⟩,
    ⟨49, true, ((mkRat (130713) 500000))⟩,
    ⟨459, true, ((mkRat (116429) 1000000))⟩,
    ⟨78, true, ((mkRat (19459) 100000))⟩,
    ⟨79, true, ((mkRat (126443) 500000))⟩,
    ⟨69, true, ((mkRat (159587) 1000000))⟩,
    ⟨167, true, ((mkRat (144129) 500000))⟩,
    ⟨389, true, ((mkRat (92213) 500000))⟩,
    ⟨38, true, ((mkRat (607731) 1000000))⟩,
    ⟨37, true, ((mkRat (104883) 250000))⟩,
    ⟨47, true, ((mkRat (37957) 62500))⟩,
    ⟨348, true, ((mkRat (185213) 500000))⟩,
    ⟨357, true, ((mkRat (201147) 500000))⟩,
    ⟨457, true, ((mkRat (302429) 1000000))⟩,
    ⟨567, true, ((mkRat (19047) 100000))⟩,
    ⟨456, true, ((mkRat (91703) 500000))⟩,
    ⟨569, true, ((mkRat (135317) 1000000))⟩,
    ⟨678, true, ((mkRat (105369) 1000000))⟩,
    ⟨379, true, ((mkRat (17649) 100000))⟩,
    ⟨679, true, ((mkRat (8057) 62500))⟩,
    ⟨367, true, ((mkRat (1868) 15625))⟩,
    ⟨49, true, ((mkRat (8177) 31250))⟩,
    ⟨59, true, ((mkRat (93369) 500000))⟩,
    ⟨459, true, ((mkRat (29119) 250000))⟩,
    ⟨37, true, ((mkRat (209819) 500000))⟩,
    ⟨47, true, ((mkRat (12151) 20000))⟩,
    ⟨345, true, ((mkRat (184703) 500000))⟩,
    ⟨347, true, ((mkRat (36249) 100000))⟩,
    ⟨357, true, ((mkRat (201511) 500000))⟩,
    ⟨359, true, ((mkRat (321317) 1000000))⟩,
    ⟨457, true, ((mkRat (75619) 250000))⟩,
    ⟨467, true, ((mkRat (9841) 31250))⟩,
    ⟨57, true, ((mkRat (9513) 31250))⟩,
    ⟨367, true, ((mkRat (29931) 250000))⟩,
    ⟨134, true, ((mkRat (282097) 1000000))⟩,
    ⟨49, true, ((mkRat (52341) 200000))⟩,
    ⟨459, true, ((mkRat (14567) 125000))⟩,
    ⟨78, true, ((mkRat (195081) 1000000))⟩,
    ⟨79, true, ((mkRat (63259) 250000))⟩,
    ⟨69, true, ((mkRat (159997) 1000000))⟩,
    ⟨167, true, ((mkRat (144349) 500000))⟩,
    ⟨389, true, ((mkRat (184553) 1000000))⟩,
    ⟨38, true, ((mkRat (608229) 1000000))⟩,
    ⟨37, true, ((mkRat (41981) 100000))⟩,
    ⟨47, true, ((mkRat (607741) 1000000))⟩,
    ⟨348, true, ((mkRat (370553) 1000000))⟩,
    ⟨357, true, ((mkRat (201597) 500000))⟩,
    ⟨457, true, ((mkRat (37817) 125000))⟩,
    ⟨567, true, ((mkRat (190683) 1000000))⟩,
    ⟨456, true, ((mkRat (183471) 1000000))⟩,
    ⟨569, true, ((mkRat (27099) 200000))⟩,
    ⟨678, true, ((mkRat (26357) 250000))⟩,
    ⟨379, true, ((mkRat (176581) 1000000))⟩,
    ⟨679, true, ((mkRat (64503) 500000))⟩,
    ⟨367, true, ((mkRat (119751) 1000000))⟩,
    ⟨49, true, ((mkRat (130869) 500000))⟩,
    ⟨59, true, ((mkRat (186873) 1000000))⟩,
    ⟨459, true, ((mkRat (58273) 500000))⟩,
    ⟨37, true, ((mkRat (419837) 1000000))⟩,
    ⟨47, true, ((mkRat (303887) 500000))⟩,
    ⟨345, true, ((mkRat (369471) 1000000))⟩,
    ⟨347, true, ((mkRat (362581) 1000000))⟩,
    ⟨357, true, ((mkRat (201717) 500000))⟩,
    ⟨359, true, ((mkRat (64299) 200000))⟩,
    ⟨457, true, ((mkRat (151273) 500000))⟩,
    ⟨467, true, ((mkRat (157503) 500000))⟩,
    ⟨57, true, ((mkRat (304533) 1000000))⟩,
    ⟨367, true, ((mkRat (119803) 1000000))⟩,
    ⟨134, true, ((mkRat (5643) 20000))⟩,
    ⟨49, true, ((mkRat (16359) 62500))⟩,
    ⟨459, true, ((mkRat (116559) 1000000))⟩,
    ⟨78, true, ((mkRat (9761) 50000))⟩,
    ⟨79, true, ((mkRat (63269) 250000))⟩,
    ⟨69, true, ((mkRat (80043) 500000))⟩,
    ⟨167, true, ((mkRat (144397) 500000))⟩,
    ⟨389, true, ((mkRat (23073) 125000))⟩,
    ⟨38, true, ((mkRat (152089) 250000))⟩,
    ⟨37, true, ((mkRat (419889) 1000000))⟩,
    ⟨47, true, ((mkRat (30391) 50000))⟩,
    ⟨348, true, ((mkRat (46323) 125000))⟩,
    ⟨357, true, ((mkRat (201743) 500000))⟩,
    ⟨457, true, ((mkRat (302559) 1000000))⟩,
    ⟨567, true, ((mkRat (190727) 1000000))⟩,
    ⟨456, true, ((mkRat (36697) 200000))⟩,
    ⟨569, true, ((mkRat (33887) 250000))⟩,
    ⟨678, true, ((mkRat (21089) 200000))⟩,
    ⟨379, true, ((mkRat (35321) 200000))⟩,
    ⟨679, true, ((mkRat (129027) 1000000))⟩,
    ⟨367, true, ((mkRat (119811) 1000000))⟩,
    ⟨49, true, ((mkRat (32719) 125000))⟩,
    ⟨59, true, ((mkRat (186893) 1000000))⟩,
    ⟨459, true, ((mkRat (58281) 500000))⟩,
    ⟨37, true, ((mkRat (419897) 1000000))⟩,
    ⟨47, true, ((mkRat (151957) 250000))⟩,
    ⟨345, true, ((mkRat (73897) 200000))⟩,
    ⟨347, true, ((mkRat (72521) 200000))⟩,
    ⟨357, true, ((mkRat (201769) 500000))⟩,
    ⟨359, true, ((mkRat (80387) 250000))⟩,
    ⟨457, true, ((mkRat (151281) 500000))⟩,
    ⟨467, true, ((mkRat (315027) 1000000))⟩,
    ⟨367, true, ((mkRat (119823) 1000000))⟩,
    ⟨134, true, ((mkRat (282163) 1000000))⟩,
    ⟨49, true, ((mkRat (261753) 1000000))⟩,
    ⟨459, true, ((mkRat (23313) 200000))⟩,
    ⟨78, true, ((mkRat (39051) 200000))⟩,
    ⟨79, true, ((mkRat (126543) 500000))⟩,
    ⟨69, true, ((mkRat (160107) 1000000))⟩,
    ⟨167, true, ((mkRat (18051) 62500))⟩,
    ⟨389, true, ((mkRat (92297) 500000))⟩,
    ⟨38, true, ((mkRat (608387) 1000000))⟩,
    ⟨37, true, ((mkRat (419909) 1000000))⟩,
    ⟨47, true, ((mkRat (607839) 1000000))⟩,
    ⟨348, true, ((mkRat (185297) 500000))⟩,
    ⟨357, true, ((mkRat (8071) 20000))⟩,
    ⟨457, true, ((mkRat (60513) 200000))⟩,
    ⟨567, true, ((mkRat (190737) 1000000))⟩,
    ⟨456, true, ((mkRat (183489) 1000000))⟩,
    ⟨569, true, ((mkRat (3389) 25000))⟩,
    ⟨689, true, ((mkRat (104153) 1000000))⟩,
    ⟨678, true, ((mkRat (2109) 20000))⟩,
    ⟨379, true, ((mkRat (176611) 1000000))⟩,
    ⟨679, true, ((mkRat (16129) 125000))⟩,
    ⟨367, true, ((mkRat (4793) 40000))⟩,
    ⟨49, true, ((mkRat (52351) 200000))⟩,
    ⟨37, true, ((mkRat (419911) 1000000))⟩,
    ⟨47, true, ((mkRat (607841) 1000000))⟩,
    ⟨345, true, ((mkRat (369489) 1000000))⟩,
    ⟨347, true, ((mkRat (362611) 1000000))⟩,
    ⟨357, true, ((mkRat (201781) 500000))⟩,
    ⟨359, true, ((mkRat (8039) 25000))⟩,
    ⟨467, true, ((mkRat (39379) 125000))⟩,
    ⟨468, true, ((mkRat (290153) 1000000))⟩,
    ⟨367, true, ((mkRat (29957) 250000))⟩,
    ⟨134, true, ((mkRat (35271) 125000))⟩,
    ⟨49, true, ((mkRat (65439) 250000))⟩,
    ⟨78, true, ((mkRat (3051) 15625))⟩,
    ⟨79, true, ((mkRat (253089) 1000000))⟩,
    ⟨69, true, ((mkRat (160113) 1000000))⟩,
    ⟨167, true, ((mkRat (288821) 1000000))⟩,
    ⟨389, true, ((mkRat (46149) 250000))⟩,
    ⟨37, true, ((mkRat (209957) 500000))⟩,
    ⟨47, true, ((mkRat (121569) 200000))⟩,
    ⟨48, true, ((mkRat (111939) 250000))⟩,
    ⟨348, true, ((mkRat (92649) 250000))⟩,
    ⟨567, true, ((mkRat (9537) 50000))⟩,
    ⟨678, true, ((mkRat (105451) 1000000))⟩,
    ⟨379, true, ((mkRat (176613) 1000000))⟩,
    ⟨679, true, ((mkRat (129033) 1000000))⟩,
    ⟨347, true, ((mkRat (362613) 1000000))⟩,
    ⟨357, true, ((mkRat (25223) 62500))⟩,
    ⟨467, true, ((mkRat (315033) 1000000))⟩,
    ⟨367, true, ((mkRat (119829) 1000000))⟩,
    ⟨46, true, ((mkRat (166113) 500000))⟩,
    ⟨38, true, ((mkRat (608399) 1000000))⟩,
    ⟨37, true, ((mkRat (83983) 200000))⟩,
    ⟨389, true, ((mkRat (184597) 1000000))⟩,
    ⟨348, true, ((mkRat (370597) 1000000))⟩,
    ⟨368, true, ((mkRat (34291) 250000))⟩]
theorem bittt_node_rmmpppppppStage0Records_eq : bittt_node_rmmpppppppStage0Records = bittt_node_rmmpppppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpppppppStage0Area0_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area1_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area2_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area3_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area4_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area5_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area6_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area7_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area8_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area9_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area10_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area11_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area12_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area13_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area14_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area15_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area16_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area17_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area18_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area19_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area20_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area21_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area22_checked :
    bittt_node_rmmpppppppStage0.area.checkSlice .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records (264,5) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Area_checked :
    bittt_node_rmmpppppppStage0.area.check .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpppppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 5)] bittt_node_rmmpppppppStage0Records_eq (by decide +kernel) bittt_node_rmmpppppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppppStage0Area0_checked, bittt_node_rmmpppppppStage0Area1_checked, bittt_node_rmmpppppppStage0Area2_checked, bittt_node_rmmpppppppStage0Area3_checked, bittt_node_rmmpppppppStage0Area4_checked, bittt_node_rmmpppppppStage0Area5_checked, bittt_node_rmmpppppppStage0Area6_checked, bittt_node_rmmpppppppStage0Area7_checked, bittt_node_rmmpppppppStage0Area8_checked, bittt_node_rmmpppppppStage0Area9_checked, bittt_node_rmmpppppppStage0Area10_checked, bittt_node_rmmpppppppStage0Area11_checked, bittt_node_rmmpppppppStage0Area12_checked, bittt_node_rmmpppppppStage0Area13_checked, bittt_node_rmmpppppppStage0Area14_checked, bittt_node_rmmpppppppStage0Area15_checked, bittt_node_rmmpppppppStage0Area16_checked, bittt_node_rmmpppppppStage0Area17_checked, bittt_node_rmmpppppppStage0Area18_checked, bittt_node_rmmpppppppStage0Area19_checked, bittt_node_rmmpppppppStage0Area20_checked, bittt_node_rmmpppppppStage0Area21_checked, bittt_node_rmmpppppppStage0Area22_checked]

theorem bittt_node_rmmpppppppStage0Factors0_checked :
    (listSlice bittt_node_rmmpppppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Factors1_checked :
    (listSlice bittt_node_rmmpppppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Factors2_checked :
    (listSlice bittt_node_rmmpppppppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Factors3_checked :
    (listSlice bittt_node_rmmpppppppStage0.coordinate.factors (24,3)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Factors_checked : bittt_node_rmmpppppppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppppStage0Factors0_checked, bittt_node_rmmpppppppStage0Factors1_checked, bittt_node_rmmpppppppStage0Factors2_checked, bittt_node_rmmpppppppStage0Factors3_checked]

def bittt_node_rmmpppppppStage0CutData1 : List Cut := (bittt_node_rmmpppppppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmpppppppStage0CutBox1 : Box := [((mkRat (793191) 1000000), 1), ((mkRat (74921) 200000), (mkRat (463671) 500000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93) 1000), (mkRat (181331) 1000000)), ((mkRat (23391) 50000), (mkRat (344993) 500000)), ((mkRat (374527) 1000000), (mkRat (207231) 250000)), ((mkRat (54411) 200000), (mkRat (296181) 500000)), ((mkRat (807083) 1000000), 1), ((mkRat (75401) 125000), (mkRat (421973) 500000)), ((mkRat (347) 500), (mkRat (437473) 500000)), ((mkRat (378951) 500000), 1), ((mkRat (264549) 500000), (mkRat (820213) 1000000)), ((mkRat (151709) 250000), (mkRat (408441) 500000))]
theorem bittt_node_rmmpppppppStage0Cut1_checked : fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0CutData1 = some bittt_node_rmmpppppppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmpppppppStage0CutData2 : List Cut := (bittt_node_rmmpppppppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmpppppppStage0CutBox2 : Box := [((mkRat (793191) 1000000), (mkRat (199293) 200000)), ((mkRat (74921) 200000), (mkRat (463671) 500000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93329) 1000000), (mkRat (181331) 1000000)), ((mkRat (23391) 50000), (mkRat (344993) 500000)), ((mkRat (374527) 1000000), (mkRat (207231) 250000)), ((mkRat (54411) 200000), (mkRat (256561) 500000)), ((mkRat (807083) 1000000), 1), ((mkRat (75401) 125000), (mkRat (421973) 500000)), ((mkRat (347) 500), (mkRat (437473) 500000)), ((mkRat (385167) 500000), 1), ((mkRat (264549) 500000), (mkRat (762511) 1000000)), ((mkRat (151709) 250000), (mkRat (408441) 500000))]
theorem bittt_node_rmmpppppppStage0Cut2_checked : fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0CutBox1 bittt_node_rmmpppppppStage0CutData2 = some bittt_node_rmmpppppppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmpppppppStage0CutData3 : List Cut := (bittt_node_rmmpppppppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmpppppppStage0CutBox3 : Box := [((mkRat (793191) 1000000), (mkRat (199293) 200000)), ((mkRat (74921) 200000), (mkRat (463671) 500000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93329) 1000000), (mkRat (181331) 1000000)), ((mkRat (58581) 125000), (mkRat (344993) 500000)), ((mkRat (374527) 1000000), (mkRat (207231) 250000)), ((mkRat (272201) 1000000), (mkRat (256561) 500000)), ((mkRat (807083) 1000000), 1), ((mkRat (75401) 125000), (mkRat (421973) 500000)), ((mkRat (347) 500), (mkRat (437473) 500000)), ((mkRat (12526) 15625), 1), ((mkRat (132277) 250000), (mkRat (362211) 500000)), ((mkRat (151709) 250000), (mkRat (408441) 500000))]
theorem bittt_node_rmmpppppppStage0Cut3_checked : fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0CutBox2 bittt_node_rmmpppppppStage0CutData3 = some bittt_node_rmmpppppppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmpppppppStage0CutData4 : List Cut := (bittt_node_rmmpppppppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmpppppppStage0CutBox4 : Box := [((mkRat (793191) 1000000), (mkRat (199293) 200000)), ((mkRat (74921) 200000), (mkRat (463671) 500000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93329) 1000000), (mkRat (181331) 1000000)), ((mkRat (58581) 125000), (mkRat (167663) 250000)), ((mkRat (40817) 100000), (mkRat (823653) 1000000)), ((mkRat (272201) 1000000), (mkRat (256561) 500000)), ((mkRat (807083) 1000000), 1), ((mkRat (75401) 125000), (mkRat (421973) 500000)), ((mkRat (347) 500), (mkRat (437473) 500000)), ((mkRat (12526) 15625), 1), ((mkRat (132277) 250000), (mkRat (359467) 500000)), ((mkRat (127179) 200000), (mkRat (408441) 500000))]
theorem bittt_node_rmmpppppppStage0Cut4_checked : fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0CutBox3 bittt_node_rmmpppppppStage0CutData4 = some bittt_node_rmmpppppppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmpppppppStage0CutData5 : List Cut := (bittt_node_rmmpppppppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmpppppppStage0CutBox5 : Box := [((mkRat (793191) 1000000), (mkRat (199293) 200000)), ((mkRat (74921) 200000), (mkRat (924279) 1000000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279989) 1000000), (mkRat (99397) 250000)), ((mkRat (93329) 1000000), (mkRat (181331) 1000000)), ((mkRat (58581) 125000), (mkRat (167663) 250000)), ((mkRat (40817) 100000), (mkRat (823653) 1000000)), ((mkRat (272201) 1000000), (mkRat (256561) 500000)), ((mkRat (810757) 1000000), 1), ((mkRat (603899) 1000000), (mkRat (421973) 500000)), ((mkRat (696461) 1000000), (mkRat (437473) 500000)), ((mkRat (12526) 15625), 1), ((mkRat (132277) 250000), (mkRat (359467) 500000)), ((mkRat (127179) 200000), (mkRat (408441) 500000))]
theorem bittt_node_rmmpppppppStage0Cut5_checked : fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0CutBox4 bittt_node_rmmpppppppStage0CutData5 = some bittt_node_rmmpppppppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmpppppppStage0CutData6 : List Cut := (bittt_node_rmmpppppppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmpppppppStage0CutBox6 : Box := [((mkRat (793191) 1000000), (mkRat (970371) 1000000)), ((mkRat (74921) 200000), (mkRat (924279) 1000000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279989) 1000000), (mkRat (99397) 250000)), ((mkRat (95839) 1000000), (mkRat (181331) 1000000)), ((mkRat (58581) 125000), (mkRat (167663) 250000)), ((mkRat (40817) 100000), (mkRat (823653) 1000000)), ((mkRat (272201) 1000000), (mkRat (512313) 1000000)), ((mkRat (810757) 1000000), 1), ((mkRat (603899) 1000000), (mkRat (843687) 1000000)), ((mkRat (696461) 1000000), (mkRat (437473) 500000)), ((mkRat (809893) 1000000), 1), ((mkRat (132277) 250000), (mkRat (359467) 500000)), ((mkRat (127179) 200000), (mkRat (408441) 500000))]
theorem bittt_node_rmmpppppppStage0Cut6_checked : fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0CutBox5 bittt_node_rmmpppppppStage0CutData6 = some bittt_node_rmmpppppppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmpppppppStage0CutData7 : List Cut := (bittt_node_rmmpppppppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmpppppppStage0CutBox7 : Box := [((mkRat (793191) 1000000), (mkRat (970371) 1000000)), ((mkRat (74921) 200000), (mkRat (924279) 1000000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (11263) 40000), (mkRat (99397) 250000)), ((mkRat (95839) 1000000), (mkRat (43411) 250000)), ((mkRat (58581) 125000), (mkRat (167663) 250000)), ((mkRat (40817) 100000), (mkRat (823653) 1000000)), ((mkRat (137491) 500000), (mkRat (512313) 1000000)), ((mkRat (810757) 1000000), 1), ((mkRat (603899) 1000000), (mkRat (843687) 1000000)), ((mkRat (696461) 1000000), (mkRat (437473) 500000)), ((mkRat (809893) 1000000), 1), ((mkRat (66237) 125000), (mkRat (359467) 500000)), ((mkRat (127179) 200000), (mkRat (816581) 1000000))]
theorem bittt_node_rmmpppppppStage0Cut7_checked : fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0CutBox6 bittt_node_rmmpppppppStage0CutData7 = some bittt_node_rmmpppppppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmpppppppStage0CutData8 : List Cut := (bittt_node_rmmpppppppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmpppppppStage0CutBox8 : Box := [((mkRat (793191) 1000000), (mkRat (970371) 1000000)), ((mkRat (74921) 200000), (mkRat (924279) 1000000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (11263) 40000), (mkRat (99397) 250000)), ((mkRat (95839) 1000000), (mkRat (43411) 250000)), ((mkRat (474961) 1000000), (mkRat (167663) 250000)), ((mkRat (204827) 500000), (mkRat (164629) 200000)), ((mkRat (137491) 500000), (mkRat (512313) 1000000)), ((mkRat (810757) 1000000), 1), ((mkRat (603899) 1000000), (mkRat (843687) 1000000)), ((mkRat (696461) 1000000), (mkRat (437473) 500000)), ((mkRat (809893) 1000000), 1), ((mkRat (66237) 125000), (mkRat (359467) 500000)), ((mkRat (639717) 1000000), (mkRat (816581) 1000000))]
theorem bittt_node_rmmpppppppStage0Cut8_checked : fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0CutBox7 bittt_node_rmmpppppppStage0CutData8 = some bittt_node_rmmpppppppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmpppppppStage0CutData9 : List Cut := (bittt_node_rmmpppppppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmpppppppStage0CutBox9 : Box := [((mkRat (793191) 1000000), (mkRat (970371) 1000000)), ((mkRat (75743) 200000), (mkRat (924279) 1000000)), ((mkRat (50309) 500000), (mkRat (245567) 1000000)), ((mkRat (11263) 40000), (mkRat (99397) 250000)), ((mkRat (95839) 1000000), (mkRat (43411) 250000)), ((mkRat (474961) 1000000), (mkRat (661583) 1000000)), ((mkRat (204827) 500000), (mkRat (164629) 200000)), ((mkRat (137491) 500000), (mkRat (512313) 1000000)), ((mkRat (810757) 1000000), 1), ((mkRat (603899) 1000000), (mkRat (843687) 1000000)), ((mkRat (696461) 1000000), (mkRat (437473) 500000)), ((mkRat (809893) 1000000), 1), ((mkRat (66237) 125000), (mkRat (359093) 500000)), ((mkRat (639717) 1000000), (mkRat (816581) 1000000))]
theorem bittt_node_rmmpppppppStage0Cut9_checked : fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0CutBox8 bittt_node_rmmpppppppStage0CutData9 = some bittt_node_rmmpppppppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmpppppppStage0CutData10 : List Cut := (bittt_node_rmmpppppppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmpppppppStage0CutBox10 : Box := [((mkRat (793191) 1000000), (mkRat (970371) 1000000)), ((mkRat (75743) 200000), (mkRat (92221) 100000)), ((mkRat (50309) 500000), (mkRat (245567) 1000000)), ((mkRat (143759) 500000), (mkRat (99397) 250000)), ((mkRat (95839) 1000000), (mkRat (43411) 250000)), ((mkRat (474961) 1000000), (mkRat (661583) 1000000)), ((mkRat (204827) 500000), (mkRat (164629) 200000)), ((mkRat (137491) 500000), (mkRat (512313) 1000000)), ((mkRat (832739) 1000000), 1), ((mkRat (603899) 1000000), (mkRat (843687) 1000000)), ((mkRat (71519) 100000), (mkRat (218711) 250000)), ((mkRat (809893) 1000000), 1), ((mkRat (66237) 125000), (mkRat (359093) 500000)), ((mkRat (639717) 1000000), (mkRat (816581) 1000000))]
theorem bittt_node_rmmpppppppStage0Cut10_checked : fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0CutBox9 bittt_node_rmmpppppppStage0CutData10 = some bittt_node_rmmpppppppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmpppppppStage0CutData11 : List Cut := (bittt_node_rmmpppppppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmpppppppStage0CutBox11 : Box := [((mkRat (793191) 1000000), (mkRat (963509) 1000000)), ((mkRat (380719) 1000000), (mkRat (92221) 100000)), ((mkRat (50309) 500000), (mkRat (245567) 1000000)), ((mkRat (143759) 500000), (mkRat (99397) 250000)), ((mkRat (48261) 500000), (mkRat (43411) 250000)), ((mkRat (474961) 1000000), (mkRat (661583) 1000000)), ((mkRat (204827) 500000), (mkRat (164629) 200000)), ((mkRat (137491) 500000), (mkRat (512313) 1000000)), ((mkRat (832739) 1000000), 1), ((mkRat (609561) 1000000), (mkRat (105207) 125000)), ((mkRat (71519) 100000), (mkRat (218711) 250000)), ((mkRat (809893) 1000000), 1), ((mkRat (66237) 125000), (mkRat (359093) 500000)), ((mkRat (639717) 1000000), (mkRat (816581) 1000000))]
theorem bittt_node_rmmpppppppStage0Cut11_checked : fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0CutBox10 bittt_node_rmmpppppppStage0CutData11 = some bittt_node_rmmpppppppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmpppppppStage0CutData12 : List Cut := (bittt_node_rmmpppppppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmpppppppStage0CutBox12 : Box := [((mkRat (793191) 1000000), (mkRat (963509) 1000000)), ((mkRat (380719) 1000000), (mkRat (92221) 100000)), ((mkRat (50309) 500000), (mkRat (245567) 1000000)), ((mkRat (143759) 500000), (mkRat (99397) 250000)), ((mkRat (48261) 500000), (mkRat (43411) 250000)), ((mkRat (474961) 1000000), (mkRat (661583) 1000000)), ((mkRat (204827) 500000), (mkRat (164629) 200000)), ((mkRat (27683) 100000), (mkRat (505977) 1000000)), ((mkRat (832739) 1000000), 1), ((mkRat (609561) 1000000), (mkRat (105207) 125000)), ((mkRat (71519) 100000), (mkRat (218711) 250000)), ((mkRat (407709) 500000), 1), ((mkRat (21449) 40000), (mkRat (359093) 500000)), ((mkRat (639717) 1000000), (mkRat (407099) 500000))]
theorem bittt_node_rmmpppppppStage0Cut12_checked : fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0CutBox11 bittt_node_rmmpppppppStage0CutData12 = some bittt_node_rmmpppppppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmpppppppStage0CutData13 : List Cut := (bittt_node_rmmpppppppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmpppppppStage0CutBox13 : Box := [((mkRat (793191) 1000000), (mkRat (963509) 1000000)), ((mkRat (380719) 1000000), (mkRat (92221) 100000)), ((mkRat (50309) 500000), (mkRat (245567) 1000000)), ((mkRat (143759) 500000), (mkRat (99397) 250000)), ((mkRat (48261) 500000), (mkRat (85019) 500000)), ((mkRat (476679) 1000000), (mkRat (661583) 1000000)), ((mkRat (411819) 1000000), (mkRat (205239) 250000)), ((mkRat (27683) 100000), (mkRat (505977) 1000000)), ((mkRat (832739) 1000000), 1), ((mkRat (609561) 1000000), (mkRat (105207) 125000)), ((mkRat (71519) 100000), (mkRat (218711) 250000)), ((mkRat (407709) 500000), 1), ((mkRat (21449) 40000), (mkRat (359093) 500000)), ((mkRat (639717) 1000000), (mkRat (407099) 500000))]
theorem bittt_node_rmmpppppppStage0Cut13_checked : fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0CutBox12 bittt_node_rmmpppppppStage0CutData13 = some bittt_node_rmmpppppppStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmpppppppStage0CutData14 : List Cut := (bittt_node_rmmpppppppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmpppppppStage0CutBox14 : Box := [((mkRat (793191) 1000000), (mkRat (963509) 1000000)), ((mkRat (380719) 1000000), (mkRat (92221) 100000)), ((mkRat (50309) 500000), (mkRat (119637) 500000)), ((mkRat (143759) 500000), (mkRat (4967) 12500)), ((mkRat (48261) 500000), (mkRat (85019) 500000)), ((mkRat (476679) 1000000), (mkRat (328741) 500000)), ((mkRat (411819) 1000000), (mkRat (205239) 250000)), ((mkRat (27683) 100000), (mkRat (505977) 1000000)), ((mkRat (832739) 1000000), 1), ((mkRat (609561) 1000000), (mkRat (105207) 125000)), ((mkRat (71519) 100000), (mkRat (218711) 250000)), ((mkRat (407709) 500000), 1), ((mkRat (21449) 40000), (mkRat (44811) 62500)), ((mkRat (128857) 200000), (mkRat (407099) 500000))]
theorem bittt_node_rmmpppppppStage0Cut14_checked : fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0CutBox13 bittt_node_rmmpppppppStage0CutData14 = some bittt_node_rmmpppppppStage0CutBox14 := by
  decide +kernel

theorem bittt_node_rmmpppppppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0.coordinate.updates = some bittt_node_rmmpppppppStage0.coordinate.final := by
  let chunks := bittt_node_rmmpppppppStage0CutData1 ++ (bittt_node_rmmpppppppStage0CutData2 ++ (bittt_node_rmmpppppppStage0CutData3 ++ (bittt_node_rmmpppppppStage0CutData4 ++ (bittt_node_rmmpppppppStage0CutData5 ++ (bittt_node_rmmpppppppStage0CutData6 ++ (bittt_node_rmmpppppppStage0CutData7 ++ (bittt_node_rmmpppppppStage0CutData8 ++ (bittt_node_rmmpppppppStage0CutData9 ++ (bittt_node_rmmpppppppStage0CutData10 ++ (bittt_node_rmmpppppppStage0CutData11 ++ (bittt_node_rmmpppppppStage0CutData12 ++ (bittt_node_rmmpppppppStage0CutData13 ++ (bittt_node_rmmpppppppStage0CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rmmpppppppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpppppppStage0CutBox14 = bittt_node_rmmpppppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0Input updates = some bittt_node_rmmpppppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpppppppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmpppppppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmpppppppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmpppppppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmpppppppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmpppppppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmpppppppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmpppppppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmpppppppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmpppppppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmpppppppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmpppppppStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmpppppppStage0Cut13_checked (bittt_node_rmmpppppppStage0Cut14_checked)))))))))))))))

theorem bittt_node_rmmpppppppStage0Coordinate_checked :
    bittt_node_rmmpppppppStage0.coordinate.check .bittt bittt_node_rmmpppppppStage0Input bittt_node_rmmpppppppStage0Facts6 bittt_node_rmmpppppppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpppppppStage0Factors_checked bittt_node_rmmpppppppStage0Cuts_checked

theorem bittt_node_rmmpppppppStage0_checked : bittt_node_rmmpppppppStage0.check .bittt bittt_node_rmmpppppppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpppppppStage0Signs_checked bittt_node_rmmpppppppStage0Area_checked (bittt_node_rmmpppppppStage0Records_eq ▸ bittt_node_rmmpppppppStage0Coordinate_checked)

def bittt_node_rmmpppppppStage1Input : Box := [((mkRat (793191) 1000000), (mkRat (963509) 1000000)), ((mkRat (380719) 1000000), (mkRat (92221) 100000)), ((mkRat (50309) 500000), (mkRat (119637) 500000)), ((mkRat (143759) 500000), (mkRat (4967) 12500)), ((mkRat (48261) 500000), (mkRat (85019) 500000)), ((mkRat (476679) 1000000), (mkRat (328741) 500000)), ((mkRat (411819) 1000000), (mkRat (205239) 250000)), ((mkRat (27683) 100000), (mkRat (505977) 1000000)), ((mkRat (832739) 1000000), 1), ((mkRat (609561) 1000000), (mkRat (105207) 125000)), ((mkRat (71519) 100000), (mkRat (218711) 250000)), ((mkRat (407709) 500000), 1), ((mkRat (21449) 40000), (mkRat (44811) 62500)), ((mkRat (128857) 200000), (mkRat (407099) 500000))]

def bittt_node_rmmpppppppStage1Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmpppppppStage1SignData1 : List SignStep := (bittt_node_rmmpppppppStage1.signs.drop 0).take 8
def bittt_node_rmmpppppppStage1Facts1 : List SFact := bittt_node_rmmpppppppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppStage1Facts0
theorem bittt_node_rmmpppppppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts0 bittt_node_rmmpppppppStage1SignData1 = some bittt_node_rmmpppppppStage1Facts1 := by
  decide +kernel

def bittt_node_rmmpppppppStage1SignData2 : List SignStep := (bittt_node_rmmpppppppStage1.signs.drop 8).take 8
def bittt_node_rmmpppppppStage1Facts2 : List SFact := bittt_node_rmmpppppppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppStage1Facts1
theorem bittt_node_rmmpppppppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts1 bittt_node_rmmpppppppStage1SignData2 = some bittt_node_rmmpppppppStage1Facts2 := by
  decide +kernel

def bittt_node_rmmpppppppStage1SignData3 : List SignStep := (bittt_node_rmmpppppppStage1.signs.drop 16).take 8
def bittt_node_rmmpppppppStage1Facts3 : List SFact := bittt_node_rmmpppppppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppStage1Facts2
theorem bittt_node_rmmpppppppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts2 bittt_node_rmmpppppppStage1SignData3 = some bittt_node_rmmpppppppStage1Facts3 := by
  decide +kernel

def bittt_node_rmmpppppppStage1SignData4 : List SignStep := (bittt_node_rmmpppppppStage1.signs.drop 24).take 8
def bittt_node_rmmpppppppStage1Facts4 : List SFact := bittt_node_rmmpppppppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppStage1Facts3
theorem bittt_node_rmmpppppppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts3 bittt_node_rmmpppppppStage1SignData4 = some bittt_node_rmmpppppppStage1Facts4 := by
  decide +kernel

def bittt_node_rmmpppppppStage1SignData5 : List SignStep := (bittt_node_rmmpppppppStage1.signs.drop 32).take 8
def bittt_node_rmmpppppppStage1Facts5 : List SFact := bittt_node_rmmpppppppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppStage1Facts4
theorem bittt_node_rmmpppppppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts4 bittt_node_rmmpppppppStage1SignData5 = some bittt_node_rmmpppppppStage1Facts5 := by
  decide +kernel

def bittt_node_rmmpppppppStage1SignData6 : List SignStep := (bittt_node_rmmpppppppStage1.signs.drop 40).take 2
def bittt_node_rmmpppppppStage1Facts6 : List SFact := bittt_node_rmmpppppppStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppStage1Facts5
theorem bittt_node_rmmpppppppStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts5 bittt_node_rmmpppppppStage1SignData6 = some bittt_node_rmmpppppppStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts0 bittt_node_rmmpppppppStage1.signs = some bittt_node_rmmpppppppStage1Facts6 := by
  let chunks := bittt_node_rmmpppppppStage1SignData1 ++ (bittt_node_rmmpppppppStage1SignData2 ++ (bittt_node_rmmpppppppStage1SignData3 ++ (bittt_node_rmmpppppppStage1SignData4 ++ (bittt_node_rmmpppppppStage1SignData5 ++ (bittt_node_rmmpppppppStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmmpppppppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts0 steps = some bittt_node_rmmpppppppStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmmpppppppStage1Signs1_checked (replaySigns_compose bittt_node_rmmpppppppStage1Signs2_checked (replaySigns_compose bittt_node_rmmpppppppStage1Signs3_checked (replaySigns_compose bittt_node_rmmpppppppStage1Signs4_checked (replaySigns_compose bittt_node_rmmpppppppStage1Signs5_checked (bittt_node_rmmpppppppStage1Signs6_checked))))))

theorem bittt_node_rmmpppppppStage1Seeds0_checked :
    (listSlice bittt_node_rmmpppppppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Seeds1_checked :
    (listSlice bittt_node_rmmpppppppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Seeds2_checked :
    (listSlice bittt_node_rmmpppppppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Seeds3_checked :
    (listSlice bittt_node_rmmpppppppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Seeds4_checked :
    (listSlice bittt_node_rmmpppppppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Seeds5_checked :
    (listSlice bittt_node_rmmpppppppStage1.area.seeds (40,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Seeds_checked : bittt_node_rmmpppppppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppppStage1Seeds0_checked, bittt_node_rmmpppppppStage1Seeds1_checked, bittt_node_rmmpppppppStage1Seeds2_checked, bittt_node_rmmpppppppStage1Seeds3_checked, bittt_node_rmmpppppppStage1Seeds4_checked, bittt_node_rmmpppppppStage1Seeds5_checked]

def bittt_node_rmmpppppppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (793191) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (660521080149) 1000000000000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (17013153759) 40000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (5655763021) 6250000000))⟩,
    ⟨35, true, ((mkRat (108998331897) 250000000000))⟩,
    ⟨37, true, ((mkRat (370287) 1000000))⟩,
    ⟨38, true, ((mkRat (75761322093) 125000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (1557183037) 3125000000))⟩,
    ⟨49, true, ((mkRat (1329345517) 6250000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (4785749203) 12500000000))⟩,
    ⟨34, false, ((mkRat (242767628469) 250000000000))⟩,
    ⟨35, false, ((mkRat (161942537351) 250000000000))⟩,
    ⟨37, false, ((mkRat (378933733649) 500000000000))⟩,
    ⟨39, false, ((mkRat (15204882259) 20000000000))⟩,
    ⟨47, false, ((mkRat (412370120201) 500000000000))⟩,
    ⟨48, false, ((mkRat (160099161869) 250000000000))⟩,
    ⟨345, false, ((mkRat (146485612389) 250000000000))⟩,
    ⟨347, false, ((mkRat (131994059079) 250000000000))⟩,
    ⟨348, false, ((mkRat (132057608133) 250000000000))⟩,
    ⟨357, false, ((mkRat (167377882541) 250000000000))⟩,
    ⟨49, false, ((mkRat (454397) 1000000))⟩,
    ⟨389, false, ((mkRat (342231) 1000000))⟩,
    ⟨59, true, ((mkRat (154981) 1000000))⟩,
    ⟨36, true, ((mkRat (53207) 250000))⟩,
    ⟨367, true, ((mkRat (9661) 100000))⟩,
    ⟨345, true, ((mkRat (67517) 200000))⟩,
    ⟨347, true, ((mkRat (35899) 125000))⟩,
    ⟨49, true, ((mkRat (247169) 1000000))⟩,
    ⟨459, true, ((mkRat (108607) 1000000))⟩,
    ⟨78, true, ((mkRat (7599) 40000))⟩,
    ⟨379, true, ((mkRat (157313) 1000000))⟩,
    ⟨79, true, ((mkRat (243329) 1000000))⟩,
    ⟨46, true, ((mkRat (148899) 500000))⟩,
    ⟨569, true, ((mkRat (19651) 200000))⟩,
    ⟨389, true, ((mkRat (8809) 50000))⟩,
    ⟨345, true, ((mkRat (350151) 1000000))⟩,
    ⟨39, true, ((mkRat (21741) 40000))⟩,
    ⟨37, true, ((mkRat (201219) 500000))⟩,
    ⟨47, true, ((mkRat (291749) 500000))⟩,
    ⟨347, true, ((mkRat (343313) 1000000))⟩,
    ⟨348, true, ((mkRat (18109) 50000))⟩,
    ⟨359, true, ((mkRat (56851) 200000))⟩,
    ⟨457, true, ((mkRat (294607) 1000000))⟩,
    ⟨57, true, ((mkRat (302183) 1000000))⟩,
    ⟨59, true, ((mkRat (32671) 200000))⟩,
    ⟨367, true, ((mkRat (22757) 200000))⟩,
    ⟨69, true, ((mkRat (13503) 100000))⟩,
    ⟨569, true, ((mkRat (15879) 125000))⟩,
    ⟨678, true, ((mkRat (52431) 500000))⟩,
    ⟨379, true, ((mkRat (10893) 62500))⟩,
    ⟨679, true, ((mkRat (124589) 1000000))⟩,
    ⟨49, true, ((mkRat (8193) 31250))⟩,
    ⟨59, true, ((mkRat (95131) 500000))⟩,
    ⟨389, false, ((mkRat (1018) 3125))⟩,
    ⟨459, true, ((mkRat (11357) 100000))⟩,
    ⟨37, true, ((mkRat (419613) 1000000))⟩,
    ⟨47, true, ((mkRat (119701) 200000))⟩,
    ⟨347, true, ((mkRat (11259) 31250))⟩,
    ⟨359, true, ((mkRat (39129) 125000))⟩,
    ⟨457, true, ((mkRat (29957) 100000))⟩,
    ⟨467, true, ((mkRat (310589) 1000000))⟩,
    ⟨367, true, ((mkRat (2383) 20000))⟩,
    ⟨134, true, ((mkRat (57841) 200000))⟩,
    ⟨345, true, ((mkRat (369321) 1000000))⟩,
    ⟨49, true, ((mkRat (13241) 50000))⟩,
    ⟨459, true, ((mkRat (117821) 1000000))⟩,
    ⟨78, true, ((mkRat (9979) 50000))⟩,
    ⟨79, true, ((mkRat (25789) 100000))⟩,
    ⟨46, true, ((mkRat (336697) 1000000))⟩,
    ⟨69, true, ((mkRat (80219) 500000))⟩,
    ⟨167, true, ((mkRat (157813) 500000))⟩,
    ⟨389, true, ((mkRat (37997) 200000))⟩,
    ⟨37, true, ((mkRat (440469) 1000000))⟩,
    ⟨38, true, ((mkRat (125341) 200000))⟩,
    ⟨47, true, ((mkRat (61571) 100000))⟩,
    ⟨348, true, ((mkRat (75197) 200000))⟩,
    ⟨457, true, ((mkRat (303821) 1000000))⟩,
    ⟨57, true, ((mkRat (310007) 1000000))⟩,
    ⟨567, true, ((mkRat (49983) 250000))⟩,
    ⟨367, true, ((mkRat (121147) 1000000))⟩,
    ⟨569, true, ((mkRat (33887) 250000))⟩,
    ⟨678, true, ((mkRat (106037) 1000000))⟩,
    ⟨379, true, ((mkRat (45569) 250000))⟩,
    ⟨679, true, ((mkRat (129989) 1000000))⟩,
    ⟨49, true, ((mkRat (5357) 20000))⟩,
    ⟨59, true, ((mkRat (4791) 25000))⟩,
    ⟨459, true, ((mkRat (11857) 100000))⟩,
    ⟨47, true, ((mkRat (30937) 50000))⟩,
    ⟨347, true, ((mkRat (92069) 250000))⟩,
    ⟨357, true, ((mkRat (414079) 1000000))⟩,
    ⟨359, true, ((mkRat (80387) 250000))⟩,
    ⟨457, true, ((mkRat (30457) 100000))⟩,
    ⟨467, true, ((mkRat (315989) 1000000))⟩,
    ⟨57, true, ((mkRat (319987) 1000000))⟩,
    ⟨367, true, ((mkRat (62087) 500000))⟩,
    ⟨134, true, ((mkRat (295219) 1000000))⟩,
    ⟨345, true, ((mkRat (93927) 250000))⟩,
    ⟨49, true, ((mkRat (8387) 31250))⟩,
    ⟨459, true, ((mkRat (119827) 1000000))⟩,
    ⟨78, true, ((mkRat (41093) 200000))⟩,
    ⟨79, true, ((mkRat (65083) 250000))⟩,
    ⟨69, true, ((mkRat (165477) 1000000))⟩,
    ⟨167, true, ((mkRat (40257) 125000))⟩,
    ⟨389, true, ((mkRat (193237) 1000000))⟩,
    ⟨37, true, ((mkRat (448457) 1000000))⟩,
    ⟨38, true, ((mkRat (64051) 100000))⟩,
    ⟨47, true, ((mkRat (155429) 250000))⟩,
    ⟨348, true, ((mkRat (379237) 1000000))⟩,
    ⟨357, true, ((mkRat (208553) 500000))⟩,
    ⟨457, true, ((mkRat (305827) 1000000))⟩,
    ⟨567, true, ((mkRat (40561) 200000))⟩,
    ⟨456, true, ((mkRat (93729) 500000))⟩,
    ⟨569, true, ((mkRat (137207) 1000000))⟩,
    ⟨678, true, ((mkRat (106757) 1000000))⟩,
    ⟨379, true, ((mkRat (46149) 250000))⟩,
    ⟨679, true, ((mkRat (32787) 250000))⟩,
    ⟨367, true, ((mkRat (62327) 500000))⟩,
    ⟨49, true, ((mkRat (67227) 250000))⟩,
    ⟨59, true, ((mkRat (96699) 500000))⟩,
    ⟨459, true, ((mkRat (7503) 62500))⟩,
    ⟨47, true, ((mkRat (3889) 6250))⟩,
    ⟨347, true, ((mkRat (92649) 250000))⟩,
    ⟨357, true, ((mkRat (420459) 1000000))⟩,
    ⟨359, true, ((mkRat (323207) 1000000))⟩,
    ⟨457, true, ((mkRat (4782) 15625))⟩,
    ⟨467, true, ((mkRat (79287) 250000))⟩,
    ⟨57, true, ((mkRat (322323) 1000000))⟩,
    ⟨367, true, ((mkRat (25111) 200000))⟩,
    ⟨134, true, ((mkRat (74159) 250000))⟩,
    ⟨345, true, ((mkRat (377591) 1000000))⟩,
    ⟨49, true, ((mkRat (269) 1000))⟩,
    ⟨459, true, ((mkRat (120419) 1000000))⟩,
    ⟨78, true, ((mkRat (209407) 1000000))⟩,
    ⟨79, true, ((mkRat (52287) 200000))⟩,
    ⟨69, true, ((mkRat (20827) 125000))⟩,
    ⟨167, true, ((mkRat (64707) 200000))⟩,
    ⟨389, true, ((mkRat (243) 1250))⟩,
    ⟨37, true, ((mkRat (450777) 1000000))⟩,
    ⟨38, true, ((mkRat (321881) 500000))⟩,
    ⟨47, true, ((mkRat (124687) 200000))⟩,
    ⟨348, true, ((mkRat (951) 2500))⟩,
    ⟨357, true, ((mkRat (5267) 12500))⟩,
    ⟨457, true, ((mkRat (306419) 1000000))⟩,
    ⟨567, true, ((mkRat (101723) 500000))⟩,
    ⟨456, true, ((mkRat (11741) 62500))⟩,
    ⟨569, true, ((mkRat (68941) 500000))⟩,
    ⟨678, true, ((mkRat (107239) 1000000))⟩,
    ⟨379, true, ((mkRat (18527) 100000))⟩,
    ⟨679, true, ((mkRat (32883) 250000))⟩,
    ⟨367, true, ((mkRat (62849) 500000))⟩,
    ⟨49, true, ((mkRat (269211) 1000000))⟩,
    ⟨59, true, ((mkRat (19381) 100000))⟩,
    ⟨459, true, ((mkRat (30121) 250000))⟩,
    ⟨47, true, ((mkRat (311823) 500000))⟩,
    ⟨347, true, ((mkRat (37127) 100000))⟩,
    ⟨357, true, ((mkRat (6596) 15625))⟩,
    ⟨359, true, ((mkRat (161941) 500000))⟩,
    ⟨457, true, ((mkRat (76621) 250000))⟩,
    ⟨467, true, ((mkRat (79383) 250000))⟩,
    ⟨57, true, ((mkRat (323177) 1000000))⟩,
    ⟨367, true, ((mkRat (125929) 1000000))⟩,
    ⟨134, true, ((mkRat (148571) 500000))⟩,
    ⟨345, true, ((mkRat (189073) 500000))⟩,
    ⟨49, true, ((mkRat (4207) 15625))⟩,
    ⟨459, true, ((mkRat (120593) 1000000))⟩,
    ⟨78, true, ((mkRat (42067) 200000))⟩,
    ⟨79, true, ((mkRat (261717) 1000000))⟩,
    ⟨69, true, ((mkRat (166999) 1000000))⟩,
    ⟨167, true, ((mkRat (64801) 200000))⟩,
    ⟨389, true, ((mkRat (194737) 1000000))⟩,
    ⟨37, true, ((mkRat (451451) 1000000))⟩,
    ⟨38, true, ((mkRat (25797) 40000))⟩,
    ⟨47, true, ((mkRat (124793) 200000))⟩,
    ⟨348, true, ((mkRat (380737) 1000000))⟩,
    ⟨357, true, ((mkRat (3379) 8000))⟩,
    ⟨457, true, ((mkRat (306593) 1000000))⟩,
    ⟨567, true, ((mkRat (203653) 1000000))⟩,
    ⟨456, true, ((mkRat (187973) 1000000))⟩,
    ⟨569, true, ((mkRat (69041) 500000))⟩,
    ⟨678, true, ((mkRat (107353) 1000000))⟩,
    ⟨379, true, ((mkRat (92733) 500000))⟩,
    ⟨679, true, ((mkRat (131641) 1000000))⟩,
    ⟨367, true, ((mkRat (62983) 500000))⟩,
    ⟨49, true, ((mkRat (33663) 125000))⟩,
    ⟨59, true, ((mkRat (4849) 25000))⟩,
    ⟨459, true, ((mkRat (30153) 250000))⟩,
    ⟨47, true, ((mkRat (624021) 1000000))⟩,
    ⟨347, true, ((mkRat (185733) 500000))⟩,
    ⟨357, true, ((mkRat (422619) 1000000))⟩,
    ⟨359, true, ((mkRat (162041) 500000))⟩,
    ⟨457, true, ((mkRat (76653) 250000))⟩,
    ⟨467, true, ((mkRat (317641) 1000000))⟩,
    ⟨57, true, ((mkRat (32341) 100000))⟩,
    ⟨367, true, ((mkRat (31509) 250000))⟩,
    ⟨134, true, ((mkRat (297289) 1000000))⟩,
    ⟨345, true, ((mkRat (94577) 250000))⟩,
    ⟨49, true, ((mkRat (134657) 500000))⟩,
    ⟨459, true, ((mkRat (30161) 250000))⟩,
    ⟨78, true, ((mkRat (210667) 1000000))⟩,
    ⟨79, true, ((mkRat (26181) 100000))⟩,
    ⟨69, true, ((mkRat (16711) 100000))⟩,
    ⟨167, true, ((mkRat (324139) 1000000))⟩,
    ⟨389, true, ((mkRat (38967) 200000))⟩,
    ⟨37, true, ((mkRat (451647) 1000000))⟩,
    ⟨38, true, ((mkRat (322631) 500000))⟩,
    ⟨47, true, ((mkRat (156031) 250000))⟩,
    ⟨348, true, ((mkRat (76167) 200000))⟩,
    ⟨357, true, ((mkRat (422689) 1000000))⟩,
    ⟨457, true, ((mkRat (76661) 250000))⟩,
    ⟨567, true, ((mkRat (3183) 15625))⟩,
    ⟨456, true, ((mkRat (188007) 1000000))⟩,
    ⟨569, true, ((mkRat (69073) 500000))⟩,
    ⟨678, true, ((mkRat (53697) 500000))⟩,
    ⟨379, true, ((mkRat (185523) 1000000))⟩,
    ⟨679, true, ((mkRat (32919) 250000))⟩,
    ⟨367, true, ((mkRat (126047) 1000000))⟩,
    ⟨49, true, ((mkRat (67333) 250000))⟩,
    ⟨59, true, ((mkRat (194001) 1000000))⟩,
    ⟨459, true, ((mkRat (2413) 20000))⟩,
    ⟨47, true, ((mkRat (312071) 500000))⟩,
    ⟨347, true, ((mkRat (371523) 1000000))⟩,
    ⟨357, true, ((mkRat (422759) 1000000))⟩,
    ⟨359, true, ((mkRat (162073) 500000))⟩,
    ⟨457, true, ((mkRat (6133) 20000))⟩,
    ⟨467, true, ((mkRat (79419) 250000))⟩,
    ⟨57, true, ((mkRat (323483) 1000000))⟩,
    ⟨367, true, ((mkRat (126067) 1000000))⟩,
    ⟨134, true, ((mkRat (74333) 250000))⟩,
    ⟨345, true, ((mkRat (94589) 250000))⟩,
    ⟨49, true, ((mkRat (53867) 200000))⟩,
    ⟨459, true, ((mkRat (120659) 1000000))⟩,
    ⟨78, true, ((mkRat (210763) 1000000))⟩,
    ⟨79, true, ((mkRat (261837) 1000000))⟩,
    ⟨69, true, ((mkRat (83573) 500000))⟩,
    ⟨167, true, ((mkRat (16209) 50000))⟩,
    ⟨389, true, ((mkRat (12179) 62500))⟩,
    ⟨37, true, ((mkRat (56463) 125000))⟩,
    ⟨38, true, ((mkRat (8067) 12500))⟩,
    ⟨47, true, ((mkRat (156043) 250000))⟩,
    ⟨348, true, ((mkRat (5951) 15625))⟩,
    ⟨357, true, ((mkRat (422779) 1000000))⟩,
    ⟨457, true, ((mkRat (306659) 1000000))⟩,
    ⟨567, true, ((mkRat (203731) 1000000))⟩,
    ⟨456, true, ((mkRat (188017) 1000000))⟩,
    ⟨569, true, ((mkRat (27633) 200000))⟩,
    ⟨678, true, ((mkRat (21481) 200000))⟩,
    ⟨379, true, ((mkRat (185539) 1000000))⟩,
    ⟨679, true, ((mkRat (65843) 500000))⟩,
    ⟨367, true, ((mkRat (12607) 100000))⟩,
    ⟨49, true, ((mkRat (269341) 1000000))⟩,
    ⟨59, true, ((mkRat (97007) 500000))⟩,
    ⟨459, true, ((mkRat (120661) 1000000))⟩,
    ⟨47, true, ((mkRat (312089) 500000))⟩,
    ⟨347, true, ((mkRat (371539) 1000000))⟩,
    ⟨357, true, ((mkRat (422801) 1000000))⟩,
    ⟨359, true, ((mkRat (64833) 200000))⟩,
    ⟨457, true, ((mkRat (306661) 1000000))⟩,
    ⟨467, true, ((mkRat (158843) 500000))⟩,
    ⟨367, true, ((mkRat (31519) 250000))⟩,
    ⟨134, true, ((mkRat (59469) 200000))⟩,
    ⟨345, true, ((mkRat (37837) 100000))⟩,
    ⟨49, true, ((mkRat (134671) 500000))⟩,
    ⟨459, true, ((mkRat (15083) 125000))⟩,
    ⟨78, true, ((mkRat (210791) 1000000))⟩,
    ⟨79, true, ((mkRat (65461) 250000))⟩,
    ⟨69, true, ((mkRat (41789) 250000))⟩,
    ⟨167, true, ((mkRat (10131) 31250))⟩,
    ⟨37, true, ((mkRat (11293) 25000))⟩,
    ⟨38, true, ((mkRat (645389) 1000000))⟩,
    ⟨47, true, ((mkRat (312093) 500000))⟩,
    ⟨357, true, ((mkRat (422807) 1000000))⟩,
    ⟨457, true, ((mkRat (38333) 125000))⟩,
    ⟨567, true, ((mkRat (25467) 125000))⟩,
    ⟨456, true, ((mkRat (9401) 50000))⟩,
    ⟨569, true, ((mkRat (138171) 1000000))⟩,
    ⟨678, true, ((mkRat (107409) 1000000))⟩,
    ⟨379, true, ((mkRat (23193) 125000))⟩,
    ⟨679, true, ((mkRat (131689) 1000000))⟩,
    ⟨367, true, ((mkRat (126077) 1000000))⟩,
    ⟨49, true, ((mkRat (269343) 1000000))⟩,
    ⟨347, true, ((mkRat (46443) 125000))⟩,
    ⟨357, true, ((mkRat (422813) 1000000))⟩,
    ⟨359, true, ((mkRat (324171) 1000000))⟩,
    ⟨467, true, ((mkRat (317689) 1000000))⟩,
    ⟨367, true, ((mkRat (126079) 1000000))⟩,
    ⟨345, true, ((mkRat (189187) 500000))⟩,
    ⟨459, true, ((mkRat (24133) 200000))⟩,
    ⟨78, true, ((mkRat (210799) 1000000))⟩,
    ⟨79, true, ((mkRat (261847) 1000000))⟩,
    ⟨69, true, ((mkRat (167159) 1000000))⟩,
    ⟨389, true, ((mkRat (1559) 8000))⟩,
    ⟨37, true, ((mkRat (18069) 40000))⟩,
    ⟨47, true, ((mkRat (62419) 100000))⟩,
    ⟨348, true, ((mkRat (3047) 8000))⟩,
    ⟨457, true, ((mkRat (61333) 200000))⟩,
    ⟨689, true, ((mkRat (105501) 1000000))⟩,
    ⟨678, true, ((mkRat (10741) 100000))⟩,
    ⟨379, true, ((mkRat (37109) 200000))⟩,
    ⟨679, true, ((mkRat (13169) 100000))⟩,
    ⟨49, true, ((mkRat (8417) 31250))⟩,
    ⟨47, true, ((mkRat (624191) 1000000))⟩,
    ⟨347, true, ((mkRat (74309) 200000))⟩,
    ⟨467, true, ((mkRat (31769) 100000))⟩,
    ⟨468, true, ((mkRat (291501) 1000000))⟩,
    ⟨345, true, ((mkRat (3027) 8000))⟩,
    ⟨46, true, ((mkRat (173073) 500000))⟩,
    ⟨38, true, ((mkRat (3227) 5000))⟩,
    ⟨368, true, ((mkRat (72643) 500000))⟩]
theorem bittt_node_rmmpppppppStage1Records_eq : bittt_node_rmmpppppppStage1Records = bittt_node_rmmpppppppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpppppppStage1Area0_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area1_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area2_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area3_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area4_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area5_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area6_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area7_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area8_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area9_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area10_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area11_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area12_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area13_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area14_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area15_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area16_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area17_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area18_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area19_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area20_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area21_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area22_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area23_checked :
    bittt_node_rmmpppppppStage1.area.checkSlice .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Area_checked :
    bittt_node_rmmpppppppStage1.area.check .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpppppppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12)] bittt_node_rmmpppppppStage1Records_eq (by decide +kernel) bittt_node_rmmpppppppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppppStage1Area0_checked, bittt_node_rmmpppppppStage1Area1_checked, bittt_node_rmmpppppppStage1Area2_checked, bittt_node_rmmpppppppStage1Area3_checked, bittt_node_rmmpppppppStage1Area4_checked, bittt_node_rmmpppppppStage1Area5_checked, bittt_node_rmmpppppppStage1Area6_checked, bittt_node_rmmpppppppStage1Area7_checked, bittt_node_rmmpppppppStage1Area8_checked, bittt_node_rmmpppppppStage1Area9_checked, bittt_node_rmmpppppppStage1Area10_checked, bittt_node_rmmpppppppStage1Area11_checked, bittt_node_rmmpppppppStage1Area12_checked, bittt_node_rmmpppppppStage1Area13_checked, bittt_node_rmmpppppppStage1Area14_checked, bittt_node_rmmpppppppStage1Area15_checked, bittt_node_rmmpppppppStage1Area16_checked, bittt_node_rmmpppppppStage1Area17_checked, bittt_node_rmmpppppppStage1Area18_checked, bittt_node_rmmpppppppStage1Area19_checked, bittt_node_rmmpppppppStage1Area20_checked, bittt_node_rmmpppppppStage1Area21_checked, bittt_node_rmmpppppppStage1Area22_checked, bittt_node_rmmpppppppStage1Area23_checked]

theorem bittt_node_rmmpppppppStage1Factors0_checked :
    (listSlice bittt_node_rmmpppppppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Factors1_checked :
    (listSlice bittt_node_rmmpppppppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Factors2_checked :
    (listSlice bittt_node_rmmpppppppStage1.coordinate.factors (16,6)).all (CoordinateFactor.check .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Factors_checked : bittt_node_rmmpppppppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppppStage1Factors0_checked, bittt_node_rmmpppppppStage1Factors1_checked, bittt_node_rmmpppppppStage1Factors2_checked]

def bittt_node_rmmpppppppStage1CutData1 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmpppppppStage1CutBox1 : Box := [((mkRat (198321) 250000), (mkRat (963509) 1000000)), ((mkRat (15547) 40000), (mkRat (92221) 100000)), ((mkRat (25211) 250000), (mkRat (119637) 500000)), ((mkRat (144783) 500000), (mkRat (4967) 12500)), ((mkRat (48261) 500000), (mkRat (85019) 500000)), ((mkRat (476679) 1000000), (mkRat (328741) 500000)), ((mkRat (411819) 1000000), (mkRat (205239) 250000)), ((mkRat (27683) 100000), (mkRat (505977) 1000000)), ((mkRat (832739) 1000000), 1), ((mkRat (609561) 1000000), (mkRat (105207) 125000)), ((mkRat (720283) 1000000), (mkRat (218711) 250000)), ((mkRat (407709) 500000), 1), ((mkRat (21449) 40000), (mkRat (44811) 62500)), ((mkRat (128857) 200000), (mkRat (407099) 500000))]
theorem bittt_node_rmmpppppppStage1Cut1_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1CutData1 = some bittt_node_rmmpppppppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData2 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmpppppppStage1CutBox2 : Box := [((mkRat (198321) 250000), (mkRat (963509) 1000000)), ((mkRat (15547) 40000), (mkRat (228013) 250000)), ((mkRat (25211) 250000), (mkRat (119637) 500000)), ((mkRat (144783) 500000), (mkRat (4967) 12500)), ((mkRat (48261) 500000), (mkRat (85019) 500000)), ((mkRat (476679) 1000000), (mkRat (328741) 500000)), ((mkRat (411819) 1000000), (mkRat (205239) 250000)), ((mkRat (27683) 100000), (mkRat (505977) 1000000)), ((mkRat (840159) 1000000), 1), ((mkRat (623827) 1000000), (mkRat (420499) 500000)), ((mkRat (720283) 1000000), (mkRat (874463) 1000000)), ((mkRat (407709) 500000), 1), ((mkRat (21449) 40000), (mkRat (44811) 62500)), ((mkRat (128857) 200000), (mkRat (407099) 500000))]
theorem bittt_node_rmmpppppppStage1Cut2_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox1 bittt_node_rmmpppppppStage1CutData2 = some bittt_node_rmmpppppppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData3 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmpppppppStage1CutBox3 : Box := [((mkRat (198321) 250000), (mkRat (191761) 200000)), ((mkRat (15547) 40000), (mkRat (228013) 250000)), ((mkRat (25211) 250000), (mkRat (119637) 500000)), ((mkRat (144783) 500000), (mkRat (4967) 12500)), ((mkRat (19399) 200000), (mkRat (85019) 500000)), ((mkRat (476679) 1000000), (mkRat (328741) 500000)), ((mkRat (411819) 1000000), (mkRat (205239) 250000)), ((mkRat (27683) 100000), (mkRat (25081) 50000)), ((mkRat (840159) 1000000), 1), ((mkRat (623827) 1000000), (mkRat (420499) 500000)), ((mkRat (720283) 1000000), (mkRat (874463) 1000000)), ((mkRat (207473) 250000), 1), ((mkRat (2699) 5000), (mkRat (44811) 62500)), ((mkRat (128857) 200000), (mkRat (407099) 500000))]
theorem bittt_node_rmmpppppppStage1Cut3_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox2 bittt_node_rmmpppppppStage1CutData3 = some bittt_node_rmmpppppppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData4 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmpppppppStage1CutBox4 : Box := [((mkRat (198321) 250000), (mkRat (191761) 200000)), ((mkRat (15547) 40000), (mkRat (228013) 250000)), ((mkRat (25211) 250000), (mkRat (119637) 500000)), ((mkRat (144783) 500000), (mkRat (4967) 12500)), ((mkRat (19399) 200000), (mkRat (84129) 500000)), ((mkRat (478143) 1000000), (mkRat (328741) 500000)), ((mkRat (411819) 1000000), (mkRat (205239) 250000)), ((mkRat (17397) 62500), (mkRat (25081) 50000)), ((mkRat (840159) 1000000), 1), ((mkRat (623827) 1000000), (mkRat (420499) 500000)), ((mkRat (720283) 1000000), (mkRat (874463) 1000000)), ((mkRat (207473) 250000), 1), ((mkRat (2699) 5000), (mkRat (176849) 250000)), ((mkRat (128857) 200000), (mkRat (81309) 100000))]
theorem bittt_node_rmmpppppppStage1Cut4_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox3 bittt_node_rmmpppppppStage1CutData4 = some bittt_node_rmmpppppppStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData5 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmpppppppStage1CutBox5 : Box := [((mkRat (198321) 250000), (mkRat (191761) 200000)), ((mkRat (15547) 40000), (mkRat (228013) 250000)), ((mkRat (25211) 250000), (mkRat (237081) 1000000)), ((mkRat (144783) 500000), (mkRat (397209) 1000000)), ((mkRat (19399) 200000), (mkRat (84129) 500000)), ((mkRat (478143) 1000000), (mkRat (328741) 500000)), ((mkRat (426747) 1000000), (mkRat (813637) 1000000)), ((mkRat (17397) 62500), (mkRat (25081) 50000)), ((mkRat (840159) 1000000), 1), ((mkRat (623827) 1000000), (mkRat (420499) 500000)), ((mkRat (720283) 1000000), (mkRat (874463) 1000000)), ((mkRat (207473) 250000), 1), ((mkRat (2699) 5000), (mkRat (176849) 250000)), ((mkRat (652571) 1000000), (mkRat (81309) 100000))]
theorem bittt_node_rmmpppppppStage1Cut5_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox4 bittt_node_rmmpppppppStage1CutData5 = some bittt_node_rmmpppppppStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData6 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmpppppppStage1CutBox6 : Box := [((mkRat (793629) 1000000), (mkRat (191761) 200000)), ((mkRat (39227) 100000), (mkRat (228013) 250000)), ((mkRat (101967) 1000000), (mkRat (237081) 1000000)), ((mkRat (144783) 500000), (mkRat (397209) 1000000)), ((mkRat (19399) 200000), (mkRat (84129) 500000)), ((mkRat (478143) 1000000), (mkRat (325783) 500000)), ((mkRat (426747) 1000000), (mkRat (813637) 1000000)), ((mkRat (17397) 62500), (mkRat (25081) 50000)), ((mkRat (840159) 1000000), 1), ((mkRat (623827) 1000000), (mkRat (420499) 500000)), ((mkRat (723817) 1000000), (mkRat (874463) 1000000)), ((mkRat (207473) 250000), 1), ((mkRat (2699) 5000), (mkRat (176849) 250000)), ((mkRat (652571) 1000000), (mkRat (81309) 100000))]
theorem bittt_node_rmmpppppppStage1Cut6_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox5 bittt_node_rmmpppppppStage1CutData6 = some bittt_node_rmmpppppppStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData7 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmpppppppStage1CutBox7 : Box := [((mkRat (793629) 1000000), (mkRat (191761) 200000)), ((mkRat (39227) 100000), (mkRat (181751) 200000)), ((mkRat (101967) 1000000), (mkRat (237081) 1000000)), ((mkRat (290987) 1000000), (mkRat (397209) 1000000)), ((mkRat (19399) 200000), (mkRat (84129) 500000)), ((mkRat (478143) 1000000), (mkRat (325783) 500000)), ((mkRat (426747) 1000000), (mkRat (813637) 1000000)), ((mkRat (17397) 62500), (mkRat (25081) 50000)), ((mkRat (847363) 1000000), 1), ((mkRat (312999) 500000), (mkRat (420499) 500000)), ((mkRat (723817) 1000000), (mkRat (10927) 12500)), ((mkRat (207473) 250000), 1), ((mkRat (2699) 5000), (mkRat (176849) 250000)), ((mkRat (652571) 1000000), (mkRat (81309) 100000))]
theorem bittt_node_rmmpppppppStage1Cut7_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox6 bittt_node_rmmpppppppStage1CutData7 = some bittt_node_rmmpppppppStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData8 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmpppppppStage1CutBox8 : Box := [((mkRat (793629) 1000000), (mkRat (946679) 1000000)), ((mkRat (19849) 50000), (mkRat (181751) 200000)), ((mkRat (101967) 1000000), (mkRat (237081) 1000000)), ((mkRat (290987) 1000000), (mkRat (397209) 1000000)), ((mkRat (49119) 500000), (mkRat (84129) 500000)), ((mkRat (478143) 1000000), (mkRat (325783) 500000)), ((mkRat (426747) 1000000), (mkRat (813637) 1000000)), ((mkRat (17397) 62500), (mkRat (500147) 1000000)), ((mkRat (847363) 1000000), 1), ((mkRat (312999) 500000), (mkRat (52533) 62500)), ((mkRat (723817) 1000000), (mkRat (10927) 12500)), ((mkRat (207473) 250000), 1), ((mkRat (2699) 5000), (mkRat (176849) 250000)), ((mkRat (652571) 1000000), (mkRat (81309) 100000))]
theorem bittt_node_rmmpppppppStage1Cut8_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox7 bittt_node_rmmpppppppStage1CutData8 = some bittt_node_rmmpppppppStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData9 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmpppppppStage1CutBox9 : Box := [((mkRat (793629) 1000000), (mkRat (946679) 1000000)), ((mkRat (19849) 50000), (mkRat (181751) 200000)), ((mkRat (101967) 1000000), (mkRat (237081) 1000000)), ((mkRat (290987) 1000000), (mkRat (397209) 1000000)), ((mkRat (49119) 500000), (mkRat (84129) 500000)), ((mkRat (478143) 1000000), (mkRat (325783) 500000)), ((mkRat (426747) 1000000), (mkRat (813637) 1000000)), ((mkRat (7071) 25000), (mkRat (500147) 1000000)), ((mkRat (847363) 1000000), 1), ((mkRat (312999) 500000), (mkRat (52533) 62500)), ((mkRat (723817) 1000000), (mkRat (10927) 12500)), ((mkRat (16707) 20000), 1), ((mkRat (108423) 200000), (mkRat (705843) 1000000)), ((mkRat (652571) 1000000), (mkRat (203087) 250000))]
theorem bittt_node_rmmpppppppStage1Cut9_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox8 bittt_node_rmmpppppppStage1CutData9 = some bittt_node_rmmpppppppStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData10 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmpppppppStage1CutBox10 : Box := [((mkRat (793629) 1000000), (mkRat (946679) 1000000)), ((mkRat (19849) 50000), (mkRat (181751) 200000)), ((mkRat (101967) 1000000), (mkRat (237081) 1000000)), ((mkRat (58701) 200000), (mkRat (397209) 1000000)), ((mkRat (49119) 500000), (mkRat (10363) 62500)), ((mkRat (240727) 500000), (mkRat (325783) 500000)), ((mkRat (10729) 25000), (mkRat (812873) 1000000)), ((mkRat (7071) 25000), (mkRat (500147) 1000000)), ((mkRat (847363) 1000000), 1), ((mkRat (312999) 500000), (mkRat (52533) 62500)), ((mkRat (723817) 1000000), (mkRat (10927) 12500)), ((mkRat (16707) 20000), 1), ((mkRat (108423) 200000), (mkRat (705843) 1000000)), ((mkRat (652571) 1000000), (mkRat (203087) 250000))]
theorem bittt_node_rmmpppppppStage1Cut10_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox9 bittt_node_rmmpppppppStage1CutData10 = some bittt_node_rmmpppppppStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData11 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmpppppppStage1CutBox11 : Box := [((mkRat (793629) 1000000), (mkRat (946679) 1000000)), ((mkRat (199719) 500000), (mkRat (181751) 200000)), ((mkRat (101967) 1000000), (mkRat (232827) 1000000)), ((mkRat (58701) 200000), (mkRat (79291) 200000)), ((mkRat (49119) 500000), (mkRat (10363) 62500)), ((mkRat (240727) 500000), (mkRat (646633) 1000000)), ((mkRat (10729) 25000), (mkRat (812873) 1000000)), ((mkRat (7071) 25000), (mkRat (500147) 1000000)), ((mkRat (847363) 1000000), 1), ((mkRat (312999) 500000), (mkRat (52533) 62500)), ((mkRat (723817) 1000000), (mkRat (10927) 12500)), ((mkRat (16707) 20000), 1), ((mkRat (108423) 200000), (mkRat (705843) 1000000)), ((mkRat (327867) 500000), (mkRat (203087) 250000))]
theorem bittt_node_rmmpppppppStage1Cut11_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox10 bittt_node_rmmpppppppStage1CutData11 = some bittt_node_rmmpppppppStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData12 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmpppppppStage1CutBox12 : Box := [((mkRat (158781) 200000), (mkRat (946679) 1000000)), ((mkRat (199719) 500000), (mkRat (226361) 250000)), ((mkRat (102337) 1000000), (mkRat (232827) 1000000)), ((mkRat (147357) 500000), (mkRat (79291) 200000)), ((mkRat (49119) 500000), (mkRat (10363) 62500)), ((mkRat (240727) 500000), (mkRat (646633) 1000000)), ((mkRat (10729) 25000), (mkRat (812873) 1000000)), ((mkRat (7071) 25000), (mkRat (500147) 1000000)), ((mkRat (847363) 1000000), 1), ((mkRat (312999) 500000), (mkRat (52533) 62500)), ((mkRat (733089) 1000000), (mkRat (10927) 12500)), ((mkRat (16707) 20000), 1), ((mkRat (108423) 200000), (mkRat (705843) 1000000)), ((mkRat (327867) 500000), (mkRat (203087) 250000))]
theorem bittt_node_rmmpppppppStage1Cut12_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox11 bittt_node_rmmpppppppStage1CutData12 = some bittt_node_rmmpppppppStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData13 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmmpppppppStage1CutBox13 : Box := [((mkRat (158781) 200000), (mkRat (235487) 250000)), ((mkRat (199719) 500000), (mkRat (226361) 250000)), ((mkRat (102337) 1000000), (mkRat (232827) 1000000)), ((mkRat (147357) 500000), (mkRat (79291) 200000)), ((mkRat (49119) 500000), (mkRat (10363) 62500)), ((mkRat (240727) 500000), (mkRat (646633) 1000000)), ((mkRat (10729) 25000), (mkRat (812873) 1000000)), ((mkRat (7071) 25000), (mkRat (500147) 1000000)), ((mkRat (858077) 1000000), 1), ((mkRat (629137) 1000000), (mkRat (839463) 1000000)), ((mkRat (733089) 1000000), (mkRat (874017) 1000000)), ((mkRat (16707) 20000), 1), ((mkRat (108423) 200000), (mkRat (705843) 1000000)), ((mkRat (327867) 500000), (mkRat (203087) 250000))]
theorem bittt_node_rmmpppppppStage1Cut13_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox12 bittt_node_rmmpppppppStage1CutData13 = some bittt_node_rmmpppppppStage1CutBox13 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData14 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmmpppppppStage1CutBox14 : Box := [((mkRat (158781) 200000), (mkRat (235487) 250000)), ((mkRat (50489) 125000), (mkRat (226361) 250000)), ((mkRat (102337) 1000000), (mkRat (232827) 1000000)), ((mkRat (147357) 500000), (mkRat (79291) 200000)), ((mkRat (98731) 1000000), (mkRat (10363) 62500)), ((mkRat (240727) 500000), (mkRat (646633) 1000000)), ((mkRat (10729) 25000), (mkRat (812873) 1000000)), ((mkRat (7071) 25000), (mkRat (62101) 125000)), ((mkRat (858077) 1000000), 1), ((mkRat (629137) 1000000), (mkRat (839463) 1000000)), ((mkRat (733089) 1000000), (mkRat (874017) 1000000)), ((mkRat (419781) 500000), 1), ((mkRat (68219) 125000), (mkRat (705843) 1000000)), ((mkRat (327867) 500000), (mkRat (203087) 250000))]
theorem bittt_node_rmmpppppppStage1Cut14_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox13 bittt_node_rmmpppppppStage1CutData14 = some bittt_node_rmmpppppppStage1CutBox14 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData15 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmmpppppppStage1CutBox15 : Box := [((mkRat (158781) 200000), (mkRat (235487) 250000)), ((mkRat (50489) 125000), (mkRat (226361) 250000)), ((mkRat (102337) 1000000), (mkRat (232827) 1000000)), ((mkRat (148253) 500000), (mkRat (79291) 200000)), ((mkRat (98731) 1000000), (mkRat (163361) 1000000)), ((mkRat (240727) 500000), (mkRat (646633) 1000000)), ((mkRat (10729) 25000), (mkRat (812873) 1000000)), ((mkRat (284239) 1000000), (mkRat (62101) 125000)), ((mkRat (858077) 1000000), 1), ((mkRat (629137) 1000000), (mkRat (839463) 1000000)), ((mkRat (733089) 1000000), (mkRat (874017) 1000000)), ((mkRat (419781) 500000), 1), ((mkRat (68219) 125000), (mkRat (352621) 500000)), ((mkRat (327867) 500000), (mkRat (405499) 500000))]
theorem bittt_node_rmmpppppppStage1Cut15_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox14 bittt_node_rmmpppppppStage1CutData15 = some bittt_node_rmmpppppppStage1CutBox15 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData16 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 75).take 5
def bittt_node_rmmpppppppStage1CutBox16 : Box := [((mkRat (158781) 200000), (mkRat (235487) 250000)), ((mkRat (50489) 125000), (mkRat (226361) 250000)), ((mkRat (102337) 1000000), (mkRat (45911) 200000)), ((mkRat (148253) 500000), (mkRat (79291) 200000)), ((mkRat (98731) 1000000), (mkRat (163361) 1000000)), ((mkRat (483613) 1000000), (mkRat (646633) 1000000)), ((mkRat (53803) 125000), (mkRat (406311) 500000)), ((mkRat (284239) 1000000), (mkRat (62101) 125000)), ((mkRat (858077) 1000000), 1), ((mkRat (629137) 1000000), (mkRat (839463) 1000000)), ((mkRat (733089) 1000000), (mkRat (874017) 1000000)), ((mkRat (419781) 500000), 1), ((mkRat (68219) 125000), (mkRat (352621) 500000)), ((mkRat (658979) 1000000), (mkRat (405499) 500000))]
theorem bittt_node_rmmpppppppStage1Cut16_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox15 bittt_node_rmmpppppppStage1CutData16 = some bittt_node_rmmpppppppStage1CutBox16 := by
  decide +kernel

def bittt_node_rmmpppppppStage1CutData17 : List Cut := (bittt_node_rmmpppppppStage1.coordinate.updates.drop 80).take 2
def bittt_node_rmmpppppppStage1CutBox17 : Box := [((mkRat (158781) 200000), (mkRat (235487) 250000)), ((mkRat (50489) 125000), (mkRat (226361) 250000)), ((mkRat (102337) 1000000), (mkRat (45911) 200000)), ((mkRat (148253) 500000), (mkRat (198103) 500000)), ((mkRat (98731) 1000000), (mkRat (163361) 1000000)), ((mkRat (483613) 1000000), (mkRat (322027) 500000)), ((mkRat (53803) 125000), (mkRat (406311) 500000)), ((mkRat (284239) 1000000), (mkRat (62101) 125000)), ((mkRat (858077) 1000000), 1), ((mkRat (629137) 1000000), (mkRat (839463) 1000000)), ((mkRat (733089) 1000000), (mkRat (874017) 1000000)), ((mkRat (419781) 500000), 1), ((mkRat (68219) 125000), (mkRat (352621) 500000)), ((mkRat (658979) 1000000), (mkRat (405499) 500000))]
theorem bittt_node_rmmpppppppStage1Cut17_checked : fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1CutBox16 bittt_node_rmmpppppppStage1CutData17 = some bittt_node_rmmpppppppStage1CutBox17 := by
  decide +kernel

theorem bittt_node_rmmpppppppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1.coordinate.updates = some bittt_node_rmmpppppppStage1.coordinate.final := by
  let chunks := bittt_node_rmmpppppppStage1CutData1 ++ (bittt_node_rmmpppppppStage1CutData2 ++ (bittt_node_rmmpppppppStage1CutData3 ++ (bittt_node_rmmpppppppStage1CutData4 ++ (bittt_node_rmmpppppppStage1CutData5 ++ (bittt_node_rmmpppppppStage1CutData6 ++ (bittt_node_rmmpppppppStage1CutData7 ++ (bittt_node_rmmpppppppStage1CutData8 ++ (bittt_node_rmmpppppppStage1CutData9 ++ (bittt_node_rmmpppppppStage1CutData10 ++ (bittt_node_rmmpppppppStage1CutData11 ++ (bittt_node_rmmpppppppStage1CutData12 ++ (bittt_node_rmmpppppppStage1CutData13 ++ (bittt_node_rmmpppppppStage1CutData14 ++ (bittt_node_rmmpppppppStage1CutData15 ++ (bittt_node_rmmpppppppStage1CutData16 ++ (bittt_node_rmmpppppppStage1CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmpppppppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpppppppStage1CutBox17 = bittt_node_rmmpppppppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1Input updates = some bittt_node_rmmpppppppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppppppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut12_checked (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut13_checked (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut14_checked (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut15_checked (fastRefineBox_compose bittt_node_rmmpppppppStage1Cut16_checked (bittt_node_rmmpppppppStage1Cut17_checked))))))))))))))))))

theorem bittt_node_rmmpppppppStage1Coordinate_checked :
    bittt_node_rmmpppppppStage1.coordinate.check .bittt bittt_node_rmmpppppppStage1Input bittt_node_rmmpppppppStage1Facts6 bittt_node_rmmpppppppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpppppppStage1Factors_checked bittt_node_rmmpppppppStage1Cuts_checked

theorem bittt_node_rmmpppppppStage1_checked : bittt_node_rmmpppppppStage1.check .bittt bittt_node_rmmpppppppStage1Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpppppppStage1Signs_checked bittt_node_rmmpppppppStage1Area_checked (bittt_node_rmmpppppppStage1Records_eq ▸ bittt_node_rmmpppppppStage1Coordinate_checked)

def bittt_node_rmmpppppppEndInput : Box := [((mkRat (158781) 200000), (mkRat (235487) 250000)), ((mkRat (50489) 125000), (mkRat (226361) 250000)), ((mkRat (102337) 1000000), (mkRat (45911) 200000)), ((mkRat (148253) 500000), (mkRat (198103) 500000)), ((mkRat (98731) 1000000), (mkRat (163361) 1000000)), ((mkRat (483613) 1000000), (mkRat (322027) 500000)), ((mkRat (53803) 125000), (mkRat (406311) 500000)), ((mkRat (284239) 1000000), (mkRat (62101) 125000)), ((mkRat (858077) 1000000), 1), ((mkRat (629137) 1000000), (mkRat (839463) 1000000)), ((mkRat (733089) 1000000), (mkRat (874017) 1000000)), ((mkRat (419781) 500000), 1), ((mkRat (68219) 125000), (mkRat (352621) 500000)), ((mkRat (658979) 1000000), (mkRat (405499) 500000))]

def bittt_node_rmmpppppppEndFacts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmpppppppEndSignData1 : List SignStep := (bittt_node_rmmpppppppEnd.signs.drop 0).take 8
def bittt_node_rmmpppppppEndFacts1 : List SFact := bittt_node_rmmpppppppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppEndFacts0
theorem bittt_node_rmmpppppppEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts0 bittt_node_rmmpppppppEndSignData1 = some bittt_node_rmmpppppppEndFacts1 := by
  decide +kernel

def bittt_node_rmmpppppppEndSignData2 : List SignStep := (bittt_node_rmmpppppppEnd.signs.drop 8).take 8
def bittt_node_rmmpppppppEndFacts2 : List SFact := bittt_node_rmmpppppppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppEndFacts1
theorem bittt_node_rmmpppppppEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts1 bittt_node_rmmpppppppEndSignData2 = some bittt_node_rmmpppppppEndFacts2 := by
  decide +kernel

def bittt_node_rmmpppppppEndSignData3 : List SignStep := (bittt_node_rmmpppppppEnd.signs.drop 16).take 8
def bittt_node_rmmpppppppEndFacts3 : List SFact := bittt_node_rmmpppppppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppEndFacts2
theorem bittt_node_rmmpppppppEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts2 bittt_node_rmmpppppppEndSignData3 = some bittt_node_rmmpppppppEndFacts3 := by
  decide +kernel

def bittt_node_rmmpppppppEndSignData4 : List SignStep := (bittt_node_rmmpppppppEnd.signs.drop 24).take 8
def bittt_node_rmmpppppppEndFacts4 : List SFact := bittt_node_rmmpppppppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppEndFacts3
theorem bittt_node_rmmpppppppEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts3 bittt_node_rmmpppppppEndSignData4 = some bittt_node_rmmpppppppEndFacts4 := by
  decide +kernel

def bittt_node_rmmpppppppEndSignData5 : List SignStep := (bittt_node_rmmpppppppEnd.signs.drop 32).take 8
def bittt_node_rmmpppppppEndFacts5 : List SFact := bittt_node_rmmpppppppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppEndFacts4
theorem bittt_node_rmmpppppppEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts4 bittt_node_rmmpppppppEndSignData5 = some bittt_node_rmmpppppppEndFacts5 := by
  decide +kernel

def bittt_node_rmmpppppppEndSignData6 : List SignStep := (bittt_node_rmmpppppppEnd.signs.drop 40).take 3
def bittt_node_rmmpppppppEndFacts6 : List SFact := bittt_node_rmmpppppppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppppppEndFacts5
theorem bittt_node_rmmpppppppEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts5 bittt_node_rmmpppppppEndSignData6 = some bittt_node_rmmpppppppEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmpppppppEndSigns_checked :
    replaySigns .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts0 bittt_node_rmmpppppppEnd.signs = some bittt_node_rmmpppppppEndFacts6 := by
  let chunks := bittt_node_rmmpppppppEndSignData1 ++ (bittt_node_rmmpppppppEndSignData2 ++ (bittt_node_rmmpppppppEndSignData3 ++ (bittt_node_rmmpppppppEndSignData4 ++ (bittt_node_rmmpppppppEndSignData5 ++ (bittt_node_rmmpppppppEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmpppppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts0 steps = some bittt_node_rmmpppppppEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmpppppppEndSigns1_checked (replaySigns_compose bittt_node_rmmpppppppEndSigns2_checked (replaySigns_compose bittt_node_rmmpppppppEndSigns3_checked (replaySigns_compose bittt_node_rmmpppppppEndSigns4_checked (replaySigns_compose bittt_node_rmmpppppppEndSigns5_checked (bittt_node_rmmpppppppEndSigns6_checked))))))

theorem bittt_node_rmmpppppppEndSeeds0_checked :
    (listSlice bittt_node_rmmpppppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndSeeds1_checked :
    (listSlice bittt_node_rmmpppppppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndSeeds2_checked :
    (listSlice bittt_node_rmmpppppppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndSeeds3_checked :
    (listSlice bittt_node_rmmpppppppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndSeeds4_checked :
    (listSlice bittt_node_rmmpppppppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndSeeds5_checked :
    (listSlice bittt_node_rmmpppppppEnd.area.seeds (40,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndSeeds_checked : bittt_node_rmmpppppppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppppEndSeeds0_checked, bittt_node_rmmpppppppEndSeeds1_checked, bittt_node_rmmpppppppEndSeeds2_checked, bittt_node_rmmpppppppEndSeeds3_checked, bittt_node_rmmpppppppEndSeeds4_checked, bittt_node_rmmpppppppEndSeeds5_checked]

def bittt_node_rmmpppppppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (158781) 200000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (10831881039) 25000000000))⟩,
    ⟨34, true, ((mkRat (90904893167) 100000000000))⟩,
    ⟨35, true, ((mkRat (89222533129) 200000000000))⟩,
    ⟨37, true, ((mkRat (199791) 500000))⟩,
    ⟨38, true, ((mkRat (127785405513) 200000000000))⟩,
    ⟨39, true, ((mkRat (49708717269) 100000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (262738361311) 500000000000))⟩,
    ⟨49, true, ((mkRat (56107431603) 250000000000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (134640399429) 500000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (46650681161) 125000000000))⟩,
    ⟨15, false, ((mkRat (38469391807) 250000000000))⟩,
    ⟨17, false, ((mkRat (235487) 250000))⟩,
    ⟨18, false, ((mkRat (205819641279) 250000000000))⟩,
    ⟨34, false, ((mkRat (484828232739) 500000000000))⟩,
    ⟨47, false, ((mkRat (406728552339) 500000000000))⟩,
    ⟨48, false, ((mkRat (156270457407) 250000000000))⟩,
    ⟨137, false, ((mkRat (368563) 500000))⟩,
    ⟨157, false, ((mkRat (89643310693) 200000000000))⟩,
    ⟨347, false, ((mkRat (129640929561) 250000000000))⟩,
    ⟨348, false, ((mkRat (518410256793) 1000000000000))⟩,
    ⟨457, false, ((mkRat (436622586003) 1000000000000))⟩,
    ⟨79, false, ((mkRat (415673) 1000000))⟩,
    ⟨19, false, ((mkRat (637279) 1000000))⟩,
    ⟨48, true, ((mkRat (410429) 1000000))⟩,
    ⟨49, false, ((mkRat (219541) 500000))⟩,
    ⟨159, false, ((mkRat (262217) 1000000))⟩,
    ⟨379, false, ((mkRat (83141) 250000))⟩,
    ⟨389, false, ((mkRat (332411) 1000000))⟩,
    ⟨57, true, ((mkRat (75971) 250000))⟩,
    ⟨59, true, ((mkRat (32779) 200000))⟩,
    ⟨137, true, ((mkRat (339397) 1000000))⟩,
    ⟨139, true, ((mkRat (53547) 250000))⟩,
    ⟨147, true, ((mkRat (11969) 100000))⟩,
    ⟨79, true, ((mkRat (207049) 1000000))⟩,
    ⟨78, true, ((mkRat (169641) 1000000))⟩,
    ⟨178, true, ((mkRat (32123) 250000))⟩,
    ⟨78, true, ((mkRat (102387) 500000))⟩,
    ⟨79, true, ((mkRat (211797) 1000000))⟩,
    ⟨379, true, ((mkRat (87459) 500000))⟩,
    ⟨345, true, ((mkRat (7189) 20000))⟩,
    ⟨49, true, ((mkRat (282963) 1000000))⟩,
    ⟨137, true, ((mkRat (118759) 250000))⟩,
    ⟨389, true, ((mkRat (177791) 1000000))⟩,
    ⟨347, true, ((mkRat (323431) 1000000))⟩,
    ⟨79, true, ((mkRat (51567) 200000))⟩,
    ⟨159, true, ((mkRat (162793) 1000000))⟩,
    ⟨139, true, ((mkRat (128283) 500000))⟩,
    ⟨489, true, ((mkRat (27189) 250000))⟩,
    ⟨135, true, ((mkRat (77161) 500000))⟩,
    ⟨145, true, ((mkRat (26009) 250000))⟩,
    ⟨479, true, ((mkRat (21401) 200000))⟩,
    ⟨389, true, ((mkRat (24291) 125000))⟩,
    ⟨14, true, ((mkRat (72509) 250000))⟩,
    ⟨17, true, ((mkRat (78411) 100000))⟩,
    ⟨37, true, ((mkRat (209511) 500000))⟩,
    ⟨39, true, ((mkRat (281483) 500000))⟩,
    ⟨47, true, ((mkRat (647803) 1000000))⟩,
    ⟨48, true, ((mkRat (484719) 1000000))⟩,
    ⟨157, true, ((mkRat (348793) 1000000))⟩,
    ⟨347, true, ((mkRat (374923) 1000000))⟩,
    ⟨57, true, ((mkRat (356821) 1000000))⟩,
    ⟨58, true, ((mkRat (293727) 1000000))⟩,
    ⟨157, false, ((mkRat (44267) 100000))⟩,
    ⟨58, false, ((mkRat (416927) 1000000))⟩,
    ⟨145, true, ((mkRat (59607) 500000))⟩,
    ⟨489, true, ((mkRat (5267) 40000))⟩,
    ⟨379, true, ((mkRat (203621) 1000000))⟩,
    ⟨19, false, ((mkRat (578491) 1000000))⟩,
    ⟨49, false, ((mkRat (39119) 100000))⟩,
    ⟨159, true, ((mkRat (167631) 1000000))⟩,
    ⟨19, true, ((mkRat (245243) 500000))⟩,
    ⟨49, true, ((mkRat (79463) 250000))⟩,
    ⟨59, true, ((mkRat (218699) 1000000))⟩,
    ⟨389, false, ((mkRat (36717) 125000))⟩,
    ⟨14, true, ((mkRat (152607) 500000))⟩,
    ⟨17, true, ((mkRat (841321) 1000000))⟩,
    ⟨79, false, ((mkRat (179231) 500000))⟩,
    ⟨47, true, ((mkRat (170673) 250000))⟩,
    ⟨48, true, ((mkRat (542527) 1000000))⟩,
    ⟨137, true, ((mkRat (553187) 1000000))⟩,
    ⟨157, true, ((mkRat (353631) 1000000))⟩,
    ⟨348, true, ((mkRat (419003) 1000000))⟩,
    ⟨134, true, ((mkRat (169919) 500000))⟩,
    ⟨147, true, ((mkRat (146981) 1000000))⟩,
    ⟨479, false, ((mkRat (153311) 1000000))⟩,
    ⟨348, true, ((mkRat (86993) 200000))⟩,
    ⟨49, true, ((mkRat (164111) 500000))⟩,
    ⟨479, true, ((mkRat (21527) 200000))⟩,
    ⟨178, true, ((mkRat (72787) 500000))⟩,
    ⟨78, true, ((mkRat (28967) 125000))⟩,
    ⟨379, true, ((mkRat (43239) 200000))⟩,
    ⟨189, true, ((mkRat (155657) 1000000))⟩,
    ⟨149, true, ((mkRat (903) 8000))⟩,
    ⟨479, true, ((mkRat (5483) 50000))⟩,
    ⟨345, true, ((mkRat (116377) 250000))⟩,
    ⟨49, true, ((mkRat (33309) 100000))⟩,
    ⟨137, true, ((mkRat (9807) 15625))⟩,
    ⟨459, true, ((mkRat (84179) 500000))⟩,
    ⟨347, true, ((mkRat (432861) 1000000))⟩,
    ⟨79, true, ((mkRat (282303) 1000000))⟩,
    ⟨159, true, ((mkRat (51963) 250000))⟩,
    ⟨189, true, ((mkRat (165061) 1000000))⟩,
    ⟨145, true, ((mkRat (131763) 1000000))⟩,
    ⟨479, true, ((mkRat (127653) 1000000))⟩,
    ⟨14, true, ((mkRat (317763) 1000000))⟩,
    ⟨19, true, ((mkRat (519551) 1000000))⟩,
    ⟨17, true, ((mkRat (447427) 500000))⟩,
    ⟨19, false, ((mkRat (282609) 500000))⟩,
    ⟨37, true, ((mkRat (132113) 250000))⟩,
    ⟨39, true, ((mkRat (305429) 500000))⟩,
    ⟨47, true, ((mkRat (371523) 500000))⟩,
    ⟨157, true, ((mkRat (98463) 250000))⟩,
    ⟨347, true, ((mkRat (27303) 62500))⟩,
    ⟨379, false, ((mkRat (297911) 1000000))⟩,
    ⟨457, true, ((mkRat (389011) 1000000))⟩,
    ⟨57, true, ((mkRat (51019) 125000))⟩,
    ⟨157, false, ((mkRat (435869) 1000000))⟩,
    ⟨357, true, ((mkRat (103347) 200000))⟩,
    ⟨57, false, ((mkRat (56887) 125000))⟩,
    ⟨135, true, ((mkRat (222437) 1000000))⟩,
    ⟨145, true, ((mkRat (9211) 62500))⟩,
    ⟨59, false, ((mkRat (241049) 1000000))⟩,
    ⟨379, true, ((mkRat (244173) 1000000))⟩,
    ⟨19, true, ((mkRat (538469) 1000000))⟩,
    ⟨49, true, ((mkRat (89259) 250000))⟩,
    ⟨59, true, ((mkRat (59111) 250000))⟩,
    ⟨159, true, ((mkRat (26257) 125000))⟩,
    ⟨459, true, ((mkRat (92179) 500000))⟩,
    ⟨49, false, ((mkRat (46897) 125000))⟩,
    ⟨17, true, ((mkRat (228443) 250000))⟩,
    ⟨79, false, ((mkRat (310479) 1000000))⟩,
    ⟨189, false, ((mkRat (19181) 100000))⟩,
    ⟨19, true, ((mkRat (1079) 2000))⟩,
    ⟨159, false, ((mkRat (117887) 500000))⟩,
    ⟨47, true, ((mkRat (47937) 62500))⟩,
    ⟨157, true, ((mkRat (49507) 125000))⟩,
    ⟨14, true, ((mkRat (69179) 200000))⟩,
    ⟨149, true, ((mkRat (32573) 250000))⟩,
    ⟨49, true, ((mkRat (36133) 100000))⟩,
    ⟨479, false, ((mkRat (135551) 1000000))⟩,
    ⟨57, true, ((mkRat (54233) 125000))⟩,
    ⟨157, false, ((mkRat (417227) 1000000))⟩,
    ⟨79, true, ((mkRat (75097) 250000))⟩,
    ⟨479, true, ((mkRat (16087) 125000))⟩,
    ⟨79, true, ((mkRat (30667) 100000))⟩,
    ⟨379, true, ((mkRat (7139) 25000))⟩,
    ⟨389, true, ((mkRat (26851) 100000))⟩,
    ⟨489, true, ((mkRat (7339) 50000))⟩,
    ⟨479, true, ((mkRat (134339) 1000000))⟩,
    ⟨489, false, ((mkRat (149279) 1000000))⟩,
    ⟨379, true, ((mkRat (11983) 40000))⟩]
theorem bittt_node_rmmpppppppEndRecords_eq : bittt_node_rmmpppppppEndRecords = bittt_node_rmmpppppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpppppppEndArea0_checked :
    bittt_node_rmmpppppppEnd.area.checkSlice .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 bittt_node_rmmpppppppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndArea1_checked :
    bittt_node_rmmpppppppEnd.area.checkSlice .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 bittt_node_rmmpppppppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndArea2_checked :
    bittt_node_rmmpppppppEnd.area.checkSlice .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 bittt_node_rmmpppppppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndArea3_checked :
    bittt_node_rmmpppppppEnd.area.checkSlice .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 bittt_node_rmmpppppppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndArea4_checked :
    bittt_node_rmmpppppppEnd.area.checkSlice .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 bittt_node_rmmpppppppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndArea5_checked :
    bittt_node_rmmpppppppEnd.area.checkSlice .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 bittt_node_rmmpppppppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndArea6_checked :
    bittt_node_rmmpppppppEnd.area.checkSlice .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 bittt_node_rmmpppppppEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndArea7_checked :
    bittt_node_rmmpppppppEnd.area.checkSlice .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 bittt_node_rmmpppppppEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndArea8_checked :
    bittt_node_rmmpppppppEnd.area.checkSlice .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 bittt_node_rmmpppppppEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndArea9_checked :
    bittt_node_rmmpppppppEnd.area.checkSlice .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 bittt_node_rmmpppppppEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndArea10_checked :
    bittt_node_rmmpppppppEnd.area.checkSlice .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 bittt_node_rmmpppppppEndRecords (120,10) = true := by
  decide +kernel

theorem bittt_node_rmmpppppppEndArea_checked :
    bittt_node_rmmpppppppEnd.area.check .bittt bittt_node_rmmpppppppEndInput bittt_node_rmmpppppppEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpppppppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 10)] bittt_node_rmmpppppppEndRecords_eq (by decide +kernel) bittt_node_rmmpppppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppppppEndArea0_checked, bittt_node_rmmpppppppEndArea1_checked, bittt_node_rmmpppppppEndArea2_checked, bittt_node_rmmpppppppEndArea3_checked, bittt_node_rmmpppppppEndArea4_checked, bittt_node_rmmpppppppEndArea5_checked, bittt_node_rmmpppppppEndArea6_checked, bittt_node_rmmpppppppEndArea7_checked, bittt_node_rmmpppppppEndArea8_checked, bittt_node_rmmpppppppEndArea9_checked, bittt_node_rmmpppppppEndArea10_checked]

theorem bittt_node_rmmpppppppEnd_checked : bittt_node_rmmpppppppEnd.check .bittt bittt_node_rmmpppppppEndInput (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmpppppppEndSigns_checked bittt_node_rmmpppppppEndArea_checked
  rw [← bittt_node_rmmpppppppEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppppp : Branch :=
  .refine bittt_node_rmmpppppppStage0 (.refine bittt_node_rmmpppppppStage1 (.area bittt_node_rmmpppppppEnd))

theorem bittt_node_rmmppppppp_checked : bittt_node_rmmppppppp.check .bittt [((mkRat (701731) 1000000), 1), ((mkRat (74921) 200000), (mkRat (463671) 500000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93) 1000), (mkRat (181331) 1000000)), ((mkRat (23391) 50000), (mkRat (344993) 500000)), ((mkRat (374527) 1000000), (mkRat (207231) 250000)), ((mkRat (54411) 200000), (mkRat (296181) 500000)), ((mkRat (799733) 1000000), 1), ((mkRat (135923) 250000), (mkRat (421973) 500000)), ((mkRat (117819) 200000), (mkRat (437473) 500000)), ((mkRat (378951) 500000), 1), ((mkRat (264549) 500000), (mkRat (820213) 1000000)), ((mkRat (151709) 250000), (mkRat (408441) 500000))] (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  change bittt_node_rmmpppppppStage0.check .bittt bittt_node_rmmpppppppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) && (bittt_node_rmmpppppppStage1.check .bittt bittt_node_rmmpppppppStage1Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) && (bittt_node_rmmpppppppEnd.check .bittt bittt_node_rmmpppppppEndInput (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rmmpppppppStage0_checked, bittt_node_rmmpppppppStage1_checked, bittt_node_rmmpppppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
