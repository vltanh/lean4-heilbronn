module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppppmStage0 : Stage :=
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
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (168626719) 250000000)),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true),
    .support ⟨(6, 7, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (701731) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (225323601383) 250000000000))),
    (.floor (0, 3, 5) true, ((mkRat (422802584609) 1000000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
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
    (.cap (0, 3, 8) true .box, ((mkRat (94092673159) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (212077483) 250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (331745671) 500000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (134349873841) 250000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (74329517837) 125000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (134046157) 250000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (134046431753) 250000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (168626719) 250000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (192521314183) 250000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (117143767) 250000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [37, 24, 8], ⟨areaIndex (0, 3, 9), false, ((mkRat (754927) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [46, 27, 29], ⟨areaIndex (4, 5, 9), false, ((mkRat (17661) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [12, 4, 14, 3, 36], ⟨areaIndex (2, 3, 4), true, ((mkRat (143721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [13, 5, 17, 4, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (103543) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 8⟩), [15, 17, 13, 19, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (6087) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [15, 1, 11, 4, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (60913) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [15, 1, 11, 4, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (300821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [14, 6, 25, 4, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (81753) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [14, 6, 25, 4, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (466517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [18, 6, 25, 5, 41], ⟨areaIndex (0, 5, 7), true, ((mkRat (242011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 9⟩), [27, 56, 55, 29, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (8789) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 7⟩), [16, 29, 20, 27, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (12243) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 10, 49, 2, 4, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (114127) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [26, 5, 7, 54, 55, 17, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (35537) 125000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [7, 20, 30, 5, 57, 17, 44], ⟨areaIndex (0, 6, 9), true, ((mkRat (14519) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 26, 52, 7, 1, 21, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (251423) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 5), [54, 7, 6, 21, 5, 26, 35], ⟨areaIndex (5, 6, 7), true, ((mkRat (80771) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 29, 6, 58, 5, 27, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (113117) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [16, 4, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (239367) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [21, 50, 7], ⟨areaIndex (0, 3, 7), true, ((mkRat (196543) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [22, 50, 61], ⟨areaIndex (0, 3, 9), true, ((mkRat (208119) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [27, 65, 64], ⟨areaIndex (0, 4, 7), true, ((mkRat (558601) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 58, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (30843) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [17, 21, 63], ⟨areaIndex (3, 5, 7), true, ((mkRat (173771) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 5, 1, 4, 8) false)) ⟨areaIndex (3, 5, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 5), (mkRat (1023) 1000)⟩, [19, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (330253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [32, 59, 5, 2, 53, 11, 15], ⟨areaIndex (4, 5, 8), true, ((mkRat (26803) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [33, 10, 6, 2, 7, 62, 26], ⟨areaIndex (5, 6, 7), true, ((mkRat (43391) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [35, 13, 60, 50, 66, 69], ⟨areaIndex (3, 6, 7), true, ((mkRat (103319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 24, 8, 67, 1, 52, 11], ⟨areaIndex (1, 4, 9), true, ((mkRat (63137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 5, false⟩, [37, 24, 8, 67, 6, 71, 72], ⟨areaIndex (4, 5, 9), true, ((mkRat (134593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [38, 27, 64, 65, 66, 69], ⟨areaIndex (3, 7, 9), true, ((mkRat (31337) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [42, 27, 77, 16, 4, 68], ⟨areaIndex (0, 4, 9), true, ((mkRat (50643) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 3, false⟩, [46, 29, 27, 76, 4, 5, 66], ⟨areaIndex (0, 3, 9), true, ((mkRat (9997) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 4, false⟩, [46, 29, 27, 76, 6, 38], ⟨areaIndex (0, 4, 9), false, ((mkRat (493117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [46, 29, 27, 76, 69, 70], ⟨areaIndex (3, 7, 9), true, ((mkRat (130193) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [27, 78, 64], ⟨areaIndex (0, 4, 7), true, ((mkRat (572449) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [16, 81, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (316193) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [17, 74, 73], ⟨areaIndex (3, 5, 7), true, ((mkRat (369883) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [27, 76, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (320593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [12, 4, 83, 3, 36], ⟨areaIndex (2, 3, 4), true, ((mkRat (593) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [83, 17, 13, 84, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (107301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [16, 1, 75, 4, 80], ⟨areaIndex (1, 3, 4), true, ((mkRat (56683) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [83, 6, 85, 4, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (375281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [16, 64, 27, 79, 80], ⟨areaIndex (3, 7, 9), true, ((mkRat (17117) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 10, 86, 2, 4, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (114581) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [26, 5, 7, 89, 82, 17, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (305557) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 26, 88, 7, 1, 87, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (259333) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [16, 4, 80], ⟨areaIndex (0, 3, 9), true, ((mkRat (501177) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [87, 50, 7], ⟨areaIndex (0, 3, 7), true, ((mkRat (407387) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 90, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (40367) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [17, 87, 73], ⟨areaIndex (3, 5, 7), true, ((mkRat (74773) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [32, 91, 5, 2, 53, 11, 15], ⟨areaIndex (4, 5, 8), true, ((mkRat (13411) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [33, 10, 6, 2, 7, 93, 26], ⟨areaIndex (5, 6, 7), true, ((mkRat (87707) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [35, 13, 92, 50, 95, 96], ⟨areaIndex (3, 6, 7), true, ((mkRat (107777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [36, 100, 7, 50, 6, 89, 85], ⟨areaIndex (4, 5, 6), true, ((mkRat (189083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 24, 8, 94, 1, 88, 11], ⟨areaIndex (1, 4, 9), true, ((mkRat (32551) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 5, false⟩, [37, 24, 8, 94, 6, 89, 98], ⟨areaIndex (4, 5, 9), true, ((mkRat (142797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [41, 101, 17, 13, 96, 97], ⟨areaIndex (3, 6, 7), true, ((mkRat (54489) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 3, false⟩, [46, 29, 27, 103, 4, 5, 95], ⟨areaIndex (0, 3, 9), true, ((mkRat (254237) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [46, 29, 27, 103, 96, 97], ⟨areaIndex (3, 7, 9), true, ((mkRat (17287) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [16, 106, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (40537) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [17, 104, 99], ⟨areaIndex (3, 5, 7), true, ((mkRat (23587) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [27, 103, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (328797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [12, 4, 107, 3, 36], ⟨areaIndex (2, 3, 4), true, ((mkRat (149237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [107, 17, 13, 108, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (54871) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [16, 1, 102, 4, 80], ⟨areaIndex (1, 3, 4), true, ((mkRat (145299) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [16, 1, 102, 4, 40], ⟨areaIndex (0, 4, 9), true, ((mkRat (66663) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [107, 6, 109, 4, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (76977) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [107, 29, 108, 27, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (69633) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 10, 110, 2, 4, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (2867) 25000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 26, 112, 7, 1, 111, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (3259) 12500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 29, 6, 115, 5, 27, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (228867) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 28, 112, 8, 1, 24, 35], ⟨areaIndex (1, 8, 9), true, ((mkRat (30409) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [111, 50, 7], ⟨areaIndex (0, 3, 7), true, ((mkRat (102457) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [27, 113, 118], ⟨areaIndex (0, 4, 7), true, ((mkRat (588519) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 115, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (162633) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [17, 111, 99], ⟨areaIndex (3, 5, 7), true, ((mkRat (94539) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [32, 116, 5, 2, 53, 11, 15], ⟨areaIndex (4, 5, 8), true, ((mkRat (13413) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [33, 10, 6, 2, 7, 117, 26], ⟨areaIndex (5, 6, 7), true, ((mkRat (87869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 8, 9, true⟩, [33, 10, 6, 2, 8, 119, 28], ⟨areaIndex (5, 8, 9), true, ((mkRat (49849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [36, 111, 7, 50, 6, 114, 109], ⟨areaIndex (4, 5, 6), true, ((mkRat (48119) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 24, 8, 105, 1, 112, 11], ⟨areaIndex (1, 4, 9), true, ((mkRat (65457) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 5, false⟩, [37, 24, 8, 105, 6, 114, 124], ⟨areaIndex (4, 5, 9), true, ((mkRat (36019) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [41, 127, 17, 13, 122, 123], ⟨areaIndex (3, 6, 7), true, ((mkRat (110013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 3, false⟩, [46, 29, 27, 129, 4, 5, 120], ⟨areaIndex (0, 3, 9), true, ((mkRat (254973) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [46, 29, 27, 129, 122, 123], ⟨areaIndex (3, 7, 9), true, ((mkRat (139611) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [16, 132, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (325611) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [17, 130, 125], ⟨areaIndex (3, 5, 7), true, ((mkRat (378751) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [27, 129, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (82519) 250000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [31, 29, 126], ⟨areaIndex (5, 7, 8), true, ((mkRat (142849) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [12, 4, 133, 3, 36], ⟨areaIndex (2, 3, 4), true, ((mkRat (149397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [133, 17, 13, 134, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (1377) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [16, 1, 128, 4, 80], ⟨areaIndex (1, 3, 4), true, ((mkRat (36487) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [133, 6, 135, 4, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (96597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [19, 6, 124, 5, 41], ⟨areaIndex (0, 5, 8), true, ((mkRat (20391) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [133, 29, 134, 27, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (139797) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 10, 137, 2, 4, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (14337) 125000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [26, 5, 7, 140, 121, 17, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (38663) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 26, 139, 7, 1, 138, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (52193) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [138, 50, 7], ⟨areaIndex (0, 3, 7), true, ((mkRat (205123) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 142, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (325797) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [17, 138, 125], ⟨areaIndex (3, 5, 7), true, ((mkRat (189449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [32, 143, 5, 2, 53, 11, 15], ⟨areaIndex (4, 5, 8), true, ((mkRat (67067) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [33, 10, 6, 2, 7, 145, 26], ⟨areaIndex (5, 6, 7), true, ((mkRat (43949) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [36, 138, 7, 50, 6, 140, 135], ⟨areaIndex (4, 5, 6), true, ((mkRat (96503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [36, 138, 7, 50, 141, 19, 136], ⟨areaIndex (5, 6, 8), true, ((mkRat (285763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 24, 8, 131, 1, 139, 11], ⟨areaIndex (1, 4, 9), true, ((mkRat (65521) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 5, false⟩, [37, 24, 8, 131, 6, 140, 149], ⟨areaIndex (4, 5, 9), true, ((mkRat (144291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [41, 151, 17, 13, 147, 148], ⟨areaIndex (3, 6, 7), true, ((mkRat (110213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 5, true⟩, [45, 152, 51, 17, 5, 141], ⟨areaIndex (0, 5, 6), true, ((mkRat (90759) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 3, false⟩, [46, 29, 27, 154, 4, 5, 146], ⟨areaIndex (0, 3, 9), true, ((mkRat (255099) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [46, 29, 27, 154, 144, 156, 7], ⟨areaIndex (0, 6, 9), true, ((mkRat (153499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [46, 29, 27, 154, 147, 148], ⟨areaIndex (3, 7, 9), true, ((mkRat (139863) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [16, 159, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (325863) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [17, 155, 150], ⟨areaIndex (3, 5, 7), true, ((mkRat (379009) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [27, 154, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (330291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [160, 17, 13, 161, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (689) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [16, 1, 153, 4, 80], ⟨areaIndex (1, 3, 4), true, ((mkRat (29213) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [160, 6, 162, 4, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (96661) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [160, 29, 161, 27, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (69949) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 26, 164, 7, 1, 163, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (26101) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 29, 6, 166, 5, 27, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (114483) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [163, 50, 7], ⟨areaIndex (0, 3, 7), true, ((mkRat (205163) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [168, 8, 31], ⟨areaIndex (0, 7, 8), true, ((mkRat (207483) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 166, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (162949) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [17, 163, 150], ⟨areaIndex (3, 5, 7), true, ((mkRat (94759) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [33, 10, 6, 2, 7, 167, 26], ⟨areaIndex (5, 6, 7), true, ((mkRat (87903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [36, 163, 7, 50, 6, 165, 162], ⟨areaIndex (4, 5, 6), true, ((mkRat (24137) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 24, 8, 157, 1, 164, 11], ⟨areaIndex (1, 4, 9), true, ((mkRat (26213) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 5, false⟩, [37, 24, 8, 157, 6, 165, 149], ⟨areaIndex (4, 5, 9), true, ((mkRat (144327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [47, 22, 158, 50, 170, 23, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (132663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [41, 174, 17, 13, 171, 172], ⟨areaIndex (3, 6, 7), true, ((mkRat (441) 4000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 3, false⟩, [46, 29, 27, 176, 4, 5, 169], ⟨areaIndex (0, 3, 9), true, ((mkRat (255123) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [46, 29, 27, 176, 171, 172], ⟨areaIndex (3, 7, 9), true, ((mkRat (139911) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [16, 180, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (325911) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [17, 178, 173], ⟨areaIndex (3, 5, 7), true, ((mkRat (23691) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [27, 176, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (330327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [12, 4, 181, 3, 36], ⟨areaIndex (2, 3, 4), true, ((mkRat (149433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [181, 17, 13, 182, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (22051) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [16, 1, 175, 4, 80], ⟨areaIndex (1, 3, 4), true, ((mkRat (73043) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [181, 6, 183, 4, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (6042) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [181, 29, 182, 27, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (139917) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 10, 184, 2, 4, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (1147) 10000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [7, 19, 177, 5, 170, 17, 44], ⟨areaIndex (0, 6, 8), true, ((mkRat (11803) 50000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 26, 186, 7, 1, 185, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (130509) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 29, 6, 188, 5, 27, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (228969) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 28, 186, 8, 1, 24, 35], ⟨areaIndex (1, 8, 9), true, ((mkRat (121787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [185, 50, 7], ⟨areaIndex (0, 3, 7), true, ((mkRat (410341) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 188, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (325917) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [17, 185, 173], ⟨areaIndex (3, 5, 7), true, ((mkRat (379061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [32, 189, 5, 2, 53, 11, 15], ⟨areaIndex (4, 5, 8), true, ((mkRat (26827) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [33, 10, 6, 2, 7, 191, 26], ⟨areaIndex (5, 6, 7), true, ((mkRat (2747) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 8, 9, true⟩, [33, 10, 6, 2, 8, 193, 28], ⟨areaIndex (5, 8, 9), true, ((mkRat (99733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 5, false⟩, [36, 185, 7, 50, 6, 187, 183], ⟨areaIndex (4, 5, 6), true, ((mkRat (193111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 24, 8, 179, 1, 186, 11], ⟨areaIndex (1, 4, 9), true, ((mkRat (131069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 5, false⟩, [37, 24, 8, 179, 6, 187, 197], ⟨areaIndex (4, 5, 9), true, ((mkRat (72167) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [41, 200, 17, 13, 195, 196], ⟨areaIndex (3, 6, 7), true, ((mkRat (110257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 3, false⟩, [46, 29, 27, 202, 4, 5, 194], ⟨areaIndex (0, 3, 9), true, ((mkRat (102051) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [46, 29, 27, 202, 195, 196], ⟨areaIndex (3, 7, 9), true, ((mkRat (139919) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [16, 205, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (325919) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [17, 203, 198], ⟨areaIndex (3, 5, 7), true, ((mkRat (75813) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [27, 202, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (165167) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [31, 29, 199], ⟨areaIndex (5, 7, 8), true, ((mkRat (285733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [16, 1, 201, 4, 40], ⟨areaIndex (0, 4, 9), true, ((mkRat (268103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [206, 6, 208, 4, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (48337) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 5, 9⟩), [206, 29, 207, 27, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (139921) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [27, 210, 192], ⟨areaIndex (0, 4, 7), true, ((mkRat (73759) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [16, 212, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (325921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 5, false⟩, [37, 24, 8, 204, 6, 211, 197], ⟨areaIndex (4, 5, 9), true, ((mkRat (28867) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [27, 215, 29], ⟨areaIndex (4, 5, 7), true, ((mkRat (66067) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [214, 6, 216, 4, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (386697) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [26, 5, 7, 217, 213, 17, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (309561) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 214 (3, 4, 7) false, [((mkRat (-1325921) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 209 (5, 7, 8) true, [((mkRat (-285733) 1000000), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 212 (3, 7, 9) true, [((mkRat (-139921) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 16 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 17 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 218 (0, 4, 6) false, [((mkRat (-309561) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 19 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 51 (3, 6, 8) false, [((mkRat (-6087) 40000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 216 (4, 5, 7) true, [((mkRat (-66067) 200000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 26 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 190 (0, 6, 8) true, [((mkRat (-11803) 50000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 29 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.relation (.quad (5, 6, 7, 8) [9] false), [((mkRat (-449) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 9]), (-1, [7, 8]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 12 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 23 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 11 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 27 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 6 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (3, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 31 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 198 (5, 6, 7) true, [((mkRat (-2747) 15625), []), (1, [4, 7]), (-1, [4, 9]), (-1, [5, 6]), (1, [5, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 7 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 22 (3, 6, 9) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 12]), (-1, [6, 13]), (-1, [7]), (1, [7, 12]), (1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 9, true, ((mkRat (276159) 500000))⟩,
    ⟨1, 11, true, ((mkRat (207267) 250000))⟩,
    ⟨2, 12, false, ((mkRat (811851) 1000000))⟩,
    ⟨3, 12, true, ((mkRat (132277) 250000))⟩,
    ⟨4, 7, true, ((mkRat (136069) 500000))⟩,
    ⟨5, 6, true, ((mkRat (385487) 1000000))⟩,
    ⟨6, 2, false, ((mkRat (197581) 1000000))⟩,
    ⟨6, 4, false, ((mkRat (88783) 500000))⟩,
    ⟨6, 10, true, ((mkRat (333967) 500000))⟩,
    ⟨6, 11, true, ((mkRat (916113) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (403489) 500000))⟩,
    ⟨8, 5, false, ((mkRat (678001) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (58999) 100000))⟩,
    ⟨10, 6, true, ((mkRat (41783) 100000))⟩,
    ⟨11, 13, true, ((mkRat (76373) 125000))⟩,
    ⟨12, 7, false, ((mkRat (35519) 62500))⟩,
    ⟨13, 1, true, ((mkRat (470693) 1000000))⟩,
    ⟨14, 1, false, ((mkRat (917337) 1000000))⟩,
    ⟨15, 8, true, ((mkRat (811301) 1000000))⟩,
    ⟨16, 0, false, ((mkRat (883219) 1000000))⟩,
    ⟨17, 4, true, ((mkRat (6581) 62500))⟩,
    ⟨1, 9, false, ((mkRat (161249) 200000))⟩,
    ⟨2, 12, false, ((mkRat (801803) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (803801) 1000000))⟩,
    ⟨4, 7, true, ((mkRat (56703) 200000))⟩,
    ⟨19, 3, true, ((mkRat (292471) 1000000))⟩,
    ⟨19, 4, false, ((mkRat (88283) 500000))⟩,
    ⟨19, 5, true, ((mkRat (498747) 1000000))⟩,
    ⟨6, 2, false, ((mkRat (22467) 125000))⟩,
    ⟨6, 4, false, ((mkRat (173267) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (721471) 1000000))⟩,
    ⟨6, 11, true, ((mkRat (14557) 15625))⟩,
    ⟨7, 6, false, ((mkRat (201349) 250000))⟩,
    ⟨8, 5, false, ((mkRat (668863) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (440607) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (157017) 250000))⟩,
    ⟨20, 1, false, ((mkRat (883219) 1000000))⟩,
    ⟨21, 5, false, ((mkRat (16193) 25000))⟩,
    ⟨22, 8, true, ((mkRat (204611) 250000))⟩,
    ⟨23, 8, true, ((mkRat (33481) 40000))⟩,
    ⟨12, 7, false, ((mkRat (68059) 125000))⟩,
    ⟨13, 1, true, ((mkRat (20697) 40000))⟩,
    ⟨13, 2, true, ((mkRat (6581) 62500))⟩,
    ⟨24, 3, true, ((mkRat (315889) 1000000))⟩,
    ⟨15, 8, true, ((mkRat (876281) 1000000))⟩,
    ⟨15, 10, false, ((mkRat (867323) 1000000))⟩,
    ⟨0, 9, true, ((mkRat (581711) 1000000))⟩,
    ⟨16, 0, false, ((mkRat (174101) 200000))⟩,
    ⟨17, 4, true, ((mkRat (53417) 500000))⟩,
    ⟨1, 9, false, ((mkRat (762267) 1000000))⟩,
    ⟨2, 12, false, ((mkRat (393511) 500000))⟩,
    ⟨25, 12, false, ((mkRat (766033) 1000000))⟩,
    ⟨3, 12, true, ((mkRat (142463) 250000))⟩,
    ⟨18, 13, false, ((mkRat (19441) 25000))⟩,
    ⟨4, 7, true, ((mkRat (59029) 200000))⟩,
    ⟨26, 7, false, ((mkRat (540473) 1000000))⟩,
    ⟨19, 4, false, ((mkRat (82263) 500000))⟩,
    ⟨19, 5, true, ((mkRat (100523) 200000))⟩,
    ⟨27, 6, true, ((mkRat (230647) 500000))⟩,
    ⟨6, 2, false, ((mkRat (34841) 200000))⟩,
    ⟨6, 10, true, ((mkRat (183857) 250000))⟩,
    ⟨6, 11, true, ((mkRat (941327) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (801763) 1000000))⟩,
    ⟨28, 6, false, ((mkRat (798991) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (323871) 500000))⟩,
    ⟨20, 1, false, ((mkRat (174101) 200000))⟩,
    ⟨29, 3, false, ((mkRat (394209) 1000000))⟩,
    ⟨21, 5, false, ((mkRat (633993) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (260531) 500000))⟩],
    [((mkRat (701731) 1000000), (mkRat (174101) 200000)), ((mkRat (20697) 40000), (mkRat (174101) 200000)), ((mkRat (6581) 62500), (mkRat (34841) 200000)), ((mkRat (315889) 1000000), (mkRat (394209) 1000000)), ((mkRat (53417) 500000), (mkRat (82263) 500000)), ((mkRat (100523) 200000), (mkRat (633993) 1000000)), ((mkRat (230647) 500000), (mkRat (798991) 1000000)), ((mkRat (59029) 200000), (mkRat (260531) 500000)), ((mkRat (876281) 1000000), 1), ((mkRat (581711) 1000000), (mkRat (762267) 1000000)), ((mkRat (183857) 250000), (mkRat (867323) 1000000)), ((mkRat (941327) 1000000), 1), ((mkRat (142463) 250000), (mkRat (766033) 1000000)), ((mkRat (323871) 500000), (mkRat (19441) 25000))]⟩⟩

def bittt_node_rmmppppppmStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-47395374817) 100000000000)),
    .box (0, 3, 6) true ((mkRat (-31191354569) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-102859044247) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-127943335021) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-6582482831) 25000000000)),
    .box (0, 5, 7) false ((mkRat (-315019234373) 1000000000000)),
    .box (0, 5, 8) false ((mkRat (-10255557211) 50000000000)),
    .box (0, 5, 9) false ((mkRat (-7923708217) 50000000000)),
    .box (0, 6, 8) true ((mkRat (1106284993) 62500000000)),
    .box (0, 7, 9) true ((mkRat (16317669309) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-60428541989) 200000000000)),
    .box (1, 3, 5) false ((mkRat (3039106481) 100000000000)),
    .box (1, 3, 9) true ((mkRat (-435062369) 2500000000)),
    .box (1, 5, 6) true ((mkRat (556981801) 15625000000)),
    .box (1, 5, 7) true ((mkRat (-19805555929) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-589167351) 7812500000)),
    .box (1, 5, 9) true ((mkRat (-14859020281) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-62421912169) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-60848309639) 250000000000)),
    .box (1, 6, 9) true ((mkRat (-21145160303) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-14139327637) 200000000000)),
    .box (2, 4, 5) true ((mkRat (-1758801459) 7812500000)),
    .box (2, 4, 9) false ((mkRat (-491495227) 62500000000)),
    .box (2, 5, 6) false ((mkRat (1595960549) 31250000000)),
    .box (2, 5, 7) false ((mkRat (-385651638629) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-220882467409) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-254938100663) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-2683776801) 62500000000)),
    .box (3, 4, 5) true ((mkRat (-187692111681) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-129815863773) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-98925481457) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-58049713127) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (34902192677) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-231044955143) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-115358879381) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-30783370769) 500000000000)),
    .box (4, 6, 9) true ((mkRat (29232795311) 500000000000)),
    .box (5, 7, 9) true ((mkRat (73978965723) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (15465364813) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (4186803467) 200000000000)),
    .support ⟨(6, 7, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (701731) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (186265364231) 200000000000))),
    (.floor (0, 3, 5) true, ((mkRat (47395374817) 100000000000))),
    (.floor (0, 3, 7) true, ((mkRat (203753) 500000))),
    (.floor (0, 3, 8) true, ((mkRat (158046999357) 200000000000))),
    (.floor (0, 3, 9) true, ((mkRat (102859044247) 200000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (575788488197) 1000000000000))),
    (.floor (0, 4, 8) false, ((mkRat (341219) 1000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (3494485107) 10000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (2806985369) 15625000000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.floor (4, 5, 9) true, ((mkRat (115358879381) 1000000000000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (174101) 200000))),
    (.cap (0, 1, 4) false .box, ((mkRat (68632181109) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (174101) 200000))),
    (.cap (0, 2, 4) true .box, ((mkRat (174101) 200000))),
    (.cap (0, 3, 4) true .box, ((mkRat (60421134491) 62500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (14415037083) 15625000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (816243893921) 1000000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (143048360673) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (656971) 1000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (111685383707) 200000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (449441087781) 1000000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (293392080093) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (746404099901) 1000000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (43454032853) 250000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (42771195663) 100000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (197264049943) 500000000000)))], #[⟨.relation (.fan (4, 5, 7) 9), [33, 30, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (150679) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [51, 33, 35], ⟨areaIndex (4, 5, 9), false, ((mkRat (15107) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [7, 9, 5, 11, 41], ⟨areaIndex (0, 5, 8), true, ((mkRat (121653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [21, 5, 25, 4, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (117017) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [22, 56, 21, 6, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (13343) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [22, 9, 53, 4, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (75127) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 10, 33, 4, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (311857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 7⟩), [24, 35, 27, 33, 54], ⟨areaIndex (3, 7, 9), true, ((mkRat (143129) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 7 9), [53, 13, 35, 11, 33, 55, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (8999) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 16, 19, 2, 4, 14, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (1029) 8000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [31, 5, 12, 58, 10, 25, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (23509) 62500))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [35, 23, 33, 26, 54, 50, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (14167) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 31, 15, 12, 1, 57, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (133471) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 35, 9, 60, 5, 33, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (25787) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [26, 42, 5], ⟨areaIndex (0, 5, 8), true, ((mkRat (245391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [57, 56, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (216889) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [33, 59, 66], ⟨areaIndex (0, 4, 7), true, ((mkRat (662727) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [66, 13, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (44387) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 60, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (329129) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 64, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (37417) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 8)), [29, 26, 52], ⟨areaIndex (3, 5, 7), true, ((mkRat (392471) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [33, 61, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (5156) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 62, 5, 2, 11, 17, 72], ⟨areaIndex (4, 5, 8), true, ((mkRat (3793) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [38, 16, 9, 2, 12, 65, 31], ⟨areaIndex (5, 6, 7), true, ((mkRat (190547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [41, 21, 63, 56, 68, 71], ⟨areaIndex (3, 6, 7), true, ((mkRat (60703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [42, 64, 13, 8, 1, 15, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (141701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [43, 33, 66, 59, 68, 71], ⟨areaIndex (3, 7, 9), true, ((mkRat (76701) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 4, 5, false⟩, [44, 36, 13, 66, 9, 74, 75], ⟨areaIndex (4, 5, 9), true, ((mkRat (7899) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [47, 33, 79, 24, 4, 69], ⟨areaIndex (0, 4, 9), true, ((mkRat (329847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 3, false⟩, [51, 35, 33, 80, 4, 5, 68], ⟨areaIndex (0, 3, 9), true, ((mkRat (275349) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 4, false⟩, [51, 35, 33, 80, 9, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (441061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 7, false⟩, [51, 35, 33, 80, 71, 73], ⟨areaIndex (3, 7, 9), true, ((mkRat (156901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 8, false⟩, [51, 35, 33, 80, 72, 26, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (58879) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 6, 7, false⟩, [51, 35, 33, 80, 31, 76], ⟨areaIndex (6, 7, 9), true, ((mkRat (6381) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [77, 56, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (11211) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [33, 81, 66], ⟨areaIndex (0, 4, 7), true, ((mkRat (680717) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [24, 84, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (342901) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 85, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (151879) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [33, 80, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (17199) 50000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [33, 32, 86], ⟨areaIndex (4, 6, 7), true, ((mkRat (9003) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [87, 9, 5, 88, 41], ⟨areaIndex (0, 5, 7), true, ((mkRat (94217) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [89, 56, 21, 87, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (126151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [24, 1, 78, 4, 83], ⟨areaIndex (1, 3, 4), true, ((mkRat (179019) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [89, 9, 91, 4, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (215773) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 88, 33, 4, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (33357) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [33, 76, 92, 35, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (52037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 66, 33, 82, 83], ⟨areaIndex (3, 7, 9), true, ((mkRat (17049) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [89, 2, 88, 62, 87, 16, 41], ⟨areaIndex (1, 5, 7), true, ((mkRat (20837) 125000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [92, 5, 12, 96, 88, 25, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (204491) 500000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [35, 90, 33, 26, 54, 50, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (371) 3125))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 92, 95, 12, 1, 94, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (279971) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 35, 9, 99, 5, 33, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (262427) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [89, 4, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (457983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [24, 4, 83], ⟨areaIndex (0, 3, 9), true, ((mkRat (116653) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [50, 42, 70], ⟨areaIndex (0, 3, 7), false, ((mkRat (652509) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [33, 97, 104], ⟨areaIndex (0, 4, 7), true, ((mkRat (688997) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [104, 13, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (448427) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 99, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (35649) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 102, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (3809) 12500))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 32, 98], ⟨areaIndex (4, 6, 7), true, ((mkRat (145037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 62, 5, 2, 11, 17, 111], ⟨areaIndex (4, 5, 8), true, ((mkRat (30459) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [38, 16, 9, 2, 12, 103, 112], ⟨areaIndex (5, 6, 7), true, ((mkRat (197079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 3, 7, true⟩, [39, 100, 93, 2, 107, 45], ⟨areaIndex (3, 5, 7), false, ((mkRat (58593) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [41, 21, 101, 56, 105, 110], ⟨areaIndex (3, 6, 7), true, ((mkRat (130359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [42, 102, 13, 106, 1, 95, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (35913) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 5, false⟩, [42, 102, 13, 106, 9, 96, 113], ⟨areaIndex (4, 5, 9), true, ((mkRat (32923) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [47, 33, 99, 24, 4, 108], ⟨areaIndex (0, 4, 9), true, ((mkRat (335283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 8, false⟩, [51, 35, 33, 118, 111, 26, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (118929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 6, 7, false⟩, [51, 35, 33, 118, 112, 114], ⟨areaIndex (6, 7, 9), true, ((mkRat (26481) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [33, 119, 104], ⟨areaIndex (0, 4, 7), true, ((mkRat (69071) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 120, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (304929) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [33, 118, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (70123) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [33, 32, 121], ⟨areaIndex (4, 6, 7), true, ((mkRat (72981) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [105, 9, 5, 122, 41], ⟨areaIndex (0, 5, 7), true, ((mkRat (76537) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 4, 110, 3, 107], ⟨areaIndex (2, 3, 4), true, ((mkRat (45887) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [24, 1, 117, 4, 83], ⟨areaIndex (1, 3, 4), true, ((mkRat (181079) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [110, 9, 124, 4, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (88133) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 122, 33, 4, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (335637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [33, 114, 125, 35, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (53163) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 104, 33, 106, 83], ⟨areaIndex (3, 7, 9), true, ((mkRat (89159) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 16, 127, 2, 4, 14, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (64521) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [110, 2, 122, 133, 105, 16, 41], ⟨areaIndex (1, 5, 7), true, ((mkRat (170549) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [125, 5, 12, 129, 122, 25, 115], ⟨areaIndex (0, 4, 6), true, ((mkRat (103927) 250000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [35, 123, 33, 26, 54, 50, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (59487) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 125, 128, 12, 1, 116, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (284361) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 35, 9, 132, 5, 33, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (263731) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 34, 128, 13, 1, 136, 41], ⟨areaIndex (1, 8, 9), true, ((mkRat (136681) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [110, 4, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (117893) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [50, 42, 109], ⟨areaIndex (0, 3, 7), false, ((mkRat (40497) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [33, 130, 138], ⟨areaIndex (0, 4, 7), true, ((mkRat (43273) 62500))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [138, 13, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (449731) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 132, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (182159) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 136, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (152487) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 32, 131], ⟨areaIndex (4, 6, 7), true, ((mkRat (146163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 133, 5, 2, 11, 17, 145], ⟨areaIndex (4, 5, 8), true, ((mkRat (152441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [38, 16, 9, 2, 12, 137, 146], ⟨areaIndex (5, 6, 7), true, ((mkRat (1243) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 8, 9, true⟩, [38, 16, 9, 2, 13, 139, 34], ⟨areaIndex (5, 8, 9), true, ((mkRat (104837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 3, 7, true⟩, [39, 134, 126, 2, 141, 45], ⟨areaIndex (3, 5, 7), false, ((mkRat (585017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [41, 21, 135, 56, 140, 144], ⟨areaIndex (3, 6, 7), true, ((mkRat (133561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [42, 136, 13, 106, 1, 128, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (144119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 5, false⟩, [42, 136, 13, 106, 9, 129, 147], ⟨areaIndex (4, 5, 9), true, ((mkRat (82813) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [47, 33, 132, 24, 4, 142], ⟨areaIndex (0, 4, 9), true, ((mkRat (16799) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 5, false⟩, [51, 35, 33, 153, 46, 150], ⟨areaIndex (3, 5, 9), false, ((mkRat (7063) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 8, false⟩, [51, 35, 33, 153, 145, 26, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (14873) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 6, 7, false⟩, [51, 35, 33, 153, 146, 148], ⟨areaIndex (6, 7, 9), true, ((mkRat (21361) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [33, 154, 138], ⟨areaIndex (0, 4, 7), true, ((mkRat (692711) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 156, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (38123) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [33, 153, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (175813) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [33, 32, 157], ⟨areaIndex (4, 6, 7), true, ((mkRat (58561) 200000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [36, 35, 149], ⟨areaIndex (5, 7, 8), true, ((mkRat (290837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [140, 9, 5, 158, 41], ⟨areaIndex (0, 5, 7), true, ((mkRat (192487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 4, 144, 3, 141], ⟨areaIndex (2, 3, 4), true, ((mkRat (92981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [156, 25, 26, 28, 155], ⟨areaIndex (3, 6, 8), true, ((mkRat (167261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [24, 1, 152, 4, 83], ⟨areaIndex (1, 3, 4), true, ((mkRat (45393) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [144, 9, 160, 4, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (442711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 158, 33, 4, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (336051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [33, 148, 161, 35, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (10691) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 138, 33, 106, 83], ⟨areaIndex (3, 7, 9), true, ((mkRat (178593) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 16, 164, 2, 4, 14, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (1293) 10000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [144, 2, 158, 171, 140, 16, 41], ⟨areaIndex (1, 5, 7), true, ((mkRat (173061) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [161, 5, 12, 167, 158, 25, 150], ⟨areaIndex (0, 4, 6), true, ((mkRat (208857) 500000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [35, 159, 33, 26, 54, 50, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (59493) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 161, 166, 12, 1, 151, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (286019) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 35, 9, 170, 5, 33, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (263777) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [144, 4, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (2397) 5000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [50, 42, 143], ⟨areaIndex (0, 3, 7), false, ((mkRat (80831) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [33, 168, 176], ⟨areaIndex (0, 4, 7), true, ((mkRat (173207) 250000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [176, 13, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (449777) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 170, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (364593) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 174, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (152493) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 32, 169], ⟨areaIndex (4, 6, 7), true, ((mkRat (29291) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 171, 5, 2, 11, 17, 182], ⟨areaIndex (4, 5, 8), true, ((mkRat (38129) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [38, 16, 9, 2, 12, 175, 183], ⟨areaIndex (5, 6, 7), true, ((mkRat (199487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 3, 7, true⟩, [39, 172, 163, 2, 178, 45], ⟨areaIndex (3, 5, 7), false, ((mkRat (146183) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [41, 21, 173, 56, 177, 181], ⟨areaIndex (3, 6, 7), true, ((mkRat (134381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [178, 187, 12, 56, 67, 26, 162], ⟨areaIndex (5, 6, 8), true, ((mkRat (326357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [42, 174, 13, 106, 1, 166, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (144221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 5, false⟩, [42, 174, 13, 106, 9, 167, 184], ⟨areaIndex (4, 5, 9), true, ((mkRat (4147) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [47, 33, 170, 24, 41, 178], ⟨areaIndex (0, 3, 9), false, ((mkRat (700463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [47, 33, 170, 24, 4, 179], ⟨areaIndex (0, 4, 9), true, ((mkRat (84019) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 5, true⟩, [49, 188, 165, 25, 5, 67], ⟨areaIndex (0, 5, 6), true, ((mkRat (118903) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [51, 35, 33, 190, 173, 193, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (19509) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 8, false⟩, [51, 35, 33, 190, 182, 26, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (118987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 6, 7, false⟩, [51, 35, 33, 190, 183, 185], ⟨areaIndex (6, 7, 9), true, ((mkRat (13383) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [33, 192, 176], ⟨areaIndex (0, 4, 7), true, ((mkRat (692853) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 195, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (304987) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [33, 190, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (8797) 25000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [33, 32, 196], ⟨areaIndex (4, 6, 7), true, ((mkRat (36633) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [177, 9, 5, 197, 41], ⟨areaIndex (0, 5, 7), true, ((mkRat (96449) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 4, 181, 3, 178], ⟨areaIndex (2, 3, 4), true, ((mkRat (186377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [24, 1, 189, 4, 83], ⟨areaIndex (1, 3, 4), true, ((mkRat (363359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [181, 9, 199, 4, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (55379) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [24, 197, 33, 4, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (336081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [33, 185, 200, 35, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (53549) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [24, 176, 33, 106, 83], ⟨areaIndex (3, 7, 9), true, ((mkRat (178603) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 16, 202, 2, 4, 14, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (2021) 15625))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [181, 2, 197, 208, 177, 16, 41], ⟨areaIndex (1, 5, 7), true, ((mkRat (173891) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [200, 5, 12, 204, 197, 25, 186], ⟨areaIndex (0, 4, 6), true, ((mkRat (418201) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 200, 203, 12, 1, 187, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (57293) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 5), [4, 35, 9, 207, 5, 33, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (131889) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [181, 4, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (19187) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [50, 42, 180], ⟨areaIndex (0, 3, 7), false, ((mkRat (323301) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [33, 205, 212], ⟨areaIndex (0, 4, 7), true, ((mkRat (692859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [212, 13, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (224889) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 207, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (364603) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 32, 206], ⟨areaIndex (4, 6, 7), true, ((mkRat (146549) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 208, 5, 2, 11, 17, 198], ⟨areaIndex (4, 5, 8), true, ((mkRat (152529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [38, 16, 9, 2, 12, 211, 218], ⟨areaIndex (5, 6, 7), true, ((mkRat (199659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 3, 7, true⟩, [39, 209, 201, 2, 214, 45], ⟨areaIndex (3, 5, 7), false, ((mkRat (584713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [41, 21, 210, 56, 213, 217], ⟨areaIndex (3, 6, 7), true, ((mkRat (134409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [42, 195, 13, 106, 1, 203, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (144243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 5, false⟩, [42, 195, 13, 106, 9, 204, 219], ⟨areaIndex (4, 5, 9), true, ((mkRat (1037) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [191, 28, 194, 56, 216, 29, 36], ⟨areaIndex (6, 7, 8), true, ((mkRat (140369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [47, 33, 207, 24, 4, 215], ⟨areaIndex (0, 4, 9), true, ((mkRat (168041) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 5, false⟩, [51, 35, 33, 224, 46, 221], ⟨areaIndex (3, 5, 9), false, ((mkRat (22593) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 6, 7, false⟩, [51, 35, 33, 224, 218, 220], ⟨areaIndex (6, 7, 9), true, ((mkRat (107143) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [33, 226, 212], ⟨areaIndex (0, 4, 7), true, ((mkRat (34643) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [33, 224, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (4399) 12500))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [33, 32, 228], ⟨areaIndex (4, 6, 7), true, ((mkRat (293143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [213, 9, 5, 229, 41], ⟨areaIndex (0, 5, 7), true, ((mkRat (192913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 4, 217, 3, 214], ⟨areaIndex (2, 3, 4), true, ((mkRat (23299) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [195, 25, 26, 28, 227], ⟨areaIndex (3, 6, 8), true, ((mkRat (6693) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [24, 1, 223, 4, 83], ⟨areaIndex (1, 3, 4), true, ((mkRat (181703) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [217, 9, 230, 4, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (443079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [33, 220, 231, 35, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (6697) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 16, 233, 2, 4, 14, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (64673) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [217, 2, 229, 238, 213, 16, 41], ⟨areaIndex (1, 5, 7), true, ((mkRat (173921) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [231, 5, 12, 236, 229, 25, 221], ⟨areaIndex (0, 4, 6), true, ((mkRat (26143) 62500))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [12, 26, 225, 5, 216, 25, 221], ⟨areaIndex (0, 6, 8), true, ((mkRat (2957) 10000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 231, 235, 12, 1, 222, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (57307) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 34, 235, 13, 1, 195, 41], ⟨areaIndex (1, 8, 9), true, ((mkRat (27361) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [217, 4, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (95937) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [50, 42, 216], ⟨areaIndex (0, 3, 7), false, ((mkRat (646601) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 32, 237], ⟨areaIndex (4, 6, 7), true, ((mkRat (9161) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [38, 16, 9, 2, 12, 242, 246], ⟨areaIndex (5, 6, 7), true, ((mkRat (199693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 8, 9, true⟩, [38, 16, 9, 2, 13, 243, 34], ⟨areaIndex (5, 8, 9), true, ((mkRat (104871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 3, 7, true⟩, [39, 239, 232, 2, 245, 45], ⟨areaIndex (3, 5, 7), false, ((mkRat (73089) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [41, 21, 240, 56, 244, 217], ⟨areaIndex (3, 6, 7), true, ((mkRat (13441) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [42, 195, 13, 106, 1, 235, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (144247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 5, false⟩, [42, 195, 13, 106, 9, 236, 219], ⟨areaIndex (4, 5, 9), true, ((mkRat (6637) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 6, 7, false⟩, [51, 35, 33, 252, 246, 247], ⟨areaIndex (6, 7, 9), true, ((mkRat (53581) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [33, 252, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (14077) 40000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [33, 32, 253], ⟨areaIndex (4, 6, 7), true, ((mkRat (146581) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [36, 35, 248], ⟨areaIndex (5, 7, 8), true, ((mkRat (290871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [24, 1, 251, 4, 83], ⟨areaIndex (1, 3, 4), true, ((mkRat (181707) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [217, 9, 254, 4, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (110771) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 5, 6, 9⟩), [33, 247, 255, 35, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (26791) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 255, 257, 12, 1, 250, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (286549) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [33, 32, 259], ⟨areaIndex (4, 6, 7), true, ((mkRat (73291) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [38, 16, 9, 2, 12, 260, 261], ⟨areaIndex (5, 6, 7), true, ((mkRat (1997) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [245, 250, 12, 56, 67, 26, 256], ⟨areaIndex (5, 6, 8), true, ((mkRat (2611) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [42, 195, 13, 106, 1, 257, 17], ⟨areaIndex (1, 4, 9), true, ((mkRat (18031) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 5, false⟩, [42, 195, 13, 106, 9, 258, 219], ⟨areaIndex (4, 5, 9), true, ((mkRat (82963) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 5, true⟩, [49, 263, 234, 25, 5, 67], ⟨areaIndex (0, 5, 6), true, ((mkRat (237817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 6, 7, false⟩, [51, 35, 33, 265, 261, 262], ⟨areaIndex (6, 7, 9), true, ((mkRat (53583) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [18, 2, 266], ⟨areaIndex (0, 1, 6), true, ((mkRat (423817) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [33, 265, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (175963) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [33, 32, 267], ⟨areaIndex (4, 6, 7), true, ((mkRat (146583) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [24, 1, 264, 4, 83], ⟨areaIndex (1, 3, 4), true, ((mkRat (45427) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [217, 9, 269, 4, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (88617) 200000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 270, 271, 12, 1, 250, 41], ⟨areaIndex (1, 6, 7), true, ((mkRat (286553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [38, 16, 9, 2, 12, 273, 270], ⟨areaIndex (5, 6, 7), true, ((mkRat (199701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 6, 7, false⟩, [51, 35, 33, 265, 270, 274], ⟨areaIndex (6, 7, 9), true, ((mkRat (107167) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [33, 32, 275], ⟨areaIndex (4, 6, 7), true, ((mkRat (293167) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [276, 5, 12, 272, 229, 25, 249], ⟨areaIndex (0, 4, 6), true, ((mkRat (418309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [38, 16, 9, 2, 12, 273, 276], ⟨areaIndex (5, 6, 7), true, ((mkRat (99851) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 216 (0, 7, 8) true, [((mkRat (-224889) 500000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 29 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 217 (3, 4, 7) false, [((mkRat (-1364603) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 17 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 256 (5, 7, 8) true, [((mkRat (-290871) 1000000), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 21 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 250 (3, 6, 7) false, [((mkRat (-13441) 100000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 268 (0, 1, 6) false, [((mkRat (-423817) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 207 (3, 7, 9) true, [((mkRat (-178603) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 24 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 33 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 25 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 278 (5, 6, 7) true, [((mkRat (-99851) 500000), []), (1, [4, 7]), (-1, [4, 9]), (-1, [5, 6]), (1, [5, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 9 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 12 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 277 (0, 4, 6) false, [((mkRat (-418309) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 241 (0, 6, 8) true, [((mkRat (-2957) 10000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 26 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 234 (3, 6, 8) false, [((mkRat (-6693) 40000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 28 (3, 6, 9) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 12]), (-1, [6, 13]), (-1, [7]), (1, [7, 12]), (1, [13])]⟩,
    ⟨.endpoint 269 (4, 5, 7) true, [((mkRat (-175963) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 276 (4, 6, 7) true, [((mkRat (-293167) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 35 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 14 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 36 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩],
    [⟨0, 1, true, ((mkRat (533853) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (53417) 500000))⟩,
    ⟨1, 8, true, ((mkRat (54849) 62500))⟩,
    ⟨1, 9, false, ((mkRat (374083) 500000))⟩,
    ⟨2, 0, true, ((mkRat (353873) 500000))⟩,
    ⟨2, 3, true, ((mkRat (320503) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (908113) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (85499) 100000))⟩,
    ⟨4, 8, true, ((mkRat (184061) 200000))⟩,
    ⟨4, 9, true, ((mkRat (643411) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (172237) 200000))⟩,
    ⟨6, 4, true, ((mkRat (10799) 100000))⟩,
    ⟨7, 9, false, ((mkRat (186537) 250000))⟩,
    ⟨8, 6, false, ((mkRat (399331) 500000))⟩,
    ⟨9, 6, false, ((mkRat (2468) 3125))⟩,
    ⟨10, 6, true, ((mkRat (123033) 250000))⟩,
    ⟨11, 12, false, ((mkRat (360317) 500000))⟩,
    ⟨12, 12, true, ((mkRat (9278) 15625))⟩,
    ⟨13, 13, false, ((mkRat (762849) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (487) 1600))⟩,
    ⟨15, 7, false, ((mkRat (123959) 250000))⟩,
    ⟨16, 4, false, ((mkRat (78463) 500000))⟩,
    ⟨16, 5, true, ((mkRat (15933) 31250))⟩,
    ⟨17, 6, true, ((mkRat (250029) 500000))⟩,
    ⟨18, 6, true, ((mkRat (257931) 500000))⟩,
    ⟨19, 6, true, ((mkRat (103909) 200000))⟩,
    ⟨20, 2, false, ((mkRat (166099) 1000000))⟩,
    ⟨20, 10, true, ((mkRat (372571) 500000))⟩,
    ⟨20, 11, true, ((mkRat (950369) 1000000))⟩,
    ⟨21, 6, false, ((mkRat (78059) 100000))⟩,
    ⟨22, 6, false, ((mkRat (779423) 1000000))⟩,
    ⟨23, 5, false, ((mkRat (593603) 1000000))⟩,
    ⟨24, 7, false, ((mkRat (247097) 500000))⟩,
    ⟨25, 13, true, ((mkRat (13737) 20000))⟩,
    ⟨26, 1, false, ((mkRat (172237) 200000))⟩,
    ⟨27, 3, false, ((mkRat (196583) 500000))⟩,
    ⟨0, 1, true, ((mkRat (559907) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (10799) 100000))⟩,
    ⟨1, 8, true, ((mkRat (92921) 100000))⟩,
    ⟨1, 9, false, ((mkRat (738413) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (709623) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (80993) 250000))⟩,
    ⟨3, 10, false, ((mkRat (852481) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (232741) 250000))⟩,
    ⟨4, 9, true, ((mkRat (647321) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (854457) 1000000))⟩,
    ⟨6, 4, true, ((mkRat (108841) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (358347) 500000))⟩,
    ⟨12, 12, true, ((mkRat (15199) 25000))⟩,
    ⟨13, 13, false, ((mkRat (150831) 200000))⟩,
    ⟨14, 7, true, ((mkRat (311817) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (239239) 500000))⟩,
    ⟨16, 3, true, ((mkRat (170013) 500000))⟩,
    ⟨16, 4, false, ((mkRat (28077) 200000))⟩,
    ⟨16, 5, true, ((mkRat (513373) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (262167) 500000))⟩,
    ⟨19, 6, true, ((mkRat (528047) 1000000))⟩,
    ⟨20, 2, false, ((mkRat (163287) 1000000))⟩,
    ⟨20, 10, true, ((mkRat (751043) 1000000))⟩,
    ⟨20, 11, true, ((mkRat (14904) 15625))⟩,
    ⟨21, 6, false, ((mkRat (77871) 100000))⟩,
    ⟨22, 6, false, ((mkRat (771389) 1000000))⟩,
    ⟨23, 5, false, ((mkRat (5903) 10000))⟩,
    ⟨25, 13, true, ((mkRat (43297) 62500))⟩,
    ⟨26, 1, false, ((mkRat (854457) 1000000))⟩,
    ⟨27, 3, false, ((mkRat (19619) 50000))⟩,
    ⟨0, 1, true, ((mkRat (569549) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (108841) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (935943) 1000000))⟩,
    ⟨1, 9, false, ((mkRat (732611) 1000000))⟩,
    ⟨1, 10, false, ((mkRat (849999) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (142209) 200000))⟩,
    ⟨4, 8, true, ((mkRat (473591) 500000))⟩,
    ⟨4, 9, true, ((mkRat (661291) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (169681) 200000))⟩,
    ⟨6, 4, true, ((mkRat (109617) 1000000))⟩,
    ⟨28, 0, true, ((mkRat (89223) 125000))⟩,
    ⟨11, 12, false, ((mkRat (89209) 125000))⟩,
    ⟨29, 12, false, ((mkRat (88937) 125000))⟩,
    ⟨12, 12, true, ((mkRat (156613) 250000))⟩,
    ⟨13, 13, false, ((mkRat (743939) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (79289) 250000))⟩,
    ⟨15, 7, false, ((mkRat (94357) 200000))⟩,
    ⟨16, 3, true, ((mkRat (85811) 250000))⟩,
    ⟨16, 4, false, ((mkRat (69311) 500000))⟩,
    ⟨16, 5, true, ((mkRat (516379) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (536989) 1000000))⟩,
    ⟨20, 2, false, ((mkRat (40157) 250000))⟩,
    ⟨20, 10, true, ((mkRat (755917) 1000000))⟩,
    ⟨20, 11, true, ((mkRat (956937) 1000000))⟩,
    ⟨22, 6, false, ((mkRat (190787) 250000))⟩,
    ⟨23, 5, false, ((mkRat (292317) 500000))⟩,
    ⟨25, 9, false, ((mkRat (72847) 100000))⟩,
    ⟨25, 13, true, ((mkRat (44059) 62500))⟩,
    ⟨26, 1, false, ((mkRat (169681) 200000))⟩,
    ⟨27, 3, false, ((mkRat (391799) 1000000))⟩],
    [((mkRat (89223) 125000), (mkRat (169681) 200000)), ((mkRat (569549) 1000000), (mkRat (169681) 200000)), ((mkRat (108841) 1000000), (mkRat (40157) 250000)), ((mkRat (85811) 250000), (mkRat (391799) 1000000)), ((mkRat (109617) 1000000), (mkRat (69311) 500000)), ((mkRat (516379) 1000000), (mkRat (292317) 500000)), ((mkRat (536989) 1000000), (mkRat (190787) 250000)), ((mkRat (79289) 250000), (mkRat (94357) 200000)), ((mkRat (473591) 500000), 1), ((mkRat (661291) 1000000), (mkRat (72847) 100000)), ((mkRat (755917) 1000000), (mkRat (849999) 1000000)), ((mkRat (956937) 1000000), 1), ((mkRat (156613) 250000), (mkRat (88937) 125000)), ((mkRat (44059) 62500), (mkRat (743939) 1000000))]⟩⟩

def bittt_node_rmmppppppmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-61764053173) 125000000000)),
    .box (0, 3, 6) true ((mkRat (-12160816441) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-18458056891) 31250000000)),
    .box (0, 4, 6) false ((mkRat (-70428821757) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-334977443739) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (-194061462819) 500000000000)),
    .box (0, 5, 8) false ((mkRat (-251717664543) 1000000000000)),
    .box (0, 5, 9) false ((mkRat (-881441381) 4000000000)),
    .box (0, 6, 8) true ((mkRat (-56423932239) 500000000000)),
    .box (0, 6, 9) true ((mkRat (-5359254157) 125000000000)),
    .box (0, 7, 9) true ((mkRat (-9337923543) 62500000000)),
    .box (1, 2, 9) true ((mkRat (-81954395871) 200000000000)),
    .box (1, 3, 5) false ((mkRat (-22645795727) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-71849569301) 250000000000)),
    .box (1, 5, 6) true ((mkRat (-7185381367) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-57525935327) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-124280382951) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-1992021433) 25000000000)),
    .box (1, 6, 7) true ((mkRat (-94578584427) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-783754111) 2500000000)),
    .box (1, 6, 9) true ((mkRat (-31613094253) 250000000000))],
   .unsigned (1, 7, 9) ((mkRat (8437944941) 125000000000)) ((mkRat (3416373969) 50000000000))⟩

def bittt_node_rmmppppppmStage0Input : Box := [((mkRat (701731) 1000000), 1), ((mkRat (74921) 200000), (mkRat (463671) 500000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93) 1000), (mkRat (181331) 1000000)), ((mkRat (23391) 50000), (mkRat (344993) 500000)), ((mkRat (374527) 1000000), (mkRat (207231) 250000)), ((mkRat (54411) 200000), (mkRat (296181) 500000)), ((mkRat (799733) 1000000), 1), ((mkRat (135923) 250000), (mkRat (421973) 500000)), ((mkRat (117819) 200000), (mkRat (437473) 500000)), ((mkRat (378951) 500000), 1), ((mkRat (264549) 500000), (mkRat (820213) 1000000)), ((mkRat (151709) 250000), (mkRat (408441) 500000))]

def bittt_node_rmmppppppmStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmppppppmStage0SignData1 : List SignStep := (bittt_node_rmmppppppmStage0.signs.drop 0).take 8
def bittt_node_rmmppppppmStage0Facts1 : List SFact := bittt_node_rmmppppppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppmStage0Facts0
theorem bittt_node_rmmppppppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts0 bittt_node_rmmppppppmStage0SignData1 = some bittt_node_rmmppppppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppppmStage0SignData2 : List SignStep := (bittt_node_rmmppppppmStage0.signs.drop 8).take 8
def bittt_node_rmmppppppmStage0Facts2 : List SFact := bittt_node_rmmppppppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppmStage0Facts1
theorem bittt_node_rmmppppppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts1 bittt_node_rmmppppppmStage0SignData2 = some bittt_node_rmmppppppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppppmStage0SignData3 : List SignStep := (bittt_node_rmmppppppmStage0.signs.drop 16).take 8
def bittt_node_rmmppppppmStage0Facts3 : List SFact := bittt_node_rmmppppppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppmStage0Facts2
theorem bittt_node_rmmppppppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts2 bittt_node_rmmppppppmStage0SignData3 = some bittt_node_rmmppppppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppppmStage0SignData4 : List SignStep := (bittt_node_rmmppppppmStage0.signs.drop 24).take 8
def bittt_node_rmmppppppmStage0Facts4 : List SFact := bittt_node_rmmppppppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppmStage0Facts3
theorem bittt_node_rmmppppppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts3 bittt_node_rmmppppppmStage0SignData4 = some bittt_node_rmmppppppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppppmStage0SignData5 : List SignStep := (bittt_node_rmmppppppmStage0.signs.drop 32).take 8
def bittt_node_rmmppppppmStage0Facts5 : List SFact := bittt_node_rmmppppppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppmStage0Facts4
theorem bittt_node_rmmppppppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts4 bittt_node_rmmppppppmStage0SignData5 = some bittt_node_rmmppppppmStage0Facts5 := by
  decide +kernel

def bittt_node_rmmppppppmStage0SignData6 : List SignStep := (bittt_node_rmmppppppmStage0.signs.drop 40).take 1
def bittt_node_rmmppppppmStage0Facts6 : List SFact := bittt_node_rmmppppppmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppmStage0Facts5
theorem bittt_node_rmmppppppmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts5 bittt_node_rmmppppppmStage0SignData6 = some bittt_node_rmmppppppmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts0 bittt_node_rmmppppppmStage0.signs = some bittt_node_rmmppppppmStage0Facts6 := by
  let chunks := bittt_node_rmmppppppmStage0SignData1 ++ (bittt_node_rmmppppppmStage0SignData2 ++ (bittt_node_rmmppppppmStage0SignData3 ++ (bittt_node_rmmppppppmStage0SignData4 ++ (bittt_node_rmmppppppmStage0SignData5 ++ (bittt_node_rmmppppppmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmmppppppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts0 steps = some bittt_node_rmmppppppmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmmppppppmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppppmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppppmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppppmStage0Signs4_checked (replaySigns_compose bittt_node_rmmppppppmStage0Signs5_checked (bittt_node_rmmppppppmStage0Signs6_checked))))))

theorem bittt_node_rmmppppppmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppppmStage0.area.seeds (40,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Seeds_checked : bittt_node_rmmppppppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppppmStage0Seeds0_checked, bittt_node_rmmppppppmStage0Seeds1_checked, bittt_node_rmmppppppmStage0Seeds2_checked, bittt_node_rmmppppppmStage0Seeds3_checked, bittt_node_rmmppppppmStage0Seeds4_checked, bittt_node_rmmppppppmStage0Seeds5_checked]

def bittt_node_rmmppppppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (701731) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (225323601383) 250000000000))⟩,
    ⟨35, true, ((mkRat (422802584609) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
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
    ⟨38, false, ((mkRat (94092673159) 100000000000))⟩,
    ⟨47, false, ((mkRat (212077483) 250000000))⟩,
    ⟨48, false, ((mkRat (331745671) 500000000))⟩,
    ⟨134, false, ((mkRat (134349873841) 250000000000))⟩,
    ⟨345, false, ((mkRat (74329517837) 125000000000))⟩,
    ⟨347, false, ((mkRat (134046157) 250000000))⟩,
    ⟨348, false, ((mkRat (134046431753) 250000000000))⟩,
    ⟨357, false, ((mkRat (168626719) 250000000))⟩,
    ⟨358, false, ((mkRat (192521314183) 250000000000))⟩,
    ⟨457, false, ((mkRat (117143767) 250000000))⟩,
    ⟨39, false, ((mkRat (754927) 1000000))⟩,
    ⟨459, false, ((mkRat (17661) 62500))⟩,
    ⟨234, true, ((mkRat (143721) 1000000))⟩,
    ⟨36, true, ((mkRat (103543) 500000))⟩,
    ⟨368, true, ((mkRat (6087) 40000))⟩,
    ⟨134, true, ((mkRat (60913) 250000))⟩,
    ⟨48, true, ((mkRat (300821) 1000000))⟩,
    ⟨345, true, ((mkRat (81753) 250000))⟩,
    ⟨47, true, ((mkRat (466517) 1000000))⟩,
    ⟨57, true, ((mkRat (242011) 1000000))⟩,
    ⟨79, true, ((mkRat (8789) 62500))⟩,
    ⟨379, true, ((mkRat (12243) 100000))⟩,
    ⟨135, true, ((mkRat (114127) 1000000))⟩,
    ⟨46, true, ((mkRat (35537) 125000))⟩,
    ⟨69, true, ((mkRat (14519) 125000))⟩,
    ⟨167, true, ((mkRat (251423) 1000000))⟩,
    ⟨567, true, ((mkRat (80771) 500000))⟩,
    ⟨79, true, ((mkRat (113117) 500000))⟩,
    ⟨49, true, ((mkRat (239367) 1000000))⟩,
    ⟨37, true, ((mkRat (196543) 500000))⟩,
    ⟨39, true, ((mkRat (208119) 500000))⟩,
    ⟨47, true, ((mkRat (558601) 1000000))⟩,
    ⟨347, true, ((mkRat (30843) 100000))⟩,
    ⟨357, true, ((mkRat (173771) 500000))⟩,
    ⟨345, true, ((mkRat (330253) 1000000))⟩,
    ⟨458, true, ((mkRat (26803) 200000))⟩,
    ⟨567, true, ((mkRat (43391) 250000))⟩,
    ⟨367, true, ((mkRat (103319) 1000000))⟩,
    ⟨149, true, ((mkRat (63137) 500000))⟩,
    ⟨459, true, ((mkRat (134593) 1000000))⟩,
    ⟨379, true, ((mkRat (31337) 250000))⟩,
    ⟨49, true, ((mkRat (50643) 200000))⟩,
    ⟨39, true, ((mkRat (9997) 20000))⟩,
    ⟨49, false, ((mkRat (493117) 1000000))⟩,
    ⟨379, true, ((mkRat (130193) 1000000))⟩,
    ⟨47, true, ((mkRat (572449) 1000000))⟩,
    ⟨347, true, ((mkRat (316193) 1000000))⟩,
    ⟨357, true, ((mkRat (369883) 1000000))⟩,
    ⟨457, true, ((mkRat (320593) 1000000))⟩,
    ⟨234, true, ((mkRat (593) 4000))⟩,
    ⟨367, true, ((mkRat (107301) 1000000))⟩,
    ⟨134, true, ((mkRat (56683) 200000))⟩,
    ⟨345, true, ((mkRat (375281) 1000000))⟩,
    ⟨379, true, ((mkRat (17117) 125000))⟩,
    ⟨135, true, ((mkRat (114581) 1000000))⟩,
    ⟨46, true, ((mkRat (305557) 1000000))⟩,
    ⟨167, true, ((mkRat (259333) 1000000))⟩,
    ⟨39, true, ((mkRat (501177) 1000000))⟩,
    ⟨37, true, ((mkRat (407387) 1000000))⟩,
    ⟨347, true, ((mkRat (40367) 125000))⟩,
    ⟨357, true, ((mkRat (74773) 200000))⟩,
    ⟨458, true, ((mkRat (13411) 100000))⟩,
    ⟨567, true, ((mkRat (87707) 500000))⟩,
    ⟨367, true, ((mkRat (107777) 1000000))⟩,
    ⟨456, true, ((mkRat (189083) 1000000))⟩,
    ⟨149, true, ((mkRat (32551) 250000))⟩,
    ⟨459, true, ((mkRat (142797) 1000000))⟩,
    ⟨367, true, ((mkRat (54489) 500000))⟩,
    ⟨39, true, ((mkRat (254237) 500000))⟩,
    ⟨379, true, ((mkRat (17287) 125000))⟩,
    ⟨347, true, ((mkRat (40537) 125000))⟩,
    ⟨357, true, ((mkRat (23587) 62500))⟩,
    ⟨457, true, ((mkRat (328797) 1000000))⟩,
    ⟨234, true, ((mkRat (149237) 1000000))⟩,
    ⟨367, true, ((mkRat (54871) 500000))⟩,
    ⟨134, true, ((mkRat (145299) 500000))⟩,
    ⟨49, true, ((mkRat (66663) 250000))⟩,
    ⟨345, true, ((mkRat (76977) 200000))⟩,
    ⟨379, true, ((mkRat (69633) 500000))⟩,
    ⟨135, true, ((mkRat (2867) 25000))⟩,
    ⟨167, true, ((mkRat (3259) 12500))⟩,
    ⟨79, true, ((mkRat (228867) 1000000))⟩,
    ⟨189, true, ((mkRat (30409) 250000))⟩,
    ⟨37, true, ((mkRat (102457) 250000))⟩,
    ⟨47, true, ((mkRat (588519) 1000000))⟩,
    ⟨347, true, ((mkRat (162633) 500000))⟩,
    ⟨357, true, ((mkRat (94539) 250000))⟩,
    ⟨458, true, ((mkRat (13413) 100000))⟩,
    ⟨567, true, ((mkRat (87869) 500000))⟩,
    ⟨589, true, ((mkRat (49849) 500000))⟩,
    ⟨456, true, ((mkRat (48119) 250000))⟩,
    ⟨149, true, ((mkRat (65457) 500000))⟩,
    ⟨459, true, ((mkRat (36019) 250000))⟩,
    ⟨367, true, ((mkRat (110013) 1000000))⟩,
    ⟨39, true, ((mkRat (254973) 500000))⟩,
    ⟨379, true, ((mkRat (139611) 1000000))⟩,
    ⟨347, true, ((mkRat (325611) 1000000))⟩,
    ⟨357, true, ((mkRat (378751) 1000000))⟩,
    ⟨457, true, ((mkRat (82519) 250000))⟩,
    ⟨578, true, ((mkRat (142849) 500000))⟩,
    ⟨234, true, ((mkRat (149397) 1000000))⟩,
    ⟨367, true, ((mkRat (1377) 12500))⟩,
    ⟨134, true, ((mkRat (36487) 125000))⟩,
    ⟨345, true, ((mkRat (96597) 250000))⟩,
    ⟨58, true, ((mkRat (20391) 100000))⟩,
    ⟨379, true, ((mkRat (139797) 1000000))⟩,
    ⟨135, true, ((mkRat (14337) 125000))⟩,
    ⟨46, true, ((mkRat (38663) 125000))⟩,
    ⟨167, true, ((mkRat (52193) 200000))⟩,
    ⟨37, true, ((mkRat (205123) 500000))⟩,
    ⟨347, true, ((mkRat (325797) 1000000))⟩,
    ⟨357, true, ((mkRat (189449) 500000))⟩,
    ⟨458, true, ((mkRat (67067) 500000))⟩,
    ⟨567, true, ((mkRat (43949) 250000))⟩,
    ⟨456, true, ((mkRat (96503) 500000))⟩,
    ⟨568, true, ((mkRat (285763) 1000000))⟩,
    ⟨149, true, ((mkRat (65521) 500000))⟩,
    ⟨459, true, ((mkRat (144291) 1000000))⟩,
    ⟨367, true, ((mkRat (110213) 1000000))⟩,
    ⟨56, true, ((mkRat (90759) 500000))⟩,
    ⟨39, true, ((mkRat (255099) 500000))⟩,
    ⟨69, true, ((mkRat (153499) 1000000))⟩,
    ⟨379, true, ((mkRat (139863) 1000000))⟩,
    ⟨347, true, ((mkRat (325863) 1000000))⟩,
    ⟨357, true, ((mkRat (379009) 1000000))⟩,
    ⟨457, true, ((mkRat (330291) 1000000))⟩,
    ⟨367, true, ((mkRat (689) 6250))⟩,
    ⟨134, true, ((mkRat (29213) 100000))⟩,
    ⟨345, true, ((mkRat (96661) 250000))⟩,
    ⟨379, true, ((mkRat (69949) 500000))⟩,
    ⟨167, true, ((mkRat (26101) 100000))⟩,
    ⟨79, true, ((mkRat (114483) 500000))⟩,
    ⟨37, true, ((mkRat (205163) 500000))⟩,
    ⟨78, true, ((mkRat (207483) 500000))⟩,
    ⟨347, true, ((mkRat (162949) 500000))⟩,
    ⟨357, true, ((mkRat (94759) 250000))⟩,
    ⟨567, true, ((mkRat (87903) 500000))⟩,
    ⟨456, true, ((mkRat (24137) 125000))⟩,
    ⟨149, true, ((mkRat (26213) 200000))⟩,
    ⟨459, true, ((mkRat (144327) 1000000))⟩,
    ⟨678, true, ((mkRat (132663) 1000000))⟩,
    ⟨367, true, ((mkRat (441) 4000))⟩,
    ⟨39, true, ((mkRat (255123) 500000))⟩,
    ⟨379, true, ((mkRat (139911) 1000000))⟩,
    ⟨347, true, ((mkRat (325911) 1000000))⟩,
    ⟨357, true, ((mkRat (23691) 62500))⟩,
    ⟨457, true, ((mkRat (330327) 1000000))⟩,
    ⟨234, true, ((mkRat (149433) 1000000))⟩,
    ⟨367, true, ((mkRat (22051) 200000))⟩,
    ⟨134, true, ((mkRat (73043) 250000))⟩,
    ⟨345, true, ((mkRat (6042) 15625))⟩,
    ⟨379, true, ((mkRat (139917) 1000000))⟩,
    ⟨135, true, ((mkRat (1147) 10000))⟩,
    ⟨68, true, ((mkRat (11803) 50000))⟩,
    ⟨167, true, ((mkRat (130509) 500000))⟩,
    ⟨79, true, ((mkRat (228969) 1000000))⟩,
    ⟨189, true, ((mkRat (121787) 1000000))⟩,
    ⟨37, true, ((mkRat (410341) 1000000))⟩,
    ⟨347, true, ((mkRat (325917) 1000000))⟩,
    ⟨357, true, ((mkRat (379061) 1000000))⟩,
    ⟨458, true, ((mkRat (26827) 200000))⟩,
    ⟨567, true, ((mkRat (2747) 15625))⟩,
    ⟨589, true, ((mkRat (99733) 1000000))⟩,
    ⟨456, true, ((mkRat (193111) 1000000))⟩,
    ⟨149, true, ((mkRat (131069) 1000000))⟩,
    ⟨459, true, ((mkRat (72167) 500000))⟩,
    ⟨367, true, ((mkRat (110257) 1000000))⟩,
    ⟨39, true, ((mkRat (102051) 200000))⟩,
    ⟨379, true, ((mkRat (139919) 1000000))⟩,
    ⟨347, true, ((mkRat (325919) 1000000))⟩,
    ⟨357, true, ((mkRat (75813) 200000))⟩,
    ⟨457, true, ((mkRat (165167) 500000))⟩,
    ⟨578, true, ((mkRat (285733) 1000000))⟩,
    ⟨49, true, ((mkRat (268103) 1000000))⟩,
    ⟨345, true, ((mkRat (48337) 125000))⟩,
    ⟨379, true, ((mkRat (139921) 1000000))⟩,
    ⟨47, true, ((mkRat (73759) 125000))⟩,
    ⟨347, true, ((mkRat (325921) 1000000))⟩,
    ⟨459, true, ((mkRat (28867) 200000))⟩,
    ⟨457, true, ((mkRat (66067) 200000))⟩,
    ⟨345, true, ((mkRat (386697) 1000000))⟩,
    ⟨46, true, ((mkRat (309561) 1000000))⟩]
theorem bittt_node_rmmppppppmStage0Records_eq : bittt_node_rmmppppppmStage0Records = bittt_node_rmmppppppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppppmStage0Area0_checked :
    bittt_node_rmmppppppmStage0.area.checkSlice .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Area1_checked :
    bittt_node_rmmppppppmStage0.area.checkSlice .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Area2_checked :
    bittt_node_rmmppppppmStage0.area.checkSlice .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Area3_checked :
    bittt_node_rmmppppppmStage0.area.checkSlice .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Area4_checked :
    bittt_node_rmmppppppmStage0.area.checkSlice .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Area5_checked :
    bittt_node_rmmppppppmStage0.area.checkSlice .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Area6_checked :
    bittt_node_rmmppppppmStage0.area.checkSlice .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Area7_checked :
    bittt_node_rmmppppppmStage0.area.checkSlice .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Area8_checked :
    bittt_node_rmmppppppmStage0.area.checkSlice .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Area9_checked :
    bittt_node_rmmppppppmStage0.area.checkSlice .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Area10_checked :
    bittt_node_rmmppppppmStage0.area.checkSlice .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Area11_checked :
    bittt_node_rmmppppppmStage0.area.checkSlice .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Area12_checked :
    bittt_node_rmmppppppmStage0.area.checkSlice .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Area13_checked :
    bittt_node_rmmppppppmStage0.area.checkSlice .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Area14_checked :
    bittt_node_rmmppppppmStage0.area.checkSlice .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records (168,4) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Area_checked :
    bittt_node_rmmppppppmStage0.area.check .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 4)] bittt_node_rmmppppppmStage0Records_eq (by decide +kernel) bittt_node_rmmppppppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppppmStage0Area0_checked, bittt_node_rmmppppppmStage0Area1_checked, bittt_node_rmmppppppmStage0Area2_checked, bittt_node_rmmppppppmStage0Area3_checked, bittt_node_rmmppppppmStage0Area4_checked, bittt_node_rmmppppppmStage0Area5_checked, bittt_node_rmmppppppmStage0Area6_checked, bittt_node_rmmppppppmStage0Area7_checked, bittt_node_rmmppppppmStage0Area8_checked, bittt_node_rmmppppppmStage0Area9_checked, bittt_node_rmmppppppmStage0Area10_checked, bittt_node_rmmppppppmStage0Area11_checked, bittt_node_rmmppppppmStage0Area12_checked, bittt_node_rmmppppppmStage0Area13_checked, bittt_node_rmmppppppmStage0Area14_checked]

theorem bittt_node_rmmppppppmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Factors2_checked :
    (listSlice bittt_node_rmmppppppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Factors3_checked :
    (listSlice bittt_node_rmmppppppmStage0.coordinate.factors (24,6)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Factors_checked : bittt_node_rmmppppppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppppmStage0Factors0_checked, bittt_node_rmmppppppmStage0Factors1_checked, bittt_node_rmmppppppmStage0Factors2_checked, bittt_node_rmmppppppmStage0Factors3_checked]

def bittt_node_rmmppppppmStage0CutData1 : List Cut := (bittt_node_rmmppppppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppppmStage0CutBox1 : Box := [((mkRat (701731) 1000000), 1), ((mkRat (74921) 200000), (mkRat (463671) 500000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93) 1000), (mkRat (181331) 1000000)), ((mkRat (23391) 50000), (mkRat (344993) 500000)), ((mkRat (374527) 1000000), (mkRat (207231) 250000)), ((mkRat (136069) 500000), (mkRat (296181) 500000)), ((mkRat (799733) 1000000), 1), ((mkRat (276159) 500000), (mkRat (421973) 500000)), ((mkRat (117819) 200000), (mkRat (437473) 500000)), ((mkRat (207267) 250000), 1), ((mkRat (132277) 250000), (mkRat (811851) 1000000)), ((mkRat (151709) 250000), (mkRat (408441) 500000))]
theorem bittt_node_rmmppppppmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0CutData1 = some bittt_node_rmmppppppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppppmStage0CutData2 : List Cut := (bittt_node_rmmppppppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppppmStage0CutBox2 : Box := [((mkRat (701731) 1000000), 1), ((mkRat (74921) 200000), (mkRat (463671) 500000)), ((mkRat (50139) 500000), (mkRat (197581) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93) 1000), (mkRat (88783) 500000)), ((mkRat (23391) 50000), (mkRat (344993) 500000)), ((mkRat (385487) 1000000), (mkRat (207231) 250000)), ((mkRat (136069) 500000), (mkRat (296181) 500000)), ((mkRat (799733) 1000000), 1), ((mkRat (276159) 500000), (mkRat (421973) 500000)), ((mkRat (333967) 500000), (mkRat (437473) 500000)), ((mkRat (916113) 1000000), 1), ((mkRat (132277) 250000), (mkRat (811851) 1000000)), ((mkRat (151709) 250000), (mkRat (408441) 500000))]
theorem bittt_node_rmmppppppmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0CutBox1 bittt_node_rmmppppppmStage0CutData2 = some bittt_node_rmmppppppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppppmStage0CutData3 : List Cut := (bittt_node_rmmppppppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppppmStage0CutBox3 : Box := [((mkRat (701731) 1000000), 1), ((mkRat (74921) 200000), (mkRat (463671) 500000)), ((mkRat (50139) 500000), (mkRat (197581) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93) 1000), (mkRat (88783) 500000)), ((mkRat (23391) 50000), (mkRat (678001) 1000000)), ((mkRat (41783) 100000), (mkRat (403489) 500000)), ((mkRat (136069) 500000), (mkRat (58999) 100000)), ((mkRat (799733) 1000000), 1), ((mkRat (276159) 500000), (mkRat (421973) 500000)), ((mkRat (333967) 500000), (mkRat (437473) 500000)), ((mkRat (916113) 1000000), 1), ((mkRat (132277) 250000), (mkRat (811851) 1000000)), ((mkRat (76373) 125000), (mkRat (408441) 500000))]
theorem bittt_node_rmmppppppmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0CutBox2 bittt_node_rmmppppppmStage0CutData3 = some bittt_node_rmmppppppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppppmStage0CutData4 : List Cut := (bittt_node_rmmppppppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppppmStage0CutBox4 : Box := [((mkRat (701731) 1000000), (mkRat (883219) 1000000)), ((mkRat (470693) 1000000), (mkRat (917337) 1000000)), ((mkRat (50139) 500000), (mkRat (197581) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93) 1000), (mkRat (88783) 500000)), ((mkRat (23391) 50000), (mkRat (678001) 1000000)), ((mkRat (41783) 100000), (mkRat (403489) 500000)), ((mkRat (136069) 500000), (mkRat (35519) 62500)), ((mkRat (811301) 1000000), 1), ((mkRat (276159) 500000), (mkRat (421973) 500000)), ((mkRat (333967) 500000), (mkRat (437473) 500000)), ((mkRat (916113) 1000000), 1), ((mkRat (132277) 250000), (mkRat (811851) 1000000)), ((mkRat (76373) 125000), (mkRat (408441) 500000))]
theorem bittt_node_rmmppppppmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0CutBox3 bittt_node_rmmppppppmStage0CutData4 = some bittt_node_rmmppppppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppppmStage0CutData5 : List Cut := (bittt_node_rmmppppppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppppmStage0CutBox5 : Box := [((mkRat (701731) 1000000), (mkRat (883219) 1000000)), ((mkRat (470693) 1000000), (mkRat (917337) 1000000)), ((mkRat (50139) 500000), (mkRat (197581) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (6581) 62500), (mkRat (88783) 500000)), ((mkRat (23391) 50000), (mkRat (678001) 1000000)), ((mkRat (41783) 100000), (mkRat (403489) 500000)), ((mkRat (56703) 200000), (mkRat (35519) 62500)), ((mkRat (811301) 1000000), 1), ((mkRat (276159) 500000), (mkRat (161249) 200000)), ((mkRat (333967) 500000), (mkRat (437473) 500000)), ((mkRat (916113) 1000000), 1), ((mkRat (132277) 250000), (mkRat (801803) 1000000)), ((mkRat (76373) 125000), (mkRat (803801) 1000000))]
theorem bittt_node_rmmppppppmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0CutBox4 bittt_node_rmmppppppmStage0CutData5 = some bittt_node_rmmppppppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppppmStage0CutData6 : List Cut := (bittt_node_rmmppppppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppppmStage0CutBox6 : Box := [((mkRat (701731) 1000000), (mkRat (883219) 1000000)), ((mkRat (470693) 1000000), (mkRat (917337) 1000000)), ((mkRat (50139) 500000), (mkRat (22467) 125000)), ((mkRat (292471) 1000000), (mkRat (99397) 250000)), ((mkRat (6581) 62500), (mkRat (173267) 1000000)), ((mkRat (498747) 1000000), (mkRat (678001) 1000000)), ((mkRat (41783) 100000), (mkRat (403489) 500000)), ((mkRat (56703) 200000), (mkRat (35519) 62500)), ((mkRat (811301) 1000000), 1), ((mkRat (276159) 500000), (mkRat (161249) 200000)), ((mkRat (333967) 500000), (mkRat (437473) 500000)), ((mkRat (916113) 1000000), 1), ((mkRat (132277) 250000), (mkRat (801803) 1000000)), ((mkRat (76373) 125000), (mkRat (803801) 1000000))]
theorem bittt_node_rmmppppppmStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0CutBox5 bittt_node_rmmppppppmStage0CutData6 = some bittt_node_rmmppppppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppppmStage0CutData7 : List Cut := (bittt_node_rmmppppppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppppmStage0CutBox7 : Box := [((mkRat (701731) 1000000), (mkRat (883219) 1000000)), ((mkRat (470693) 1000000), (mkRat (917337) 1000000)), ((mkRat (50139) 500000), (mkRat (22467) 125000)), ((mkRat (292471) 1000000), (mkRat (99397) 250000)), ((mkRat (6581) 62500), (mkRat (173267) 1000000)), ((mkRat (498747) 1000000), (mkRat (668863) 1000000)), ((mkRat (440607) 1000000), (mkRat (201349) 250000)), ((mkRat (56703) 200000), (mkRat (35519) 62500)), ((mkRat (811301) 1000000), 1), ((mkRat (276159) 500000), (mkRat (161249) 200000)), ((mkRat (721471) 1000000), (mkRat (437473) 500000)), ((mkRat (14557) 15625), 1), ((mkRat (132277) 250000), (mkRat (801803) 1000000)), ((mkRat (76373) 125000), (mkRat (803801) 1000000))]
theorem bittt_node_rmmppppppmStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0CutBox6 bittt_node_rmmppppppmStage0CutData7 = some bittt_node_rmmppppppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppppmStage0CutData8 : List Cut := (bittt_node_rmmppppppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppppmStage0CutBox8 : Box := [((mkRat (701731) 1000000), (mkRat (883219) 1000000)), ((mkRat (470693) 1000000), (mkRat (883219) 1000000)), ((mkRat (50139) 500000), (mkRat (22467) 125000)), ((mkRat (292471) 1000000), (mkRat (99397) 250000)), ((mkRat (6581) 62500), (mkRat (173267) 1000000)), ((mkRat (498747) 1000000), (mkRat (16193) 25000)), ((mkRat (440607) 1000000), (mkRat (201349) 250000)), ((mkRat (56703) 200000), (mkRat (35519) 62500)), ((mkRat (33481) 40000), 1), ((mkRat (276159) 500000), (mkRat (161249) 200000)), ((mkRat (721471) 1000000), (mkRat (437473) 500000)), ((mkRat (14557) 15625), 1), ((mkRat (132277) 250000), (mkRat (801803) 1000000)), ((mkRat (157017) 250000), (mkRat (803801) 1000000))]
theorem bittt_node_rmmppppppmStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0CutBox7 bittt_node_rmmppppppmStage0CutData8 = some bittt_node_rmmppppppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppppmStage0CutData9 : List Cut := (bittt_node_rmmppppppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppppmStage0CutBox9 : Box := [((mkRat (701731) 1000000), (mkRat (883219) 1000000)), ((mkRat (20697) 40000), (mkRat (883219) 1000000)), ((mkRat (6581) 62500), (mkRat (22467) 125000)), ((mkRat (315889) 1000000), (mkRat (99397) 250000)), ((mkRat (6581) 62500), (mkRat (173267) 1000000)), ((mkRat (498747) 1000000), (mkRat (16193) 25000)), ((mkRat (440607) 1000000), (mkRat (201349) 250000)), ((mkRat (56703) 200000), (mkRat (68059) 125000)), ((mkRat (876281) 1000000), 1), ((mkRat (276159) 500000), (mkRat (161249) 200000)), ((mkRat (721471) 1000000), (mkRat (437473) 500000)), ((mkRat (14557) 15625), 1), ((mkRat (132277) 250000), (mkRat (801803) 1000000)), ((mkRat (157017) 250000), (mkRat (803801) 1000000))]
theorem bittt_node_rmmppppppmStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0CutBox8 bittt_node_rmmppppppmStage0CutData9 = some bittt_node_rmmppppppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppppmStage0CutData10 : List Cut := (bittt_node_rmmppppppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppppmStage0CutBox10 : Box := [((mkRat (701731) 1000000), (mkRat (174101) 200000)), ((mkRat (20697) 40000), (mkRat (883219) 1000000)), ((mkRat (6581) 62500), (mkRat (22467) 125000)), ((mkRat (315889) 1000000), (mkRat (99397) 250000)), ((mkRat (53417) 500000), (mkRat (173267) 1000000)), ((mkRat (498747) 1000000), (mkRat (16193) 25000)), ((mkRat (440607) 1000000), (mkRat (201349) 250000)), ((mkRat (56703) 200000), (mkRat (68059) 125000)), ((mkRat (876281) 1000000), 1), ((mkRat (581711) 1000000), (mkRat (762267) 1000000)), ((mkRat (721471) 1000000), (mkRat (867323) 1000000)), ((mkRat (14557) 15625), 1), ((mkRat (132277) 250000), (mkRat (801803) 1000000)), ((mkRat (157017) 250000), (mkRat (803801) 1000000))]
theorem bittt_node_rmmppppppmStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0CutBox9 bittt_node_rmmppppppmStage0CutData10 = some bittt_node_rmmppppppmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppppmStage0CutData11 : List Cut := (bittt_node_rmmppppppmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppppmStage0CutBox11 : Box := [((mkRat (701731) 1000000), (mkRat (174101) 200000)), ((mkRat (20697) 40000), (mkRat (883219) 1000000)), ((mkRat (6581) 62500), (mkRat (22467) 125000)), ((mkRat (315889) 1000000), (mkRat (99397) 250000)), ((mkRat (53417) 500000), (mkRat (173267) 1000000)), ((mkRat (498747) 1000000), (mkRat (16193) 25000)), ((mkRat (440607) 1000000), (mkRat (201349) 250000)), ((mkRat (59029) 200000), (mkRat (68059) 125000)), ((mkRat (876281) 1000000), 1), ((mkRat (581711) 1000000), (mkRat (762267) 1000000)), ((mkRat (721471) 1000000), (mkRat (867323) 1000000)), ((mkRat (14557) 15625), 1), ((mkRat (142463) 250000), (mkRat (766033) 1000000)), ((mkRat (157017) 250000), (mkRat (19441) 25000))]
theorem bittt_node_rmmppppppmStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0CutBox10 bittt_node_rmmppppppmStage0CutData11 = some bittt_node_rmmppppppmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppppmStage0CutData12 : List Cut := (bittt_node_rmmppppppmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppppmStage0CutBox12 : Box := [((mkRat (701731) 1000000), (mkRat (174101) 200000)), ((mkRat (20697) 40000), (mkRat (883219) 1000000)), ((mkRat (6581) 62500), (mkRat (34841) 200000)), ((mkRat (315889) 1000000), (mkRat (99397) 250000)), ((mkRat (53417) 500000), (mkRat (82263) 500000)), ((mkRat (100523) 200000), (mkRat (16193) 25000)), ((mkRat (230647) 500000), (mkRat (201349) 250000)), ((mkRat (59029) 200000), (mkRat (540473) 1000000)), ((mkRat (876281) 1000000), 1), ((mkRat (581711) 1000000), (mkRat (762267) 1000000)), ((mkRat (721471) 1000000), (mkRat (867323) 1000000)), ((mkRat (14557) 15625), 1), ((mkRat (142463) 250000), (mkRat (766033) 1000000)), ((mkRat (157017) 250000), (mkRat (19441) 25000))]
theorem bittt_node_rmmppppppmStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0CutBox11 bittt_node_rmmppppppmStage0CutData12 = some bittt_node_rmmppppppmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppppmStage0CutData13 : List Cut := (bittt_node_rmmppppppmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppppmStage0CutBox13 : Box := [((mkRat (701731) 1000000), (mkRat (174101) 200000)), ((mkRat (20697) 40000), (mkRat (883219) 1000000)), ((mkRat (6581) 62500), (mkRat (34841) 200000)), ((mkRat (315889) 1000000), (mkRat (99397) 250000)), ((mkRat (53417) 500000), (mkRat (82263) 500000)), ((mkRat (100523) 200000), (mkRat (16193) 25000)), ((mkRat (230647) 500000), (mkRat (798991) 1000000)), ((mkRat (59029) 200000), (mkRat (540473) 1000000)), ((mkRat (876281) 1000000), 1), ((mkRat (581711) 1000000), (mkRat (762267) 1000000)), ((mkRat (183857) 250000), (mkRat (867323) 1000000)), ((mkRat (941327) 1000000), 1), ((mkRat (142463) 250000), (mkRat (766033) 1000000)), ((mkRat (323871) 500000), (mkRat (19441) 25000))]
theorem bittt_node_rmmppppppmStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0CutBox12 bittt_node_rmmppppppmStage0CutData13 = some bittt_node_rmmppppppmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppppppmStage0CutData14 : List Cut := (bittt_node_rmmppppppmStage0.coordinate.updates.drop 65).take 4
def bittt_node_rmmppppppmStage0CutBox14 : Box := [((mkRat (701731) 1000000), (mkRat (174101) 200000)), ((mkRat (20697) 40000), (mkRat (174101) 200000)), ((mkRat (6581) 62500), (mkRat (34841) 200000)), ((mkRat (315889) 1000000), (mkRat (394209) 1000000)), ((mkRat (53417) 500000), (mkRat (82263) 500000)), ((mkRat (100523) 200000), (mkRat (633993) 1000000)), ((mkRat (230647) 500000), (mkRat (798991) 1000000)), ((mkRat (59029) 200000), (mkRat (260531) 500000)), ((mkRat (876281) 1000000), 1), ((mkRat (581711) 1000000), (mkRat (762267) 1000000)), ((mkRat (183857) 250000), (mkRat (867323) 1000000)), ((mkRat (941327) 1000000), 1), ((mkRat (142463) 250000), (mkRat (766033) 1000000)), ((mkRat (323871) 500000), (mkRat (19441) 25000))]
theorem bittt_node_rmmppppppmStage0Cut14_checked : fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0CutBox13 bittt_node_rmmppppppmStage0CutData14 = some bittt_node_rmmppppppmStage0CutBox14 := by
  decide +kernel

theorem bittt_node_rmmppppppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0.coordinate.updates = some bittt_node_rmmppppppmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppppmStage0CutData1 ++ (bittt_node_rmmppppppmStage0CutData2 ++ (bittt_node_rmmppppppmStage0CutData3 ++ (bittt_node_rmmppppppmStage0CutData4 ++ (bittt_node_rmmppppppmStage0CutData5 ++ (bittt_node_rmmppppppmStage0CutData6 ++ (bittt_node_rmmppppppmStage0CutData7 ++ (bittt_node_rmmppppppmStage0CutData8 ++ (bittt_node_rmmppppppmStage0CutData9 ++ (bittt_node_rmmppppppmStage0CutData10 ++ (bittt_node_rmmppppppmStage0CutData11 ++ (bittt_node_rmmppppppmStage0CutData12 ++ (bittt_node_rmmppppppmStage0CutData13 ++ (bittt_node_rmmppppppmStage0CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppppmStage0CutBox14 = bittt_node_rmmppppppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0Input updates = some bittt_node_rmmppppppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppppmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppppmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppppmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppppmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppppppmStage0Cut13_checked (bittt_node_rmmppppppmStage0Cut14_checked)))))))))))))))

theorem bittt_node_rmmppppppmStage0Coordinate_checked :
    bittt_node_rmmppppppmStage0.coordinate.check .bittt bittt_node_rmmppppppmStage0Input bittt_node_rmmppppppmStage0Facts6 bittt_node_rmmppppppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppppmStage0Factors_checked bittt_node_rmmppppppmStage0Cuts_checked

theorem bittt_node_rmmppppppmStage0_checked : bittt_node_rmmppppppmStage0.check .bittt bittt_node_rmmppppppmStage0Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppppmStage0Signs_checked bittt_node_rmmppppppmStage0Area_checked (bittt_node_rmmppppppmStage0Records_eq ▸ bittt_node_rmmppppppmStage0Coordinate_checked)

def bittt_node_rmmppppppmStage1Input : Box := [((mkRat (701731) 1000000), (mkRat (174101) 200000)), ((mkRat (20697) 40000), (mkRat (174101) 200000)), ((mkRat (6581) 62500), (mkRat (34841) 200000)), ((mkRat (315889) 1000000), (mkRat (394209) 1000000)), ((mkRat (53417) 500000), (mkRat (82263) 500000)), ((mkRat (100523) 200000), (mkRat (633993) 1000000)), ((mkRat (230647) 500000), (mkRat (798991) 1000000)), ((mkRat (59029) 200000), (mkRat (260531) 500000)), ((mkRat (876281) 1000000), 1), ((mkRat (581711) 1000000), (mkRat (762267) 1000000)), ((mkRat (183857) 250000), (mkRat (867323) 1000000)), ((mkRat (941327) 1000000), 1), ((mkRat (142463) 250000), (mkRat (766033) 1000000)), ((mkRat (323871) 500000), (mkRat (19441) 25000))]

def bittt_node_rmmppppppmStage1Facts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmppppppmStage1SignData1 : List SignStep := (bittt_node_rmmppppppmStage1.signs.drop 0).take 8
def bittt_node_rmmppppppmStage1Facts1 : List SFact := bittt_node_rmmppppppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppmStage1Facts0
theorem bittt_node_rmmppppppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts0 bittt_node_rmmppppppmStage1SignData1 = some bittt_node_rmmppppppmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppppmStage1SignData2 : List SignStep := (bittt_node_rmmppppppmStage1.signs.drop 8).take 8
def bittt_node_rmmppppppmStage1Facts2 : List SFact := bittt_node_rmmppppppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppmStage1Facts1
theorem bittt_node_rmmppppppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts1 bittt_node_rmmppppppmStage1SignData2 = some bittt_node_rmmppppppmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppppmStage1SignData3 : List SignStep := (bittt_node_rmmppppppmStage1.signs.drop 16).take 8
def bittt_node_rmmppppppmStage1Facts3 : List SFact := bittt_node_rmmppppppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppmStage1Facts2
theorem bittt_node_rmmppppppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts2 bittt_node_rmmppppppmStage1SignData3 = some bittt_node_rmmppppppmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppppmStage1SignData4 : List SignStep := (bittt_node_rmmppppppmStage1.signs.drop 24).take 8
def bittt_node_rmmppppppmStage1Facts4 : List SFact := bittt_node_rmmppppppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppmStage1Facts3
theorem bittt_node_rmmppppppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts3 bittt_node_rmmppppppmStage1SignData4 = some bittt_node_rmmppppppmStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppppmStage1SignData5 : List SignStep := (bittt_node_rmmppppppmStage1.signs.drop 32).take 8
def bittt_node_rmmppppppmStage1Facts5 : List SFact := bittt_node_rmmppppppmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppmStage1Facts4
theorem bittt_node_rmmppppppmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts4 bittt_node_rmmppppppmStage1SignData5 = some bittt_node_rmmppppppmStage1Facts5 := by
  decide +kernel

def bittt_node_rmmppppppmStage1SignData6 : List SignStep := (bittt_node_rmmppppppmStage1.signs.drop 40).take 1
def bittt_node_rmmppppppmStage1Facts6 : List SFact := bittt_node_rmmppppppmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppmStage1Facts5
theorem bittt_node_rmmppppppmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts5 bittt_node_rmmppppppmStage1SignData6 = some bittt_node_rmmppppppmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts0 bittt_node_rmmppppppmStage1.signs = some bittt_node_rmmppppppmStage1Facts6 := by
  let chunks := bittt_node_rmmppppppmStage1SignData1 ++ (bittt_node_rmmppppppmStage1SignData2 ++ (bittt_node_rmmppppppmStage1SignData3 ++ (bittt_node_rmmppppppmStage1SignData4 ++ (bittt_node_rmmppppppmStage1SignData5 ++ (bittt_node_rmmppppppmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmmppppppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts0 steps = some bittt_node_rmmppppppmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmmppppppmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppppmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppppmStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppppmStage1Signs4_checked (replaySigns_compose bittt_node_rmmppppppmStage1Signs5_checked (bittt_node_rmmppppppmStage1Signs6_checked))))))

theorem bittt_node_rmmppppppmStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppppmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppppmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppppmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppppmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppppmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppppmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppppmStage1.area.seeds (48,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Seeds_checked : bittt_node_rmmppppppmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppppmStage1Seeds0_checked, bittt_node_rmmppppppmStage1Seeds1_checked, bittt_node_rmmppppppmStage1Seeds2_checked, bittt_node_rmmppppppmStage1Seeds3_checked, bittt_node_rmmppppppmStage1Seeds4_checked, bittt_node_rmmppppppmStage1Seeds5_checked, bittt_node_rmmppppppmStage1Seeds6_checked]

def bittt_node_rmmppppppmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (701731) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (186265364231) 200000000000))⟩,
    ⟨35, true, ((mkRat (47395374817) 100000000000))⟩,
    ⟨37, true, ((mkRat (203753) 500000))⟩,
    ⟨38, true, ((mkRat (158046999357) 200000000000))⟩,
    ⟨39, true, ((mkRat (102859044247) 200000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (575788488197) 1000000000000))⟩,
    ⟨48, true, ((mkRat (341219) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (3494485107) 10000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (2806985369) 15625000000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (115358879381) 1000000000000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (174101) 200000))⟩,
    ⟨14, false, ((mkRat (68632181109) 200000000000))⟩,
    ⟨17, false, ((mkRat (174101) 200000))⟩,
    ⟨24, false, ((mkRat (174101) 200000))⟩,
    ⟨34, false, ((mkRat (60421134491) 62500000000))⟩,
    ⟨38, false, ((mkRat (14415037083) 15625000000))⟩,
    ⟨47, false, ((mkRat (816243893921) 1000000000000))⟩,
    ⟨78, false, ((mkRat (143048360673) 250000000000))⟩,
    ⟨137, false, ((mkRat (656971) 1000000))⟩,
    ⟨345, false, ((mkRat (111685383707) 200000000000))⟩,
    ⟨347, false, ((mkRat (449441087781) 1000000000000))⟩,
    ⟨357, false, ((mkRat (293392080093) 500000000000))⟩,
    ⟨358, false, ((mkRat (746404099901) 1000000000000))⟩,
    ⟨378, false, ((mkRat (43454032853) 250000000000))⟩,
    ⟨457, false, ((mkRat (42771195663) 100000000000))⟩,
    ⟨578, false, ((mkRat (197264049943) 500000000000))⟩,
    ⟨457, true, ((mkRat (150679) 500000))⟩,
    ⟨459, false, ((mkRat (15107) 62500))⟩,
    ⟨58, true, ((mkRat (121653) 500000))⟩,
    ⟨36, true, ((mkRat (117017) 500000))⟩,
    ⟨367, true, ((mkRat (13343) 125000))⟩,
    ⟨345, true, ((mkRat (75127) 200000))⟩,
    ⟨49, true, ((mkRat (311857) 1000000))⟩,
    ⟨379, true, ((mkRat (143129) 1000000))⟩,
    ⟨459, true, ((mkRat (8999) 62500))⟩,
    ⟨135, true, ((mkRat (1029) 8000))⟩,
    ⟨46, true, ((mkRat (23509) 62500))⟩,
    ⟨389, true, ((mkRat (14167) 125000))⟩,
    ⟨167, true, ((mkRat (133471) 500000))⟩,
    ⟨79, true, ((mkRat (25787) 100000))⟩,
    ⟨58, true, ((mkRat (245391) 1000000))⟩,
    ⟨37, true, ((mkRat (216889) 500000))⟩,
    ⟨47, true, ((mkRat (662727) 1000000))⟩,
    ⟨78, true, ((mkRat (44387) 100000))⟩,
    ⟨347, true, ((mkRat (329129) 1000000))⟩,
    ⟨348, true, ((mkRat (37417) 125000))⟩,
    ⟨357, true, ((mkRat (392471) 1000000))⟩,
    ⟨457, true, ((mkRat (5156) 15625))⟩,
    ⟨458, true, ((mkRat (3793) 25000))⟩,
    ⟨567, true, ((mkRat (190547) 1000000))⟩,
    ⟨367, true, ((mkRat (60703) 500000))⟩,
    ⟨149, true, ((mkRat (141701) 1000000))⟩,
    ⟨379, true, ((mkRat (76701) 500000))⟩,
    ⟨459, true, ((mkRat (7899) 50000))⟩,
    ⟨49, true, ((mkRat (329847) 1000000))⟩,
    ⟨39, true, ((mkRat (275349) 500000))⟩,
    ⟨49, false, ((mkRat (441061) 1000000))⟩,
    ⟨379, true, ((mkRat (156901) 1000000))⟩,
    ⟨389, true, ((mkRat (58879) 500000))⟩,
    ⟨679, true, ((mkRat (6381) 62500))⟩,
    ⟨37, true, ((mkRat (11211) 25000))⟩,
    ⟨47, true, ((mkRat (680717) 1000000))⟩,
    ⟨347, true, ((mkRat (342901) 1000000))⟩,
    ⟨348, true, ((mkRat (151879) 500000))⟩,
    ⟨457, true, ((mkRat (17199) 50000))⟩,
    ⟨467, true, ((mkRat (9003) 31250))⟩,
    ⟨57, true, ((mkRat (94217) 250000))⟩,
    ⟨367, true, ((mkRat (126151) 1000000))⟩,
    ⟨134, true, ((mkRat (179019) 500000))⟩,
    ⟨345, true, ((mkRat (215773) 500000))⟩,
    ⟨49, true, ((mkRat (33357) 100000))⟩,
    ⟨679, true, ((mkRat (52037) 500000))⟩,
    ⟨379, true, ((mkRat (17049) 100000))⟩,
    ⟨157, true, ((mkRat (20837) 125000))⟩,
    ⟨46, true, ((mkRat (204491) 500000))⟩,
    ⟨389, true, ((mkRat (371) 3125))⟩,
    ⟨167, true, ((mkRat (279971) 1000000))⟩,
    ⟨79, true, ((mkRat (262427) 1000000))⟩,
    ⟨37, true, ((mkRat (457983) 1000000))⟩,
    ⟨39, true, ((mkRat (116653) 200000))⟩,
    ⟨37, false, ((mkRat (652509) 1000000))⟩,
    ⟨47, true, ((mkRat (688997) 1000000))⟩,
    ⟨78, true, ((mkRat (448427) 1000000))⟩,
    ⟨347, true, ((mkRat (35649) 100000))⟩,
    ⟨348, true, ((mkRat (3809) 12500))⟩,
    ⟨467, true, ((mkRat (145037) 500000))⟩,
    ⟨458, true, ((mkRat (30459) 200000))⟩,
    ⟨567, true, ((mkRat (197079) 1000000))⟩,
    ⟨357, false, ((mkRat (58593) 100000))⟩,
    ⟨367, true, ((mkRat (130359) 1000000))⟩,
    ⟨149, true, ((mkRat (35913) 250000))⟩,
    ⟨459, true, ((mkRat (32923) 200000))⟩,
    ⟨49, true, ((mkRat (335283) 1000000))⟩,
    ⟨389, true, ((mkRat (118929) 1000000))⟩,
    ⟨679, true, ((mkRat (26481) 250000))⟩,
    ⟨47, true, ((mkRat (69071) 100000))⟩,
    ⟨348, true, ((mkRat (304929) 1000000))⟩,
    ⟨457, true, ((mkRat (70123) 200000))⟩,
    ⟨467, true, ((mkRat (72981) 250000))⟩,
    ⟨57, true, ((mkRat (76537) 200000))⟩,
    ⟨234, true, ((mkRat (45887) 250000))⟩,
    ⟨134, true, ((mkRat (181079) 500000))⟩,
    ⟨345, true, ((mkRat (88133) 200000))⟩,
    ⟨49, true, ((mkRat (335637) 1000000))⟩,
    ⟨679, true, ((mkRat (53163) 500000))⟩,
    ⟨379, true, ((mkRat (89159) 500000))⟩,
    ⟨135, true, ((mkRat (64521) 500000))⟩,
    ⟨157, true, ((mkRat (170549) 1000000))⟩,
    ⟨46, true, ((mkRat (103927) 250000))⟩,
    ⟨389, true, ((mkRat (59487) 500000))⟩,
    ⟨167, true, ((mkRat (284361) 1000000))⟩,
    ⟨79, true, ((mkRat (263731) 1000000))⟩,
    ⟨189, true, ((mkRat (136681) 1000000))⟩,
    ⟨37, true, ((mkRat (117893) 250000))⟩,
    ⟨37, false, ((mkRat (40497) 62500))⟩,
    ⟨47, true, ((mkRat (43273) 62500))⟩,
    ⟨78, true, ((mkRat (449731) 1000000))⟩,
    ⟨347, true, ((mkRat (182159) 500000))⟩,
    ⟨348, true, ((mkRat (152487) 500000))⟩,
    ⟨467, true, ((mkRat (146163) 500000))⟩,
    ⟨458, true, ((mkRat (152441) 1000000))⟩,
    ⟨567, true, ((mkRat (1243) 6250))⟩,
    ⟨589, true, ((mkRat (104837) 1000000))⟩,
    ⟨357, false, ((mkRat (585017) 1000000))⟩,
    ⟨367, true, ((mkRat (133561) 1000000))⟩,
    ⟨149, true, ((mkRat (144119) 1000000))⟩,
    ⟨459, true, ((mkRat (82813) 500000))⟩,
    ⟨49, true, ((mkRat (16799) 50000))⟩,
    ⟨359, false, ((mkRat (7063) 15625))⟩,
    ⟨389, true, ((mkRat (14873) 125000))⟩,
    ⟨679, true, ((mkRat (21361) 200000))⟩,
    ⟨47, true, ((mkRat (692711) 1000000))⟩,
    ⟨348, true, ((mkRat (38123) 125000))⟩,
    ⟨457, true, ((mkRat (175813) 500000))⟩,
    ⟨467, true, ((mkRat (58561) 200000))⟩,
    ⟨578, true, ((mkRat (290837) 1000000))⟩,
    ⟨57, true, ((mkRat (192487) 500000))⟩,
    ⟨234, true, ((mkRat (92981) 500000))⟩,
    ⟨368, true, ((mkRat (167261) 1000000))⟩,
    ⟨134, true, ((mkRat (45393) 125000))⟩,
    ⟨345, true, ((mkRat (442711) 1000000))⟩,
    ⟨49, true, ((mkRat (336051) 1000000))⟩,
    ⟨679, true, ((mkRat (10691) 100000))⟩,
    ⟨379, true, ((mkRat (178593) 1000000))⟩,
    ⟨135, true, ((mkRat (1293) 10000))⟩,
    ⟨157, true, ((mkRat (173061) 1000000))⟩,
    ⟨46, true, ((mkRat (208857) 500000))⟩,
    ⟨389, true, ((mkRat (59493) 500000))⟩,
    ⟨167, true, ((mkRat (286019) 1000000))⟩,
    ⟨79, true, ((mkRat (263777) 1000000))⟩,
    ⟨37, true, ((mkRat (2397) 5000))⟩,
    ⟨37, false, ((mkRat (80831) 125000))⟩,
    ⟨47, true, ((mkRat (173207) 250000))⟩,
    ⟨78, true, ((mkRat (449777) 1000000))⟩,
    ⟨347, true, ((mkRat (364593) 1000000))⟩,
    ⟨348, true, ((mkRat (152493) 500000))⟩,
    ⟨467, true, ((mkRat (29291) 100000))⟩,
    ⟨458, true, ((mkRat (38129) 250000))⟩,
    ⟨567, true, ((mkRat (199487) 1000000))⟩,
    ⟨357, false, ((mkRat (146183) 250000))⟩,
    ⟨367, true, ((mkRat (134381) 1000000))⟩,
    ⟨568, true, ((mkRat (326357) 1000000))⟩,
    ⟨149, true, ((mkRat (144221) 1000000))⟩,
    ⟨459, true, ((mkRat (4147) 25000))⟩,
    ⟨39, false, ((mkRat (700463) 1000000))⟩,
    ⟨49, true, ((mkRat (84019) 250000))⟩,
    ⟨56, true, ((mkRat (118903) 500000))⟩,
    ⟨69, true, ((mkRat (19509) 100000))⟩,
    ⟨389, true, ((mkRat (118987) 1000000))⟩,
    ⟨679, true, ((mkRat (13383) 125000))⟩,
    ⟨47, true, ((mkRat (692853) 1000000))⟩,
    ⟨348, true, ((mkRat (304987) 1000000))⟩,
    ⟨457, true, ((mkRat (8797) 25000))⟩,
    ⟨467, true, ((mkRat (36633) 125000))⟩,
    ⟨57, true, ((mkRat (96449) 250000))⟩,
    ⟨234, true, ((mkRat (186377) 1000000))⟩,
    ⟨134, true, ((mkRat (363359) 1000000))⟩,
    ⟨345, true, ((mkRat (55379) 125000))⟩,
    ⟨49, true, ((mkRat (336081) 1000000))⟩,
    ⟨679, true, ((mkRat (53549) 500000))⟩,
    ⟨379, true, ((mkRat (178603) 1000000))⟩,
    ⟨135, true, ((mkRat (2021) 15625))⟩,
    ⟨157, true, ((mkRat (173891) 1000000))⟩,
    ⟨46, true, ((mkRat (418201) 1000000))⟩,
    ⟨167, true, ((mkRat (57293) 200000))⟩,
    ⟨79, true, ((mkRat (131889) 500000))⟩,
    ⟨37, true, ((mkRat (19187) 40000))⟩,
    ⟨37, false, ((mkRat (323301) 500000))⟩,
    ⟨47, true, ((mkRat (692859) 1000000))⟩,
    ⟨78, true, ((mkRat (224889) 500000))⟩,
    ⟨347, true, ((mkRat (364603) 1000000))⟩,
    ⟨467, true, ((mkRat (146549) 500000))⟩,
    ⟨458, true, ((mkRat (152529) 1000000))⟩,
    ⟨567, true, ((mkRat (199659) 1000000))⟩,
    ⟨357, false, ((mkRat (584713) 1000000))⟩,
    ⟨367, true, ((mkRat (134409) 1000000))⟩,
    ⟨149, true, ((mkRat (144243) 1000000))⟩,
    ⟨459, true, ((mkRat (1037) 6250))⟩,
    ⟨678, true, ((mkRat (140369) 1000000))⟩,
    ⟨49, true, ((mkRat (168041) 500000))⟩,
    ⟨359, false, ((mkRat (22593) 50000))⟩,
    ⟨679, true, ((mkRat (107143) 1000000))⟩,
    ⟨47, true, ((mkRat (34643) 50000))⟩,
    ⟨457, true, ((mkRat (4399) 12500))⟩,
    ⟨467, true, ((mkRat (293143) 1000000))⟩,
    ⟨57, true, ((mkRat (192913) 500000))⟩,
    ⟨234, true, ((mkRat (23299) 125000))⟩,
    ⟨368, true, ((mkRat (6693) 40000))⟩,
    ⟨134, true, ((mkRat (181703) 500000))⟩,
    ⟨345, true, ((mkRat (443079) 1000000))⟩,
    ⟨679, true, ((mkRat (6697) 62500))⟩,
    ⟨135, true, ((mkRat (64673) 500000))⟩,
    ⟨157, true, ((mkRat (173921) 1000000))⟩,
    ⟨46, true, ((mkRat (26143) 62500))⟩,
    ⟨68, true, ((mkRat (2957) 10000))⟩,
    ⟨167, true, ((mkRat (57307) 200000))⟩,
    ⟨189, true, ((mkRat (27361) 200000))⟩,
    ⟨37, true, ((mkRat (95937) 200000))⟩,
    ⟨37, false, ((mkRat (646601) 1000000))⟩,
    ⟨467, true, ((mkRat (9161) 31250))⟩,
    ⟨567, true, ((mkRat (199693) 1000000))⟩,
    ⟨589, true, ((mkRat (104871) 1000000))⟩,
    ⟨357, false, ((mkRat (73089) 125000))⟩,
    ⟨367, true, ((mkRat (13441) 100000))⟩,
    ⟨149, true, ((mkRat (144247) 1000000))⟩,
    ⟨459, true, ((mkRat (6637) 40000))⟩,
    ⟨679, true, ((mkRat (53581) 500000))⟩,
    ⟨457, true, ((mkRat (14077) 40000))⟩,
    ⟨467, true, ((mkRat (146581) 500000))⟩,
    ⟨578, true, ((mkRat (290871) 1000000))⟩,
    ⟨134, true, ((mkRat (181707) 500000))⟩,
    ⟨345, true, ((mkRat (110771) 250000))⟩,
    ⟨679, true, ((mkRat (26791) 250000))⟩,
    ⟨167, true, ((mkRat (286549) 1000000))⟩,
    ⟨467, true, ((mkRat (73291) 250000))⟩,
    ⟨567, true, ((mkRat (1997) 10000))⟩,
    ⟨568, true, ((mkRat (2611) 8000))⟩,
    ⟨149, true, ((mkRat (18031) 125000))⟩,
    ⟨459, true, ((mkRat (82963) 500000))⟩,
    ⟨56, true, ((mkRat (237817) 1000000))⟩,
    ⟨679, true, ((mkRat (53583) 500000))⟩,
    ⟨16, true, ((mkRat (423817) 1000000))⟩,
    ⟨457, true, ((mkRat (175963) 500000))⟩,
    ⟨467, true, ((mkRat (146583) 500000))⟩,
    ⟨134, true, ((mkRat (45427) 125000))⟩,
    ⟨345, true, ((mkRat (88617) 200000))⟩,
    ⟨167, true, ((mkRat (286553) 1000000))⟩,
    ⟨567, true, ((mkRat (199701) 1000000))⟩,
    ⟨679, true, ((mkRat (107167) 1000000))⟩,
    ⟨467, true, ((mkRat (293167) 1000000))⟩,
    ⟨46, true, ((mkRat (418309) 1000000))⟩,
    ⟨567, true, ((mkRat (99851) 500000))⟩]
theorem bittt_node_rmmppppppmStage1Records_eq : bittt_node_rmmppppppmStage1Records = bittt_node_rmmppppppmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppppmStage1Area0_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area1_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area2_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area3_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area4_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area5_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area6_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area7_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area8_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area9_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area10_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area11_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area12_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area13_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area14_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area15_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area16_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area17_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area18_checked :
    bittt_node_rmmppppppmStage1.area.checkSlice .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records (216,10) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Area_checked :
    bittt_node_rmmppppppmStage1.area.check .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppppmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 10)] bittt_node_rmmppppppmStage1Records_eq (by decide +kernel) bittt_node_rmmppppppmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppppmStage1Area0_checked, bittt_node_rmmppppppmStage1Area1_checked, bittt_node_rmmppppppmStage1Area2_checked, bittt_node_rmmppppppmStage1Area3_checked, bittt_node_rmmppppppmStage1Area4_checked, bittt_node_rmmppppppmStage1Area5_checked, bittt_node_rmmppppppmStage1Area6_checked, bittt_node_rmmppppppmStage1Area7_checked, bittt_node_rmmppppppmStage1Area8_checked, bittt_node_rmmppppppmStage1Area9_checked, bittt_node_rmmppppppmStage1Area10_checked, bittt_node_rmmppppppmStage1Area11_checked, bittt_node_rmmppppppmStage1Area12_checked, bittt_node_rmmppppppmStage1Area13_checked, bittt_node_rmmppppppmStage1Area14_checked, bittt_node_rmmppppppmStage1Area15_checked, bittt_node_rmmppppppmStage1Area16_checked, bittt_node_rmmppppppmStage1Area17_checked, bittt_node_rmmppppppmStage1Area18_checked]

theorem bittt_node_rmmppppppmStage1Factors0_checked :
    (listSlice bittt_node_rmmppppppmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Factors1_checked :
    (listSlice bittt_node_rmmppppppmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Factors2_checked :
    (listSlice bittt_node_rmmppppppmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Factors3_checked :
    (listSlice bittt_node_rmmppppppmStage1.coordinate.factors (24,6)).all (CoordinateFactor.check .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Factors_checked : bittt_node_rmmppppppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppppmStage1Factors0_checked, bittt_node_rmmppppppmStage1Factors1_checked, bittt_node_rmmppppppmStage1Factors2_checked, bittt_node_rmmppppppmStage1Factors3_checked]

def bittt_node_rmmppppppmStage1CutData1 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppppmStage1CutBox1 : Box := [((mkRat (353873) 500000), (mkRat (174101) 200000)), ((mkRat (533853) 1000000), (mkRat (174101) 200000)), ((mkRat (53417) 500000), (mkRat (34841) 200000)), ((mkRat (315889) 1000000), (mkRat (394209) 1000000)), ((mkRat (53417) 500000), (mkRat (82263) 500000)), ((mkRat (100523) 200000), (mkRat (633993) 1000000)), ((mkRat (230647) 500000), (mkRat (798991) 1000000)), ((mkRat (59029) 200000), (mkRat (260531) 500000)), ((mkRat (54849) 62500), 1), ((mkRat (581711) 1000000), (mkRat (374083) 500000)), ((mkRat (183857) 250000), (mkRat (867323) 1000000)), ((mkRat (941327) 1000000), 1), ((mkRat (142463) 250000), (mkRat (766033) 1000000)), ((mkRat (323871) 500000), (mkRat (19441) 25000))]
theorem bittt_node_rmmppppppmStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1CutData1 = some bittt_node_rmmppppppmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData2 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppppmStage1CutBox2 : Box := [((mkRat (353873) 500000), (mkRat (174101) 200000)), ((mkRat (533853) 1000000), (mkRat (174101) 200000)), ((mkRat (53417) 500000), (mkRat (34841) 200000)), ((mkRat (320503) 1000000), (mkRat (394209) 1000000)), ((mkRat (53417) 500000), (mkRat (82263) 500000)), ((mkRat (100523) 200000), (mkRat (633993) 1000000)), ((mkRat (230647) 500000), (mkRat (798991) 1000000)), ((mkRat (59029) 200000), (mkRat (260531) 500000)), ((mkRat (184061) 200000), 1), ((mkRat (643411) 1000000), (mkRat (374083) 500000)), ((mkRat (183857) 250000), (mkRat (85499) 100000)), ((mkRat (941327) 1000000), 1), ((mkRat (142463) 250000), (mkRat (766033) 1000000)), ((mkRat (323871) 500000), (mkRat (19441) 25000))]
theorem bittt_node_rmmppppppmStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox1 bittt_node_rmmppppppmStage1CutData2 = some bittt_node_rmmppppppmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData3 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppppmStage1CutBox3 : Box := [((mkRat (353873) 500000), (mkRat (172237) 200000)), ((mkRat (533853) 1000000), (mkRat (174101) 200000)), ((mkRat (53417) 500000), (mkRat (34841) 200000)), ((mkRat (320503) 1000000), (mkRat (394209) 1000000)), ((mkRat (10799) 100000), (mkRat (82263) 500000)), ((mkRat (100523) 200000), (mkRat (633993) 1000000)), ((mkRat (230647) 500000), (mkRat (2468) 3125)), ((mkRat (59029) 200000), (mkRat (260531) 500000)), ((mkRat (184061) 200000), 1), ((mkRat (643411) 1000000), (mkRat (186537) 250000)), ((mkRat (183857) 250000), (mkRat (85499) 100000)), ((mkRat (941327) 1000000), 1), ((mkRat (142463) 250000), (mkRat (766033) 1000000)), ((mkRat (323871) 500000), (mkRat (19441) 25000))]
theorem bittt_node_rmmppppppmStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox2 bittt_node_rmmppppppmStage1CutData3 = some bittt_node_rmmppppppmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData4 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppppmStage1CutBox4 : Box := [((mkRat (353873) 500000), (mkRat (172237) 200000)), ((mkRat (533853) 1000000), (mkRat (174101) 200000)), ((mkRat (53417) 500000), (mkRat (34841) 200000)), ((mkRat (320503) 1000000), (mkRat (394209) 1000000)), ((mkRat (10799) 100000), (mkRat (82263) 500000)), ((mkRat (100523) 200000), (mkRat (633993) 1000000)), ((mkRat (123033) 250000), (mkRat (2468) 3125)), ((mkRat (487) 1600), (mkRat (260531) 500000)), ((mkRat (184061) 200000), 1), ((mkRat (643411) 1000000), (mkRat (186537) 250000)), ((mkRat (183857) 250000), (mkRat (85499) 100000)), ((mkRat (941327) 1000000), 1), ((mkRat (9278) 15625), (mkRat (360317) 500000)), ((mkRat (323871) 500000), (mkRat (762849) 1000000))]
theorem bittt_node_rmmppppppmStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox3 bittt_node_rmmppppppmStage1CutData4 = some bittt_node_rmmppppppmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData5 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppppmStage1CutBox5 : Box := [((mkRat (353873) 500000), (mkRat (172237) 200000)), ((mkRat (533853) 1000000), (mkRat (174101) 200000)), ((mkRat (53417) 500000), (mkRat (34841) 200000)), ((mkRat (320503) 1000000), (mkRat (394209) 1000000)), ((mkRat (10799) 100000), (mkRat (78463) 500000)), ((mkRat (15933) 31250), (mkRat (633993) 1000000)), ((mkRat (257931) 500000), (mkRat (2468) 3125)), ((mkRat (487) 1600), (mkRat (123959) 250000)), ((mkRat (184061) 200000), 1), ((mkRat (643411) 1000000), (mkRat (186537) 250000)), ((mkRat (183857) 250000), (mkRat (85499) 100000)), ((mkRat (941327) 1000000), 1), ((mkRat (9278) 15625), (mkRat (360317) 500000)), ((mkRat (323871) 500000), (mkRat (762849) 1000000))]
theorem bittt_node_rmmppppppmStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox4 bittt_node_rmmppppppmStage1CutData5 = some bittt_node_rmmppppppmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData6 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppppmStage1CutBox6 : Box := [((mkRat (353873) 500000), (mkRat (172237) 200000)), ((mkRat (533853) 1000000), (mkRat (174101) 200000)), ((mkRat (53417) 500000), (mkRat (166099) 1000000)), ((mkRat (320503) 1000000), (mkRat (394209) 1000000)), ((mkRat (10799) 100000), (mkRat (78463) 500000)), ((mkRat (15933) 31250), (mkRat (633993) 1000000)), ((mkRat (103909) 200000), (mkRat (78059) 100000)), ((mkRat (487) 1600), (mkRat (123959) 250000)), ((mkRat (184061) 200000), 1), ((mkRat (643411) 1000000), (mkRat (186537) 250000)), ((mkRat (372571) 500000), (mkRat (85499) 100000)), ((mkRat (950369) 1000000), 1), ((mkRat (9278) 15625), (mkRat (360317) 500000)), ((mkRat (323871) 500000), (mkRat (762849) 1000000))]
theorem bittt_node_rmmppppppmStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox5 bittt_node_rmmppppppmStage1CutData6 = some bittt_node_rmmppppppmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData7 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppppmStage1CutBox7 : Box := [((mkRat (353873) 500000), (mkRat (172237) 200000)), ((mkRat (533853) 1000000), (mkRat (172237) 200000)), ((mkRat (53417) 500000), (mkRat (166099) 1000000)), ((mkRat (320503) 1000000), (mkRat (394209) 1000000)), ((mkRat (10799) 100000), (mkRat (78463) 500000)), ((mkRat (15933) 31250), (mkRat (593603) 1000000)), ((mkRat (103909) 200000), (mkRat (779423) 1000000)), ((mkRat (487) 1600), (mkRat (247097) 500000)), ((mkRat (184061) 200000), 1), ((mkRat (643411) 1000000), (mkRat (186537) 250000)), ((mkRat (372571) 500000), (mkRat (85499) 100000)), ((mkRat (950369) 1000000), 1), ((mkRat (9278) 15625), (mkRat (360317) 500000)), ((mkRat (13737) 20000), (mkRat (762849) 1000000))]
theorem bittt_node_rmmppppppmStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox6 bittt_node_rmmppppppmStage1CutData7 = some bittt_node_rmmppppppmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData8 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppppmStage1CutBox8 : Box := [((mkRat (353873) 500000), (mkRat (172237) 200000)), ((mkRat (559907) 1000000), (mkRat (172237) 200000)), ((mkRat (10799) 100000), (mkRat (166099) 1000000)), ((mkRat (320503) 1000000), (mkRat (196583) 500000)), ((mkRat (10799) 100000), (mkRat (78463) 500000)), ((mkRat (15933) 31250), (mkRat (593603) 1000000)), ((mkRat (103909) 200000), (mkRat (779423) 1000000)), ((mkRat (487) 1600), (mkRat (247097) 500000)), ((mkRat (92921) 100000), 1), ((mkRat (643411) 1000000), (mkRat (738413) 1000000)), ((mkRat (372571) 500000), (mkRat (85499) 100000)), ((mkRat (950369) 1000000), 1), ((mkRat (9278) 15625), (mkRat (360317) 500000)), ((mkRat (13737) 20000), (mkRat (762849) 1000000))]
theorem bittt_node_rmmppppppmStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox7 bittt_node_rmmppppppmStage1CutData8 = some bittt_node_rmmppppppmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData9 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppppmStage1CutBox9 : Box := [((mkRat (709623) 1000000), (mkRat (172237) 200000)), ((mkRat (559907) 1000000), (mkRat (172237) 200000)), ((mkRat (10799) 100000), (mkRat (166099) 1000000)), ((mkRat (80993) 250000), (mkRat (196583) 500000)), ((mkRat (10799) 100000), (mkRat (78463) 500000)), ((mkRat (15933) 31250), (mkRat (593603) 1000000)), ((mkRat (103909) 200000), (mkRat (779423) 1000000)), ((mkRat (487) 1600), (mkRat (247097) 500000)), ((mkRat (232741) 250000), 1), ((mkRat (647321) 1000000), (mkRat (738413) 1000000)), ((mkRat (372571) 500000), (mkRat (852481) 1000000)), ((mkRat (950369) 1000000), 1), ((mkRat (9278) 15625), (mkRat (360317) 500000)), ((mkRat (13737) 20000), (mkRat (762849) 1000000))]
theorem bittt_node_rmmppppppmStage1Cut9_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox8 bittt_node_rmmppppppmStage1CutData9 = some bittt_node_rmmppppppmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData10 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppppmStage1CutBox10 : Box := [((mkRat (709623) 1000000), (mkRat (854457) 1000000)), ((mkRat (559907) 1000000), (mkRat (172237) 200000)), ((mkRat (10799) 100000), (mkRat (166099) 1000000)), ((mkRat (80993) 250000), (mkRat (196583) 500000)), ((mkRat (108841) 1000000), (mkRat (78463) 500000)), ((mkRat (15933) 31250), (mkRat (593603) 1000000)), ((mkRat (103909) 200000), (mkRat (779423) 1000000)), ((mkRat (487) 1600), (mkRat (247097) 500000)), ((mkRat (232741) 250000), 1), ((mkRat (647321) 1000000), (mkRat (738413) 1000000)), ((mkRat (372571) 500000), (mkRat (852481) 1000000)), ((mkRat (950369) 1000000), 1), ((mkRat (15199) 25000), (mkRat (358347) 500000)), ((mkRat (13737) 20000), (mkRat (150831) 200000))]
theorem bittt_node_rmmppppppmStage1Cut10_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox9 bittt_node_rmmppppppmStage1CutData10 = some bittt_node_rmmppppppmStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData11 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppppmStage1CutBox11 : Box := [((mkRat (709623) 1000000), (mkRat (854457) 1000000)), ((mkRat (559907) 1000000), (mkRat (172237) 200000)), ((mkRat (10799) 100000), (mkRat (166099) 1000000)), ((mkRat (170013) 500000), (mkRat (196583) 500000)), ((mkRat (108841) 1000000), (mkRat (28077) 200000)), ((mkRat (513373) 1000000), (mkRat (593603) 1000000)), ((mkRat (103909) 200000), (mkRat (779423) 1000000)), ((mkRat (311817) 1000000), (mkRat (239239) 500000)), ((mkRat (232741) 250000), 1), ((mkRat (647321) 1000000), (mkRat (738413) 1000000)), ((mkRat (372571) 500000), (mkRat (852481) 1000000)), ((mkRat (950369) 1000000), 1), ((mkRat (15199) 25000), (mkRat (358347) 500000)), ((mkRat (13737) 20000), (mkRat (150831) 200000))]
theorem bittt_node_rmmppppppmStage1Cut11_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox10 bittt_node_rmmppppppmStage1CutData11 = some bittt_node_rmmppppppmStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData12 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppppmStage1CutBox12 : Box := [((mkRat (709623) 1000000), (mkRat (854457) 1000000)), ((mkRat (559907) 1000000), (mkRat (172237) 200000)), ((mkRat (10799) 100000), (mkRat (163287) 1000000)), ((mkRat (170013) 500000), (mkRat (196583) 500000)), ((mkRat (108841) 1000000), (mkRat (28077) 200000)), ((mkRat (513373) 1000000), (mkRat (593603) 1000000)), ((mkRat (528047) 1000000), (mkRat (779423) 1000000)), ((mkRat (311817) 1000000), (mkRat (239239) 500000)), ((mkRat (232741) 250000), 1), ((mkRat (647321) 1000000), (mkRat (738413) 1000000)), ((mkRat (751043) 1000000), (mkRat (852481) 1000000)), ((mkRat (14904) 15625), 1), ((mkRat (15199) 25000), (mkRat (358347) 500000)), ((mkRat (13737) 20000), (mkRat (150831) 200000))]
theorem bittt_node_rmmppppppmStage1Cut12_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox11 bittt_node_rmmppppppmStage1CutData12 = some bittt_node_rmmppppppmStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData13 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppppmStage1CutBox13 : Box := [((mkRat (709623) 1000000), (mkRat (854457) 1000000)), ((mkRat (559907) 1000000), (mkRat (854457) 1000000)), ((mkRat (10799) 100000), (mkRat (163287) 1000000)), ((mkRat (170013) 500000), (mkRat (196583) 500000)), ((mkRat (108841) 1000000), (mkRat (28077) 200000)), ((mkRat (513373) 1000000), (mkRat (5903) 10000)), ((mkRat (528047) 1000000), (mkRat (771389) 1000000)), ((mkRat (311817) 1000000), (mkRat (239239) 500000)), ((mkRat (232741) 250000), 1), ((mkRat (647321) 1000000), (mkRat (738413) 1000000)), ((mkRat (751043) 1000000), (mkRat (852481) 1000000)), ((mkRat (14904) 15625), 1), ((mkRat (15199) 25000), (mkRat (358347) 500000)), ((mkRat (43297) 62500), (mkRat (150831) 200000))]
theorem bittt_node_rmmppppppmStage1Cut13_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox12 bittt_node_rmmppppppmStage1CutData13 = some bittt_node_rmmppppppmStage1CutBox13 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData14 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppppmStage1CutBox14 : Box := [((mkRat (709623) 1000000), (mkRat (854457) 1000000)), ((mkRat (569549) 1000000), (mkRat (854457) 1000000)), ((mkRat (108841) 1000000), (mkRat (163287) 1000000)), ((mkRat (170013) 500000), (mkRat (19619) 50000)), ((mkRat (108841) 1000000), (mkRat (28077) 200000)), ((mkRat (513373) 1000000), (mkRat (5903) 10000)), ((mkRat (528047) 1000000), (mkRat (771389) 1000000)), ((mkRat (311817) 1000000), (mkRat (239239) 500000)), ((mkRat (935943) 1000000), 1), ((mkRat (647321) 1000000), (mkRat (732611) 1000000)), ((mkRat (751043) 1000000), (mkRat (852481) 1000000)), ((mkRat (14904) 15625), 1), ((mkRat (15199) 25000), (mkRat (358347) 500000)), ((mkRat (43297) 62500), (mkRat (150831) 200000))]
theorem bittt_node_rmmppppppmStage1Cut14_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox13 bittt_node_rmmppppppmStage1CutData14 = some bittt_node_rmmppppppmStage1CutBox14 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData15 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppppmStage1CutBox15 : Box := [((mkRat (142209) 200000), (mkRat (169681) 200000)), ((mkRat (569549) 1000000), (mkRat (854457) 1000000)), ((mkRat (108841) 1000000), (mkRat (163287) 1000000)), ((mkRat (170013) 500000), (mkRat (19619) 50000)), ((mkRat (108841) 1000000), (mkRat (28077) 200000)), ((mkRat (513373) 1000000), (mkRat (5903) 10000)), ((mkRat (528047) 1000000), (mkRat (771389) 1000000)), ((mkRat (311817) 1000000), (mkRat (239239) 500000)), ((mkRat (473591) 500000), 1), ((mkRat (661291) 1000000), (mkRat (732611) 1000000)), ((mkRat (751043) 1000000), (mkRat (849999) 1000000)), ((mkRat (14904) 15625), 1), ((mkRat (15199) 25000), (mkRat (358347) 500000)), ((mkRat (43297) 62500), (mkRat (150831) 200000))]
theorem bittt_node_rmmppppppmStage1Cut15_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox14 bittt_node_rmmppppppmStage1CutData15 = some bittt_node_rmmppppppmStage1CutBox15 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData16 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 75).take 5
def bittt_node_rmmppppppmStage1CutBox16 : Box := [((mkRat (89223) 125000), (mkRat (169681) 200000)), ((mkRat (569549) 1000000), (mkRat (854457) 1000000)), ((mkRat (108841) 1000000), (mkRat (163287) 1000000)), ((mkRat (170013) 500000), (mkRat (19619) 50000)), ((mkRat (109617) 1000000), (mkRat (28077) 200000)), ((mkRat (513373) 1000000), (mkRat (5903) 10000)), ((mkRat (528047) 1000000), (mkRat (771389) 1000000)), ((mkRat (311817) 1000000), (mkRat (239239) 500000)), ((mkRat (473591) 500000), 1), ((mkRat (661291) 1000000), (mkRat (732611) 1000000)), ((mkRat (751043) 1000000), (mkRat (849999) 1000000)), ((mkRat (14904) 15625), 1), ((mkRat (156613) 250000), (mkRat (88937) 125000)), ((mkRat (43297) 62500), (mkRat (150831) 200000))]
theorem bittt_node_rmmppppppmStage1Cut16_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox15 bittt_node_rmmppppppmStage1CutData16 = some bittt_node_rmmppppppmStage1CutBox16 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData17 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 80).take 5
def bittt_node_rmmppppppmStage1CutBox17 : Box := [((mkRat (89223) 125000), (mkRat (169681) 200000)), ((mkRat (569549) 1000000), (mkRat (854457) 1000000)), ((mkRat (108841) 1000000), (mkRat (163287) 1000000)), ((mkRat (85811) 250000), (mkRat (19619) 50000)), ((mkRat (109617) 1000000), (mkRat (69311) 500000)), ((mkRat (513373) 1000000), (mkRat (5903) 10000)), ((mkRat (528047) 1000000), (mkRat (771389) 1000000)), ((mkRat (79289) 250000), (mkRat (94357) 200000)), ((mkRat (473591) 500000), 1), ((mkRat (661291) 1000000), (mkRat (732611) 1000000)), ((mkRat (751043) 1000000), (mkRat (849999) 1000000)), ((mkRat (14904) 15625), 1), ((mkRat (156613) 250000), (mkRat (88937) 125000)), ((mkRat (43297) 62500), (mkRat (743939) 1000000))]
theorem bittt_node_rmmppppppmStage1Cut17_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox16 bittt_node_rmmppppppmStage1CutData17 = some bittt_node_rmmppppppmStage1CutBox17 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData18 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 85).take 5
def bittt_node_rmmppppppmStage1CutBox18 : Box := [((mkRat (89223) 125000), (mkRat (169681) 200000)), ((mkRat (569549) 1000000), (mkRat (854457) 1000000)), ((mkRat (108841) 1000000), (mkRat (40157) 250000)), ((mkRat (85811) 250000), (mkRat (19619) 50000)), ((mkRat (109617) 1000000), (mkRat (69311) 500000)), ((mkRat (516379) 1000000), (mkRat (5903) 10000)), ((mkRat (536989) 1000000), (mkRat (771389) 1000000)), ((mkRat (79289) 250000), (mkRat (94357) 200000)), ((mkRat (473591) 500000), 1), ((mkRat (661291) 1000000), (mkRat (732611) 1000000)), ((mkRat (755917) 1000000), (mkRat (849999) 1000000)), ((mkRat (956937) 1000000), 1), ((mkRat (156613) 250000), (mkRat (88937) 125000)), ((mkRat (43297) 62500), (mkRat (743939) 1000000))]
theorem bittt_node_rmmppppppmStage1Cut18_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox17 bittt_node_rmmppppppmStage1CutData18 = some bittt_node_rmmppppppmStage1CutBox18 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData19 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 90).take 5
def bittt_node_rmmppppppmStage1CutBox19 : Box := [((mkRat (89223) 125000), (mkRat (169681) 200000)), ((mkRat (569549) 1000000), (mkRat (169681) 200000)), ((mkRat (108841) 1000000), (mkRat (40157) 250000)), ((mkRat (85811) 250000), (mkRat (19619) 50000)), ((mkRat (109617) 1000000), (mkRat (69311) 500000)), ((mkRat (516379) 1000000), (mkRat (292317) 500000)), ((mkRat (536989) 1000000), (mkRat (190787) 250000)), ((mkRat (79289) 250000), (mkRat (94357) 200000)), ((mkRat (473591) 500000), 1), ((mkRat (661291) 1000000), (mkRat (72847) 100000)), ((mkRat (755917) 1000000), (mkRat (849999) 1000000)), ((mkRat (956937) 1000000), 1), ((mkRat (156613) 250000), (mkRat (88937) 125000)), ((mkRat (44059) 62500), (mkRat (743939) 1000000))]
theorem bittt_node_rmmppppppmStage1Cut19_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox18 bittt_node_rmmppppppmStage1CutData19 = some bittt_node_rmmppppppmStage1CutBox19 := by
  decide +kernel

def bittt_node_rmmppppppmStage1CutData20 : List Cut := (bittt_node_rmmppppppmStage1.coordinate.updates.drop 95).take 1
def bittt_node_rmmppppppmStage1CutBox20 : Box := [((mkRat (89223) 125000), (mkRat (169681) 200000)), ((mkRat (569549) 1000000), (mkRat (169681) 200000)), ((mkRat (108841) 1000000), (mkRat (40157) 250000)), ((mkRat (85811) 250000), (mkRat (391799) 1000000)), ((mkRat (109617) 1000000), (mkRat (69311) 500000)), ((mkRat (516379) 1000000), (mkRat (292317) 500000)), ((mkRat (536989) 1000000), (mkRat (190787) 250000)), ((mkRat (79289) 250000), (mkRat (94357) 200000)), ((mkRat (473591) 500000), 1), ((mkRat (661291) 1000000), (mkRat (72847) 100000)), ((mkRat (755917) 1000000), (mkRat (849999) 1000000)), ((mkRat (956937) 1000000), 1), ((mkRat (156613) 250000), (mkRat (88937) 125000)), ((mkRat (44059) 62500), (mkRat (743939) 1000000))]
theorem bittt_node_rmmppppppmStage1Cut20_checked : fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1CutBox19 bittt_node_rmmppppppmStage1CutData20 = some bittt_node_rmmppppppmStage1CutBox20 := by
  decide +kernel

theorem bittt_node_rmmppppppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1.coordinate.updates = some bittt_node_rmmppppppmStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppppmStage1CutData1 ++ (bittt_node_rmmppppppmStage1CutData2 ++ (bittt_node_rmmppppppmStage1CutData3 ++ (bittt_node_rmmppppppmStage1CutData4 ++ (bittt_node_rmmppppppmStage1CutData5 ++ (bittt_node_rmmppppppmStage1CutData6 ++ (bittt_node_rmmppppppmStage1CutData7 ++ (bittt_node_rmmppppppmStage1CutData8 ++ (bittt_node_rmmppppppmStage1CutData9 ++ (bittt_node_rmmppppppmStage1CutData10 ++ (bittt_node_rmmppppppmStage1CutData11 ++ (bittt_node_rmmppppppmStage1CutData12 ++ (bittt_node_rmmppppppmStage1CutData13 ++ (bittt_node_rmmppppppmStage1CutData14 ++ (bittt_node_rmmppppppmStage1CutData15 ++ (bittt_node_rmmppppppmStage1CutData16 ++ (bittt_node_rmmppppppmStage1CutData17 ++ (bittt_node_rmmppppppmStage1CutData18 ++ (bittt_node_rmmppppppmStage1CutData19 ++ (bittt_node_rmmppppppmStage1CutData20)))))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppppmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppppmStage1CutBox20 = bittt_node_rmmppppppmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1Input updates = some bittt_node_rmmppppppmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppppmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut12_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut13_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut14_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut15_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut16_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut17_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut18_checked (fastRefineBox_compose bittt_node_rmmppppppmStage1Cut19_checked (bittt_node_rmmppppppmStage1Cut20_checked)))))))))))))))))))))

theorem bittt_node_rmmppppppmStage1Coordinate_checked :
    bittt_node_rmmppppppmStage1.coordinate.check .bittt bittt_node_rmmppppppmStage1Input bittt_node_rmmppppppmStage1Facts6 bittt_node_rmmppppppmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppppmStage1Factors_checked bittt_node_rmmppppppmStage1Cuts_checked

theorem bittt_node_rmmppppppmStage1_checked : bittt_node_rmmppppppmStage1.check .bittt bittt_node_rmmppppppmStage1Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppppmStage1Signs_checked bittt_node_rmmppppppmStage1Area_checked (bittt_node_rmmppppppmStage1Records_eq ▸ bittt_node_rmmppppppmStage1Coordinate_checked)

def bittt_node_rmmppppppmEndInput : Box := [((mkRat (89223) 125000), (mkRat (169681) 200000)), ((mkRat (569549) 1000000), (mkRat (169681) 200000)), ((mkRat (108841) 1000000), (mkRat (40157) 250000)), ((mkRat (85811) 250000), (mkRat (391799) 1000000)), ((mkRat (109617) 1000000), (mkRat (69311) 500000)), ((mkRat (516379) 1000000), (mkRat (292317) 500000)), ((mkRat (536989) 1000000), (mkRat (190787) 250000)), ((mkRat (79289) 250000), (mkRat (94357) 200000)), ((mkRat (473591) 500000), 1), ((mkRat (661291) 1000000), (mkRat (72847) 100000)), ((mkRat (755917) 1000000), (mkRat (849999) 1000000)), ((mkRat (956937) 1000000), 1), ((mkRat (156613) 250000), (mkRat (88937) 125000)), ((mkRat (44059) 62500), (mkRat (743939) 1000000))]

def bittt_node_rmmppppppmEndFacts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmppppppmEndSignData1 : List SignStep := (bittt_node_rmmppppppmEnd.signs.drop 0).take 8
def bittt_node_rmmppppppmEndFacts1 : List SFact := bittt_node_rmmppppppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppmEndFacts0
theorem bittt_node_rmmppppppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppppmEndInput bittt_node_rmmppppppmEndFacts0 bittt_node_rmmppppppmEndSignData1 = some bittt_node_rmmppppppmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppppmEndSignData2 : List SignStep := (bittt_node_rmmppppppmEnd.signs.drop 8).take 8
def bittt_node_rmmppppppmEndFacts2 : List SFact := bittt_node_rmmppppppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppmEndFacts1
theorem bittt_node_rmmppppppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppppmEndInput bittt_node_rmmppppppmEndFacts1 bittt_node_rmmppppppmEndSignData2 = some bittt_node_rmmppppppmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppppmEndSignData3 : List SignStep := (bittt_node_rmmppppppmEnd.signs.drop 16).take 5
def bittt_node_rmmppppppmEndFacts3 : List SFact := bittt_node_rmmppppppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppppmEndFacts2
theorem bittt_node_rmmppppppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppppmEndInput bittt_node_rmmppppppmEndFacts2 bittt_node_rmmppppppmEndSignData3 = some bittt_node_rmmppppppmEndFacts3 := by
  decide +kernel

theorem bittt_node_rmmppppppmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppppmEndInput bittt_node_rmmppppppmEndFacts0 bittt_node_rmmppppppmEnd.signs = some bittt_node_rmmppppppmEndFacts3 := by
  let chunks := bittt_node_rmmppppppmEndSignData1 ++ (bittt_node_rmmppppppmEndSignData2 ++ (bittt_node_rmmppppppmEndSignData3))
  have hSteps : chunks = bittt_node_rmmppppppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppppmEndInput bittt_node_rmmppppppmEndFacts0 steps = some bittt_node_rmmppppppmEndFacts3)
    hSteps (replaySigns_compose bittt_node_rmmppppppmEndSigns1_checked (replaySigns_compose bittt_node_rmmppppppmEndSigns2_checked (bittt_node_rmmppppppmEndSigns3_checked)))

theorem bittt_node_rmmppppppmEnd_checked : bittt_node_rmmppppppmEnd.check .bittt bittt_node_rmmppppppmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmmppppppmEndSigns_checked
  decide +kernel

def bittt_node_rmmppppppm : Branch :=
  .refine bittt_node_rmmppppppmStage0 (.refine bittt_node_rmmppppppmStage1 (.geometry bittt_node_rmmppppppmEnd))

theorem bittt_node_rmmppppppm_checked : bittt_node_rmmppppppm.check .bittt [((mkRat (701731) 1000000), 1), ((mkRat (74921) 200000), (mkRat (463671) 500000)), ((mkRat (50139) 500000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (99397) 250000)), ((mkRat (93) 1000), (mkRat (181331) 1000000)), ((mkRat (23391) 50000), (mkRat (344993) 500000)), ((mkRat (374527) 1000000), (mkRat (207231) 250000)), ((mkRat (54411) 200000), (mkRat (296181) 500000)), ((mkRat (799733) 1000000), 1), ((mkRat (135923) 250000), (mkRat (421973) 500000)), ((mkRat (117819) 200000), (mkRat (437473) 500000)), ((mkRat (378951) 500000), 1), ((mkRat (264549) 500000), (mkRat (820213) 1000000)), ((mkRat (151709) 250000), (mkRat (408441) 500000))] (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  change bittt_node_rmmppppppmStage0.check .bittt bittt_node_rmmppppppmStage0Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) && (bittt_node_rmmppppppmStage1.check .bittt bittt_node_rmmppppppmStage1Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) && (bittt_node_rmmppppppmEnd.check .bittt bittt_node_rmmppppppmEndInput (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rmmppppppmStage0_checked, bittt_node_rmmppppppmStage1_checked, bittt_node_rmmppppppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
