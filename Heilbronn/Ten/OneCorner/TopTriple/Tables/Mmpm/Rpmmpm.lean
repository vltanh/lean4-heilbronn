module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rpmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (9024186031) 100000000000)),
    .box (0, 3, 8) true ((mkRat (-15819592657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 6) false ((mkRat (9023686031) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-15819592657) 100000000000)),
    .box (1, 2, 8) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (572249491) 6250000000)),
    .box (1, 7, 8) false ((mkRat (3299690539) 250000000000)),
    .box (2, 4, 8) false ((mkRat (572249491) 6250000000)),
    .box (2, 7, 9) true ((mkRat (3299690539) 250000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), true)⟩ 4 1 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 8⟩ ((0, 7, 8), false),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨6, 0, 1, 2, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (5577356889) 15625000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (40383) 62500))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (34946707593) 62500000000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (34946707593) 62500000000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (42987801349) 50000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (2, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449281) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (28651098651) 50000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (28651098651) 50000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [33, 24, 10], ⟨areaIndex (0, 3, 8), false, ((mkRat (269683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 7⟩), [12, 1, 13, 0, 30], ⟨areaIndex (1, 3, 4), true, ((mkRat (181039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [20, 6, 24, 5, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (189149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [19, 11, 22, 45, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (3201) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [19, 26, 21, 24, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (7983) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [18, 1, 13, 4, 35], ⟨areaIndex (1, 2, 4), true, ((mkRat (182117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [19, 1, 13, 5, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (361087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [17, 5, 47, 4, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (26551) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [19, 28, 48, 27, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (33341) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [38, 35, 13, 6, 19], ⟨areaIndex (0, 1, 7), false, ((mkRat (450499) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [25, 2, 14, 6, 38], ⟨areaIndex (0, 7, 9), true, ((mkRat (182659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [24, 54, 25, 10, 33], ⟨areaIndex (7, 8, 9), true, ((mkRat (2081) 20000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [19, 9, 24, 51, 48, 8, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (167837) 1000000))⟩⟩,
    ⟨.relation (.six 1 4 0 3 7 8), [24, 1, 10, 50, 46, 13, 33], ⟨areaIndex (1, 4, 8), true, ((mkRat (11121) 62500))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 17, 11, 4, 56, 49, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (161097) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [8, 48, 10, 47, 9, 19, 32], ⟨areaIndex (6, 7, 8), true, ((mkRat (113309) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 4 7), [1, 22, 13, 56, 7, 11, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (73731) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 27, 5, 14, 1, 25, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (57499) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [50, 32, 29], ⟨areaIndex (0, 1, 3), false, ((mkRat (104667) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [11, 56, 58], ⟨areaIndex (0, 1, 3), true, ((mkRat (210967) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [19, 5, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [19, 5, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [48, 5, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (107307) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [48, 5, 36], ⟨areaIndex (0, 3, 8), true, ((mkRat (43229) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [8, 9, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (299309) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [15, 17, 60], ⟨areaIndex (2, 3, 4), true, ((mkRat (166731) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [24, 23, 59], ⟨areaIndex (3, 6, 7), true, ((mkRat (299309) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [24, 26, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (5801) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [62, 11, 56, 58, 5, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (177687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [62, 11, 56, 58, 64, 13, 19], ⟨areaIndex (4, 6, 7), true, ((mkRat (409023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [62, 11, 56, 58, 66, 57, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (45799) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [33, 70, 8, 56, 5, 64], ⟨areaIndex (0, 4, 6), true, ((mkRat (231341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [33, 70, 8, 56, 1, 50, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (15461) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [33, 24, 68, 67, 33], ⟨areaIndex (0, 3, 8), false, ((mkRat (519057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [33, 24, 68, 67, 1, 50, 13], ⟨areaIndex (1, 4, 8), true, ((mkRat (225157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [33, 24, 68, 67, 61, 71], ⟨areaIndex (7, 8, 9), true, ((mkRat (118727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [36, 74, 9, 75, 3, 69, 16], ⟨areaIndex (2, 3, 6), true, ((mkRat (11901) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [42, 79, 26, 24, 19, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (134279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [43, 79, 28, 27, 19, 81], ⟨areaIndex (3, 4, 9), true, ((mkRat (134427) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [80, 17, 72], ⟨areaIndex (2, 3, 4), true, ((mkRat (389697) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [24, 26, 79], ⟨areaIndex (3, 7, 9), true, ((mkRat (304727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 64, 4, 65, 32], ⟨areaIndex (0, 2, 7), true, ((mkRat (370319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [81, 65, 24, 5, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (230751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [82, 86, 26, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (138643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [19, 11, 70, 50, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (38421) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [83, 1, 50, 4, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (9283) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [17, 64, 73, 4, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (261591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [82, 64, 27, 5, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (46177) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [87, 91, 28, 5, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (34949) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [24, 61, 84, 68, 33], ⟨areaIndex (7, 8, 9), true, ((mkRat (123547) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [19, 9, 24, 90, 87, 8, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (177591) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [19, 58, 64, 11, 65, 76, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (1479) 5000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [63, 17, 11, 4, 94, 89, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (83311) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [8, 87, 68, 88, 9, 19, 32], ⟨areaIndex (6, 7, 8), true, ((mkRat (136337) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [63, 27, 5, 14, 1, 84, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (235501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [11, 94, 96], ⟨areaIndex (0, 1, 3), true, ((mkRat (437213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [87, 5, 77], ⟨areaIndex (0, 4, 8), true, ((mkRat (567759) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [8, 9, 97], ⟨areaIndex (0, 7, 8), true, ((mkRat (322337) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [80, 17, 88], ⟨areaIndex (2, 3, 4), true, ((mkRat (80823) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [24, 23, 97], ⟨areaIndex (3, 6, 7), true, ((mkRat (322337) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [24, 26, 93], ⟨areaIndex (3, 7, 9), true, ((mkRat (309547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [62, 11, 94, 96, 64, 13, 19], ⟨areaIndex (4, 6, 7), true, ((mkRat (411761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [62, 11, 94, 96, 100, 78, 87], ⟨areaIndex (4, 6, 8), true, ((mkRat (51163) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [33, 103, 8, 94, 1, 50, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (156601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [33, 24, 101, 86, 33], ⟨areaIndex (0, 3, 8), false, ((mkRat (496029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [33, 24, 101, 86, 1, 50, 13], ⟨areaIndex (1, 4, 8), true, ((mkRat (7341) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [33, 24, 101, 86, 64, 19], ⟨areaIndex (4, 7, 8), true, ((mkRat (320033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [33, 24, 101, 86, 98, 104], ⟨areaIndex (7, 8, 9), true, ((mkRat (66757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [36, 106, 9, 90, 3, 102, 16], ⟨areaIndex (2, 3, 6), true, ((mkRat (126653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [41, 110, 24, 87, 5, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (234701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [41, 27, 104, 92, 5, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (47149) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [41, 27, 104, 92, 11, 107, 95], ⟨areaIndex (1, 6, 9), true, ((mkRat (9531) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [42, 111, 26, 24, 11, 95, 115], ⟨areaIndex (1, 6, 8), true, ((mkRat (135569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [43, 111, 28, 27, 107, 95, 116], ⟨areaIndex (1, 6, 9), true, ((mkRat (83237) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [112, 17, 88], ⟨areaIndex (2, 3, 4), true, ((mkRat (205879) 500000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [24, 26, 111], ⟨areaIndex (3, 7, 9), true, ((mkRat (159757) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [92, 113, 26, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (70363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [19, 11, 103, 50, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (201359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [118, 1, 50, 4, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (187733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [17, 64, 105, 4, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (65709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [120, 114, 28, 5, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (141151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [24, 98, 119, 101, 33], ⟨areaIndex (7, 8, 9), true, ((mkRat (137039) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [19, 9, 24, 123, 120, 8, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (178131) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [19, 96, 64, 11, 65, 107, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (37643) 125000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [99, 17, 11, 4, 126, 122, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (4237) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [8, 120, 101, 121, 9, 19, 32], ⟨areaIndex (6, 7, 8), true, ((mkRat (9001) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [99, 27, 5, 14, 1, 119, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (239729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [11, 126, 128], ⟨areaIndex (0, 1, 3), true, ((mkRat (440611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [120, 5, 108], ⟨areaIndex (0, 4, 8), true, ((mkRat (59287) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [8, 9, 129], ⟨areaIndex (0, 7, 8), true, ((mkRat (10313) 31250))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [112, 17, 121], ⟨areaIndex (2, 3, 4), true, ((mkRat (105253) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [24, 23, 129], ⟨areaIndex (3, 6, 7), true, ((mkRat (10313) 31250))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [24, 26, 125], ⟨areaIndex (3, 7, 9), true, ((mkRat (323039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [62, 11, 126, 128, 64, 13, 19], ⟨areaIndex (4, 6, 7), true, ((mkRat (206589) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [62, 11, 126, 128, 132, 109, 120], ⟨areaIndex (4, 6, 8), true, ((mkRat (10549) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [33, 135, 8, 126, 1, 50, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (156711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [33, 24, 133, 113, 33], ⟨areaIndex (0, 3, 8), false, ((mkRat (9767) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [33, 24, 133, 113, 1, 50, 13], ⟨areaIndex (1, 4, 8), true, ((mkRat (237977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [33, 24, 133, 113, 64, 19], ⟨areaIndex (4, 7, 8), true, ((mkRat (8147) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [33, 24, 133, 113, 130, 136], ⟨areaIndex (7, 8, 9), true, ((mkRat (141439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [36, 138, 9, 123, 3, 134, 16], ⟨areaIndex (2, 3, 6), true, ((mkRat (128481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [41, 142, 24, 120, 5, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (236587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [41, 27, 136, 124, 5, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (236971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [42, 143, 26, 24, 11, 127, 117], ⟨areaIndex (1, 6, 8), true, ((mkRat (27741) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [43, 143, 28, 27, 139, 127, 147], ⟨areaIndex (1, 6, 9), true, ((mkRat (21189) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [144, 17, 121], ⟨areaIndex (2, 3, 4), true, ((mkRat (10571) 25000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [24, 26, 143], ⟨areaIndex (3, 7, 9), true, ((mkRat (327439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [124, 145, 26, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (28281) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [19, 11, 135, 50, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (51111) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [149, 1, 50, 4, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (94387) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [17, 64, 137, 4, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (6587) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [151, 146, 28, 5, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (70769) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [24, 130, 150, 133, 33], ⟨areaIndex (7, 8, 9), true, ((mkRat (17879) 125000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [19, 9, 24, 154, 151, 8, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (89173) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [19, 128, 64, 11, 65, 139, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (30323) 100000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [131, 17, 11, 4, 157, 153, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (170299) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [8, 151, 133, 152, 9, 19, 32], ⟨areaIndex (6, 7, 8), true, ((mkRat (146671) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [131, 27, 5, 14, 1, 150, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (241321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [11, 157, 159], ⟨areaIndex (0, 1, 3), true, ((mkRat (88329) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [151, 5, 140], ⟨areaIndex (0, 4, 8), true, ((mkRat (150307) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [8, 9, 160], ⟨areaIndex (0, 7, 8), true, ((mkRat (332671) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [144, 17, 152], ⟨areaIndex (2, 3, 4), true, ((mkRat (17037) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [41, 151, 24], ⟨areaIndex (4, 7, 8), false, ((mkRat (573009) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 155, 27], ⟨areaIndex (3, 7, 9), false, ((mkRat (143219) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [24, 23, 160], ⟨areaIndex (3, 6, 7), true, ((mkRat (332671) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [24, 26, 156], ⟨areaIndex (3, 7, 9), true, ((mkRat (41129) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 156], ⟨areaIndex (4, 7, 8), true, ((mkRat (41129) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [62, 11, 157, 159, 64, 13, 19], ⟨areaIndex (4, 6, 7), true, ((mkRat (25849) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [62, 11, 157, 159, 163, 141, 151], ⟨areaIndex (4, 6, 8), true, ((mkRat (42609) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [33, 168, 8, 157, 1, 50, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (31351) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [33, 24, 164, 145, 33], ⟨areaIndex (0, 3, 8), false, ((mkRat (97139) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [33, 24, 164, 145, 1, 50, 13], ⟨areaIndex (1, 4, 8), true, ((mkRat (239143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [33, 24, 164, 145, 161, 169], ⟨areaIndex (7, 8, 9), true, ((mkRat (14473) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [36, 172, 9, 154, 3, 165, 16], ⟨areaIndex (2, 3, 6), true, ((mkRat (32253) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [41, 170, 24, 151, 5, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (237201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [41, 27, 169, 155, 5, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (118661) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [167, 176, 26, 24, 11, 158, 148], ⟨areaIndex (1, 6, 8), true, ((mkRat (139549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [166, 176, 28, 27, 173, 158, 180], ⟨areaIndex (1, 6, 9), true, ((mkRat (8523) 50000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [177, 17, 152], ⟨areaIndex (2, 3, 4), true, ((mkRat (53307) 125000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [24, 26, 176], ⟨areaIndex (3, 7, 9), true, ((mkRat (33073) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [155, 178, 26, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (141613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [19, 11, 168, 50, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (205511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [182, 1, 50, 4, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (94557) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [17, 64, 171, 4, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (16479) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [184, 179, 28, 5, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (70827) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [24, 161, 183, 164, 33], ⟨areaIndex (7, 8, 9), true, ((mkRat (2907) 20000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [19, 9, 24, 187, 184, 8, 166], ⟨areaIndex (0, 3, 6), true, ((mkRat (178413) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [19, 159, 64, 11, 65, 173, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (75959) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [162, 17, 11, 4, 190, 186, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (42639) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [8, 184, 164, 185, 9, 19, 32], ⟨areaIndex (6, 7, 8), true, ((mkRat (73799) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [162, 27, 5, 14, 1, 183, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (241929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [11, 190, 192], ⟨areaIndex (0, 1, 3), true, ((mkRat (441969) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [184, 5, 174], ⟨areaIndex (0, 4, 8), true, ((mkRat (604091) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [8, 9, 193], ⟨areaIndex (0, 7, 8), true, ((mkRat (166799) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [177, 17, 185], ⟨areaIndex (2, 3, 4), true, ((mkRat (427523) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [41, 184, 24], ⟨areaIndex (4, 7, 8), false, ((mkRat (572801) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 188, 27], ⟨areaIndex (3, 7, 9), false, ((mkRat (14319) 25000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [24, 23, 193], ⟨areaIndex (3, 6, 7), true, ((mkRat (166799) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [24, 26, 189], ⟨areaIndex (3, 7, 9), true, ((mkRat (6627) 20000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 189], ⟨areaIndex (4, 7, 8), true, ((mkRat (6627) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [62, 11, 190, 192, 64, 13, 19], ⟨areaIndex (4, 6, 7), true, ((mkRat (413711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [62, 11, 190, 192, 196, 175, 184], ⟨areaIndex (4, 6, 8), true, ((mkRat (213759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [33, 201, 8, 190, 1, 50, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (156769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [33, 24, 197, 178, 33], ⟨areaIndex (0, 3, 8), false, ((mkRat (15149) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [33, 24, 197, 178, 1, 50, 13], ⟨areaIndex (1, 4, 8), true, ((mkRat (239541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [33, 24, 197, 178, 194, 202], ⟨areaIndex (7, 8, 9), true, ((mkRat (5839) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [36, 205, 9, 187, 3, 198, 16], ⟨areaIndex (2, 3, 6), true, ((mkRat (25837) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [41, 203, 24, 184, 5, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (23739) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [41, 27, 202, 188, 5, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (237427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [200, 209, 26, 24, 11, 191, 181], ⟨areaIndex (1, 6, 8), true, ((mkRat (139811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [199, 209, 28, 27, 206, 191, 213], ⟨areaIndex (1, 6, 9), true, ((mkRat (170763) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [210, 17, 185], ⟨areaIndex (2, 3, 4), true, ((mkRat (26731) 62500))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [24, 26, 209], ⟨areaIndex (3, 7, 9), true, ((mkRat (13279) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [188, 211, 26, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (35419) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [19, 11, 201, 50, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (51471) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [215, 1, 50, 4, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (189231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [17, 64, 204, 4, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (131861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [217, 212, 28, 5, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (17711) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [24, 194, 216, 197, 33], ⟨areaIndex (7, 8, 9), true, ((mkRat (36551) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [19, 9, 24, 220, 217, 8, 199], ⟨areaIndex (0, 3, 6), true, ((mkRat (89249) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [19, 192, 64, 11, 65, 206, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (304027) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [195, 17, 11, 4, 223, 219, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (170657) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [8, 217, 197, 218, 9, 19, 32], ⟨areaIndex (6, 7, 8), true, ((mkRat (73961) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [195, 27, 5, 14, 1, 216, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (4843) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [11, 223, 225], ⟨areaIndex (0, 1, 3), true, ((mkRat (88431) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [217, 5, 207], ⟨areaIndex (0, 4, 8), true, ((mkRat (605081) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [8, 9, 226], ⟨areaIndex (0, 7, 8), true, ((mkRat (166961) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [210, 17, 218], ⟨areaIndex (2, 3, 4), true, ((mkRat (428069) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [41, 217, 24], ⟨areaIndex (4, 7, 8), false, ((mkRat (286369) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 221, 27], ⟨areaIndex (3, 7, 9), false, ((mkRat (286363) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [24, 23, 226], ⟨areaIndex (3, 6, 7), true, ((mkRat (166961) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [24, 26, 222], ⟨areaIndex (3, 7, 9), true, ((mkRat (83051) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 222], ⟨areaIndex (4, 7, 8), true, ((mkRat (83051) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [62, 11, 223, 225, 64, 13, 19], ⟨areaIndex (4, 6, 7), true, ((mkRat (413761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [62, 11, 223, 225, 229, 208, 217], ⟨areaIndex (4, 6, 8), true, ((mkRat (214007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [33, 234, 8, 223, 1, 50, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (78393) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [33, 24, 230, 211, 33], ⟨areaIndex (0, 3, 8), false, ((mkRat (121111) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [33, 24, 230, 211, 1, 50, 13], ⟨areaIndex (1, 4, 8), true, ((mkRat (9587) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [33, 24, 230, 211, 227, 235], ⟨areaIndex (7, 8, 9), true, ((mkRat (36607) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [36, 238, 9, 220, 3, 231, 16], ⟨areaIndex (2, 3, 6), true, ((mkRat (32311) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [41, 236, 24, 217, 5, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (237447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [41, 27, 235, 221, 5, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (237457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [233, 242, 26, 24, 11, 224, 214], ⟨areaIndex (1, 6, 8), true, ((mkRat (69947) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [232, 242, 28, 27, 239, 224, 246], ⟨areaIndex (1, 6, 9), true, ((mkRat (10679) 62500))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [243, 17, 218], ⟨areaIndex (2, 3, 4), true, ((mkRat (13379) 31250))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [24, 26, 242], ⟨areaIndex (3, 7, 9), true, ((mkRat (83107) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [221, 244, 26, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (28339) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [19, 11, 234, 50, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (103007) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [248, 1, 50, 4, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (189271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [17, 64, 237, 4, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (52749) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [250, 245, 28, 5, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (141699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [24, 227, 249, 230, 33], ⟨areaIndex (7, 8, 9), true, ((mkRat (14651) 100000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [19, 9, 24, 253, 250, 8, 232], ⟨areaIndex (0, 3, 6), true, ((mkRat (44631) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [19, 225, 64, 11, 65, 239, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (30411) 100000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [228, 17, 11, 4, 256, 252, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (85351) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [8, 250, 230, 251, 9, 19, 32], ⟨areaIndex (6, 7, 8), true, ((mkRat (29607) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [228, 27, 5, 14, 1, 249, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (757) 3125))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [11, 256, 258], ⟨areaIndex (0, 1, 3), true, ((mkRat (221113) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [250, 5, 240], ⟨areaIndex (0, 4, 8), true, ((mkRat (37839) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [8, 9, 259], ⟨areaIndex (0, 7, 8), true, ((mkRat (66807) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [243, 17, 251], ⟨areaIndex (2, 3, 4), true, ((mkRat (214129) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [41, 250, 24], ⟨areaIndex (4, 7, 8), false, ((mkRat (572719) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 254, 27], ⟨areaIndex (3, 7, 9), false, ((mkRat (114543) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [24, 23, 259], ⟨areaIndex (3, 6, 7), true, ((mkRat (66807) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [24, 26, 255], ⟨areaIndex (3, 7, 9), true, ((mkRat (33251) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 255], ⟨areaIndex (4, 7, 8), true, ((mkRat (33251) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [62, 11, 256, 258, 64, 13, 19], ⟨areaIndex (4, 6, 7), true, ((mkRat (413783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [62, 11, 256, 258, 262, 241, 250], ⟨areaIndex (4, 6, 8), true, ((mkRat (214089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [33, 267, 8, 256, 1, 50, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (156791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [33, 24, 263, 244, 33], ⟨areaIndex (0, 3, 8), false, ((mkRat (484331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [33, 24, 263, 244, 1, 50, 13], ⟨areaIndex (1, 4, 8), true, ((mkRat (5993) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [33, 24, 263, 244, 260, 268], ⟨areaIndex (7, 8, 9), true, ((mkRat (146591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [36, 271, 9, 253, 3, 264, 16], ⟨areaIndex (2, 3, 6), true, ((mkRat (8079) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [41, 269, 24, 250, 5, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (29683) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [41, 27, 268, 254, 5, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (237467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [266, 275, 26, 24, 11, 257, 247], ⟨areaIndex (1, 6, 8), true, ((mkRat (34981) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [265, 275, 28, 27, 272, 257, 279], ⟨areaIndex (1, 6, 9), true, ((mkRat (85451) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [276, 17, 251], ⟨areaIndex (2, 3, 4), true, ((mkRat (214139) 500000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [24, 26, 275], ⟨areaIndex (3, 7, 9), true, ((mkRat (332591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [254, 277, 26, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (141701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [19, 11, 267, 50, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (10303) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [281, 1, 50, 4, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (37857) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [17, 64, 270, 4, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (52751) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [283, 278, 28, 5, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (70851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [24, 260, 282, 263, 33], ⟨areaIndex (7, 8, 9), true, ((mkRat (146621) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [19, 9, 24, 286, 283, 8, 265], ⟨areaIndex (0, 3, 6), true, ((mkRat (178533) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [19, 258, 64, 11, 65, 272, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (152073) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [261, 17, 11, 4, 289, 285, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (85359) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [8, 283, 263, 284, 9, 19, 32], ⟨areaIndex (6, 7, 8), true, ((mkRat (5923) 40000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [261, 27, 5, 14, 1, 282, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (7571) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [11, 289, 291], ⟨areaIndex (0, 1, 3), true, ((mkRat (442251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [283, 5, 273], ⟨areaIndex (0, 4, 8), true, ((mkRat (605543) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [8, 9, 292], ⟨areaIndex (0, 7, 8), true, ((mkRat (13363) 40000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [276, 17, 284], ⟨areaIndex (2, 3, 4), true, ((mkRat (107081) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [41, 283, 24], ⟨areaIndex (4, 7, 8), false, ((mkRat (572713) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 287, 27], ⟨areaIndex (3, 7, 9), false, ((mkRat (71589) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [24, 23, 292], ⟨areaIndex (3, 6, 7), true, ((mkRat (13363) 40000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [24, 26, 288], ⟨areaIndex (3, 7, 9), true, ((mkRat (332621) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 288], ⟨areaIndex (4, 7, 8), true, ((mkRat (332621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [62, 11, 289, 291, 64, 13, 19], ⟨areaIndex (4, 6, 7), true, ((mkRat (413791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [62, 11, 289, 291, 295, 274, 283], ⟨areaIndex (4, 6, 8), true, ((mkRat (214117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [33, 300, 8, 289, 1, 50, 13], ⟨areaIndex (1, 4, 6), true, ((mkRat (156793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [33, 24, 296, 277, 33], ⟨areaIndex (0, 3, 8), false, ((mkRat (484291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [33, 24, 296, 277, 1, 50, 13], ⟨areaIndex (1, 4, 8), true, ((mkRat (47947) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [33, 24, 296, 277, 293, 301], ⟨areaIndex (7, 8, 9), true, ((mkRat (146649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [36, 304, 9, 286, 3, 297, 16], ⟨areaIndex (2, 3, 6), true, ((mkRat (16159) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [41, 302, 24, 283, 3, 4, 85], ⟨areaIndex (0, 2, 8), true, ((mkRat (17801) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [41, 302, 24, 283, 5, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (237469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [41, 27, 301, 287, 5, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (23747) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [299, 308, 26, 24, 11, 290, 280], ⟨areaIndex (1, 6, 8), true, ((mkRat (139937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [298, 308, 28, 27, 305, 290, 313], ⟨areaIndex (1, 6, 9), true, ((mkRat (85459) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [309, 17, 284], ⟨areaIndex (2, 3, 4), true, ((mkRat (107083) 250000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [24, 26, 308], ⟨areaIndex (3, 7, 9), true, ((mkRat (332649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [287, 311, 26, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (70851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [19, 11, 300, 50, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (51519) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [315, 1, 50, 4, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (18929) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [17, 64, 303, 4, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (131879) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [317, 312, 28, 5, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (141703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [24, 293, 316, 296, 33], ⟨areaIndex (7, 8, 9), true, ((mkRat (7333) 50000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [19, 9, 24, 320, 317, 8, 298], ⟨areaIndex (0, 3, 6), true, ((mkRat (35707) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [19, 291, 64, 11, 65, 305, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (152079) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [294, 17, 11, 4, 323, 319, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (170723) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [8, 317, 296, 318, 9, 19, 32], ⟨areaIndex (6, 7, 8), true, ((mkRat (18511) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [294, 27, 5, 14, 1, 316, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (60571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [11, 323, 325], ⟨areaIndex (0, 1, 3), true, ((mkRat (221129) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [317, 5, 306], ⟨areaIndex (0, 4, 8), true, ((mkRat (37849) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [8, 9, 326], ⟨areaIndex (0, 7, 8), true, ((mkRat (41761) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [309, 17, 318], ⟨areaIndex (2, 3, 4), true, ((mkRat (107087) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [41, 317, 24], ⟨areaIndex (4, 7, 8), false, ((mkRat (71589) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 321, 27], ⟨areaIndex (3, 7, 9), false, ((mkRat (572711) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [24, 23, 326], ⟨areaIndex (3, 6, 7), true, ((mkRat (41761) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [24, 26, 322], ⟨areaIndex (3, 7, 9), true, ((mkRat (16633) 50000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 322], ⟨areaIndex (4, 7, 8), true, ((mkRat (16633) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [62, 11, 323, 325, 64, 13, 19], ⟨areaIndex (4, 6, 7), true, ((mkRat (206897) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [62, 11, 323, 325, 329, 307, 317], ⟨areaIndex (4, 6, 8), true, ((mkRat (107063) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [33, 24, 330, 311, 33], ⟨areaIndex (0, 3, 8), false, ((mkRat (242139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [33, 24, 330, 311, 327, 335], ⟨areaIndex (7, 8, 9), true, ((mkRat (14667) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 2, false⟩, [36, 338, 9, 320, 4, 310], ⟨areaIndex (0, 2, 6), true, ((mkRat (98799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [36, 338, 9, 320, 3, 331, 16], ⟨areaIndex (2, 3, 6), true, ((mkRat (64637) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [41, 336, 24, 317, 5, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (23747) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [333, 340, 26, 24, 11, 324, 314], ⟨areaIndex (1, 6, 8), true, ((mkRat (139941) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [342, 17, 318], ⟨areaIndex (2, 3, 4), true, ((mkRat (8567) 20000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [24, 26, 340], ⟨areaIndex (3, 7, 9), true, ((mkRat (33267) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [321, 343, 26, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (141703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [19, 11, 334, 50, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (206081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [345, 1, 50, 4, 32], ⟨areaIndex (1, 2, 4), true, ((mkRat (47323) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [17, 64, 337, 4, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (3297) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [24, 327, 346, 330, 33], ⟨areaIndex (7, 8, 9), true, ((mkRat (146673) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [19, 9, 24, 350, 347, 8, 332], ⟨areaIndex (0, 3, 6), true, ((mkRat (22317) 125000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [328, 17, 11, 4, 352, 349, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (6829) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [8, 347, 330, 348, 9, 19, 32], ⟨areaIndex (6, 7, 8), true, ((mkRat (148093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [11, 352, 353], ⟨areaIndex (0, 1, 3), true, ((mkRat (442261) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [344, 353, 9], ⟨areaIndex (0, 1, 8), true, ((mkRat (201833) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [345, 31, 32], ⟨areaIndex (0, 2, 4), false, ((mkRat (770073) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [347, 5, 339], ⟨areaIndex (0, 4, 8), true, ((mkRat (302799) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [8, 9, 354], ⟨areaIndex (0, 7, 8), true, ((mkRat (334093) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [342, 17, 348], ⟨areaIndex (2, 3, 4), true, ((mkRat (85671) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [360, 40, 19], ⟨areaIndex (2, 3, 7), true, ((mkRat (223793) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [24, 23, 354], ⟨areaIndex (3, 6, 7), true, ((mkRat (334093) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [24, 26, 351], ⟨areaIndex (3, 7, 9), true, ((mkRat (332673) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 351], ⟨areaIndex (4, 7, 8), true, ((mkRat (332673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [62, 11, 352, 353, 64, 13, 19], ⟨areaIndex (4, 6, 7), true, ((mkRat (82759) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 357 (0, 2, 4) true, [((mkRat (770073) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 355 (0, 1, 3) false, [((mkRat (-442261) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 62 (0, 1, 3) false, [((mkRat (104667) 125000), []), (-1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 361 (2, 3, 7) true, [((mkRat (-223793) 1000000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 360 (2, 3, 4) true, [((mkRat (114329) 200000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 19 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 50 (1, 3, 4) true, [((mkRat (638913) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 13 (1, 4, 7) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 341 (0, 2, 6) true, [((mkRat (-98799) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 362 (3, 6, 7) false, [((mkRat (-334093) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 365 (4, 6, 7) true, [((mkRat (-82759) 200000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 353 (0, 1, 6) false, [((mkRat (-6829) 40000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 364 (4, 7, 8) false, [((mkRat (-332673) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 347 (3, 4, 8) false, [((mkRat (-1141703) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 356 (0, 1, 8) false, [((mkRat (-201833) 500000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 363 (3, 7, 9) true, [((mkRat (-332673) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 321 (3, 4, 9) false, [((mkRat (-1141703) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 11 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 14 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 17 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 352 (0, 3, 6) true, [((mkRat (-22317) 125000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 358 (0, 4, 8) false, [((mkRat (-302799) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 359 (0, 7, 8) false, [((mkRat (-334093) 1000000), []), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 24 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩],
    [⟨0, 1, false, ((mkRat (770073) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (442261) 1000000))⟩,
    ⟨2, 0, false, ((mkRat (104667) 125000))⟩,
    ⟨3, 3, true, ((mkRat (55533) 500000))⟩,
    ⟨4, 1, false, ((mkRat (95649) 125000))⟩,
    ⟨5, 1, false, ((mkRat (141481) 200000))⟩,
    ⟨6, 2, false, ((mkRat (21929) 100000))⟩,
    ⟨6, 8, true, ((mkRat (883411) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (220537) 250000))⟩,
    ⟨7, 0, false, ((mkRat (797339) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (350433) 500000))⟩,
    ⟨9, 7, true, ((mkRat (139663) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (19631) 31250))⟩,
    ⟨11, 7, false, ((mkRat (133877) 250000))⟩,
    ⟨12, 6, true, ((mkRat (243591) 1000000))⟩,
    ⟨13, 11, false, ((mkRat (312881) 500000))⟩,
    ⟨14, 10, true, ((mkRat (638993) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (18273) 50000))⟩,
    ⟨15, 0, true, ((mkRat (90053) 200000))⟩,
    ⟨16, 12, false, ((mkRat (157443) 250000))⟩,
    ⟨17, 13, false, ((mkRat (895381) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (372263) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (635083) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (40607) 200000))⟩,
    ⟨20, 7, false, ((mkRat (490559) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (704039) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (355597) 1000000))⟩,
    ⟨23, 7, true, ((mkRat (214607) 1000000))⟩,
    ⟨24, 10, true, ((mkRat (161547) 250000))⟩,
    ⟨25, 10, true, ((mkRat (41059) 62500))⟩,
    ⟨26, 1, false, ((mkRat (350433) 500000))⟩,
    ⟨27, 1, true, ((mkRat (84819) 200000))⟩,
    ⟨27, 2, true, ((mkRat (33173) 250000))⟩,
    ⟨3, 3, true, ((mkRat (33173) 250000))⟩,
    ⟨5, 1, false, ((mkRat (694941) 1000000))⟩,
    ⟨6, 2, false, ((mkRat (199823) 1000000))⟩,
    ⟨6, 3, false, ((mkRat (199823) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (932869) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (932869) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (344293) 500000))⟩,
    ⟨10, 6, false, ((mkRat (307397) 500000))⟩,
    ⟨28, 10, false, ((mkRat (223193) 250000))⟩,
    ⟨13, 11, false, ((mkRat (616431) 1000000))⟩,
    ⟨14, 10, true, ((mkRat (679643) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (201651) 500000))⟩,
    ⟨15, 0, true, ((mkRat (452149) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (616431) 1000000))⟩,
    ⟨17, 13, false, ((mkRat (223193) 250000))⟩,
    ⟨18, 12, true, ((mkRat (201651) 500000))⟩,
    ⟨19, 7, true, ((mkRat (264807) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (52723) 125000))⟩,
    ⟨21, 13, true, ((mkRat (46189) 62500))⟩,
    ⟨22, 6, true, ((mkRat (78837) 200000))⟩,
    ⟨25, 10, true, ((mkRat (8879) 12500))⟩,
    ⟨25, 11, false, ((mkRat (598883) 1000000))⟩,
    ⟨26, 1, false, ((mkRat (344293) 500000))⟩,
    ⟨27, 1, true, ((mkRat (465411) 1000000))⟩,
    ⟨27, 2, true, ((mkRat (135059) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (465411) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (135059) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (680671) 1000000))⟩,
    ⟨6, 2, false, ((mkRat (98817) 500000))⟩,
    ⟨6, 3, false, ((mkRat (98817) 500000))⟩,
    ⟨6, 8, true, ((mkRat (37497) 40000))⟩,
    ⟨6, 9, true, ((mkRat (37497) 40000))⟩,
    ⟨8, 0, false, ((mkRat (343603) 500000))⟩,
    ⟨10, 6, false, ((mkRat (613739) 1000000))⟩,
    ⟨28, 10, false, ((mkRat (892479) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (406409) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (615381) 1000000))⟩,
    ⟨17, 13, false, ((mkRat (892479) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (406409) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (35463) 125000))⟩,
    ⟨20, 0, true, ((mkRat (493219) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (16049) 40000))⟩,
    ⟨21, 13, true, ((mkRat (191687) 250000))⟩,
    ⟨22, 6, true, ((mkRat (85173) 200000))⟩,
    ⟨25, 10, true, ((mkRat (71507) 100000))⟩,
    ⟨25, 11, false, ((mkRat (29783) 50000))⟩],
    [((mkRat (493219) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (680671) 1000000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85173) 200000), (mkRat (613739) 1000000)), ((mkRat (35463) 125000), (mkRat (16049) 40000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (71507) 100000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (29783) 50000)), ((mkRat (406409) 1000000), (mkRat (615381) 1000000)), ((mkRat (191687) 250000), (mkRat (892479) 1000000))]⟩⟩

def mmpm_node_rpmmpmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-81204153237) 500000000000)),
    .box (0, 3, 8) true ((mkRat (-115012402657) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-322563895723) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-6931385967) 20000000000)),
    .box (0, 4, 8) false ((mkRat (-14933683289) 25000000000)),
    .box (0, 4, 9) false ((mkRat (-115012402657) 500000000000)),
    .box (0, 6, 9) true ((mkRat (-15924979059) 200000000000)),
    .box (0, 7, 8) false ((mkRat (-298657979) 4000000000)),
    .box (0, 7, 9) true ((mkRat (-1033877439) 10000000000)),
    .box (0, 8, 9) true ((mkRat (-1817206459) 10000000000)),
    .box (1, 2, 8) true ((mkRat (-14679853041) 50000000000)),
    .box (1, 2, 9) true ((mkRat (-39538303127) 125000000000)),
    .box (1, 3, 8) true ((mkRat (-1732031251) 25000000000)),
    .box (1, 3, 9) true ((mkRat (-69627116737) 250000000000)),
    .box (1, 6, 7) true ((mkRat (-6885231591) 25000000000)),
    .box (1, 6, 8) true ((mkRat (-1250346699) 100000000000)),
    .box (1, 6, 9) true ((mkRat (-150099406059) 1000000000000)),
    .box (1, 7, 8) false ((mkRat (-10759869221) 50000000000)),
    .box (1, 8, 9) true ((mkRat (-47041608127) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-230709584133) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-24026413419) 250000000000)),
    .box (2, 6, 7) false ((mkRat (900983759) 62500000000)),
    .box (2, 6, 8) false ((mkRat (2190474943) 125000000000)),
    .box (2, 7, 9) true ((mkRat (-26493223809) 125000000000)),
    .box (2, 8, 9) true ((mkRat (-26454904031) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-4526491329) 200000000000)),
    .box (3, 6, 9) false ((mkRat (-86003082723) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-12566311569) 200000000000)),
    .box (4, 6, 9) true ((mkRat (-5590385433) 200000000000)),
    .box (6, 7, 8) false ((mkRat (10850846773) 200000000000)),
    .box (6, 7, 9) true ((mkRat (-3675475149) 50000000000)),
    .box (6, 8, 9) true ((mkRat (-36719548843) 1000000000000)),
    .capacity ⟨(0, 2, 7), [6], 8, ((2, 7, 8), false)⟩ true ((mkRat (680671) 1000000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (493219) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (42008941887) 200000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (465411) 1000000))),
    (.floor (0, 2, 7) true, ((mkRat (17451516267) 40000000000))),
    (.floor (0, 2, 8) true, ((mkRat (189147219099) 1000000000000))),
    (.floor (0, 2, 9) true, ((mkRat (89213238357) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (240235200511) 250000000000))),
    (.floor (0, 3, 7) true, ((mkRat (739791) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (115012402657) 500000000000))),
    (.floor (0, 3, 9) true, ((mkRat (322563895723) 500000000000))),
    (.floor (0, 4, 6) false, ((mkRat (6931385967) 20000000000))),
    (.floor (0, 4, 7) false, ((mkRat (739791) 1000000))),
    (.floor (0, 4, 8) false, ((mkRat (14933683289) 25000000000))),
    (.floor (0, 4, 9) false, ((mkRat (115012402657) 500000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (7449722609) 31250000000))),
    (.floor (1, 3, 4) true, ((mkRat (94728776187) 250000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (7091560321) 10000000000))),
    (.floor (1, 4, 6) false, ((mkRat (171832324689) 1000000000000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.floor (1, 4, 8) false, ((mkRat (118016858397) 500000000000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (384567494183) 1000000000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (343603) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (33953817651) 250000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (67261866207) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (981759066519) 1000000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (68741619793) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (34935692677) 40000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (837589806869) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (34935692677) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (837589806869) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (3609784959) 6250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (864941) 1000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (223393490923) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (18746180849) 31250000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (235419630587) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (864941) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (748122933481) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (513421193131) 1000000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (513421193131) 1000000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (50437304533) 250000000000)))], #[⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [8, 17, 10, 12, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (201873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [20, 56, 21, 8, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (120677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [32, 0, 20, 11, 40], ⟨areaIndex (1, 3, 9), true, ((mkRat (9241) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [31, 56, 57, 9, 40], ⟨areaIndex (3, 6, 7), true, ((mkRat (324571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [33, 11, 34, 9, 53], ⟨areaIndex (0, 3, 8), true, ((mkRat (250861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [33, 58, 34, 22, 53], ⟨areaIndex (1, 3, 8), true, ((mkRat (182019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [31, 34, 32, 33, 53], ⟨areaIndex (3, 4, 8), true, ((mkRat (28511) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 1, 24, 8, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (5951) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [62, 15, 36, 8, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (29169) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [64, 24, 35, 63, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (12717) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [31, 36, 62, 35, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (151531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [31, 26, 35, 22, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (29207) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [19, 56, 28, 0, 23, 3, 40], ⟨areaIndex (1, 2, 6), true, ((mkRat (112017) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [21, 13, 59, 1, 22, 12, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (175581) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 4 7 9), [35, 2, 26, 12, 65, 16, 48], ⟨areaIndex (0, 6, 9), true, ((mkRat (137037) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [31, 17, 33, 12, 62, 16, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (53577) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 7 8 9), [33, 70, 34, 16, 67, 17, 41], ⟨areaIndex (7, 8, 9), true, ((mkRat (14127) 100000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [27, 17, 57, 6, 28, 60, 45], ⟨areaIndex (2, 3, 6), true, ((mkRat (1954) 15625))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [12, 61, 17, 63, 14, 21, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (224177) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [16, 61, 18, 21, 17, 22, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (3959) 25000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 28, 21, 4, 71, 19, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (233783) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 35, 8, 26, 1, 67, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (281179) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [21, 71, 76], ⟨areaIndex (0, 1, 3), true, ((mkRat (541091) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [31, 8, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (195387) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [31, 8, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (195387) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [62, 8, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (53181) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [74, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (331873) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [16, 17, 75], ⟨areaIndex (0, 7, 8), true, ((mkRat (8609) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [73, 68, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (330073) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 65, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (35967) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [73, 28, 57], ⟨areaIndex (2, 3, 4), true, ((mkRat (45941) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [86, 51, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (288469) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [52, 66, 35], ⟨areaIndex (3, 7, 9), false, ((mkRat (62949) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 34, 72], ⟨areaIndex (3, 7, 9), true, ((mkRat (32727) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [37, 21, 71, 76, 8, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (124409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 21, 71, 76, 79, 85, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (123193) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [37, 21, 71, 76, 82, 25, 62], ⟨areaIndex (4, 6, 8), true, ((mkRat (242239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 3, false⟩, [42, 33, 83, 81, 3, 87], ⟨areaIndex (2, 3, 8), true, ((mkRat (97727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [42, 33, 83, 81, 77, 89], ⟨areaIndex (7, 8, 9), true, ((mkRat (6359) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [45, 92, 17, 12, 8, 81], ⟨areaIndex (0, 3, 6), true, ((mkRat (216719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [45, 92, 17, 12, 3, 86, 93], ⟨areaIndex (2, 3, 6), true, ((mkRat (135639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [45, 92, 17, 12, 80, 31, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (71773) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [48, 35, 26, 65, 78, 8, 80], ⟨areaIndex (0, 3, 9), true, ((mkRat (683237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 2, 3, false⟩, [48, 35, 26, 65, 84, 86, 87], ⟨areaIndex (2, 3, 9), true, ((mkRat (33271) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 1, 4, true⟩, [50, 33, 30, 93, 19, 63, 85], ⟨areaIndex (1, 4, 8), true, ((mkRat (138387) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [51, 91, 29, 28, 4, 79], ⟨areaIndex (0, 4, 6), true, ((mkRat (174593) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 35, 89, 66, 63, 85], ⟨areaIndex (1, 4, 9), true, ((mkRat (52813) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [52, 35, 89, 66, 21, 23, 69], ⟨areaIndex (1, 6, 9), true, ((mkRat (7191) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [88, 94, 34, 33, 3, 5, 7], ⟨areaIndex (0, 2, 8), true, ((mkRat (102561) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, false⟩, [88, 94, 34, 33, 80, 98], ⟨areaIndex (0, 3, 8), true, ((mkRat (135253) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [88, 94, 34, 33, 21, 69, 103], ⟨areaIndex (1, 6, 8), true, ((mkRat (1567) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 3, false⟩, [88, 94, 34, 33, 87, 99], ⟨areaIndex (2, 3, 8), true, ((mkRat (22943) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [88, 94, 34, 33, 31, 66], ⟨areaIndex (3, 4, 8), true, ((mkRat (156147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [88, 94, 34, 33, 52, 55], ⟨areaIndex (4, 7, 8), false, ((mkRat (63633) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [109, 94, 36, 35, 23, 69, 106], ⟨areaIndex (1, 6, 9), true, ((mkRat (196951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [109, 94, 36, 35, 31, 108], ⟨areaIndex (3, 4, 9), true, ((mkRat (155311) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [21, 95, 76], ⟨areaIndex (0, 1, 3), true, ((mkRat (271751) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [92, 101, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (27377) 40000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 102, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (145813) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [96, 28, 90], ⟨areaIndex (2, 3, 4), true, ((mkRat (477457) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [107, 30, 33], ⟨areaIndex (2, 3, 7), true, ((mkRat (60143) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [52, 108, 33], ⟨areaIndex (4, 7, 8), false, ((mkRat (15593) 31250))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 34, 94], ⟨areaIndex (3, 7, 9), true, ((mkRat (13799) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [80, 1, 79, 112, 40], ⟨areaIndex (0, 1, 7), true, ((mkRat (506699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 79, 4, 80, 40], ⟨areaIndex (0, 2, 7), true, ((mkRat (444533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [8, 17, 105, 101, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (54867) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [63, 121, 21, 8, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (125839) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [108, 80, 33, 8, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (282579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [111, 123, 34, 8, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (159093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [124, 22, 33, 63, 52], ⟨areaIndex (1, 3, 8), true, ((mkRat (24769) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [115, 33, 116, 124, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (61651) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 7, 8⟩), [124, 97, 122, 33, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (107601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 1, 114, 8, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (98689) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [111, 79, 35, 8, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (56341) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [124, 129, 36, 8, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (160203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [130, 114, 35, 128, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (111521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [118, 119, 26, 80, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (143063) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 132, 118, 83, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (166483) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [31, 17, 33, 101, 124, 16, 117], ⟨areaIndex (0, 3, 6), true, ((mkRat (112041) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [115, 17, 122, 104, 28, 123, 45], ⟨areaIndex (2, 3, 6), true, ((mkRat (146023) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [101, 125, 17, 128, 113, 21, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (61683) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [16, 125, 83, 21, 17, 22, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (42347) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 76, 79, 21, 80, 23, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (94021) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [112, 28, 21, 4, 134, 19, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (245463) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [112, 35, 8, 26, 1, 118, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (148897) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [40, 112, 38], ⟨areaIndex (1, 3, 4), false, ((mkRat (574073) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [136, 101, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (344459) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [16, 17, 137], ⟨areaIndex (0, 7, 8), true, ((mkRat (88847) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 131, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (297521) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [135, 28, 122], ⟨areaIndex (2, 3, 4), true, ((mkRat (490701) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [145, 50, 31], ⟨areaIndex (2, 4, 7), true, ((mkRat (713861) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [145, 51, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (3997) 12500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [52, 124, 33], ⟨areaIndex (4, 7, 8), false, ((mkRat (49603) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [52, 130, 35], ⟨areaIndex (3, 7, 9), false, ((mkRat (12373) 25000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [33, 127, 137], ⟨areaIndex (3, 6, 7), true, ((mkRat (369989) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 34, 133], ⟨areaIndex (3, 7, 9), true, ((mkRat (352483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [37, 21, 134, 139, 8, 128], ⟨areaIndex (3, 4, 6), true, ((mkRat (51753) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 21, 134, 139, 79, 144, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (252321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [37, 21, 134, 139, 142, 100, 124], ⟨areaIndex (4, 6, 8), true, ((mkRat (269167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [42, 150, 16, 134, 1, 128, 144], ⟨areaIndex (1, 4, 6), true, ((mkRat (44401) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 7, false⟩, [42, 33, 143, 123, 120, 50], ⟨areaIndex (2, 7, 8), false, ((mkRat (221033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [42, 33, 143, 123, 79, 31], ⟨areaIndex (4, 7, 8), true, ((mkRat (91403) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [42, 33, 143, 123, 140, 151], ⟨areaIndex (7, 8, 9), true, ((mkRat (5473) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [45, 154, 17, 101, 8, 123], ⟨areaIndex (0, 3, 6), true, ((mkRat (224501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [45, 154, 17, 101, 3, 145, 126], ⟨areaIndex (2, 3, 6), true, ((mkRat (14979) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 7, false⟩, [45, 154, 17, 101, 120, 146, 156], ⟨areaIndex (2, 6, 7), true, ((mkRat (6041) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [45, 154, 17, 101, 80, 31, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (381001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 1, 4, true⟩, [50, 33, 30, 126, 19, 128, 144], ⟨areaIndex (1, 4, 8), true, ((mkRat (284761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [51, 153, 161, 28, 4, 79], ⟨areaIndex (0, 4, 6), true, ((mkRat (355573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [52, 157, 33, 124, 3, 4, 120], ⟨areaIndex (0, 2, 8), true, ((mkRat (4281) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 157, 33, 124, 8, 80], ⟨areaIndex (0, 3, 8), true, ((mkRat (35707) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [52, 157, 33, 124, 40, 44], ⟨areaIndex (0, 4, 8), false, ((mkRat (836671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [52, 157, 33, 124, 42, 79], ⟨areaIndex (0, 7, 8), false, ((mkRat (481933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [52, 35, 151, 130, 40, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (83651) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 35, 151, 130, 128, 144], ⟨areaIndex (1, 4, 9), true, ((mkRat (112783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [149, 158, 34, 33, 21, 138, 110], ⟨areaIndex (1, 6, 8), true, ((mkRat (165727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [149, 158, 34, 33, 31, 130], ⟨areaIndex (3, 4, 8), true, ((mkRat (2508) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [148, 158, 36, 35, 155, 138, 171], ⟨areaIndex (1, 6, 9), true, ((mkRat (2617) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [148, 158, 36, 35, 31, 172], ⟨areaIndex (3, 4, 9), true, ((mkRat (160211) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [21, 159, 139], ⟨areaIndex (0, 1, 3), true, ((mkRat (140741) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [154, 164, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (35887) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [167, 154, 17], ⟨areaIndex (0, 4, 6), false, ((mkRat (59313) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 170, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (298783) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [160, 28, 152], ⟨areaIndex (2, 3, 4), true, ((mkRat (100311) 200000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 34, 158], ⟨areaIndex (3, 7, 9), true, ((mkRat (22571) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [80, 1, 79, 175, 40], ⟨areaIndex (0, 1, 7), true, ((mkRat (32637) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [8, 17, 166, 164, 167], ⟨areaIndex (0, 3, 6), true, ((mkRat (57053) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [128, 182, 21, 8, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (261137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [172, 80, 33, 8, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (287139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [174, 184, 34, 8, 169], ⟨areaIndex (3, 4, 8), true, ((mkRat (161827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [179, 33, 147, 185, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (32879) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 7, 8⟩), [185, 162, 183, 33, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (28719) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 1, 178, 8, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (40263) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [49, 177, 183, 4, 8], ⟨areaIndex (2, 4, 6), false, ((mkRat (169739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [179, 79, 31, 4, 40], ⟨areaIndex (2, 4, 7), true, ((mkRat (182067) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [174, 79, 35, 8, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (35853) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [185, 191, 36, 8, 167], ⟨areaIndex (3, 4, 9), true, ((mkRat (16229) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [192, 178, 35, 188, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (57433) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [180, 181, 26, 80, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (151031) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 194, 180, 143, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (22389) 125000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [179, 17, 183, 165, 28, 184, 167], ⟨areaIndex (2, 3, 6), true, ((mkRat (6179) 40000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 7), [153, 165, 190, 17, 189, 168, 167], ⟨areaIndex (2, 6, 7), true, ((mkRat (112283) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 139, 79, 21, 80, 155, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (77787) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [175, 28, 21, 4, 182, 19, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (250121) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [16, 185, 143, 183, 17, 31, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (175599) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [175, 35, 8, 26, 1, 180, 141], ⟨areaIndex (0, 7, 9), true, ((mkRat (305377) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [40, 175, 38], ⟨areaIndex (1, 3, 4), false, ((mkRat (554611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [16, 17, 200], ⟨areaIndex (0, 7, 8), true, ((mkRat (361599) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 193, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (150433) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [196, 28, 183], ⟨areaIndex (2, 3, 4), true, ((mkRat (127153) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [205, 51, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (337671) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [52, 185, 33], ⟨areaIndex (4, 7, 8), false, ((mkRat (30831) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [52, 192, 35], ⟨areaIndex (3, 7, 9), false, ((mkRat (492833) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [33, 187, 200], ⟨areaIndex (3, 6, 7), true, ((mkRat (15339) 40000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 34, 195], ⟨areaIndex (3, 7, 9), true, ((mkRat (45639) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [37, 21, 182, 199, 8, 188], ⟨areaIndex (3, 4, 6), true, ((mkRat (32969) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 21, 182, 199, 79, 204, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (101801) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [37, 21, 182, 199, 176, 163, 185], ⟨areaIndex (4, 6, 8), true, ((mkRat (277883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [42, 209, 16, 182, 1, 188, 204], ⟨areaIndex (1, 4, 6), true, ((mkRat (180283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [42, 33, 203, 184, 79, 31], ⟨areaIndex (4, 7, 8), true, ((mkRat (370547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [42, 33, 203, 184, 201, 210], ⟨areaIndex (7, 8, 9), true, ((mkRat (183679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [167, 213, 17, 164, 8, 184], ⟨areaIndex (0, 3, 6), true, ((mkRat (228843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 7, false⟩, [167, 213, 17, 164, 79, 168], ⟨areaIndex (0, 6, 7), false, ((mkRat (181427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [167, 213, 17, 164, 3, 205, 186], ⟨areaIndex (2, 3, 6), true, ((mkRat (77783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [167, 213, 17, 164, 80, 31, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (388491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [51, 212, 197, 28, 4, 79], ⟨areaIndex (0, 4, 6), true, ((mkRat (2237) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [52, 215, 33, 185, 3, 4, 120], ⟨areaIndex (0, 2, 8), true, ((mkRat (43067) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 215, 33, 185, 8, 80], ⟨areaIndex (0, 3, 8), true, ((mkRat (4508) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [52, 215, 33, 185, 40, 44], ⟨areaIndex (0, 4, 8), false, ((mkRat (33451) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [52, 215, 33, 185, 42, 79], ⟨areaIndex (0, 7, 8), false, ((mkRat (478741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [52, 35, 210, 192, 40, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (52263) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 35, 210, 192, 8, 79], ⟨areaIndex (0, 4, 9), true, ((mkRat (72249) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 35, 210, 192, 188, 204], ⟨areaIndex (1, 4, 9), true, ((mkRat (57659) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [208, 216, 34, 33, 21, 198, 173], ⟨areaIndex (1, 6, 8), true, ((mkRat (85401) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [207, 216, 36, 35, 214, 198, 229], ⟨areaIndex (1, 6, 9), true, ((mkRat (6733) 31250))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [21, 217, 199], ⟨areaIndex (0, 1, 3), true, ((mkRat (142991) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [213, 221, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (728803) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 228, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (150659) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [219, 28, 211], ⟨areaIndex (2, 3, 4), true, ((mkRat (256159) 500000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 34, 216], ⟨areaIndex (3, 7, 9), true, ((mkRat (369679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [80, 1, 79, 231, 40], ⟨areaIndex (0, 1, 7), true, ((mkRat (529357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [8, 17, 223, 221, 224], ⟨areaIndex (0, 3, 6), true, ((mkRat (28793) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [188, 237, 21, 8, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (265001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [192, 223, 34, 8, 226], ⟨areaIndex (3, 4, 8), true, ((mkRat (81433) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [234, 33, 206, 239, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (137197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 7, 8⟩), [239, 220, 238, 33, 52], ⟨areaIndex (3, 6, 8), true, ((mkRat (29379) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [234, 1, 188, 4, 40], ⟨areaIndex (1, 2, 4), true, ((mkRat (1197) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 1, 233, 8, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (20271) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [215, 1, 233, 232, 44], ⟨areaIndex (1, 4, 8), true, ((mkRat (290891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [239, 227, 36, 8, 224], ⟨areaIndex (3, 4, 9), true, ((mkRat (81573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [245, 233, 35, 243, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (116107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [235, 236, 26, 80, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (155141) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 247, 235, 203, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (46523) 250000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [234, 17, 238, 222, 28, 223, 224], ⟨areaIndex (2, 3, 6), true, ((mkRat (78647) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 199, 79, 21, 80, 214, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (394361) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [231, 28, 21, 4, 237, 242, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (252751) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [16, 239, 203, 238, 17, 31, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (178773) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [3, 212, 4, 220, 49, 218, 40], ⟨areaIndex (2, 6, 7), true, ((mkRat (15191) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [231, 35, 8, 26, 1, 235, 202], ⟨areaIndex (0, 7, 9), true, ((mkRat (159517) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [40, 231, 38], ⟨areaIndex (1, 3, 4), false, ((mkRat (545611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [21, 237, 251], ⟨areaIndex (0, 1, 3), true, ((mkRat (115219) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [16, 17, 252], ⟨areaIndex (0, 7, 8), true, ((mkRat (364773) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 246, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (302107) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [249, 28, 238], ⟨areaIndex (2, 3, 4), true, ((mkRat (103059) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [259, 51, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (172177) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [52, 239, 33], ⟨areaIndex (4, 7, 8), false, ((mkRat (492257) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [52, 245, 35], ⟨areaIndex (3, 7, 9), false, ((mkRat (491977) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [33, 241, 252], ⟨areaIndex (3, 6, 7), true, ((mkRat (389289) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 34, 248], ⟨areaIndex (3, 7, 9), true, ((mkRat (93023) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [37, 21, 237, 251, 8, 243], ⟨areaIndex (3, 4, 6), true, ((mkRat (265937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 21, 237, 251, 79, 258, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (255563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [37, 21, 237, 251, 232, 244, 239], ⟨areaIndex (4, 6, 8), true, ((mkRat (282367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [42, 263, 16, 237, 1, 243, 258], ⟨areaIndex (1, 4, 6), true, ((mkRat (36283) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [42, 33, 257, 223, 79, 31], ⟨areaIndex (4, 7, 8), true, ((mkRat (373069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [42, 33, 257, 223, 254, 264], ⟨areaIndex (7, 8, 9), true, ((mkRat (303) 1600))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 7, false⟩, [224, 267, 17, 221, 79, 225], ⟨areaIndex (0, 6, 7), false, ((mkRat (88471) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [224, 267, 17, 221, 3, 259, 240], ⟨areaIndex (2, 3, 6), true, ((mkRat (79439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [224, 267, 17, 221, 80, 31, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (196161) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [51, 266, 253, 28, 4, 79], ⟨areaIndex (0, 4, 6), true, ((mkRat (179531) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 269, 33, 239, 8, 80], ⟨areaIndex (0, 3, 8), true, ((mkRat (144799) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [52, 269, 33, 239, 40, 44], ⟨areaIndex (0, 4, 8), false, ((mkRat (6689) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [52, 269, 33, 239, 42, 79], ⟨areaIndex (0, 7, 8), false, ((mkRat (59691) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [52, 35, 264, 245, 40, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (209021) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 35, 264, 245, 8, 79], ⟨areaIndex (0, 4, 9), true, ((mkRat (28989) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 35, 264, 245, 243, 258], ⟨areaIndex (1, 4, 9), true, ((mkRat (116279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [262, 270, 34, 33, 21, 250, 230], ⟨areaIndex (1, 6, 8), true, ((mkRat (34623) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [261, 270, 36, 35, 268, 250, 281], ⟨areaIndex (1, 6, 9), true, ((mkRat (218107) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [267, 274, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (734429) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 280, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (302279) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [272, 28, 265], ⟨areaIndex (2, 3, 4), true, ((mkRat (103563) 200000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 34, 270], ⟨areaIndex (3, 7, 9), true, ((mkRat (3003) 8000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 36, 270], ⟨areaIndex (4, 7, 8), true, ((mkRat (3003) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [8, 17, 275, 274, 276], ⟨areaIndex (0, 3, 6), true, ((mkRat (115623) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [243, 288, 21, 8, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (266469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [245, 275, 34, 8, 278], ⟨areaIndex (3, 4, 8), true, ((mkRat (163397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [285, 33, 260, 290, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (6979) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [285, 1, 243, 4, 40], ⟨areaIndex (1, 2, 4), true, ((mkRat (60311) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 1, 284, 8, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (406477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [287, 1, 284, 283, 44], ⟨areaIndex (1, 4, 8), true, ((mkRat (147077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [290, 279, 36, 8, 276], ⟨areaIndex (3, 4, 9), true, ((mkRat (163533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [295, 284, 35, 293, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (23321) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 254, 286, 257, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (95373) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 251, 79, 21, 80, 268, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (397121) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [256, 28, 21, 4, 288, 292, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (254463) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [16, 290, 257, 289, 17, 31, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (90113) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [3, 266, 4, 273, 49, 271, 40], ⟨areaIndex (2, 6, 7), true, ((mkRat (25257) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [256, 35, 8, 26, 1, 286, 255], ⟨areaIndex (0, 7, 9), true, ((mkRat (81493) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [40, 256, 38], ⟨areaIndex (1, 3, 4), false, ((mkRat (13537) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [21, 288, 299], ⟨areaIndex (0, 1, 3), true, ((mkRat (578709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [16, 17, 300], ⟨areaIndex (0, 7, 8), true, ((mkRat (183113) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 296, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (60521) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [272, 28, 289], ⟨areaIndex (2, 3, 4), true, ((mkRat (518347) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [307, 51, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (173703) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [52, 290, 33], ⟨areaIndex (4, 7, 8), false, ((mkRat (245863) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [52, 295, 35], ⟨areaIndex (3, 7, 9), false, ((mkRat (49159) 100000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 34, 297], ⟨areaIndex (3, 7, 9), true, ((mkRat (188373) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 297], ⟨areaIndex (4, 7, 8), true, ((mkRat (188373) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [37, 21, 288, 299, 8, 293], ⟨areaIndex (3, 4, 6), true, ((mkRat (33353) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 21, 288, 299, 79, 306, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (128087) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [37, 21, 288, 299, 283, 294, 290], ⟨areaIndex (4, 6, 8), true, ((mkRat (11387) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [42, 273, 16, 288, 1, 293, 306], ⟨areaIndex (1, 4, 6), true, ((mkRat (45469) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [42, 33, 305, 275, 302, 311], ⟨areaIndex (7, 8, 9), true, ((mkRat (48171) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 7, false⟩, [276, 315, 17, 274, 79, 277], ⟨areaIndex (0, 6, 7), false, ((mkRat (174901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [276, 315, 17, 274, 3, 307, 291], ⟨areaIndex (2, 3, 6), true, ((mkRat (160313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [276, 315, 17, 274, 80, 31, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (394277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [51, 314, 301, 28, 4, 79], ⟨areaIndex (0, 4, 6), true, ((mkRat (359719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 312, 33, 290, 8, 80], ⟨areaIndex (0, 3, 8), true, ((mkRat (36269) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [52, 312, 33, 290, 40, 44], ⟨areaIndex (0, 4, 8), false, ((mkRat (52253) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [52, 312, 33, 290, 42, 79], ⟨areaIndex (0, 7, 8), false, ((mkRat (119227) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [52, 35, 311, 295, 40, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (209007) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 35, 311, 295, 8, 79], ⟨areaIndex (0, 4, 9), true, ((mkRat (58059) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 35, 311, 295, 293, 306], ⟨areaIndex (1, 4, 9), true, ((mkRat (29169) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [310, 317, 34, 33, 21, 298, 282], ⟨areaIndex (1, 6, 8), true, ((mkRat (87101) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [309, 317, 36, 35, 316, 298, 328], ⟨areaIndex (1, 6, 9), true, ((mkRat (219369) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [315, 321, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (368697) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 327, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (75669) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [319, 28, 313], ⟨areaIndex (2, 3, 4), true, ((mkRat (520137) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 34, 317], ⟨areaIndex (3, 7, 9), true, ((mkRat (94671) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 36, 317], ⟨areaIndex (4, 7, 8), true, ((mkRat (94671) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [8, 17, 322, 321, 323], ⟨areaIndex (0, 3, 6), true, ((mkRat (231733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [293, 335, 21, 8, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (33389) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [295, 322, 34, 8, 325], ⟨areaIndex (3, 4, 8), true, ((mkRat (163651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [332, 33, 308, 337, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (140653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [332, 1, 293, 4, 40], ⟨areaIndex (1, 2, 4), true, ((mkRat (48393) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 1, 331, 8, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (203457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [334, 1, 331, 330, 44], ⟨areaIndex (1, 4, 8), true, ((mkRat (73967) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [337, 326, 36, 8, 323], ⟨areaIndex (3, 4, 9), true, ((mkRat (40929) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [342, 331, 35, 340, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (5841) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 302, 333, 305, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (193497) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 299, 79, 21, 80, 316, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (199349) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [304, 28, 21, 4, 335, 339, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (127671) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [16, 337, 305, 336, 17, 31, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (45221) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [3, 314, 4, 320, 49, 318, 40], ⟨areaIndex (2, 6, 7), true, ((mkRat (5143) 40000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [304, 35, 8, 26, 1, 333, 303], ⟨areaIndex (0, 7, 9), true, ((mkRat (82369) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [40, 304, 38], ⟨areaIndex (1, 3, 4), false, ((mkRat (269433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [21, 335, 346], ⟨areaIndex (0, 1, 3), true, ((mkRat (23203) 40000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [16, 17, 347], ⟨areaIndex (0, 7, 8), true, ((mkRat (91721) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 343, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (15141) 50000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [319, 28, 336], ⟨areaIndex (2, 3, 4), true, ((mkRat (20817) 40000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [354, 51, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (87371) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [52, 337, 33], ⟨areaIndex (4, 7, 8), false, ((mkRat (30717) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [52, 342, 35], ⟨areaIndex (3, 7, 9), false, ((mkRat (491407) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 34, 344], ⟨areaIndex (3, 7, 9), true, ((mkRat (379497) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 344], ⟨areaIndex (4, 7, 8), true, ((mkRat (379497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [37, 21, 335, 346, 8, 340], ⟨areaIndex (3, 4, 6), true, ((mkRat (13363) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 21, 335, 346, 79, 353, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (102591) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [37, 21, 335, 346, 330, 341, 337], ⟨areaIndex (4, 6, 8), true, ((mkRat (7147) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [42, 320, 16, 335, 1, 340, 353], ⟨areaIndex (1, 4, 6), true, ((mkRat (11381) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [42, 33, 352, 322, 349, 358], ⟨areaIndex (7, 8, 9), true, ((mkRat (194497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 7, false⟩, [323, 362, 17, 321, 79, 324], ⟨areaIndex (0, 6, 7), false, ((mkRat (86923) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [323, 362, 17, 321, 3, 354, 338], ⟨areaIndex (2, 3, 6), true, ((mkRat (20131) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [323, 362, 17, 321, 80, 31, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (395297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [51, 361, 348, 28, 4, 79], ⟨areaIndex (0, 4, 6), true, ((mkRat (180023) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 359, 33, 337, 8, 80], ⟨areaIndex (0, 3, 8), true, ((mkRat (145209) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [52, 359, 33, 337, 40, 44], ⟨areaIndex (0, 4, 8), false, ((mkRat (836011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [52, 359, 33, 337, 42, 79], ⟨areaIndex (0, 7, 8), false, ((mkRat (119153) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [52, 35, 358, 342, 40, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (836001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 35, 358, 342, 8, 79], ⟨areaIndex (0, 4, 9), true, ((mkRat (145243) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 35, 358, 342, 340, 353], ⟨areaIndex (1, 4, 9), true, ((mkRat (116851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [357, 364, 34, 33, 21, 345, 329], ⟨areaIndex (1, 6, 8), true, ((mkRat (174769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [356, 364, 36, 35, 363, 345, 375], ⟨areaIndex (1, 6, 9), true, ((mkRat (110021) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [362, 368, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (369463) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 374, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (302851) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [366, 28, 360], ⟨areaIndex (2, 3, 4), true, ((mkRat (130327) 250000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 34, 364], ⟨areaIndex (3, 7, 9), true, ((mkRat (380497) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 36, 364], ⟨areaIndex (4, 7, 8), true, ((mkRat (380497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [8, 17, 369, 368, 370], ⟨areaIndex (0, 3, 6), true, ((mkRat (57993) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [340, 382, 21, 8, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (267401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [342, 369, 34, 8, 372], ⟨areaIndex (3, 4, 8), true, ((mkRat (40943) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [379, 33, 355, 384, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (14131) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [379, 1, 340, 4, 40], ⟨areaIndex (1, 2, 4), true, ((mkRat (242283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 1, 378, 8, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (203553) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [381, 1, 378, 377, 44], ⟨areaIndex (1, 4, 8), true, ((mkRat (14837) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [384, 373, 36, 8, 370], ⟨areaIndex (3, 4, 9), true, ((mkRat (81901) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [389, 378, 35, 387, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (116917) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 349, 380, 352, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (194917) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 346, 79, 21, 80, 363, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (79899) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [351, 28, 21, 4, 382, 386, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (255773) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [16, 384, 352, 383, 17, 31, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (90591) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [3, 361, 4, 367, 49, 365, 40], ⟨areaIndex (2, 6, 7), true, ((mkRat (811) 6250))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [351, 35, 8, 26, 1, 380, 350], ⟨areaIndex (0, 7, 9), true, ((mkRat (331623) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [40, 351, 38], ⟨areaIndex (1, 3, 4), false, ((mkRat (43) 80))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [21, 382, 393], ⟨areaIndex (0, 1, 3), true, ((mkRat (116149) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [16, 17, 394], ⟨areaIndex (0, 7, 8), true, ((mkRat (183591) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 390, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (302917) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [366, 28, 383], ⟨areaIndex (2, 3, 4), true, ((mkRat (521449) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [401, 51, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (87627) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [52, 384, 33], ⟨areaIndex (4, 7, 8), false, ((mkRat (491351) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [52, 389, 35], ⟨areaIndex (3, 7, 9), false, ((mkRat (491321) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 34, 391], ⟨areaIndex (3, 7, 9), true, ((mkRat (380917) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 391], ⟨areaIndex (4, 7, 8), true, ((mkRat (380917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [37, 21, 382, 393, 8, 387], ⟨areaIndex (3, 4, 6), true, ((mkRat (133733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 21, 382, 393, 79, 400, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (16039) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [37, 21, 382, 393, 377, 388, 384], ⟨areaIndex (4, 6, 8), true, ((mkRat (71623) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [42, 367, 16, 382, 1, 387, 400], ⟨areaIndex (1, 4, 6), true, ((mkRat (911) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [42, 33, 399, 369, 396, 405], ⟨areaIndex (7, 8, 9), true, ((mkRat (48863) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 7, false⟩, [370, 409, 17, 368, 79, 371], ⟨areaIndex (0, 6, 7), false, ((mkRat (86661) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [370, 409, 17, 368, 3, 401, 385], ⟨areaIndex (2, 3, 6), true, ((mkRat (161467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [370, 409, 17, 368, 80, 31, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (197907) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [51, 408, 395, 28, 4, 79], ⟨areaIndex (0, 4, 6), true, ((mkRat (90051) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 406, 33, 384, 8, 80], ⟨areaIndex (0, 3, 8), true, ((mkRat (18159) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [52, 406, 33, 384, 40, 44], ⟨areaIndex (0, 4, 8), false, ((mkRat (835993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [52, 406, 33, 384, 42, 79], ⟨areaIndex (0, 7, 8), false, ((mkRat (476471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [52, 35, 405, 389, 40, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (835989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 35, 405, 389, 8, 79], ⟨areaIndex (0, 4, 9), true, ((mkRat (18161) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 35, 405, 389, 387, 400], ⟨areaIndex (1, 4, 9), true, ((mkRat (116931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [404, 411, 34, 33, 21, 392, 376], ⟨areaIndex (1, 6, 8), true, ((mkRat (87531) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [403, 411, 36, 35, 410, 392, 422], ⟨areaIndex (1, 6, 9), true, ((mkRat (11019) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [409, 415, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (46231) 62500))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 421, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (302931) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [413, 28, 407], ⟨areaIndex (2, 3, 4), true, ((mkRat (521933) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 34, 411], ⟨areaIndex (3, 7, 9), true, ((mkRat (95363) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 36, 411], ⟨areaIndex (4, 7, 8), true, ((mkRat (95363) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [8, 17, 416, 415, 417], ⟨areaIndex (0, 3, 6), true, ((mkRat (116043) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [387, 429, 21, 8, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (133767) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [389, 416, 34, 8, 419], ⟨areaIndex (3, 4, 8), true, ((mkRat (40957) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [426, 33, 402, 431, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (70819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [426, 1, 387, 4, 40], ⟨areaIndex (1, 2, 4), true, ((mkRat (242433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 1, 425, 8, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (203597) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [428, 1, 425, 424, 44], ⟨areaIndex (1, 4, 8), true, ((mkRat (37147) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [431, 420, 36, 8, 417], ⟨areaIndex (3, 4, 9), true, ((mkRat (163843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [436, 425, 35, 434, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (58481) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 396, 427, 399, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (195677) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 393, 79, 21, 80, 410, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (199941) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [398, 28, 21, 4, 429, 433, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (255981) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [16, 431, 399, 430, 17, 31, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (181319) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [3, 408, 4, 414, 49, 412, 40], ⟨areaIndex (2, 6, 7), true, ((mkRat (65177) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [398, 35, 8, 26, 1, 427, 397], ⟨areaIndex (0, 7, 9), true, ((mkRat (332747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [40, 398, 38], ⟨areaIndex (1, 3, 4), false, ((mkRat (53683) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [21, 429, 440], ⟨areaIndex (0, 1, 3), true, ((mkRat (581067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [16, 17, 441], ⟨areaIndex (0, 7, 8), true, ((mkRat (367319) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 437, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (151481) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [413, 28, 430], ⟨areaIndex (2, 3, 4), true, ((mkRat (522001) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [448, 51, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (17553) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [52, 431, 33], ⟨areaIndex (4, 7, 8), false, ((mkRat (98259) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [52, 436, 35], ⟨areaIndex (3, 7, 9), false, ((mkRat (6141) 12500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 34, 438], ⟨areaIndex (3, 7, 9), true, ((mkRat (381677) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 438], ⟨areaIndex (4, 7, 8), true, ((mkRat (381677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [37, 21, 429, 440, 8, 434], ⟨areaIndex (3, 4, 6), true, ((mkRat (267563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 21, 429, 440, 79, 447, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (513389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [37, 21, 429, 440, 424, 435, 431], ⟨areaIndex (4, 6, 8), true, ((mkRat (57359) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [42, 414, 16, 429, 1, 434, 447], ⟨areaIndex (1, 4, 6), true, ((mkRat (22781) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [42, 33, 446, 416, 443, 452], ⟨areaIndex (7, 8, 9), true, ((mkRat (195951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 7, false⟩, [417, 456, 17, 415, 79, 418], ⟨areaIndex (0, 6, 7), false, ((mkRat (86533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [417, 456, 17, 415, 3, 448, 432], ⟨areaIndex (2, 3, 6), true, ((mkRat (2021) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [417, 456, 17, 415, 80, 31, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (39607) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [51, 455, 442, 28, 4, 79], ⟨areaIndex (0, 4, 6), true, ((mkRat (360279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 453, 33, 431, 8, 80], ⟨areaIndex (0, 3, 8), true, ((mkRat (290603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [52, 453, 33, 431, 40, 44], ⟨areaIndex (0, 4, 8), false, ((mkRat (167197) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [52, 35, 452, 436, 40, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (835983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 35, 452, 436, 8, 79], ⟨areaIndex (0, 4, 9), true, ((mkRat (145309) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 35, 452, 436, 434, 447], ⟨areaIndex (1, 4, 9), true, ((mkRat (116969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [451, 458, 34, 33, 21, 439, 423], ⟨areaIndex (1, 6, 8), true, ((mkRat (87603) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [450, 458, 36, 35, 457, 439, 468], ⟨areaIndex (1, 6, 9), true, ((mkRat (3446) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [456, 462, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (370037) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 467, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (302969) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [460, 28, 454], ⟨areaIndex (2, 3, 4), true, ((mkRat (522243) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 34, 458], ⟨areaIndex (3, 7, 9), true, ((mkRat (381951) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 36, 458], ⟨areaIndex (4, 7, 8), true, ((mkRat (381951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [8, 17, 463, 462, 464], ⟨areaIndex (0, 3, 6), true, ((mkRat (11607) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [434, 475, 21, 8, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (53519) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [436, 463, 34, 8, 465], ⟨areaIndex (3, 4, 8), true, ((mkRat (32771) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [472, 33, 449, 477, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (14181) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [472, 1, 434, 4, 40], ⟨areaIndex (1, 2, 4), true, ((mkRat (30313) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 1, 471, 8, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (101809) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [444, 44, 31, 1, 8], ⟨areaIndex (1, 4, 7), false, ((mkRat (105189) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [474, 1, 471, 470, 44], ⟨areaIndex (1, 4, 8), true, ((mkRat (297393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [477, 466, 36, 8, 464], ⟨areaIndex (3, 4, 9), true, ((mkRat (81931) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [483, 471, 35, 480, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (116983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 443, 473, 446, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (98033) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 440, 79, 21, 80, 457, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (400067) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [445, 28, 21, 4, 475, 479, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (256081) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [16, 477, 446, 476, 17, 31, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (181381) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [3, 455, 4, 461, 49, 459, 40], ⟨areaIndex (2, 6, 7), true, ((mkRat (26129) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [445, 35, 8, 26, 1, 473, 444], ⟨areaIndex (0, 7, 9), true, ((mkRat (66661) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [21, 475, 487], ⟨areaIndex (0, 1, 3), true, ((mkRat (581221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [16, 17, 488], ⟨areaIndex (0, 7, 8), true, ((mkRat (367381) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 484, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (302983) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [460, 28, 476], ⟨areaIndex (2, 3, 4), true, ((mkRat (20891) 40000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [494, 51, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (175667) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [52, 483, 35], ⟨areaIndex (3, 7, 9), false, ((mkRat (491261) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 34, 485], ⟨areaIndex (3, 7, 9), true, ((mkRat (191033) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 485], ⟨areaIndex (4, 7, 8), true, ((mkRat (191033) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [37, 21, 475, 487, 8, 480], ⟨areaIndex (3, 4, 6), true, ((mkRat (26761) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [37, 21, 475, 487, 79, 493, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (32091) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [37, 21, 475, 487, 470, 482, 477], ⟨areaIndex (4, 6, 8), true, ((mkRat (8967) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [42, 33, 492, 463, 42], ⟨areaIndex (0, 3, 8), false, ((mkRat (103253) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [42, 33, 492, 463, 490, 497], ⟨areaIndex (7, 8, 9), true, ((mkRat (196201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [464, 501, 17, 462, 3, 494, 478], ⟨areaIndex (2, 3, 6), true, ((mkRat (16179) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [481, 35, 26, 484, 491, 8, 80], ⟨areaIndex (0, 3, 9), true, ((mkRat (720847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [51, 500, 489, 28, 4, 79], ⟨areaIndex (0, 4, 6), true, ((mkRat (72063) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [52, 498, 33, 477, 8, 80], ⟨areaIndex (0, 3, 8), true, ((mkRat (290631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [52, 498, 33, 477, 40, 44], ⟨areaIndex (0, 4, 8), false, ((mkRat (835981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [52, 35, 497, 483, 40, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (41799) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 35, 497, 483, 8, 79], ⟨areaIndex (0, 4, 9), true, ((mkRat (145319) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 35, 497, 483, 480, 493], ⟨areaIndex (1, 4, 9), true, ((mkRat (58493) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [496, 503, 34, 33, 21, 486, 469], ⟨areaIndex (1, 6, 8), true, ((mkRat (7011) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [501, 506, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (740259) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [35, 511, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (151493) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [504, 28, 499], ⟨areaIndex (2, 3, 4), true, ((mkRat (653) 1250))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [33, 34, 503], ⟨areaIndex (3, 7, 9), true, ((mkRat (382201) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 36, 503], ⟨areaIndex (4, 7, 8), true, ((mkRat (382201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [8, 17, 507, 506, 508], ⟨areaIndex (0, 3, 6), true, ((mkRat (46433) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [480, 518, 21, 8, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (33453) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [483, 507, 34, 8, 509], ⟨areaIndex (3, 4, 8), true, ((mkRat (40967) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [496, 502, 34, 80, 505], ⟨areaIndex (3, 7, 8), false, ((mkRat (180639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [515, 33, 495, 520, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (28379) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [515, 1, 480, 4, 40], ⟨areaIndex (1, 2, 4), true, ((mkRat (242539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [31, 1, 514, 8, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (81451) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [517, 1, 514, 513, 44], ⟨areaIndex (1, 4, 8), true, ((mkRat (148749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [520, 510, 36, 8, 508], ⟨areaIndex (3, 4, 9), true, ((mkRat (163871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [526, 514, 35, 524, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (116993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [33, 490, 516, 492, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (98129) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [491, 28, 21, 4, 518, 523, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (4002) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [16, 520, 492, 519, 17, 31, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (18141) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [21, 518, 529], ⟨areaIndex (0, 1, 3), true, ((mkRat (581293) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [512, 529, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (524403) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [515, 39, 40], ⟨areaIndex (0, 2, 4), false, ((mkRat (593883) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [16, 17, 530], ⟨areaIndex (0, 7, 8), true, ((mkRat (36741) 100000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [35, 527, 26], ⟨areaIndex (1, 4, 7), true, ((mkRat (302993) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [504, 28, 519], ⟨areaIndex (2, 3, 4), true, ((mkRat (261207) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 34, 528], ⟨areaIndex (3, 7, 9), true, ((mkRat (191129) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 36, 528], ⟨areaIndex (4, 7, 8), true, ((mkRat (191129) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [37, 21, 518, 529, 8, 524], ⟨areaIndex (3, 4, 6), true, ((mkRat (267631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [37, 21, 518, 529, 513, 525, 520], ⟨areaIndex (4, 6, 8), true, ((mkRat (35877) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [508, 540, 17, 506, 508], ⟨areaIndex (0, 4, 6), false, ((mkRat (91193) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [508, 540, 17, 506, 3, 536, 522], ⟨areaIndex (2, 3, 6), true, ((mkRat (40461) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [508, 540, 17, 506, 80, 31, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (396257) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 533 (0, 2, 4) true, [((mkRat (593883) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 531 (0, 1, 3) false, [((mkRat (-581293) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 536 (2, 3, 4) true, [((mkRat (238793) 500000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 31 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 535 (1, 4, 7) false, [((mkRat (-302993) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 542 (2, 3, 6) true, [((mkRat (-40461) 250000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 539 (3, 4, 6) true, [((mkRat (732369) 1000000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 543 (3, 6, 7) false, [((mkRat (-396257) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 33 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 521 (3, 7, 8) true, [((mkRat (180639) 1000000), []), (1, [2, 8]), (-1, [2, 10]), (-1, [8, 11]), (-1, [9]), (1, [9, 10]), (1, [11])]⟩,
    ⟨.endpoint 538 (4, 7, 8) false, [((mkRat (-191129) 500000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 520 (3, 4, 8) false, [((mkRat (-290967) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 532 (0, 1, 8) false, [((mkRat (-524403) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 537 (3, 7, 9) true, [((mkRat (-191129) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 35 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 526 (3, 4, 9) false, [((mkRat (-1163871) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 36 (4, 8, 9) true, [((mkRat (-93) 1000), []), (1, [3, 11]), (-1, [3, 13]), (-1, [10]), (1, [10, 13]), (-1, [11, 12]), (1, [12])]⟩,
    ⟨.endpoint 17 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 21 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 26 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 28 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 541 (0, 4, 6) false, [((mkRat (91193) 200000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 513 (0, 4, 8) false, [((mkRat (-740259) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 34 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 534 (0, 7, 8) false, [((mkRat (-36741) 100000), []), (-1, [8, 11]), (1, [9, 10])]⟩],
    [⟨0, 1, true, ((mkRat (235283) 500000))⟩,
    ⟨0, 2, true, ((mkRat (136629) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (593883) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (581293) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (13533) 100000))⟩,
    ⟨4, 1, false, ((mkRat (561889) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (98691) 500000))⟩,
    ⟨5, 3, false, ((mkRat (7847) 40000))⟩,
    ⟨5, 8, true, ((mkRat (187831) 200000))⟩,
    ⟨5, 9, true, ((mkRat (939247) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (329547) 500000))⟩,
    ⟨7, 7, true, ((mkRat (289027) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (57477) 100000))⟩,
    ⟨9, 6, false, ((mkRat (135259) 250000))⟩,
    ⟨10, 10, false, ((mkRat (892283) 1000000))⟩,
    ⟨11, 10, true, ((mkRat (723841) 1000000))⟩,
    ⟨12, 11, false, ((mkRat (111583) 200000))⟩,
    ⟨13, 10, true, ((mkRat (19197) 25000))⟩,
    ⟨13, 11, true, ((mkRat (433699) 1000000))⟩,
    ⟨14, 0, true, ((mkRat (587709) 1000000))⟩,
    ⟨14, 10, true, ((mkRat (397821) 500000))⟩,
    ⟨15, 12, false, ((mkRat (2229) 4000))⟩,
    ⟨16, 13, false, ((mkRat (178489) 200000))⟩,
    ⟨17, 12, true, ((mkRat (8657) 20000))⟩,
    ⟨17, 13, true, ((mkRat (96029) 125000))⟩,
    ⟨18, 13, true, ((mkRat (48687) 62500))⟩,
    ⟨19, 7, true, ((mkRat (311221) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (92367) 250000))⟩,
    ⟨21, 13, true, ((mkRat (104109) 125000))⟩,
    ⟨22, 6, true, ((mkRat (439707) 1000000))⟩,
    ⟨23, 6, false, ((mkRat (264223) 500000))⟩,
    ⟨24, 10, true, ((mkRat (798951) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (471167) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (165513) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (70551) 500000))⟩,
    ⟨4, 1, false, ((mkRat (35021) 62500))⟩,
    ⟨5, 2, false, ((mkRat (47997) 250000))⟩,
    ⟨5, 3, false, ((mkRat (5261) 31250))⟩,
    ⟨5, 8, true, ((mkRat (3891) 4000))⟩,
    ⟨5, 9, true, ((mkRat (38941) 40000))⟩,
    ⟨6, 0, false, ((mkRat (32579) 50000))⟩,
    ⟨9, 6, false, ((mkRat (525149) 1000000))⟩,
    ⟨10, 10, false, ((mkRat (177711) 200000))⟩,
    ⟨12, 11, false, ((mkRat (8671) 15625))⟩,
    ⟨13, 11, true, ((mkRat (464579) 1000000))⟩,
    ⟨14, 0, true, ((mkRat (23607) 40000))⟩,
    ⟨14, 10, true, ((mkRat (804817) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (21677) 40000))⟩,
    ⟨16, 13, false, ((mkRat (445861) 500000))⟩,
    ⟨17, 12, true, ((mkRat (11223) 25000))⟩,
    ⟨18, 12, true, ((mkRat (449019) 1000000))⟩,
    ⟨25, 10, true, ((mkRat (163567) 200000))⟩,
    ⟨25, 11, true, ((mkRat (469287) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (62673) 125000))⟩,
    ⟨19, 7, true, ((mkRat (336893) 1000000))⟩,
    ⟨19, 11, false, ((mkRat (535113) 1000000))⟩,
    ⟨20, 0, true, ((mkRat (154149) 250000))⟩,
    ⟨20, 6, false, ((mkRat (482357) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (71299) 200000))⟩,
    ⟨21, 12, false, ((mkRat (510259) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (869863) 1000000))⟩,
    ⟨22, 1, false, ((mkRat (65861) 125000))⟩,
    ⟨22, 6, true, ((mkRat (893) 2000))⟩,
    ⟨26, 10, true, ((mkRat (205977) 250000))⟩,
    ⟨0, 1, true, ((mkRat (96881) 200000))⟩,
    ⟨0, 2, true, ((mkRat (44127) 250000))⟩,
    ⟨3, 3, true, ((mkRat (142729) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (38091) 200000))⟩,
    ⟨5, 3, false, ((mkRat (2457) 15625))⟩,
    ⟨5, 8, true, ((mkRat (985481) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (986053) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (162221) 250000))⟩,
    ⟨10, 10, false, ((mkRat (887067) 1000000))⟩,
    ⟨13, 10, true, ((mkRat (206419) 250000))⟩,
    ⟨13, 11, true, ((mkRat (476141) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (891517) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (454657) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (92337) 200000))⟩,
    ⟨25, 10, true, ((mkRat (26741) 31250))⟩,
    ⟨25, 11, true, ((mkRat (61841) 125000))⟩,
    ⟨19, 6, false, ((mkRat (112807) 250000))⟩,
    ⟨19, 7, true, ((mkRat (176929) 500000))⟩,
    ⟨19, 10, true, ((mkRat (440253) 500000))⟩,
    ⟨19, 11, false, ((mkRat (499967) 1000000))⟩],
    [((mkRat (154149) 250000), (mkRat (162221) 250000)), ((mkRat (96881) 200000), (mkRat (65861) 125000)), ((mkRat (44127) 250000), (mkRat (38091) 200000)), ((mkRat (142729) 1000000), (mkRat (2457) 15625)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (893) 2000), (mkRat (112807) 250000)), ((mkRat (176929) 500000), (mkRat (71299) 200000)), ((mkRat (985481) 1000000), 1), ((mkRat (986053) 1000000), 1), ((mkRat (440253) 500000), (mkRat (887067) 1000000)), ((mkRat (61841) 125000), (mkRat (499967) 1000000)), ((mkRat (92337) 200000), (mkRat (510259) 1000000)), ((mkRat (869863) 1000000), (mkRat (891517) 1000000))]⟩⟩

def mmpm_node_rpmmpmEnd : CoordinateLeaf := ⟨mmpm_node_rpmmpmStage1, 20⟩

def mmpm_node_rpmmpmStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rpmmpmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rpmmpmStage0SignData1 : List SignStep := (mmpm_node_rpmmpmStage0.signs.drop 0).take 8
def mmpm_node_rpmmpmStage0Facts1 : List SFact := mmpm_node_rpmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmpmStage0Facts0
theorem mmpm_node_rpmmpmStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts0 mmpm_node_rpmmpmStage0SignData1 = some mmpm_node_rpmmpmStage0Facts1 := by
  decide +kernel

def mmpm_node_rpmmpmStage0SignData2 : List SignStep := (mmpm_node_rpmmpmStage0.signs.drop 8).take 8
def mmpm_node_rpmmpmStage0Facts2 : List SFact := mmpm_node_rpmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmpmStage0Facts1
theorem mmpm_node_rpmmpmStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts1 mmpm_node_rpmmpmStage0SignData2 = some mmpm_node_rpmmpmStage0Facts2 := by
  decide +kernel

def mmpm_node_rpmmpmStage0SignData3 : List SignStep := (mmpm_node_rpmmpmStage0.signs.drop 16).take 8
def mmpm_node_rpmmpmStage0Facts3 : List SFact := mmpm_node_rpmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmpmStage0Facts2
theorem mmpm_node_rpmmpmStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts2 mmpm_node_rpmmpmStage0SignData3 = some mmpm_node_rpmmpmStage0Facts3 := by
  decide +kernel

def mmpm_node_rpmmpmStage0SignData4 : List SignStep := (mmpm_node_rpmmpmStage0.signs.drop 24).take 7
def mmpm_node_rpmmpmStage0Facts4 : List SFact := mmpm_node_rpmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmpmStage0Facts3
theorem mmpm_node_rpmmpmStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts3 mmpm_node_rpmmpmStage0SignData4 = some mmpm_node_rpmmpmStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts0 mmpm_node_rpmmpmStage0.signs = some mmpm_node_rpmmpmStage0Facts4 := by
  let chunks := mmpm_node_rpmmpmStage0SignData1 ++ (mmpm_node_rpmmpmStage0SignData2 ++ (mmpm_node_rpmmpmStage0SignData3 ++ (mmpm_node_rpmmpmStage0SignData4)))
  have hSteps : chunks = mmpm_node_rpmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts0 steps = some mmpm_node_rpmmpmStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rpmmpmStage0Signs1_checked (replaySigns_compose mmpm_node_rpmmpmStage0Signs2_checked (replaySigns_compose mmpm_node_rpmmpmStage0Signs3_checked (mmpm_node_rpmmpmStage0Signs4_checked))))

theorem mmpm_node_rpmmpmStage0Seeds0_checked :
    (listSlice mmpm_node_rpmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Seeds1_checked :
    (listSlice mmpm_node_rpmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Seeds2_checked :
    (listSlice mmpm_node_rpmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Seeds3_checked :
    (listSlice mmpm_node_rpmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Seeds4_checked :
    (listSlice mmpm_node_rpmmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Seeds5_checked :
    (listSlice mmpm_node_rpmmpmStage0.area.seeds (40,4)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Seeds_checked : mmpm_node_rpmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmpmStage0Seeds0_checked, mmpm_node_rpmmpmStage0Seeds1_checked, mmpm_node_rpmmpmStage0Seeds2_checked, mmpm_node_rpmmpmStage0Seeds3_checked, mmpm_node_rpmmpmStage0Seeds4_checked, mmpm_node_rpmmpmStage0Seeds5_checked]

def mmpm_node_rpmmpmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (40383) 62500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (34946707593) 62500000000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (34946707593) 62500000000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨17, false, ((mkRat (916791) 1000000))⟩,
    ⟨23, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨39, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨134, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨234, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨247, false, ((mkRat (449281) 500000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨478, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨38, false, ((mkRat (269683) 500000))⟩,
    ⟨134, true, ((mkRat (181039) 1000000))⟩,
    ⟨38, true, ((mkRat (189149) 1000000))⟩,
    ⟨346, true, ((mkRat (3201) 25000))⟩,
    ⟨348, true, ((mkRat (7983) 62500))⟩,
    ⟨124, true, ((mkRat (182117) 1000000))⟩,
    ⟨134, true, ((mkRat (361087) 1000000))⟩,
    ⟨46, true, ((mkRat (26551) 125000))⟩,
    ⟨349, true, ((mkRat (33341) 250000))⟩,
    ⟨17, false, ((mkRat (450499) 500000))⟩,
    ⟨79, true, ((mkRat (182659) 1000000))⟩,
    ⟨789, true, ((mkRat (2081) 20000))⟩,
    ⟨36, true, ((mkRat (167837) 1000000))⟩,
    ⟨148, true, ((mkRat (11121) 62500))⟩,
    ⟨16, true, ((mkRat (161097) 1000000))⟩,
    ⟨678, true, ((mkRat (113309) 1000000))⟩,
    ⟨346, true, ((mkRat (73731) 500000))⟩,
    ⟨79, true, ((mkRat (57499) 250000))⟩,
    ⟨13, false, ((mkRat (104667) 125000))⟩,
    ⟨13, true, ((mkRat (210967) 500000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨48, true, ((mkRat (107307) 200000))⟩,
    ⟨38, true, ((mkRat (43229) 200000))⟩,
    ⟨78, true, ((mkRat (299309) 1000000))⟩,
    ⟨234, true, ((mkRat (166731) 500000))⟩,
    ⟨367, true, ((mkRat (299309) 1000000))⟩,
    ⟨379, true, ((mkRat (5801) 20000))⟩,
    ⟨346, true, ((mkRat (177687) 1000000))⟩,
    ⟨467, true, ((mkRat (409023) 1000000))⟩,
    ⟨468, true, ((mkRat (45799) 250000))⟩,
    ⟨46, true, ((mkRat (231341) 1000000))⟩,
    ⟨146, true, ((mkRat (15461) 100000))⟩,
    ⟨38, false, ((mkRat (519057) 1000000))⟩,
    ⟨148, true, ((mkRat (225157) 1000000))⟩,
    ⟨789, true, ((mkRat (118727) 1000000))⟩,
    ⟨236, true, ((mkRat (11901) 100000))⟩,
    ⟨348, true, ((mkRat (134279) 1000000))⟩,
    ⟨349, true, ((mkRat (134427) 1000000))⟩,
    ⟨234, true, ((mkRat (389697) 1000000))⟩,
    ⟨379, true, ((mkRat (304727) 1000000))⟩,
    ⟨27, true, ((mkRat (370319) 1000000))⟩,
    ⟨38, true, ((mkRat (230751) 1000000))⟩,
    ⟨348, true, ((mkRat (138643) 1000000))⟩,
    ⟨346, true, ((mkRat (38421) 200000))⟩,
    ⟨124, true, ((mkRat (9283) 50000))⟩,
    ⟨46, true, ((mkRat (261591) 1000000))⟩,
    ⟨49, true, ((mkRat (46177) 200000))⟩,
    ⟨349, true, ((mkRat (34949) 250000))⟩,
    ⟨789, true, ((mkRat (123547) 1000000))⟩,
    ⟨36, true, ((mkRat (177591) 1000000))⟩,
    ⟨167, true, ((mkRat (1479) 5000))⟩,
    ⟨16, true, ((mkRat (83311) 500000))⟩,
    ⟨678, true, ((mkRat (136337) 1000000))⟩,
    ⟨79, true, ((mkRat (235501) 1000000))⟩,
    ⟨13, true, ((mkRat (437213) 1000000))⟩,
    ⟨48, true, ((mkRat (567759) 1000000))⟩,
    ⟨78, true, ((mkRat (322337) 1000000))⟩,
    ⟨234, true, ((mkRat (80823) 200000))⟩,
    ⟨367, true, ((mkRat (322337) 1000000))⟩,
    ⟨379, true, ((mkRat (309547) 1000000))⟩,
    ⟨467, true, ((mkRat (411761) 1000000))⟩,
    ⟨468, true, ((mkRat (51163) 250000))⟩,
    ⟨146, true, ((mkRat (156601) 1000000))⟩,
    ⟨38, false, ((mkRat (496029) 1000000))⟩,
    ⟨148, true, ((mkRat (7341) 31250))⟩,
    ⟨478, true, ((mkRat (320033) 1000000))⟩,
    ⟨789, true, ((mkRat (66757) 500000))⟩,
    ⟨236, true, ((mkRat (126653) 1000000))⟩,
    ⟨38, true, ((mkRat (234701) 1000000))⟩,
    ⟨49, true, ((mkRat (47149) 200000))⟩,
    ⟨169, true, ((mkRat (9531) 62500))⟩,
    ⟨168, true, ((mkRat (135569) 1000000))⟩,
    ⟨169, true, ((mkRat (83237) 500000))⟩,
    ⟨234, true, ((mkRat (205879) 500000))⟩,
    ⟨379, true, ((mkRat (159757) 500000))⟩,
    ⟨348, true, ((mkRat (70363) 500000))⟩,
    ⟨346, true, ((mkRat (201359) 1000000))⟩,
    ⟨124, true, ((mkRat (187733) 1000000))⟩,
    ⟨46, true, ((mkRat (65709) 250000))⟩,
    ⟨349, true, ((mkRat (141151) 1000000))⟩,
    ⟨789, true, ((mkRat (137039) 1000000))⟩,
    ⟨36, true, ((mkRat (178131) 1000000))⟩,
    ⟨167, true, ((mkRat (37643) 125000))⟩,
    ⟨16, true, ((mkRat (4237) 25000))⟩,
    ⟨678, true, ((mkRat (9001) 62500))⟩,
    ⟨79, true, ((mkRat (239729) 1000000))⟩,
    ⟨13, true, ((mkRat (440611) 1000000))⟩,
    ⟨48, true, ((mkRat (59287) 100000))⟩,
    ⟨78, true, ((mkRat (10313) 31250))⟩,
    ⟨234, true, ((mkRat (105253) 250000))⟩,
    ⟨367, true, ((mkRat (10313) 31250))⟩,
    ⟨379, true, ((mkRat (323039) 1000000))⟩,
    ⟨467, true, ((mkRat (206589) 500000))⟩,
    ⟨468, true, ((mkRat (10549) 50000))⟩,
    ⟨146, true, ((mkRat (156711) 1000000))⟩,
    ⟨38, false, ((mkRat (9767) 20000))⟩,
    ⟨148, true, ((mkRat (237977) 1000000))⟩,
    ⟨478, true, ((mkRat (8147) 25000))⟩,
    ⟨789, true, ((mkRat (141439) 1000000))⟩,
    ⟨236, true, ((mkRat (128481) 1000000))⟩,
    ⟨38, true, ((mkRat (236587) 1000000))⟩,
    ⟨49, true, ((mkRat (236971) 1000000))⟩,
    ⟨168, true, ((mkRat (27741) 200000))⟩,
    ⟨169, true, ((mkRat (21189) 125000))⟩,
    ⟨234, true, ((mkRat (10571) 25000))⟩,
    ⟨379, true, ((mkRat (327439) 1000000))⟩,
    ⟨348, true, ((mkRat (28281) 200000))⟩,
    ⟨346, true, ((mkRat (51111) 250000))⟩,
    ⟨124, true, ((mkRat (94387) 500000))⟩,
    ⟨46, true, ((mkRat (6587) 25000))⟩,
    ⟨349, true, ((mkRat (70769) 500000))⟩,
    ⟨789, true, ((mkRat (17879) 125000))⟩,
    ⟨36, true, ((mkRat (89173) 500000))⟩,
    ⟨167, true, ((mkRat (30323) 100000))⟩,
    ⟨16, true, ((mkRat (170299) 1000000))⟩,
    ⟨678, true, ((mkRat (146671) 1000000))⟩,
    ⟨79, true, ((mkRat (241321) 1000000))⟩,
    ⟨13, true, ((mkRat (88329) 200000))⟩,
    ⟨48, true, ((mkRat (150307) 250000))⟩,
    ⟨78, true, ((mkRat (332671) 1000000))⟩,
    ⟨234, true, ((mkRat (17037) 40000))⟩,
    ⟨478, false, ((mkRat (573009) 1000000))⟩,
    ⟨379, false, ((mkRat (143219) 250000))⟩,
    ⟨367, true, ((mkRat (332671) 1000000))⟩,
    ⟨379, true, ((mkRat (41129) 125000))⟩,
    ⟨478, true, ((mkRat (41129) 125000))⟩,
    ⟨467, true, ((mkRat (25849) 62500))⟩,
    ⟨468, true, ((mkRat (42609) 200000))⟩,
    ⟨146, true, ((mkRat (31351) 200000))⟩,
    ⟨38, false, ((mkRat (97139) 200000))⟩,
    ⟨148, true, ((mkRat (239143) 1000000))⟩,
    ⟨789, true, ((mkRat (14473) 100000))⟩,
    ⟨236, true, ((mkRat (32253) 250000))⟩,
    ⟨38, true, ((mkRat (237201) 1000000))⟩,
    ⟨49, true, ((mkRat (118661) 500000))⟩,
    ⟨168, true, ((mkRat (139549) 1000000))⟩,
    ⟨169, true, ((mkRat (8523) 50000))⟩,
    ⟨234, true, ((mkRat (53307) 125000))⟩,
    ⟨379, true, ((mkRat (33073) 100000))⟩,
    ⟨348, true, ((mkRat (141613) 1000000))⟩,
    ⟨346, true, ((mkRat (205511) 1000000))⟩,
    ⟨124, true, ((mkRat (94557) 500000))⟩,
    ⟨46, true, ((mkRat (16479) 62500))⟩,
    ⟨349, true, ((mkRat (70827) 500000))⟩,
    ⟨789, true, ((mkRat (2907) 20000))⟩,
    ⟨36, true, ((mkRat (178413) 1000000))⟩,
    ⟨167, true, ((mkRat (75959) 250000))⟩,
    ⟨16, true, ((mkRat (42639) 250000))⟩,
    ⟨678, true, ((mkRat (73799) 500000))⟩,
    ⟨79, true, ((mkRat (241929) 1000000))⟩,
    ⟨13, true, ((mkRat (441969) 1000000))⟩,
    ⟨48, true, ((mkRat (604091) 1000000))⟩,
    ⟨78, true, ((mkRat (166799) 500000))⟩,
    ⟨234, true, ((mkRat (427523) 1000000))⟩,
    ⟨478, false, ((mkRat (572801) 1000000))⟩,
    ⟨379, false, ((mkRat (14319) 25000))⟩,
    ⟨367, true, ((mkRat (166799) 500000))⟩,
    ⟨379, true, ((mkRat (6627) 20000))⟩,
    ⟨478, true, ((mkRat (6627) 20000))⟩,
    ⟨467, true, ((mkRat (413711) 1000000))⟩,
    ⟨468, true, ((mkRat (213759) 1000000))⟩,
    ⟨146, true, ((mkRat (156769) 1000000))⟩,
    ⟨38, false, ((mkRat (15149) 31250))⟩,
    ⟨148, true, ((mkRat (239541) 1000000))⟩,
    ⟨789, true, ((mkRat (5839) 40000))⟩,
    ⟨236, true, ((mkRat (25837) 200000))⟩,
    ⟨38, true, ((mkRat (23739) 100000))⟩,
    ⟨49, true, ((mkRat (237427) 1000000))⟩,
    ⟨168, true, ((mkRat (139811) 1000000))⟩,
    ⟨169, true, ((mkRat (170763) 1000000))⟩,
    ⟨234, true, ((mkRat (26731) 62500))⟩,
    ⟨379, true, ((mkRat (13279) 40000))⟩,
    ⟨348, true, ((mkRat (35419) 250000))⟩,
    ⟨346, true, ((mkRat (51471) 250000))⟩,
    ⟨124, true, ((mkRat (189231) 1000000))⟩,
    ⟨46, true, ((mkRat (131861) 500000))⟩,
    ⟨349, true, ((mkRat (17711) 125000))⟩,
    ⟨789, true, ((mkRat (36551) 250000))⟩,
    ⟨36, true, ((mkRat (89249) 500000))⟩,
    ⟨167, true, ((mkRat (304027) 1000000))⟩,
    ⟨16, true, ((mkRat (170657) 1000000))⟩,
    ⟨678, true, ((mkRat (73961) 500000))⟩,
    ⟨79, true, ((mkRat (4843) 20000))⟩,
    ⟨13, true, ((mkRat (88431) 200000))⟩,
    ⟨48, true, ((mkRat (605081) 1000000))⟩,
    ⟨78, true, ((mkRat (166961) 500000))⟩,
    ⟨234, true, ((mkRat (428069) 1000000))⟩,
    ⟨478, false, ((mkRat (286369) 500000))⟩,
    ⟨379, false, ((mkRat (286363) 500000))⟩,
    ⟨367, true, ((mkRat (166961) 500000))⟩,
    ⟨379, true, ((mkRat (83051) 250000))⟩,
    ⟨478, true, ((mkRat (83051) 250000))⟩,
    ⟨467, true, ((mkRat (413761) 1000000))⟩,
    ⟨468, true, ((mkRat (214007) 1000000))⟩,
    ⟨146, true, ((mkRat (78393) 500000))⟩,
    ⟨38, false, ((mkRat (121111) 250000))⟩,
    ⟨148, true, ((mkRat (9587) 40000))⟩,
    ⟨789, true, ((mkRat (36607) 250000))⟩,
    ⟨236, true, ((mkRat (32311) 250000))⟩,
    ⟨38, true, ((mkRat (237447) 1000000))⟩,
    ⟨49, true, ((mkRat (237457) 1000000))⟩,
    ⟨168, true, ((mkRat (69947) 500000))⟩,
    ⟨169, true, ((mkRat (10679) 62500))⟩,
    ⟨234, true, ((mkRat (13379) 31250))⟩,
    ⟨379, true, ((mkRat (83107) 250000))⟩,
    ⟨348, true, ((mkRat (28339) 200000))⟩,
    ⟨346, true, ((mkRat (103007) 500000))⟩,
    ⟨124, true, ((mkRat (189271) 1000000))⟩,
    ⟨46, true, ((mkRat (52749) 200000))⟩,
    ⟨349, true, ((mkRat (141699) 1000000))⟩,
    ⟨789, true, ((mkRat (14651) 100000))⟩,
    ⟨36, true, ((mkRat (44631) 250000))⟩,
    ⟨167, true, ((mkRat (30411) 100000))⟩,
    ⟨16, true, ((mkRat (85351) 500000))⟩,
    ⟨678, true, ((mkRat (29607) 200000))⟩,
    ⟨79, true, ((mkRat (757) 3125))⟩,
    ⟨13, true, ((mkRat (221113) 500000))⟩,
    ⟨48, true, ((mkRat (37839) 62500))⟩,
    ⟨78, true, ((mkRat (66807) 200000))⟩,
    ⟨234, true, ((mkRat (214129) 500000))⟩,
    ⟨478, false, ((mkRat (572719) 1000000))⟩,
    ⟨379, false, ((mkRat (114543) 200000))⟩,
    ⟨367, true, ((mkRat (66807) 200000))⟩,
    ⟨379, true, ((mkRat (33251) 100000))⟩,
    ⟨478, true, ((mkRat (33251) 100000))⟩,
    ⟨467, true, ((mkRat (413783) 1000000))⟩,
    ⟨468, true, ((mkRat (214089) 1000000))⟩,
    ⟨146, true, ((mkRat (156791) 1000000))⟩,
    ⟨38, false, ((mkRat (484331) 1000000))⟩,
    ⟨148, true, ((mkRat (5993) 25000))⟩,
    ⟨789, true, ((mkRat (146591) 1000000))⟩,
    ⟨236, true, ((mkRat (8079) 62500))⟩,
    ⟨38, true, ((mkRat (29683) 125000))⟩,
    ⟨49, true, ((mkRat (237467) 1000000))⟩,
    ⟨168, true, ((mkRat (34981) 250000))⟩,
    ⟨169, true, ((mkRat (85451) 500000))⟩,
    ⟨234, true, ((mkRat (214139) 500000))⟩,
    ⟨379, true, ((mkRat (332591) 1000000))⟩,
    ⟨348, true, ((mkRat (141701) 1000000))⟩,
    ⟨346, true, ((mkRat (10303) 50000))⟩,
    ⟨124, true, ((mkRat (37857) 200000))⟩,
    ⟨46, true, ((mkRat (52751) 200000))⟩,
    ⟨349, true, ((mkRat (70851) 500000))⟩,
    ⟨789, true, ((mkRat (146621) 1000000))⟩,
    ⟨36, true, ((mkRat (178533) 1000000))⟩,
    ⟨167, true, ((mkRat (152073) 500000))⟩,
    ⟨16, true, ((mkRat (85359) 500000))⟩,
    ⟨678, true, ((mkRat (5923) 40000))⟩,
    ⟨79, true, ((mkRat (7571) 31250))⟩,
    ⟨13, true, ((mkRat (442251) 1000000))⟩,
    ⟨48, true, ((mkRat (605543) 1000000))⟩,
    ⟨78, true, ((mkRat (13363) 40000))⟩,
    ⟨234, true, ((mkRat (107081) 250000))⟩,
    ⟨478, false, ((mkRat (572713) 1000000))⟩,
    ⟨379, false, ((mkRat (71589) 125000))⟩,
    ⟨367, true, ((mkRat (13363) 40000))⟩,
    ⟨379, true, ((mkRat (332621) 1000000))⟩,
    ⟨478, true, ((mkRat (332621) 1000000))⟩,
    ⟨467, true, ((mkRat (413791) 1000000))⟩,
    ⟨468, true, ((mkRat (214117) 1000000))⟩,
    ⟨146, true, ((mkRat (156793) 1000000))⟩,
    ⟨38, false, ((mkRat (484291) 1000000))⟩,
    ⟨148, true, ((mkRat (47947) 200000))⟩,
    ⟨789, true, ((mkRat (146649) 1000000))⟩,
    ⟨236, true, ((mkRat (16159) 125000))⟩,
    ⟨28, true, ((mkRat (17801) 100000))⟩,
    ⟨38, true, ((mkRat (237469) 1000000))⟩,
    ⟨49, true, ((mkRat (23747) 100000))⟩,
    ⟨168, true, ((mkRat (139937) 1000000))⟩,
    ⟨169, true, ((mkRat (85459) 500000))⟩,
    ⟨234, true, ((mkRat (107083) 250000))⟩,
    ⟨379, true, ((mkRat (332649) 1000000))⟩,
    ⟨348, true, ((mkRat (70851) 500000))⟩,
    ⟨346, true, ((mkRat (51519) 250000))⟩,
    ⟨124, true, ((mkRat (18929) 100000))⟩,
    ⟨46, true, ((mkRat (131879) 500000))⟩,
    ⟨349, true, ((mkRat (141703) 1000000))⟩,
    ⟨789, true, ((mkRat (7333) 50000))⟩,
    ⟨36, true, ((mkRat (35707) 200000))⟩,
    ⟨167, true, ((mkRat (152079) 500000))⟩,
    ⟨16, true, ((mkRat (170723) 1000000))⟩,
    ⟨678, true, ((mkRat (18511) 125000))⟩,
    ⟨79, true, ((mkRat (60571) 250000))⟩,
    ⟨13, true, ((mkRat (221129) 500000))⟩,
    ⟨48, true, ((mkRat (37849) 62500))⟩,
    ⟨78, true, ((mkRat (41761) 125000))⟩,
    ⟨234, true, ((mkRat (107087) 250000))⟩,
    ⟨478, false, ((mkRat (71589) 125000))⟩,
    ⟨379, false, ((mkRat (572711) 1000000))⟩,
    ⟨367, true, ((mkRat (41761) 125000))⟩,
    ⟨379, true, ((mkRat (16633) 50000))⟩,
    ⟨478, true, ((mkRat (16633) 50000))⟩,
    ⟨467, true, ((mkRat (206897) 500000))⟩,
    ⟨468, true, ((mkRat (107063) 500000))⟩,
    ⟨38, false, ((mkRat (242139) 500000))⟩,
    ⟨789, true, ((mkRat (14667) 100000))⟩,
    ⟨26, true, ((mkRat (98799) 1000000))⟩,
    ⟨236, true, ((mkRat (64637) 500000))⟩,
    ⟨38, true, ((mkRat (23747) 100000))⟩,
    ⟨168, true, ((mkRat (139941) 1000000))⟩,
    ⟨234, true, ((mkRat (8567) 20000))⟩,
    ⟨379, true, ((mkRat (33267) 100000))⟩,
    ⟨348, true, ((mkRat (141703) 1000000))⟩,
    ⟨346, true, ((mkRat (206081) 1000000))⟩,
    ⟨124, true, ((mkRat (47323) 250000))⟩,
    ⟨46, true, ((mkRat (3297) 12500))⟩,
    ⟨789, true, ((mkRat (146673) 1000000))⟩,
    ⟨36, true, ((mkRat (22317) 125000))⟩,
    ⟨16, true, ((mkRat (6829) 40000))⟩,
    ⟨678, true, ((mkRat (148093) 1000000))⟩,
    ⟨13, true, ((mkRat (442261) 1000000))⟩,
    ⟨18, true, ((mkRat (201833) 500000))⟩,
    ⟨24, false, ((mkRat (770073) 1000000))⟩,
    ⟨48, true, ((mkRat (302799) 500000))⟩,
    ⟨78, true, ((mkRat (334093) 1000000))⟩,
    ⟨234, true, ((mkRat (85671) 200000))⟩,
    ⟨237, true, ((mkRat (223793) 1000000))⟩,
    ⟨367, true, ((mkRat (334093) 1000000))⟩,
    ⟨379, true, ((mkRat (332673) 1000000))⟩,
    ⟨478, true, ((mkRat (332673) 1000000))⟩,
    ⟨467, true, ((mkRat (82759) 200000))⟩]
theorem mmpm_node_rpmmpmStage0Records_eq : mmpm_node_rpmmpmStage0Records = mmpm_node_rpmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmmpmStage0Area0_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area1_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area2_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area3_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area4_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area5_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area6_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area7_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area8_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area9_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area10_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area11_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area12_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area13_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area14_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area15_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area16_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area17_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area18_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area19_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area20_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area21_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area22_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area23_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area24_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area25_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area26_checked :
    mmpm_node_rpmmpmStage0.area.checkSlice .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records (312,10) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Area_checked :
    mmpm_node_rpmmpmStage0.area.check .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 10)] mmpm_node_rpmmpmStage0Records_eq (by decide +kernel) mmpm_node_rpmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmpmStage0Area0_checked, mmpm_node_rpmmpmStage0Area1_checked, mmpm_node_rpmmpmStage0Area2_checked, mmpm_node_rpmmpmStage0Area3_checked, mmpm_node_rpmmpmStage0Area4_checked, mmpm_node_rpmmpmStage0Area5_checked, mmpm_node_rpmmpmStage0Area6_checked, mmpm_node_rpmmpmStage0Area7_checked, mmpm_node_rpmmpmStage0Area8_checked, mmpm_node_rpmmpmStage0Area9_checked, mmpm_node_rpmmpmStage0Area10_checked, mmpm_node_rpmmpmStage0Area11_checked, mmpm_node_rpmmpmStage0Area12_checked, mmpm_node_rpmmpmStage0Area13_checked, mmpm_node_rpmmpmStage0Area14_checked, mmpm_node_rpmmpmStage0Area15_checked, mmpm_node_rpmmpmStage0Area16_checked, mmpm_node_rpmmpmStage0Area17_checked, mmpm_node_rpmmpmStage0Area18_checked, mmpm_node_rpmmpmStage0Area19_checked, mmpm_node_rpmmpmStage0Area20_checked, mmpm_node_rpmmpmStage0Area21_checked, mmpm_node_rpmmpmStage0Area22_checked, mmpm_node_rpmmpmStage0Area23_checked, mmpm_node_rpmmpmStage0Area24_checked, mmpm_node_rpmmpmStage0Area25_checked, mmpm_node_rpmmpmStage0Area26_checked]

theorem mmpm_node_rpmmpmStage0Factors0_checked :
    (listSlice mmpm_node_rpmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Factors1_checked :
    (listSlice mmpm_node_rpmmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Factors2_checked :
    (listSlice mmpm_node_rpmmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Factors3_checked :
    (listSlice mmpm_node_rpmmpmStage0.coordinate.factors (24,5)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Factors_checked : mmpm_node_rpmmpmStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmpmStage0Factors0_checked, mmpm_node_rpmmpmStage0Factors1_checked, mmpm_node_rpmmpmStage0Factors2_checked, mmpm_node_rpmmpmStage0Factors3_checked]

def mmpm_node_rpmmpmStage0CutData1 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rpmmpmStage0CutBox1 : Box := [((mkRat (442261) 1000000), (mkRat (104667) 125000)), ((mkRat (6383) 15625), (mkRat (95649) 125000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmmpmStage0Cut1_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0CutData1 = some mmpm_node_rpmmpmStage0CutBox1 := by
  decide +kernel

def mmpm_node_rpmmpmStage0CutData2 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rpmmpmStage0CutBox2 : Box := [((mkRat (442261) 1000000), (mkRat (797339) 1000000)), ((mkRat (6383) 15625), (mkRat (141481) 200000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmmpmStage0Cut2_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0CutBox1 mmpm_node_rpmmpmStage0CutData2 = some mmpm_node_rpmmpmStage0CutBox2 := by
  decide +kernel

def mmpm_node_rpmmpmStage0CutData3 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rpmmpmStage0CutBox3 : Box := [((mkRat (442261) 1000000), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (141481) 200000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (243591) 1000000), (mkRat (19631) 31250)), ((mkRat (139663) 1000000), (mkRat (133877) 250000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmmpmStage0Cut3_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0CutBox2 mmpm_node_rpmmpmStage0CutData3 = some mmpm_node_rpmmpmStage0CutBox3 := by
  decide +kernel

def mmpm_node_rpmmpmStage0CutData4 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rpmmpmStage0CutBox4 : Box := [((mkRat (90053) 200000), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (141481) 200000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (243591) 1000000), (mkRat (19631) 31250)), ((mkRat (139663) 1000000), (mkRat (133877) 250000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (638993) 1000000), (mkRat (448253) 500000)), ((mkRat (18273) 50000), (mkRat (312881) 500000)), ((mkRat (36229) 100000), (mkRat (157443) 250000)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmmpmStage0Cut4_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0CutBox3 mmpm_node_rpmmpmStage0CutData4 = some mmpm_node_rpmmpmStage0CutBox4 := by
  decide +kernel

def mmpm_node_rpmmpmStage0CutData5 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rpmmpmStage0CutBox5 : Box := [((mkRat (90053) 200000), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (141481) 200000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (243591) 1000000), (mkRat (19631) 31250)), ((mkRat (40607) 200000), (mkRat (490559) 1000000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (638993) 1000000), (mkRat (448253) 500000)), ((mkRat (18273) 50000), (mkRat (312881) 500000)), ((mkRat (372263) 1000000), (mkRat (157443) 250000)), ((mkRat (635083) 1000000), (mkRat (895381) 1000000))]
theorem mmpm_node_rpmmpmStage0Cut5_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0CutBox4 mmpm_node_rpmmpmStage0CutData5 = some mmpm_node_rpmmpmStage0CutBox5 := by
  decide +kernel

def mmpm_node_rpmmpmStage0CutData6 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rpmmpmStage0CutBox6 : Box := [((mkRat (90053) 200000), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (141481) 200000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (355597) 1000000), (mkRat (19631) 31250)), ((mkRat (214607) 1000000), (mkRat (490559) 1000000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (41059) 62500), (mkRat (448253) 500000)), ((mkRat (18273) 50000), (mkRat (312881) 500000)), ((mkRat (372263) 1000000), (mkRat (157443) 250000)), ((mkRat (704039) 1000000), (mkRat (895381) 1000000))]
theorem mmpm_node_rpmmpmStage0Cut6_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0CutBox5 mmpm_node_rpmmpmStage0CutData6 = some mmpm_node_rpmmpmStage0CutBox6 := by
  decide +kernel

def mmpm_node_rpmmpmStage0CutData7 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rpmmpmStage0CutBox7 : Box := [((mkRat (90053) 200000), (mkRat (350433) 500000)), ((mkRat (84819) 200000), (mkRat (694941) 1000000)), ((mkRat (33173) 250000), (mkRat (21929) 100000)), ((mkRat (33173) 250000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (355597) 1000000), (mkRat (19631) 31250)), ((mkRat (214607) 1000000), (mkRat (490559) 1000000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (41059) 62500), (mkRat (448253) 500000)), ((mkRat (18273) 50000), (mkRat (312881) 500000)), ((mkRat (372263) 1000000), (mkRat (157443) 250000)), ((mkRat (704039) 1000000), (mkRat (895381) 1000000))]
theorem mmpm_node_rpmmpmStage0Cut7_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0CutBox6 mmpm_node_rpmmpmStage0CutData7 = some mmpm_node_rpmmpmStage0CutBox7 := by
  decide +kernel

def mmpm_node_rpmmpmStage0CutData8 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rpmmpmStage0CutBox8 : Box := [((mkRat (90053) 200000), (mkRat (344293) 500000)), ((mkRat (84819) 200000), (mkRat (694941) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (355597) 1000000), (mkRat (19631) 31250)), ((mkRat (214607) 1000000), (mkRat (490559) 1000000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (41059) 62500), (mkRat (448253) 500000)), ((mkRat (18273) 50000), (mkRat (312881) 500000)), ((mkRat (372263) 1000000), (mkRat (157443) 250000)), ((mkRat (704039) 1000000), (mkRat (895381) 1000000))]
theorem mmpm_node_rpmmpmStage0Cut8_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0CutBox7 mmpm_node_rpmmpmStage0CutData8 = some mmpm_node_rpmmpmStage0CutBox8 := by
  decide +kernel

def mmpm_node_rpmmpmStage0CutData9 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rpmmpmStage0CutBox9 : Box := [((mkRat (90053) 200000), (mkRat (344293) 500000)), ((mkRat (84819) 200000), (mkRat (694941) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (355597) 1000000), (mkRat (307397) 500000)), ((mkRat (214607) 1000000), (mkRat (490559) 1000000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (679643) 1000000), (mkRat (223193) 250000)), ((mkRat (201651) 500000), (mkRat (616431) 1000000)), ((mkRat (372263) 1000000), (mkRat (157443) 250000)), ((mkRat (704039) 1000000), (mkRat (895381) 1000000))]
theorem mmpm_node_rpmmpmStage0Cut9_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0CutBox8 mmpm_node_rpmmpmStage0CutData9 = some mmpm_node_rpmmpmStage0CutBox9 := by
  decide +kernel

def mmpm_node_rpmmpmStage0CutData10 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rpmmpmStage0CutBox10 : Box := [((mkRat (452149) 1000000), (mkRat (344293) 500000)), ((mkRat (84819) 200000), (mkRat (694941) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (355597) 1000000), (mkRat (307397) 500000)), ((mkRat (264807) 1000000), (mkRat (490559) 1000000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (679643) 1000000), (mkRat (223193) 250000)), ((mkRat (201651) 500000), (mkRat (616431) 1000000)), ((mkRat (201651) 500000), (mkRat (616431) 1000000)), ((mkRat (704039) 1000000), (mkRat (223193) 250000))]
theorem mmpm_node_rpmmpmStage0Cut10_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0CutBox9 mmpm_node_rpmmpmStage0CutData10 = some mmpm_node_rpmmpmStage0CutBox10 := by
  decide +kernel

def mmpm_node_rpmmpmStage0CutData11 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rpmmpmStage0CutBox11 : Box := [((mkRat (452149) 1000000), (mkRat (344293) 500000)), ((mkRat (84819) 200000), (mkRat (694941) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (78837) 200000), (mkRat (307397) 500000)), ((mkRat (264807) 1000000), (mkRat (52723) 125000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (8879) 12500), (mkRat (223193) 250000)), ((mkRat (201651) 500000), (mkRat (598883) 1000000)), ((mkRat (201651) 500000), (mkRat (616431) 1000000)), ((mkRat (46189) 62500), (mkRat (223193) 250000))]
theorem mmpm_node_rpmmpmStage0Cut11_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0CutBox10 mmpm_node_rpmmpmStage0CutData11 = some mmpm_node_rpmmpmStage0CutBox11 := by
  decide +kernel

def mmpm_node_rpmmpmStage0CutData12 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rpmmpmStage0CutBox12 : Box := [((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (199823) 1000000)), ((mkRat (135059) 1000000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (78837) 200000), (mkRat (307397) 500000)), ((mkRat (264807) 1000000), (mkRat (52723) 125000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (8879) 12500), (mkRat (223193) 250000)), ((mkRat (201651) 500000), (mkRat (598883) 1000000)), ((mkRat (201651) 500000), (mkRat (616431) 1000000)), ((mkRat (46189) 62500), (mkRat (223193) 250000))]
theorem mmpm_node_rpmmpmStage0Cut12_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0CutBox11 mmpm_node_rpmmpmStage0CutData12 = some mmpm_node_rpmmpmStage0CutBox12 := by
  decide +kernel

def mmpm_node_rpmmpmStage0CutData13 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rpmmpmStage0CutBox13 : Box := [((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (465411) 1000000), (mkRat (680671) 1000000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (78837) 200000), (mkRat (307397) 500000)), ((mkRat (264807) 1000000), (mkRat (52723) 125000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (8879) 12500), (mkRat (223193) 250000)), ((mkRat (201651) 500000), (mkRat (598883) 1000000)), ((mkRat (201651) 500000), (mkRat (616431) 1000000)), ((mkRat (46189) 62500), (mkRat (223193) 250000))]
theorem mmpm_node_rpmmpmStage0Cut13_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0CutBox12 mmpm_node_rpmmpmStage0CutData13 = some mmpm_node_rpmmpmStage0CutBox13 := by
  decide +kernel

def mmpm_node_rpmmpmStage0CutData14 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 65).take 5
def mmpm_node_rpmmpmStage0CutBox14 : Box := [((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (680671) 1000000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (78837) 200000), (mkRat (613739) 1000000)), ((mkRat (264807) 1000000), (mkRat (52723) 125000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (8879) 12500), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (598883) 1000000)), ((mkRat (201651) 500000), (mkRat (615381) 1000000)), ((mkRat (46189) 62500), (mkRat (223193) 250000))]
theorem mmpm_node_rpmmpmStage0Cut14_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0CutBox13 mmpm_node_rpmmpmStage0CutData14 = some mmpm_node_rpmmpmStage0CutBox14 := by
  decide +kernel

def mmpm_node_rpmmpmStage0CutData15 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 70).take 5
def mmpm_node_rpmmpmStage0CutBox15 : Box := [((mkRat (493219) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (680671) 1000000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (78837) 200000), (mkRat (613739) 1000000)), ((mkRat (35463) 125000), (mkRat (16049) 40000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (8879) 12500), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (598883) 1000000)), ((mkRat (406409) 1000000), (mkRat (615381) 1000000)), ((mkRat (46189) 62500), (mkRat (892479) 1000000))]
theorem mmpm_node_rpmmpmStage0Cut15_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0CutBox14 mmpm_node_rpmmpmStage0CutData15 = some mmpm_node_rpmmpmStage0CutBox15 := by
  decide +kernel

def mmpm_node_rpmmpmStage0CutData16 : List Cut := (mmpm_node_rpmmpmStage0.coordinate.updates.drop 75).take 4
def mmpm_node_rpmmpmStage0CutBox16 : Box := [((mkRat (493219) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (680671) 1000000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85173) 200000), (mkRat (613739) 1000000)), ((mkRat (35463) 125000), (mkRat (16049) 40000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (71507) 100000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (29783) 50000)), ((mkRat (406409) 1000000), (mkRat (615381) 1000000)), ((mkRat (191687) 250000), (mkRat (892479) 1000000))]
theorem mmpm_node_rpmmpmStage0Cut16_checked : fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0CutBox15 mmpm_node_rpmmpmStage0CutData16 = some mmpm_node_rpmmpmStage0CutBox16 := by
  decide +kernel

theorem mmpm_node_rpmmpmStage0Cuts_checked :
    fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0.coordinate.updates = some mmpm_node_rpmmpmStage0.coordinate.final := by
  let chunks := mmpm_node_rpmmpmStage0CutData1 ++ (mmpm_node_rpmmpmStage0CutData2 ++ (mmpm_node_rpmmpmStage0CutData3 ++ (mmpm_node_rpmmpmStage0CutData4 ++ (mmpm_node_rpmmpmStage0CutData5 ++ (mmpm_node_rpmmpmStage0CutData6 ++ (mmpm_node_rpmmpmStage0CutData7 ++ (mmpm_node_rpmmpmStage0CutData8 ++ (mmpm_node_rpmmpmStage0CutData9 ++ (mmpm_node_rpmmpmStage0CutData10 ++ (mmpm_node_rpmmpmStage0CutData11 ++ (mmpm_node_rpmmpmStage0CutData12 ++ (mmpm_node_rpmmpmStage0CutData13 ++ (mmpm_node_rpmmpmStage0CutData14 ++ (mmpm_node_rpmmpmStage0CutData15 ++ (mmpm_node_rpmmpmStage0CutData16)))))))))))))))
  have hUpdates : chunks = mmpm_node_rpmmpmStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rpmmpmStage0CutBox16 = mmpm_node_rpmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0Input updates = some mmpm_node_rpmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rpmmpmStage0Cut1_checked (fastRefineBox_compose mmpm_node_rpmmpmStage0Cut2_checked (fastRefineBox_compose mmpm_node_rpmmpmStage0Cut3_checked (fastRefineBox_compose mmpm_node_rpmmpmStage0Cut4_checked (fastRefineBox_compose mmpm_node_rpmmpmStage0Cut5_checked (fastRefineBox_compose mmpm_node_rpmmpmStage0Cut6_checked (fastRefineBox_compose mmpm_node_rpmmpmStage0Cut7_checked (fastRefineBox_compose mmpm_node_rpmmpmStage0Cut8_checked (fastRefineBox_compose mmpm_node_rpmmpmStage0Cut9_checked (fastRefineBox_compose mmpm_node_rpmmpmStage0Cut10_checked (fastRefineBox_compose mmpm_node_rpmmpmStage0Cut11_checked (fastRefineBox_compose mmpm_node_rpmmpmStage0Cut12_checked (fastRefineBox_compose mmpm_node_rpmmpmStage0Cut13_checked (fastRefineBox_compose mmpm_node_rpmmpmStage0Cut14_checked (fastRefineBox_compose mmpm_node_rpmmpmStage0Cut15_checked (mmpm_node_rpmmpmStage0Cut16_checked)))))))))))))))))

theorem mmpm_node_rpmmpmStage0Coordinate_checked :
    mmpm_node_rpmmpmStage0.coordinate.check .mmpm mmpm_node_rpmmpmStage0Input mmpm_node_rpmmpmStage0Facts4 mmpm_node_rpmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rpmmpmStage0Factors_checked mmpm_node_rpmmpmStage0Cuts_checked

theorem mmpm_node_rpmmpmStage0_checked : mmpm_node_rpmmpmStage0.check .mmpm mmpm_node_rpmmpmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rpmmpmStage0Signs_checked mmpm_node_rpmmpmStage0Area_checked (mmpm_node_rpmmpmStage0Records_eq ▸ mmpm_node_rpmmpmStage0Coordinate_checked)

def mmpm_node_rpmmpmStage1Input : Box := [((mkRat (493219) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (680671) 1000000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85173) 200000), (mkRat (613739) 1000000)), ((mkRat (35463) 125000), (mkRat (16049) 40000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (71507) 100000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (29783) 50000)), ((mkRat (406409) 1000000), (mkRat (615381) 1000000)), ((mkRat (191687) 250000), (mkRat (892479) 1000000))]

def mmpm_node_rpmmpmStage1Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rpmmpmStage1SignData1 : List SignStep := (mmpm_node_rpmmpmStage1.signs.drop 0).take 8
def mmpm_node_rpmmpmStage1Facts1 : List SFact := mmpm_node_rpmmpmStage1SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmpmStage1Facts0
theorem mmpm_node_rpmmpmStage1Signs1_checked :
    replaySigns .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts0 mmpm_node_rpmmpmStage1SignData1 = some mmpm_node_rpmmpmStage1Facts1 := by
  decide +kernel

def mmpm_node_rpmmpmStage1SignData2 : List SignStep := (mmpm_node_rpmmpmStage1.signs.drop 8).take 8
def mmpm_node_rpmmpmStage1Facts2 : List SFact := mmpm_node_rpmmpmStage1SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmpmStage1Facts1
theorem mmpm_node_rpmmpmStage1Signs2_checked :
    replaySigns .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts1 mmpm_node_rpmmpmStage1SignData2 = some mmpm_node_rpmmpmStage1Facts2 := by
  decide +kernel

def mmpm_node_rpmmpmStage1SignData3 : List SignStep := (mmpm_node_rpmmpmStage1.signs.drop 16).take 8
def mmpm_node_rpmmpmStage1Facts3 : List SFact := mmpm_node_rpmmpmStage1SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmpmStage1Facts2
theorem mmpm_node_rpmmpmStage1Signs3_checked :
    replaySigns .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts2 mmpm_node_rpmmpmStage1SignData3 = some mmpm_node_rpmmpmStage1Facts3 := by
  decide +kernel

def mmpm_node_rpmmpmStage1SignData4 : List SignStep := (mmpm_node_rpmmpmStage1.signs.drop 24).take 8
def mmpm_node_rpmmpmStage1Facts4 : List SFact := mmpm_node_rpmmpmStage1SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmpmStage1Facts3
theorem mmpm_node_rpmmpmStage1Signs4_checked :
    replaySigns .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts3 mmpm_node_rpmmpmStage1SignData4 = some mmpm_node_rpmmpmStage1Facts4 := by
  decide +kernel

def mmpm_node_rpmmpmStage1SignData5 : List SignStep := (mmpm_node_rpmmpmStage1.signs.drop 32).take 1
def mmpm_node_rpmmpmStage1Facts5 : List SFact := mmpm_node_rpmmpmStage1SignData5.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmpmStage1Facts4
theorem mmpm_node_rpmmpmStage1Signs5_checked :
    replaySigns .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts4 mmpm_node_rpmmpmStage1SignData5 = some mmpm_node_rpmmpmStage1Facts5 := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Signs_checked :
    replaySigns .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts0 mmpm_node_rpmmpmStage1.signs = some mmpm_node_rpmmpmStage1Facts5 := by
  let chunks := mmpm_node_rpmmpmStage1SignData1 ++ (mmpm_node_rpmmpmStage1SignData2 ++ (mmpm_node_rpmmpmStage1SignData3 ++ (mmpm_node_rpmmpmStage1SignData4 ++ (mmpm_node_rpmmpmStage1SignData5))))
  have hSteps : chunks = mmpm_node_rpmmpmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts0 steps = some mmpm_node_rpmmpmStage1Facts5)
    hSteps (replaySigns_compose mmpm_node_rpmmpmStage1Signs1_checked (replaySigns_compose mmpm_node_rpmmpmStage1Signs2_checked (replaySigns_compose mmpm_node_rpmmpmStage1Signs3_checked (replaySigns_compose mmpm_node_rpmmpmStage1Signs4_checked (mmpm_node_rpmmpmStage1Signs5_checked)))))

theorem mmpm_node_rpmmpmStage1Seeds0_checked :
    (listSlice mmpm_node_rpmmpmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Seeds1_checked :
    (listSlice mmpm_node_rpmmpmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Seeds2_checked :
    (listSlice mmpm_node_rpmmpmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Seeds3_checked :
    (listSlice mmpm_node_rpmmpmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Seeds4_checked :
    (listSlice mmpm_node_rpmmpmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Seeds5_checked :
    (listSlice mmpm_node_rpmmpmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Seeds6_checked :
    (listSlice mmpm_node_rpmmpmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Seeds_checked : mmpm_node_rpmmpmStage1.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmpmStage1Seeds0_checked, mmpm_node_rpmmpmStage1Seeds1_checked, mmpm_node_rpmmpmStage1Seeds2_checked, mmpm_node_rpmmpmStage1Seeds3_checked, mmpm_node_rpmmpmStage1Seeds4_checked, mmpm_node_rpmmpmStage1Seeds5_checked, mmpm_node_rpmmpmStage1Seeds6_checked]

def mmpm_node_rpmmpmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (493219) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (42008941887) 200000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (465411) 1000000))⟩,
    ⟨27, true, ((mkRat (17451516267) 40000000000))⟩,
    ⟨28, true, ((mkRat (189147219099) 1000000000000))⟩,
    ⟨29, true, ((mkRat (89213238357) 250000000000))⟩,
    ⟨34, true, ((mkRat (240235200511) 250000000000))⟩,
    ⟨37, true, ((mkRat (739791) 1000000))⟩,
    ⟨38, true, ((mkRat (115012402657) 500000000000))⟩,
    ⟨39, true, ((mkRat (322563895723) 500000000000))⟩,
    ⟨46, true, ((mkRat (6931385967) 20000000000))⟩,
    ⟨47, true, ((mkRat (739791) 1000000))⟩,
    ⟨48, true, ((mkRat (14933683289) 25000000000))⟩,
    ⟨49, true, ((mkRat (115012402657) 500000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (7449722609) 31250000000))⟩,
    ⟨134, true, ((mkRat (94728776187) 250000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (7091560321) 10000000000))⟩,
    ⟨146, true, ((mkRat (171832324689) 1000000000000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (118016858397) 500000000000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (384567494183) 1000000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (343603) 500000))⟩,
    ⟨14, false, ((mkRat (33953817651) 250000000000))⟩,
    ⟨23, false, ((mkRat (67261866207) 500000000000))⟩,
    ⟨34, false, ((mkRat (981759066519) 1000000000000))⟩,
    ⟨36, false, ((mkRat (68741619793) 200000000000))⟩,
    ⟨37, false, ((mkRat (34935692677) 40000000000))⟩,
    ⟨39, false, ((mkRat (837589806869) 1000000000000))⟩,
    ⟨47, false, ((mkRat (34935692677) 40000000000))⟩,
    ⟨48, false, ((mkRat (837589806869) 1000000000000))⟩,
    ⟨134, false, ((mkRat (3609784959) 6250000000))⟩,
    ⟨137, false, ((mkRat (864941) 1000000))⟩,
    ⟨147, false, ((mkRat (223393490923) 500000000000))⟩,
    ⟨234, false, ((mkRat (18746180849) 31250000000))⟩,
    ⟨237, false, ((mkRat (235419630587) 500000000000))⟩,
    ⟨247, false, ((mkRat (864941) 1000000))⟩,
    ⟨347, false, ((mkRat (748122933481) 1000000000000))⟩,
    ⟨379, false, ((mkRat (513421193131) 1000000000000))⟩,
    ⟨478, false, ((mkRat (513421193131) 1000000000000))⟩,
    ⟨479, false, ((mkRat (50437304533) 250000000000))⟩,
    ⟨36, true, ((mkRat (201873) 1000000))⟩,
    ⟨346, true, ((mkRat (120677) 500000))⟩,
    ⟨139, true, ((mkRat (9241) 31250))⟩,
    ⟨367, true, ((mkRat (324571) 1000000))⟩,
    ⟨38, true, ((mkRat (250861) 1000000))⟩,
    ⟨138, true, ((mkRat (182019) 1000000))⟩,
    ⟨348, true, ((mkRat (28511) 200000))⟩,
    ⟨134, true, ((mkRat (5951) 15625))⟩,
    ⟨349, true, ((mkRat (29169) 200000))⟩,
    ⟨149, true, ((mkRat (12717) 125000))⟩,
    ⟨349, true, ((mkRat (151531) 1000000))⟩,
    ⟨379, true, ((mkRat (29207) 100000))⟩,
    ⟨126, true, ((mkRat (112017) 1000000))⟩,
    ⟨167, true, ((mkRat (175581) 500000))⟩,
    ⟨69, true, ((mkRat (137037) 1000000))⟩,
    ⟨36, true, ((mkRat (53577) 250000))⟩,
    ⟨789, true, ((mkRat (14127) 100000))⟩,
    ⟨236, true, ((mkRat (1954) 15625))⟩,
    ⟨468, true, ((mkRat (224177) 1000000))⟩,
    ⟨678, true, ((mkRat (3959) 25000))⟩,
    ⟨16, true, ((mkRat (233783) 1000000))⟩,
    ⟨79, true, ((mkRat (281179) 1000000))⟩,
    ⟨13, true, ((mkRat (541091) 1000000))⟩,
    ⟨47, true, ((mkRat (195387) 250000))⟩,
    ⟨37, true, ((mkRat (195387) 250000))⟩,
    ⟨38, true, ((mkRat (53181) 200000))⟩,
    ⟨48, true, ((mkRat (331873) 500000))⟩,
    ⟨78, true, ((mkRat (8609) 25000))⟩,
    ⟨123, true, ((mkRat (330073) 1000000))⟩,
    ⟨147, true, ((mkRat (35967) 125000))⟩,
    ⟨234, true, ((mkRat (45941) 100000))⟩,
    ⟨237, true, ((mkRat (288469) 1000000))⟩,
    ⟨379, false, ((mkRat (62949) 125000))⟩,
    ⟨379, true, ((mkRat (32727) 100000))⟩,
    ⟨346, true, ((mkRat (124409) 500000))⟩,
    ⟨467, true, ((mkRat (123193) 250000))⟩,
    ⟨468, true, ((mkRat (242239) 1000000))⟩,
    ⟨238, true, ((mkRat (97727) 1000000))⟩,
    ⟨789, true, ((mkRat (6359) 40000))⟩,
    ⟨36, true, ((mkRat (216719) 1000000))⟩,
    ⟨236, true, ((mkRat (135639) 1000000))⟩,
    ⟨367, true, ((mkRat (71773) 200000))⟩,
    ⟨39, true, ((mkRat (683237) 1000000))⟩,
    ⟨239, true, ((mkRat (33271) 100000))⟩,
    ⟨148, true, ((mkRat (138387) 500000))⟩,
    ⟨46, true, ((mkRat (174593) 500000))⟩,
    ⟨149, true, ((mkRat (52813) 500000))⟩,
    ⟨169, true, ((mkRat (7191) 40000))⟩,
    ⟨28, true, ((mkRat (102561) 500000))⟩,
    ⟨38, true, ((mkRat (135253) 500000))⟩,
    ⟨168, true, ((mkRat (1567) 10000))⟩,
    ⟨238, true, ((mkRat (22943) 200000))⟩,
    ⟨348, true, ((mkRat (156147) 1000000))⟩,
    ⟨478, false, ((mkRat (63633) 125000))⟩,
    ⟨169, true, ((mkRat (196951) 1000000))⟩,
    ⟨349, true, ((mkRat (155311) 1000000))⟩,
    ⟨13, true, ((mkRat (271751) 500000))⟩,
    ⟨48, true, ((mkRat (27377) 40000))⟩,
    ⟨147, true, ((mkRat (145813) 500000))⟩,
    ⟨234, true, ((mkRat (477457) 1000000))⟩,
    ⟨237, true, ((mkRat (60143) 200000))⟩,
    ⟨478, false, ((mkRat (15593) 31250))⟩,
    ⟨379, true, ((mkRat (13799) 40000))⟩,
    ⟨17, true, ((mkRat (506699) 1000000))⟩,
    ⟨27, true, ((mkRat (444533) 1000000))⟩,
    ⟨36, true, ((mkRat (54867) 250000))⟩,
    ⟨346, true, ((mkRat (125839) 500000))⟩,
    ⟨38, true, ((mkRat (282579) 1000000))⟩,
    ⟨348, true, ((mkRat (159093) 1000000))⟩,
    ⟨138, true, ((mkRat (24769) 125000))⟩,
    ⟨238, true, ((mkRat (61651) 500000))⟩,
    ⟨368, true, ((mkRat (107601) 1000000))⟩,
    ⟨134, true, ((mkRat (98689) 250000))⟩,
    ⟨49, true, ((mkRat (56341) 200000))⟩,
    ⟨349, true, ((mkRat (160203) 1000000))⟩,
    ⟨149, true, ((mkRat (111521) 1000000))⟩,
    ⟨79, true, ((mkRat (143063) 500000))⟩,
    ⟨789, true, ((mkRat (166483) 1000000))⟩,
    ⟨36, true, ((mkRat (112041) 500000))⟩,
    ⟨236, true, ((mkRat (146023) 1000000))⟩,
    ⟨468, true, ((mkRat (61683) 250000))⟩,
    ⟨678, true, ((mkRat (42347) 250000))⟩,
    ⟨167, true, ((mkRat (94021) 250000))⟩,
    ⟨16, true, ((mkRat (245463) 1000000))⟩,
    ⟨79, true, ((mkRat (148897) 500000))⟩,
    ⟨134, false, ((mkRat (574073) 1000000))⟩,
    ⟨48, true, ((mkRat (344459) 500000))⟩,
    ⟨78, true, ((mkRat (88847) 250000))⟩,
    ⟨147, true, ((mkRat (297521) 1000000))⟩,
    ⟨234, true, ((mkRat (490701) 1000000))⟩,
    ⟨247, true, ((mkRat (713861) 1000000))⟩,
    ⟨237, true, ((mkRat (3997) 12500))⟩,
    ⟨478, false, ((mkRat (49603) 100000))⟩,
    ⟨379, false, ((mkRat (12373) 25000))⟩,
    ⟨367, true, ((mkRat (369989) 1000000))⟩,
    ⟨379, true, ((mkRat (352483) 1000000))⟩,
    ⟨346, true, ((mkRat (51753) 200000))⟩,
    ⟨467, true, ((mkRat (252321) 500000))⟩,
    ⟨468, true, ((mkRat (269167) 1000000))⟩,
    ⟨146, true, ((mkRat (44401) 250000))⟩,
    ⟨278, false, ((mkRat (221033) 1000000))⟩,
    ⟨478, true, ((mkRat (91403) 250000))⟩,
    ⟨789, true, ((mkRat (5473) 31250))⟩,
    ⟨36, true, ((mkRat (224501) 1000000))⟩,
    ⟨236, true, ((mkRat (14979) 100000))⟩,
    ⟨267, true, ((mkRat (6041) 62500))⟩,
    ⟨367, true, ((mkRat (381001) 1000000))⟩,
    ⟨148, true, ((mkRat (284761) 1000000))⟩,
    ⟨46, true, ((mkRat (355573) 1000000))⟩,
    ⟨28, true, ((mkRat (4281) 20000))⟩,
    ⟨38, true, ((mkRat (35707) 125000))⟩,
    ⟨48, false, ((mkRat (836671) 1000000))⟩,
    ⟨78, false, ((mkRat (481933) 1000000))⟩,
    ⟨39, false, ((mkRat (83651) 100000))⟩,
    ⟨149, true, ((mkRat (112783) 1000000))⟩,
    ⟨168, true, ((mkRat (165727) 1000000))⟩,
    ⟨348, true, ((mkRat (2508) 15625))⟩,
    ⟨169, true, ((mkRat (2617) 12500))⟩,
    ⟨349, true, ((mkRat (160211) 1000000))⟩,
    ⟨13, true, ((mkRat (140741) 250000))⟩,
    ⟨48, true, ((mkRat (35887) 50000))⟩,
    ⟨46, false, ((mkRat (59313) 125000))⟩,
    ⟨147, true, ((mkRat (298783) 1000000))⟩,
    ⟨234, true, ((mkRat (100311) 200000))⟩,
    ⟨379, true, ((mkRat (22571) 62500))⟩,
    ⟨17, true, ((mkRat (32637) 62500))⟩,
    ⟨36, true, ((mkRat (57053) 250000))⟩,
    ⟨346, true, ((mkRat (261137) 1000000))⟩,
    ⟨38, true, ((mkRat (287139) 1000000))⟩,
    ⟨348, true, ((mkRat (161827) 1000000))⟩,
    ⟨238, true, ((mkRat (32879) 250000))⟩,
    ⟨368, true, ((mkRat (28719) 250000))⟩,
    ⟨134, true, ((mkRat (40263) 100000))⟩,
    ⟨246, false, ((mkRat (169739) 1000000))⟩,
    ⟨247, true, ((mkRat (182067) 250000))⟩,
    ⟨49, true, ((mkRat (35853) 125000))⟩,
    ⟨349, true, ((mkRat (16229) 100000))⟩,
    ⟨149, true, ((mkRat (57433) 500000))⟩,
    ⟨79, true, ((mkRat (151031) 500000))⟩,
    ⟨789, true, ((mkRat (22389) 125000))⟩,
    ⟨236, true, ((mkRat (6179) 40000))⟩,
    ⟨267, true, ((mkRat (112283) 1000000))⟩,
    ⟨167, true, ((mkRat (77787) 200000))⟩,
    ⟨16, true, ((mkRat (250121) 1000000))⟩,
    ⟨678, true, ((mkRat (175599) 1000000))⟩,
    ⟨79, true, ((mkRat (305377) 1000000))⟩,
    ⟨134, false, ((mkRat (554611) 1000000))⟩,
    ⟨78, true, ((mkRat (361599) 1000000))⟩,
    ⟨147, true, ((mkRat (150433) 500000))⟩,
    ⟨234, true, ((mkRat (127153) 250000))⟩,
    ⟨237, true, ((mkRat (337671) 1000000))⟩,
    ⟨478, false, ((mkRat (30831) 62500))⟩,
    ⟨379, false, ((mkRat (492833) 1000000))⟩,
    ⟨367, true, ((mkRat (15339) 40000))⟩,
    ⟨379, true, ((mkRat (45639) 125000))⟩,
    ⟨346, true, ((mkRat (32969) 125000))⟩,
    ⟨467, true, ((mkRat (101801) 200000))⟩,
    ⟨468, true, ((mkRat (277883) 1000000))⟩,
    ⟨146, true, ((mkRat (180283) 1000000))⟩,
    ⟨478, true, ((mkRat (370547) 1000000))⟩,
    ⟨789, true, ((mkRat (183679) 1000000))⟩,
    ⟨36, true, ((mkRat (228843) 1000000))⟩,
    ⟨67, false, ((mkRat (181427) 1000000))⟩,
    ⟨236, true, ((mkRat (77783) 500000))⟩,
    ⟨367, true, ((mkRat (388491) 1000000))⟩,
    ⟨46, true, ((mkRat (2237) 6250))⟩,
    ⟨28, true, ((mkRat (43067) 200000))⟩,
    ⟨38, true, ((mkRat (4508) 15625))⟩,
    ⟨48, false, ((mkRat (33451) 40000))⟩,
    ⟨78, false, ((mkRat (478741) 1000000))⟩,
    ⟨39, false, ((mkRat (52263) 62500))⟩,
    ⟨49, true, ((mkRat (72249) 250000))⟩,
    ⟨149, true, ((mkRat (57659) 500000))⟩,
    ⟨168, true, ((mkRat (85401) 500000))⟩,
    ⟨169, true, ((mkRat (6733) 31250))⟩,
    ⟨13, true, ((mkRat (142991) 250000))⟩,
    ⟨48, true, ((mkRat (728803) 1000000))⟩,
    ⟨147, true, ((mkRat (150659) 500000))⟩,
    ⟨234, true, ((mkRat (256159) 500000))⟩,
    ⟨379, true, ((mkRat (369679) 1000000))⟩,
    ⟨17, true, ((mkRat (529357) 1000000))⟩,
    ⟨36, true, ((mkRat (28793) 125000))⟩,
    ⟨346, true, ((mkRat (265001) 1000000))⟩,
    ⟨348, true, ((mkRat (81433) 500000))⟩,
    ⟨238, true, ((mkRat (137197) 1000000))⟩,
    ⟨368, true, ((mkRat (29379) 250000))⟩,
    ⟨124, true, ((mkRat (1197) 5000))⟩,
    ⟨134, true, ((mkRat (20271) 50000))⟩,
    ⟨148, true, ((mkRat (290891) 1000000))⟩,
    ⟨349, true, ((mkRat (81573) 500000))⟩,
    ⟨149, true, ((mkRat (116107) 1000000))⟩,
    ⟨79, true, ((mkRat (155141) 500000))⟩,
    ⟨789, true, ((mkRat (46523) 250000))⟩,
    ⟨236, true, ((mkRat (78647) 500000))⟩,
    ⟨167, true, ((mkRat (394361) 1000000))⟩,
    ⟨16, true, ((mkRat (252751) 1000000))⟩,
    ⟨678, true, ((mkRat (178773) 1000000))⟩,
    ⟨267, true, ((mkRat (15191) 125000))⟩,
    ⟨79, true, ((mkRat (159517) 500000))⟩,
    ⟨134, false, ((mkRat (545611) 1000000))⟩,
    ⟨13, true, ((mkRat (115219) 200000))⟩,
    ⟨78, true, ((mkRat (364773) 1000000))⟩,
    ⟨147, true, ((mkRat (302107) 1000000))⟩,
    ⟨234, true, ((mkRat (103059) 200000))⟩,
    ⟨237, true, ((mkRat (172177) 500000))⟩,
    ⟨478, false, ((mkRat (492257) 1000000))⟩,
    ⟨379, false, ((mkRat (491977) 1000000))⟩,
    ⟨367, true, ((mkRat (389289) 1000000))⟩,
    ⟨379, true, ((mkRat (93023) 250000))⟩,
    ⟨346, true, ((mkRat (265937) 1000000))⟩,
    ⟨467, true, ((mkRat (255563) 500000))⟩,
    ⟨468, true, ((mkRat (282367) 1000000))⟩,
    ⟨146, true, ((mkRat (36283) 200000))⟩,
    ⟨478, true, ((mkRat (373069) 1000000))⟩,
    ⟨789, true, ((mkRat (303) 1600))⟩,
    ⟨67, false, ((mkRat (88471) 500000))⟩,
    ⟨236, true, ((mkRat (79439) 500000))⟩,
    ⟨367, true, ((mkRat (196161) 500000))⟩,
    ⟨46, true, ((mkRat (179531) 500000))⟩,
    ⟨38, true, ((mkRat (144799) 500000))⟩,
    ⟨48, false, ((mkRat (6689) 8000))⟩,
    ⟨78, false, ((mkRat (59691) 125000))⟩,
    ⟨39, false, ((mkRat (209021) 250000))⟩,
    ⟨49, true, ((mkRat (28989) 100000))⟩,
    ⟨149, true, ((mkRat (116279) 1000000))⟩,
    ⟨168, true, ((mkRat (34623) 200000))⟩,
    ⟨169, true, ((mkRat (218107) 1000000))⟩,
    ⟨48, true, ((mkRat (734429) 1000000))⟩,
    ⟨147, true, ((mkRat (302279) 1000000))⟩,
    ⟨234, true, ((mkRat (103563) 200000))⟩,
    ⟨379, true, ((mkRat (3003) 8000))⟩,
    ⟨478, true, ((mkRat (3003) 8000))⟩,
    ⟨36, true, ((mkRat (115623) 500000))⟩,
    ⟨346, true, ((mkRat (266469) 1000000))⟩,
    ⟨348, true, ((mkRat (163397) 1000000))⟩,
    ⟨238, true, ((mkRat (6979) 50000))⟩,
    ⟨124, true, ((mkRat (60311) 250000))⟩,
    ⟨134, true, ((mkRat (406477) 1000000))⟩,
    ⟨148, true, ((mkRat (147077) 500000))⟩,
    ⟨349, true, ((mkRat (163533) 1000000))⟩,
    ⟨149, true, ((mkRat (23321) 200000))⟩,
    ⟨789, true, ((mkRat (95373) 500000))⟩,
    ⟨167, true, ((mkRat (397121) 1000000))⟩,
    ⟨16, true, ((mkRat (254463) 1000000))⟩,
    ⟨678, true, ((mkRat (90113) 500000))⟩,
    ⟨267, true, ((mkRat (25257) 200000))⟩,
    ⟨79, true, ((mkRat (81493) 250000))⟩,
    ⟨134, false, ((mkRat (13537) 25000))⟩,
    ⟨13, true, ((mkRat (578709) 1000000))⟩,
    ⟨78, true, ((mkRat (183113) 500000))⟩,
    ⟨147, true, ((mkRat (60521) 200000))⟩,
    ⟨234, true, ((mkRat (518347) 1000000))⟩,
    ⟨237, true, ((mkRat (173703) 500000))⟩,
    ⟨478, false, ((mkRat (245863) 500000))⟩,
    ⟨379, false, ((mkRat (49159) 100000))⟩,
    ⟨379, true, ((mkRat (188373) 500000))⟩,
    ⟨478, true, ((mkRat (188373) 500000))⟩,
    ⟨346, true, ((mkRat (33353) 125000))⟩,
    ⟨467, true, ((mkRat (128087) 250000))⟩,
    ⟨468, true, ((mkRat (11387) 40000))⟩,
    ⟨146, true, ((mkRat (45469) 250000))⟩,
    ⟨789, true, ((mkRat (48171) 250000))⟩,
    ⟨67, false, ((mkRat (174901) 1000000))⟩,
    ⟨236, true, ((mkRat (160313) 1000000))⟩,
    ⟨367, true, ((mkRat (394277) 1000000))⟩,
    ⟨46, true, ((mkRat (359719) 1000000))⟩,
    ⟨38, true, ((mkRat (36269) 125000))⟩,
    ⟨48, false, ((mkRat (52253) 62500))⟩,
    ⟨78, false, ((mkRat (119227) 250000))⟩,
    ⟨39, false, ((mkRat (209007) 250000))⟩,
    ⟨49, true, ((mkRat (58059) 200000))⟩,
    ⟨149, true, ((mkRat (29169) 250000))⟩,
    ⟨168, true, ((mkRat (87101) 500000))⟩,
    ⟨169, true, ((mkRat (219369) 1000000))⟩,
    ⟨48, true, ((mkRat (368697) 500000))⟩,
    ⟨147, true, ((mkRat (75669) 250000))⟩,
    ⟨234, true, ((mkRat (520137) 1000000))⟩,
    ⟨379, true, ((mkRat (94671) 250000))⟩,
    ⟨478, true, ((mkRat (94671) 250000))⟩,
    ⟨36, true, ((mkRat (231733) 1000000))⟩,
    ⟨346, true, ((mkRat (33389) 125000))⟩,
    ⟨348, true, ((mkRat (163651) 1000000))⟩,
    ⟨238, true, ((mkRat (140653) 1000000))⟩,
    ⟨124, true, ((mkRat (48393) 200000))⟩,
    ⟨134, true, ((mkRat (203457) 500000))⟩,
    ⟨148, true, ((mkRat (73967) 250000))⟩,
    ⟨349, true, ((mkRat (40929) 250000))⟩,
    ⟨149, true, ((mkRat (5841) 50000))⟩,
    ⟨789, true, ((mkRat (193497) 1000000))⟩,
    ⟨167, true, ((mkRat (199349) 500000))⟩,
    ⟨16, true, ((mkRat (127671) 500000))⟩,
    ⟨678, true, ((mkRat (45221) 250000))⟩,
    ⟨267, true, ((mkRat (5143) 40000))⟩,
    ⟨79, true, ((mkRat (82369) 250000))⟩,
    ⟨134, false, ((mkRat (269433) 500000))⟩,
    ⟨13, true, ((mkRat (23203) 40000))⟩,
    ⟨78, true, ((mkRat (91721) 250000))⟩,
    ⟨147, true, ((mkRat (15141) 50000))⟩,
    ⟨234, true, ((mkRat (20817) 40000))⟩,
    ⟨237, true, ((mkRat (87371) 250000))⟩,
    ⟨478, false, ((mkRat (30717) 62500))⟩,
    ⟨379, false, ((mkRat (491407) 1000000))⟩,
    ⟨379, true, ((mkRat (379497) 1000000))⟩,
    ⟨478, true, ((mkRat (379497) 1000000))⟩,
    ⟨346, true, ((mkRat (13363) 50000))⟩,
    ⟨467, true, ((mkRat (102591) 200000))⟩,
    ⟨468, true, ((mkRat (7147) 25000))⟩,
    ⟨146, true, ((mkRat (11381) 62500))⟩,
    ⟨789, true, ((mkRat (194497) 1000000))⟩,
    ⟨67, false, ((mkRat (86923) 500000))⟩,
    ⟨236, true, ((mkRat (20131) 125000))⟩,
    ⟨367, true, ((mkRat (395297) 1000000))⟩,
    ⟨46, true, ((mkRat (180023) 500000))⟩,
    ⟨38, true, ((mkRat (145209) 500000))⟩,
    ⟨48, false, ((mkRat (836011) 1000000))⟩,
    ⟨78, false, ((mkRat (119153) 250000))⟩,
    ⟨39, false, ((mkRat (836001) 1000000))⟩,
    ⟨49, true, ((mkRat (145243) 500000))⟩,
    ⟨149, true, ((mkRat (116851) 1000000))⟩,
    ⟨168, true, ((mkRat (174769) 1000000))⟩,
    ⟨169, true, ((mkRat (110021) 500000))⟩,
    ⟨48, true, ((mkRat (369463) 500000))⟩,
    ⟨147, true, ((mkRat (302851) 1000000))⟩,
    ⟨234, true, ((mkRat (130327) 250000))⟩,
    ⟨379, true, ((mkRat (380497) 1000000))⟩,
    ⟨478, true, ((mkRat (380497) 1000000))⟩,
    ⟨36, true, ((mkRat (57993) 250000))⟩,
    ⟨346, true, ((mkRat (267401) 1000000))⟩,
    ⟨348, true, ((mkRat (40943) 250000))⟩,
    ⟨238, true, ((mkRat (14131) 100000))⟩,
    ⟨124, true, ((mkRat (242283) 1000000))⟩,
    ⟨134, true, ((mkRat (203553) 500000))⟩,
    ⟨148, true, ((mkRat (14837) 50000))⟩,
    ⟨349, true, ((mkRat (81901) 500000))⟩,
    ⟨149, true, ((mkRat (116917) 1000000))⟩,
    ⟨789, true, ((mkRat (194917) 1000000))⟩,
    ⟨167, true, ((mkRat (79899) 200000))⟩,
    ⟨16, true, ((mkRat (255773) 1000000))⟩,
    ⟨678, true, ((mkRat (90591) 500000))⟩,
    ⟨267, true, ((mkRat (811) 6250))⟩,
    ⟨79, true, ((mkRat (331623) 1000000))⟩,
    ⟨134, false, ((mkRat (43) 80))⟩,
    ⟨13, true, ((mkRat (116149) 200000))⟩,
    ⟨78, true, ((mkRat (183591) 500000))⟩,
    ⟨147, true, ((mkRat (302917) 1000000))⟩,
    ⟨234, true, ((mkRat (521449) 1000000))⟩,
    ⟨237, true, ((mkRat (87627) 250000))⟩,
    ⟨478, false, ((mkRat (491351) 1000000))⟩,
    ⟨379, false, ((mkRat (491321) 1000000))⟩,
    ⟨379, true, ((mkRat (380917) 1000000))⟩,
    ⟨478, true, ((mkRat (380917) 1000000))⟩,
    ⟨346, true, ((mkRat (133733) 500000))⟩,
    ⟨467, true, ((mkRat (16039) 31250))⟩,
    ⟨468, true, ((mkRat (71623) 250000))⟩,
    ⟨146, true, ((mkRat (911) 5000))⟩,
    ⟨789, true, ((mkRat (48863) 250000))⟩,
    ⟨67, false, ((mkRat (86661) 500000))⟩,
    ⟨236, true, ((mkRat (161467) 1000000))⟩,
    ⟨367, true, ((mkRat (197907) 500000))⟩,
    ⟨46, true, ((mkRat (90051) 250000))⟩,
    ⟨38, true, ((mkRat (18159) 62500))⟩,
    ⟨48, false, ((mkRat (835993) 1000000))⟩,
    ⟨78, false, ((mkRat (476471) 1000000))⟩,
    ⟨39, false, ((mkRat (835989) 1000000))⟩,
    ⟨49, true, ((mkRat (18161) 62500))⟩,
    ⟨149, true, ((mkRat (116931) 1000000))⟩,
    ⟨168, true, ((mkRat (87531) 500000))⟩,
    ⟨169, true, ((mkRat (11019) 50000))⟩,
    ⟨48, true, ((mkRat (46231) 62500))⟩,
    ⟨147, true, ((mkRat (302931) 1000000))⟩,
    ⟨234, true, ((mkRat (521933) 1000000))⟩,
    ⟨379, true, ((mkRat (95363) 250000))⟩,
    ⟨478, true, ((mkRat (95363) 250000))⟩,
    ⟨36, true, ((mkRat (116043) 500000))⟩,
    ⟨346, true, ((mkRat (133767) 500000))⟩,
    ⟨348, true, ((mkRat (40957) 250000))⟩,
    ⟨238, true, ((mkRat (70819) 500000))⟩,
    ⟨124, true, ((mkRat (242433) 1000000))⟩,
    ⟨134, true, ((mkRat (203597) 500000))⟩,
    ⟨148, true, ((mkRat (37147) 125000))⟩,
    ⟨349, true, ((mkRat (163843) 1000000))⟩,
    ⟨149, true, ((mkRat (58481) 500000))⟩,
    ⟨789, true, ((mkRat (195677) 1000000))⟩,
    ⟨167, true, ((mkRat (199941) 500000))⟩,
    ⟨16, true, ((mkRat (255981) 1000000))⟩,
    ⟨678, true, ((mkRat (181319) 1000000))⟩,
    ⟨267, true, ((mkRat (65177) 500000))⟩,
    ⟨79, true, ((mkRat (332747) 1000000))⟩,
    ⟨134, false, ((mkRat (53683) 100000))⟩,
    ⟨13, true, ((mkRat (581067) 1000000))⟩,
    ⟨78, true, ((mkRat (367319) 1000000))⟩,
    ⟨147, true, ((mkRat (151481) 500000))⟩,
    ⟨234, true, ((mkRat (522001) 1000000))⟩,
    ⟨237, true, ((mkRat (17553) 50000))⟩,
    ⟨478, false, ((mkRat (98259) 200000))⟩,
    ⟨379, false, ((mkRat (6141) 12500))⟩,
    ⟨379, true, ((mkRat (381677) 1000000))⟩,
    ⟨478, true, ((mkRat (381677) 1000000))⟩,
    ⟨346, true, ((mkRat (267563) 1000000))⟩,
    ⟨467, true, ((mkRat (513389) 1000000))⟩,
    ⟨468, true, ((mkRat (57359) 200000))⟩,
    ⟨146, true, ((mkRat (22781) 125000))⟩,
    ⟨789, true, ((mkRat (195951) 1000000))⟩,
    ⟨67, false, ((mkRat (86533) 500000))⟩,
    ⟨236, true, ((mkRat (2021) 12500))⟩,
    ⟨367, true, ((mkRat (39607) 100000))⟩,
    ⟨46, true, ((mkRat (360279) 1000000))⟩,
    ⟨38, true, ((mkRat (290603) 1000000))⟩,
    ⟨48, false, ((mkRat (167197) 200000))⟩,
    ⟨39, false, ((mkRat (835983) 1000000))⟩,
    ⟨49, true, ((mkRat (145309) 500000))⟩,
    ⟨149, true, ((mkRat (116969) 1000000))⟩,
    ⟨168, true, ((mkRat (87603) 500000))⟩,
    ⟨169, true, ((mkRat (3446) 15625))⟩,
    ⟨48, true, ((mkRat (370037) 500000))⟩,
    ⟨147, true, ((mkRat (302969) 1000000))⟩,
    ⟨234, true, ((mkRat (522243) 1000000))⟩,
    ⟨379, true, ((mkRat (381951) 1000000))⟩,
    ⟨478, true, ((mkRat (381951) 1000000))⟩,
    ⟨36, true, ((mkRat (11607) 50000))⟩,
    ⟨346, true, ((mkRat (53519) 200000))⟩,
    ⟨348, true, ((mkRat (32771) 200000))⟩,
    ⟨238, true, ((mkRat (14181) 100000))⟩,
    ⟨124, true, ((mkRat (30313) 125000))⟩,
    ⟨134, true, ((mkRat (101809) 250000))⟩,
    ⟨147, false, ((mkRat (105189) 250000))⟩,
    ⟨148, true, ((mkRat (297393) 1000000))⟩,
    ⟨349, true, ((mkRat (81931) 500000))⟩,
    ⟨149, true, ((mkRat (116983) 1000000))⟩,
    ⟨789, true, ((mkRat (98033) 500000))⟩,
    ⟨167, true, ((mkRat (400067) 1000000))⟩,
    ⟨16, true, ((mkRat (256081) 1000000))⟩,
    ⟨678, true, ((mkRat (181381) 1000000))⟩,
    ⟨267, true, ((mkRat (26129) 200000))⟩,
    ⟨79, true, ((mkRat (66661) 200000))⟩,
    ⟨13, true, ((mkRat (581221) 1000000))⟩,
    ⟨78, true, ((mkRat (367381) 1000000))⟩,
    ⟨147, true, ((mkRat (302983) 1000000))⟩,
    ⟨234, true, ((mkRat (20891) 40000))⟩,
    ⟨237, true, ((mkRat (175667) 500000))⟩,
    ⟨379, false, ((mkRat (491261) 1000000))⟩,
    ⟨379, true, ((mkRat (191033) 500000))⟩,
    ⟨478, true, ((mkRat (191033) 500000))⟩,
    ⟨346, true, ((mkRat (26761) 100000))⟩,
    ⟨467, true, ((mkRat (32091) 62500))⟩,
    ⟨468, true, ((mkRat (8967) 31250))⟩,
    ⟨38, false, ((mkRat (103253) 250000))⟩,
    ⟨789, true, ((mkRat (196201) 1000000))⟩,
    ⟨236, true, ((mkRat (16179) 100000))⟩,
    ⟨39, true, ((mkRat (720847) 1000000))⟩,
    ⟨46, true, ((mkRat (72063) 200000))⟩,
    ⟨38, true, ((mkRat (290631) 1000000))⟩,
    ⟨48, false, ((mkRat (835981) 1000000))⟩,
    ⟨39, false, ((mkRat (41799) 50000))⟩,
    ⟨49, true, ((mkRat (145319) 500000))⟩,
    ⟨149, true, ((mkRat (58493) 500000))⟩,
    ⟨168, true, ((mkRat (7011) 40000))⟩,
    ⟨48, true, ((mkRat (740259) 1000000))⟩,
    ⟨147, true, ((mkRat (151493) 500000))⟩,
    ⟨234, true, ((mkRat (653) 1250))⟩,
    ⟨379, true, ((mkRat (382201) 1000000))⟩,
    ⟨478, true, ((mkRat (382201) 1000000))⟩,
    ⟨36, true, ((mkRat (46433) 200000))⟩,
    ⟨346, true, ((mkRat (33453) 125000))⟩,
    ⟨348, true, ((mkRat (40967) 250000))⟩,
    ⟨378, false, ((mkRat (180639) 1000000))⟩,
    ⟨238, true, ((mkRat (28379) 200000))⟩,
    ⟨124, true, ((mkRat (242539) 1000000))⟩,
    ⟨134, true, ((mkRat (81451) 200000))⟩,
    ⟨148, true, ((mkRat (148749) 500000))⟩,
    ⟨349, true, ((mkRat (163871) 1000000))⟩,
    ⟨149, true, ((mkRat (116993) 1000000))⟩,
    ⟨789, true, ((mkRat (98129) 500000))⟩,
    ⟨16, true, ((mkRat (4002) 15625))⟩,
    ⟨678, true, ((mkRat (18141) 100000))⟩,
    ⟨13, true, ((mkRat (581293) 1000000))⟩,
    ⟨18, true, ((mkRat (524403) 1000000))⟩,
    ⟨24, false, ((mkRat (593883) 1000000))⟩,
    ⟨78, true, ((mkRat (36741) 100000))⟩,
    ⟨147, true, ((mkRat (302993) 1000000))⟩,
    ⟨234, true, ((mkRat (261207) 500000))⟩,
    ⟨379, true, ((mkRat (191129) 500000))⟩,
    ⟨478, true, ((mkRat (191129) 500000))⟩,
    ⟨346, true, ((mkRat (267631) 1000000))⟩,
    ⟨468, true, ((mkRat (35877) 125000))⟩,
    ⟨46, false, ((mkRat (91193) 200000))⟩,
    ⟨236, true, ((mkRat (40461) 250000))⟩,
    ⟨367, true, ((mkRat (396257) 1000000))⟩]
theorem mmpm_node_rpmmpmStage1Records_eq : mmpm_node_rpmmpmStage1Records = mmpm_node_rpmmpmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmmpmStage1Area0_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area1_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area2_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area3_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area4_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area5_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area6_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area7_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area8_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area9_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area10_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area11_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area12_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area13_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area14_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area15_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area16_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area17_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area18_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area19_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area20_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area21_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area22_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area23_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area24_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area25_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area26_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area27_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (324,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area28_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (336,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area29_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (348,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area30_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (360,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area31_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (372,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area32_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (384,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area33_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (396,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area34_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (408,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area35_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (420,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area36_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (432,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area37_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (444,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area38_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (456,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area39_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (468,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area40_checked :
    mmpm_node_rpmmpmStage1.area.checkSlice .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records (480,8) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Area_checked :
    mmpm_node_rpmmpmStage1.area.check .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmmpmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 8)] mmpm_node_rpmmpmStage1Records_eq (by decide +kernel) mmpm_node_rpmmpmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmpmStage1Area0_checked, mmpm_node_rpmmpmStage1Area1_checked, mmpm_node_rpmmpmStage1Area2_checked, mmpm_node_rpmmpmStage1Area3_checked, mmpm_node_rpmmpmStage1Area4_checked, mmpm_node_rpmmpmStage1Area5_checked, mmpm_node_rpmmpmStage1Area6_checked, mmpm_node_rpmmpmStage1Area7_checked, mmpm_node_rpmmpmStage1Area8_checked, mmpm_node_rpmmpmStage1Area9_checked, mmpm_node_rpmmpmStage1Area10_checked, mmpm_node_rpmmpmStage1Area11_checked, mmpm_node_rpmmpmStage1Area12_checked, mmpm_node_rpmmpmStage1Area13_checked, mmpm_node_rpmmpmStage1Area14_checked, mmpm_node_rpmmpmStage1Area15_checked, mmpm_node_rpmmpmStage1Area16_checked, mmpm_node_rpmmpmStage1Area17_checked, mmpm_node_rpmmpmStage1Area18_checked, mmpm_node_rpmmpmStage1Area19_checked, mmpm_node_rpmmpmStage1Area20_checked, mmpm_node_rpmmpmStage1Area21_checked, mmpm_node_rpmmpmStage1Area22_checked, mmpm_node_rpmmpmStage1Area23_checked, mmpm_node_rpmmpmStage1Area24_checked, mmpm_node_rpmmpmStage1Area25_checked, mmpm_node_rpmmpmStage1Area26_checked, mmpm_node_rpmmpmStage1Area27_checked, mmpm_node_rpmmpmStage1Area28_checked, mmpm_node_rpmmpmStage1Area29_checked, mmpm_node_rpmmpmStage1Area30_checked, mmpm_node_rpmmpmStage1Area31_checked, mmpm_node_rpmmpmStage1Area32_checked, mmpm_node_rpmmpmStage1Area33_checked, mmpm_node_rpmmpmStage1Area34_checked, mmpm_node_rpmmpmStage1Area35_checked, mmpm_node_rpmmpmStage1Area36_checked, mmpm_node_rpmmpmStage1Area37_checked, mmpm_node_rpmmpmStage1Area38_checked, mmpm_node_rpmmpmStage1Area39_checked, mmpm_node_rpmmpmStage1Area40_checked]

theorem mmpm_node_rpmmpmStage1Factors0_checked :
    (listSlice mmpm_node_rpmmpmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Factors1_checked :
    (listSlice mmpm_node_rpmmpmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Factors2_checked :
    (listSlice mmpm_node_rpmmpmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Factors3_checked :
    (listSlice mmpm_node_rpmmpmStage1.coordinate.factors (24,3)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Factors_checked : mmpm_node_rpmmpmStage1.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmpmStage1Factors0_checked, mmpm_node_rpmmpmStage1Factors1_checked, mmpm_node_rpmmpmStage1Factors2_checked, mmpm_node_rpmmpmStage1Factors3_checked]

def mmpm_node_rpmmpmStage1CutData1 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 0).take 5
def mmpm_node_rpmmpmStage1CutBox1 : Box := [((mkRat (581293) 1000000), (mkRat (343603) 500000)), ((mkRat (235283) 500000), (mkRat (593883) 1000000)), ((mkRat (136629) 1000000), (mkRat (98817) 500000)), ((mkRat (13533) 100000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85173) 200000), (mkRat (613739) 1000000)), ((mkRat (35463) 125000), (mkRat (16049) 40000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (71507) 100000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (29783) 50000)), ((mkRat (406409) 1000000), (mkRat (615381) 1000000)), ((mkRat (191687) 250000), (mkRat (892479) 1000000))]
theorem mmpm_node_rpmmpmStage1Cut1_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1CutData1 = some mmpm_node_rpmmpmStage1CutBox1 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData2 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 5).take 5
def mmpm_node_rpmmpmStage1CutBox2 : Box := [((mkRat (581293) 1000000), (mkRat (343603) 500000)), ((mkRat (235283) 500000), (mkRat (561889) 1000000)), ((mkRat (136629) 1000000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (7847) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85173) 200000), (mkRat (613739) 1000000)), ((mkRat (35463) 125000), (mkRat (16049) 40000)), ((mkRat (187831) 200000), 1), ((mkRat (939247) 1000000), 1), ((mkRat (71507) 100000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (29783) 50000)), ((mkRat (406409) 1000000), (mkRat (615381) 1000000)), ((mkRat (191687) 250000), (mkRat (892479) 1000000))]
theorem mmpm_node_rpmmpmStage1Cut2_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox1 mmpm_node_rpmmpmStage1CutData2 = some mmpm_node_rpmmpmStage1CutBox2 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData3 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 10).take 5
def mmpm_node_rpmmpmStage1CutBox3 : Box := [((mkRat (581293) 1000000), (mkRat (329547) 500000)), ((mkRat (235283) 500000), (mkRat (561889) 1000000)), ((mkRat (136629) 1000000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (7847) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85173) 200000), (mkRat (135259) 250000)), ((mkRat (289027) 1000000), (mkRat (16049) 40000)), ((mkRat (187831) 200000), 1), ((mkRat (939247) 1000000), 1), ((mkRat (71507) 100000), (mkRat (892283) 1000000)), ((mkRat (406409) 1000000), (mkRat (29783) 50000)), ((mkRat (406409) 1000000), (mkRat (615381) 1000000)), ((mkRat (191687) 250000), (mkRat (892479) 1000000))]
theorem mmpm_node_rpmmpmStage1Cut3_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox2 mmpm_node_rpmmpmStage1CutData3 = some mmpm_node_rpmmpmStage1CutBox3 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData4 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 15).take 5
def mmpm_node_rpmmpmStage1CutBox4 : Box := [((mkRat (587709) 1000000), (mkRat (329547) 500000)), ((mkRat (235283) 500000), (mkRat (561889) 1000000)), ((mkRat (136629) 1000000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (7847) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85173) 200000), (mkRat (135259) 250000)), ((mkRat (289027) 1000000), (mkRat (16049) 40000)), ((mkRat (187831) 200000), 1), ((mkRat (939247) 1000000), 1), ((mkRat (19197) 25000), (mkRat (892283) 1000000)), ((mkRat (433699) 1000000), (mkRat (111583) 200000)), ((mkRat (406409) 1000000), (mkRat (615381) 1000000)), ((mkRat (191687) 250000), (mkRat (892479) 1000000))]
theorem mmpm_node_rpmmpmStage1Cut4_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox3 mmpm_node_rpmmpmStage1CutData4 = some mmpm_node_rpmmpmStage1CutBox4 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData5 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 20).take 5
def mmpm_node_rpmmpmStage1CutBox5 : Box := [((mkRat (587709) 1000000), (mkRat (329547) 500000)), ((mkRat (235283) 500000), (mkRat (561889) 1000000)), ((mkRat (136629) 1000000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (7847) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85173) 200000), (mkRat (135259) 250000)), ((mkRat (289027) 1000000), (mkRat (16049) 40000)), ((mkRat (187831) 200000), 1), ((mkRat (939247) 1000000), 1), ((mkRat (397821) 500000), (mkRat (892283) 1000000)), ((mkRat (433699) 1000000), (mkRat (111583) 200000)), ((mkRat (8657) 20000), (mkRat (2229) 4000)), ((mkRat (96029) 125000), (mkRat (178489) 200000))]
theorem mmpm_node_rpmmpmStage1Cut5_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox4 mmpm_node_rpmmpmStage1CutData5 = some mmpm_node_rpmmpmStage1CutBox5 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData6 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 25).take 5
def mmpm_node_rpmmpmStage1CutBox6 : Box := [((mkRat (587709) 1000000), (mkRat (329547) 500000)), ((mkRat (235283) 500000), (mkRat (561889) 1000000)), ((mkRat (136629) 1000000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (7847) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (439707) 1000000), (mkRat (135259) 250000)), ((mkRat (311221) 1000000), (mkRat (92367) 250000)), ((mkRat (187831) 200000), 1), ((mkRat (939247) 1000000), 1), ((mkRat (397821) 500000), (mkRat (892283) 1000000)), ((mkRat (433699) 1000000), (mkRat (111583) 200000)), ((mkRat (8657) 20000), (mkRat (2229) 4000)), ((mkRat (104109) 125000), (mkRat (178489) 200000))]
theorem mmpm_node_rpmmpmStage1Cut6_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox5 mmpm_node_rpmmpmStage1CutData6 = some mmpm_node_rpmmpmStage1CutBox6 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData7 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 30).take 5
def mmpm_node_rpmmpmStage1CutBox7 : Box := [((mkRat (587709) 1000000), (mkRat (329547) 500000)), ((mkRat (471167) 1000000), (mkRat (561889) 1000000)), ((mkRat (165513) 1000000), (mkRat (98691) 500000)), ((mkRat (70551) 500000), (mkRat (7847) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (439707) 1000000), (mkRat (264223) 500000)), ((mkRat (311221) 1000000), (mkRat (92367) 250000)), ((mkRat (187831) 200000), 1), ((mkRat (939247) 1000000), 1), ((mkRat (798951) 1000000), (mkRat (892283) 1000000)), ((mkRat (433699) 1000000), (mkRat (111583) 200000)), ((mkRat (8657) 20000), (mkRat (2229) 4000)), ((mkRat (104109) 125000), (mkRat (178489) 200000))]
theorem mmpm_node_rpmmpmStage1Cut7_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox6 mmpm_node_rpmmpmStage1CutData7 = some mmpm_node_rpmmpmStage1CutBox7 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData8 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 35).take 5
def mmpm_node_rpmmpmStage1CutBox8 : Box := [((mkRat (587709) 1000000), (mkRat (329547) 500000)), ((mkRat (471167) 1000000), (mkRat (35021) 62500)), ((mkRat (165513) 1000000), (mkRat (47997) 250000)), ((mkRat (70551) 500000), (mkRat (5261) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (439707) 1000000), (mkRat (264223) 500000)), ((mkRat (311221) 1000000), (mkRat (92367) 250000)), ((mkRat (3891) 4000), 1), ((mkRat (38941) 40000), 1), ((mkRat (798951) 1000000), (mkRat (892283) 1000000)), ((mkRat (433699) 1000000), (mkRat (111583) 200000)), ((mkRat (8657) 20000), (mkRat (2229) 4000)), ((mkRat (104109) 125000), (mkRat (178489) 200000))]
theorem mmpm_node_rpmmpmStage1Cut8_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox7 mmpm_node_rpmmpmStage1CutData8 = some mmpm_node_rpmmpmStage1CutBox8 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData9 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 40).take 5
def mmpm_node_rpmmpmStage1CutBox9 : Box := [((mkRat (587709) 1000000), (mkRat (32579) 50000)), ((mkRat (471167) 1000000), (mkRat (35021) 62500)), ((mkRat (165513) 1000000), (mkRat (47997) 250000)), ((mkRat (70551) 500000), (mkRat (5261) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (439707) 1000000), (mkRat (525149) 1000000)), ((mkRat (311221) 1000000), (mkRat (92367) 250000)), ((mkRat (3891) 4000), 1), ((mkRat (38941) 40000), 1), ((mkRat (798951) 1000000), (mkRat (177711) 200000)), ((mkRat (464579) 1000000), (mkRat (8671) 15625)), ((mkRat (8657) 20000), (mkRat (2229) 4000)), ((mkRat (104109) 125000), (mkRat (178489) 200000))]
theorem mmpm_node_rpmmpmStage1Cut9_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox8 mmpm_node_rpmmpmStage1CutData9 = some mmpm_node_rpmmpmStage1CutBox9 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData10 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 45).take 5
def mmpm_node_rpmmpmStage1CutBox10 : Box := [((mkRat (23607) 40000), (mkRat (32579) 50000)), ((mkRat (471167) 1000000), (mkRat (35021) 62500)), ((mkRat (165513) 1000000), (mkRat (47997) 250000)), ((mkRat (70551) 500000), (mkRat (5261) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (439707) 1000000), (mkRat (525149) 1000000)), ((mkRat (311221) 1000000), (mkRat (92367) 250000)), ((mkRat (3891) 4000), 1), ((mkRat (38941) 40000), 1), ((mkRat (804817) 1000000), (mkRat (177711) 200000)), ((mkRat (464579) 1000000), (mkRat (8671) 15625)), ((mkRat (11223) 25000), (mkRat (21677) 40000)), ((mkRat (104109) 125000), (mkRat (445861) 500000))]
theorem mmpm_node_rpmmpmStage1Cut10_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox9 mmpm_node_rpmmpmStage1CutData10 = some mmpm_node_rpmmpmStage1CutBox10 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData11 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 50).take 5
def mmpm_node_rpmmpmStage1CutBox11 : Box := [((mkRat (23607) 40000), (mkRat (32579) 50000)), ((mkRat (471167) 1000000), (mkRat (35021) 62500)), ((mkRat (165513) 1000000), (mkRat (47997) 250000)), ((mkRat (70551) 500000), (mkRat (5261) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (439707) 1000000), (mkRat (62673) 125000)), ((mkRat (336893) 1000000), (mkRat (92367) 250000)), ((mkRat (3891) 4000), 1), ((mkRat (38941) 40000), 1), ((mkRat (163567) 200000), (mkRat (177711) 200000)), ((mkRat (469287) 1000000), (mkRat (8671) 15625)), ((mkRat (449019) 1000000), (mkRat (21677) 40000)), ((mkRat (104109) 125000), (mkRat (445861) 500000))]
theorem mmpm_node_rpmmpmStage1Cut11_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox10 mmpm_node_rpmmpmStage1CutData11 = some mmpm_node_rpmmpmStage1CutBox11 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData12 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 55).take 5
def mmpm_node_rpmmpmStage1CutBox12 : Box := [((mkRat (154149) 250000), (mkRat (32579) 50000)), ((mkRat (471167) 1000000), (mkRat (35021) 62500)), ((mkRat (165513) 1000000), (mkRat (47997) 250000)), ((mkRat (70551) 500000), (mkRat (5261) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (439707) 1000000), (mkRat (482357) 1000000)), ((mkRat (336893) 1000000), (mkRat (71299) 200000)), ((mkRat (3891) 4000), 1), ((mkRat (38941) 40000), 1), ((mkRat (163567) 200000), (mkRat (177711) 200000)), ((mkRat (469287) 1000000), (mkRat (535113) 1000000)), ((mkRat (449019) 1000000), (mkRat (510259) 1000000)), ((mkRat (104109) 125000), (mkRat (445861) 500000))]
theorem mmpm_node_rpmmpmStage1Cut12_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox11 mmpm_node_rpmmpmStage1CutData12 = some mmpm_node_rpmmpmStage1CutBox12 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData13 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 60).take 5
def mmpm_node_rpmmpmStage1CutBox13 : Box := [((mkRat (154149) 250000), (mkRat (32579) 50000)), ((mkRat (96881) 200000), (mkRat (65861) 125000)), ((mkRat (165513) 1000000), (mkRat (47997) 250000)), ((mkRat (70551) 500000), (mkRat (5261) 31250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (893) 2000), (mkRat (482357) 1000000)), ((mkRat (336893) 1000000), (mkRat (71299) 200000)), ((mkRat (3891) 4000), 1), ((mkRat (38941) 40000), 1), ((mkRat (205977) 250000), (mkRat (177711) 200000)), ((mkRat (469287) 1000000), (mkRat (535113) 1000000)), ((mkRat (449019) 1000000), (mkRat (510259) 1000000)), ((mkRat (869863) 1000000), (mkRat (445861) 500000))]
theorem mmpm_node_rpmmpmStage1Cut13_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox12 mmpm_node_rpmmpmStage1CutData13 = some mmpm_node_rpmmpmStage1CutBox13 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData14 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 65).take 5
def mmpm_node_rpmmpmStage1CutBox14 : Box := [((mkRat (154149) 250000), (mkRat (32579) 50000)), ((mkRat (96881) 200000), (mkRat (65861) 125000)), ((mkRat (44127) 250000), (mkRat (38091) 200000)), ((mkRat (142729) 1000000), (mkRat (2457) 15625)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (893) 2000), (mkRat (482357) 1000000)), ((mkRat (336893) 1000000), (mkRat (71299) 200000)), ((mkRat (985481) 1000000), 1), ((mkRat (38941) 40000), 1), ((mkRat (205977) 250000), (mkRat (177711) 200000)), ((mkRat (469287) 1000000), (mkRat (535113) 1000000)), ((mkRat (449019) 1000000), (mkRat (510259) 1000000)), ((mkRat (869863) 1000000), (mkRat (445861) 500000))]
theorem mmpm_node_rpmmpmStage1Cut14_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox13 mmpm_node_rpmmpmStage1CutData14 = some mmpm_node_rpmmpmStage1CutBox14 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData15 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 70).take 5
def mmpm_node_rpmmpmStage1CutBox15 : Box := [((mkRat (154149) 250000), (mkRat (162221) 250000)), ((mkRat (96881) 200000), (mkRat (65861) 125000)), ((mkRat (44127) 250000), (mkRat (38091) 200000)), ((mkRat (142729) 1000000), (mkRat (2457) 15625)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (893) 2000), (mkRat (482357) 1000000)), ((mkRat (336893) 1000000), (mkRat (71299) 200000)), ((mkRat (985481) 1000000), 1), ((mkRat (986053) 1000000), 1), ((mkRat (206419) 250000), (mkRat (887067) 1000000)), ((mkRat (476141) 1000000), (mkRat (535113) 1000000)), ((mkRat (449019) 1000000), (mkRat (510259) 1000000)), ((mkRat (869863) 1000000), (mkRat (445861) 500000))]
theorem mmpm_node_rpmmpmStage1Cut15_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox14 mmpm_node_rpmmpmStage1CutData15 = some mmpm_node_rpmmpmStage1CutBox15 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData16 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 75).take 5
def mmpm_node_rpmmpmStage1CutBox16 : Box := [((mkRat (154149) 250000), (mkRat (162221) 250000)), ((mkRat (96881) 200000), (mkRat (65861) 125000)), ((mkRat (44127) 250000), (mkRat (38091) 200000)), ((mkRat (142729) 1000000), (mkRat (2457) 15625)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (893) 2000), (mkRat (482357) 1000000)), ((mkRat (336893) 1000000), (mkRat (71299) 200000)), ((mkRat (985481) 1000000), 1), ((mkRat (986053) 1000000), 1), ((mkRat (26741) 31250), (mkRat (887067) 1000000)), ((mkRat (61841) 125000), (mkRat (535113) 1000000)), ((mkRat (92337) 200000), (mkRat (510259) 1000000)), ((mkRat (869863) 1000000), (mkRat (891517) 1000000))]
theorem mmpm_node_rpmmpmStage1Cut16_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox15 mmpm_node_rpmmpmStage1CutData16 = some mmpm_node_rpmmpmStage1CutBox16 := by
  decide +kernel

def mmpm_node_rpmmpmStage1CutData17 : List Cut := (mmpm_node_rpmmpmStage1.coordinate.updates.drop 80).take 4
def mmpm_node_rpmmpmStage1CutBox17 : Box := [((mkRat (154149) 250000), (mkRat (162221) 250000)), ((mkRat (96881) 200000), (mkRat (65861) 125000)), ((mkRat (44127) 250000), (mkRat (38091) 200000)), ((mkRat (142729) 1000000), (mkRat (2457) 15625)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (893) 2000), (mkRat (112807) 250000)), ((mkRat (176929) 500000), (mkRat (71299) 200000)), ((mkRat (985481) 1000000), 1), ((mkRat (986053) 1000000), 1), ((mkRat (440253) 500000), (mkRat (887067) 1000000)), ((mkRat (61841) 125000), (mkRat (499967) 1000000)), ((mkRat (92337) 200000), (mkRat (510259) 1000000)), ((mkRat (869863) 1000000), (mkRat (891517) 1000000))]
theorem mmpm_node_rpmmpmStage1Cut17_checked : fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1CutBox16 mmpm_node_rpmmpmStage1CutData17 = some mmpm_node_rpmmpmStage1CutBox17 := by
  decide +kernel

theorem mmpm_node_rpmmpmStage1Cuts_checked :
    fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1.coordinate.updates = some mmpm_node_rpmmpmStage1.coordinate.final := by
  let chunks := mmpm_node_rpmmpmStage1CutData1 ++ (mmpm_node_rpmmpmStage1CutData2 ++ (mmpm_node_rpmmpmStage1CutData3 ++ (mmpm_node_rpmmpmStage1CutData4 ++ (mmpm_node_rpmmpmStage1CutData5 ++ (mmpm_node_rpmmpmStage1CutData6 ++ (mmpm_node_rpmmpmStage1CutData7 ++ (mmpm_node_rpmmpmStage1CutData8 ++ (mmpm_node_rpmmpmStage1CutData9 ++ (mmpm_node_rpmmpmStage1CutData10 ++ (mmpm_node_rpmmpmStage1CutData11 ++ (mmpm_node_rpmmpmStage1CutData12 ++ (mmpm_node_rpmmpmStage1CutData13 ++ (mmpm_node_rpmmpmStage1CutData14 ++ (mmpm_node_rpmmpmStage1CutData15 ++ (mmpm_node_rpmmpmStage1CutData16 ++ (mmpm_node_rpmmpmStage1CutData17))))))))))))))))
  have hUpdates : chunks = mmpm_node_rpmmpmStage1.coordinate.updates := by rfl
  have hFinal : mmpm_node_rpmmpmStage1CutBox17 = mmpm_node_rpmmpmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1Input updates = some mmpm_node_rpmmpmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rpmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmpmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut1_checked (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut2_checked (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut3_checked (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut4_checked (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut5_checked (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut6_checked (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut7_checked (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut8_checked (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut9_checked (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut10_checked (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut11_checked (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut12_checked (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut13_checked (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut14_checked (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut15_checked (fastRefineBox_compose mmpm_node_rpmmpmStage1Cut16_checked (mmpm_node_rpmmpmStage1Cut17_checked))))))))))))))))))

theorem mmpm_node_rpmmpmStage1Coordinate_checked :
    mmpm_node_rpmmpmStage1.coordinate.check .mmpm mmpm_node_rpmmpmStage1Input mmpm_node_rpmmpmStage1Facts5 mmpm_node_rpmmpmStage1Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rpmmpmStage1Factors_checked mmpm_node_rpmmpmStage1Cuts_checked

theorem mmpm_node_rpmmpmStage1_checked : mmpm_node_rpmmpmStage1.check .mmpm mmpm_node_rpmmpmStage1Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rpmmpmStage1Signs_checked mmpm_node_rpmmpmStage1Area_checked (mmpm_node_rpmmpmStage1Records_eq ▸ mmpm_node_rpmmpmStage1Coordinate_checked)

theorem mmpm_node_rpmmpmEnd_checked : mmpm_node_rpmmpmEnd.check .mmpm [((mkRat (493219) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (680671) 1000000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85173) 200000), (mkRat (613739) 1000000)), ((mkRat (35463) 125000), (mkRat (16049) 40000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (71507) 100000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (29783) 50000)), ((mkRat (406409) 1000000), (mkRat (615381) 1000000)), ((mkRat (191687) 250000), (mkRat (892479) 1000000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  apply CoordinateLeaf.check_of_parts mmpm_node_rpmmpmStage1_checked
  decide +kernel

def mmpm_node_rpmmpm : Branch :=
  .refine mmpm_node_rpmmpmStage0 (.coordinateEnd mmpm_node_rpmmpmEnd)

theorem mmpm_node_rpmmpm_checked : mmpm_node_rpmmpm.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  change mmpm_node_rpmmpmStage0.check .mmpm mmpm_node_rpmmpmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) && (mmpm_node_rpmmpmEnd.check .mmpm [((mkRat (493219) 1000000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (680671) 1000000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85173) 200000), (mkRat (613739) 1000000)), ((mkRat (35463) 125000), (mkRat (16049) 40000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (71507) 100000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (29783) 50000)), ((mkRat (406409) 1000000), (mkRat (615381) 1000000)), ((mkRat (191687) 250000), (mkRat (892479) 1000000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))) = true
  rw [mmpm_node_rpmmpmStage0_checked, mmpm_node_rpmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
