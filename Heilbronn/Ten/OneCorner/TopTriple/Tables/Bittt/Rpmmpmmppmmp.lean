module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmmppmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmppmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-12042409837) 113375000000)),
    .box (0, 3, 9) true ((mkRat (731747399) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-2300158127) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 2, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 0, 2, 5, 9⟩ ((5, 7, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 2, 5, 9⟩ ((5, 8, 9), true)],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 9) false, ((mkRat (12666541) 50000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (209360021) 500000000))),
    (.cost (0, 2, 9) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 2, 9) true .box, ((mkRat (881877) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (84792921) 100000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (38532959) 50000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 5, 9) true .box, ((mkRat (32216162991) 50000000000))),
    (.cap (0, 8, 9) true .box, ((mkRat (69714128471) 125000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 2, 7) true .box, ((mkRat (5738869) 6250000))),
    (.cap (1, 2, 8) true .box, ((mkRat (229553719) 250000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (124226149) 226750000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (1, 3, 8) true .box, ((mkRat (418087277) 500000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (10622190697) 22675000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (217128303) 708593750))),
    (.cap (2, 3, 9) true .box, ((mkRat (182415320227) 453500000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (10452227) 12500000))),
    (.cap (2, 4, 8) false .box, ((mkRat (394577) 500000))),
    (.cap (2, 7, 9) true .box, ((mkRat (700181419) 1250000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (1252732313) 2500000000)))], #[⟨.relation (.fan (0, 2, 9) 6), [57, 36, 19], ⟨areaIndex (0, 2, 6), false, ((mkRat (695877) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [60, 41, 19], ⟨areaIndex (0, 3, 6), false, ((mkRat (66193) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [63, 49, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (113511) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [79, 39, 49], ⟨areaIndex (3, 8, 9), false, ((mkRat (529763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 9⟩), [4, 17, 8, 10, 60], ⟨areaIndex (0, 2, 5), true, ((mkRat (106717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 17, 10, 15, 60], ⟨areaIndex (0, 4, 5), true, ((mkRat (285951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [14, 19, 15, 18, 65], ⟨areaIndex (0, 4, 6), true, ((mkRat (65617) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 5, 6⟩), [34, 85, 35, 5, 81], ⟨areaIndex (2, 4, 5), true, ((mkRat (107011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [31, 9, 38, 4, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [39, 2, 27, 9, 83], ⟨areaIndex (1, 3, 4), true, ((mkRat (11919) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [88, 87, 43, 5, 61], ⟨areaIndex (2, 4, 6), true, ((mkRat (101971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [39, 13, 48, 9, 83], ⟨areaIndex (3, 4, 7), true, ((mkRat (62761) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [39, 14, 49, 9, 79], ⟨areaIndex (0, 4, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 7⟩), [37, 14, 47, 7, 76], ⟨areaIndex (0, 7, 8), true, ((mkRat (131131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [33, 93, 39, 8, 60], ⟨areaIndex (2, 4, 9), true, ((mkRat (1959) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [95, 20, 48, 8, 83], ⟨areaIndex (2, 7, 9), true, ((mkRat (202337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [39, 20, 48, 12, 83], ⟨areaIndex (3, 7, 9), true, ((mkRat (39859) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [39, 21, 49, 12, 83], ⟨areaIndex (3, 8, 9), true, ((mkRat (39859) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 5 6), [43, 1, 28, 9, 25, 10, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (64523) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [43, 4, 35, 9, 91, 10, 82], ⟨areaIndex (2, 4, 5), true, ((mkRat (72569) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [92, 18, 47, 99, 42, 87, 79], ⟨areaIndex (0, 6, 7), true, ((mkRat (49871) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [92, 19, 48, 99, 39, 101, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (136627) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 7 8 9), [42, 19, 51, 99, 97, 18, 84], ⟨areaIndex (0, 6, 7), true, ((mkRat (107947) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 4 5 6), [24, 19, 43, 3, 28, 93, 64], ⟨areaIndex (1, 4, 6), true, ((mkRat (105567) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 4 5), [89, 17, 100, 12, 29, 93, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (174997) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 2 4 5 6), [100, 19, 43, 8, 35, 93, 64], ⟨areaIndex (2, 4, 6), true, ((mkRat (149851) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [105, 19, 43, 12, 40, 93, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (1927) 12500))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [86, 23, 43, 0, 102, 22, 66], ⟨areaIndex (0, 5, 6), true, ((mkRat (71839) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [92, 85, 13, 29, 11, 100, 58], ⟨areaIndex (2, 5, 7), true, ((mkRat (34933) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [39, 85, 93, 29, 12, 100, 58], ⟨areaIndex (2, 5, 9), true, ((mkRat (13029) 100000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [39, 6, 93, 30, 12, 106, 58], ⟨areaIndex (2, 6, 9), true, ((mkRat (149751) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 0 2 4 5), [100, 11, 86, 31, 85, 92, 55], ⟨areaIndex (3, 5, 7), true, ((mkRat (4023) 40000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 43, 89, 108, 9, 35, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (104657) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 9), [39, 108, 93, 113, 12, 43, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (49799) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [35, 85, 108], ⟨areaIndex (0, 2, 6), true, ((mkRat (68679) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [109, 85, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (339449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [111, 57, 19], ⟨areaIndex (0, 2, 6), false, ((mkRat (319563) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [113, 10, 108], ⟨areaIndex (0, 3, 6), true, ((mkRat (68267) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [112, 10, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (11463) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [98, 12, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (335581) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [43, 102, 108], ⟨areaIndex (0, 4, 5), true, ((mkRat (74661) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [49, 63, 93], ⟨areaIndex (0, 8, 9), false, ((mkRat (266991) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [108, 19, 114], ⟨areaIndex (0, 5, 9), true, ((mkRat (84069) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [103, 19, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (293947) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 6)), [43, 104, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (291567) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [95, 96, 48], ⟨areaIndex (2, 4, 7), true, ((mkRat (393287) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 97, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (77059) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 98, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (77059) 200000))⟩⟩,
    ⟨.relation (.quad (1, 5, 8, 4) [6, 9] false), [73], ⟨areaIndex (1, 5, 8), true, ((mkRat (218789) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 5, 7, 8, 9) true)) ⟨areaIndex (0, 5, 9), areaIndex (0, 8, 9), areaIndex (0, 5, 8), (mkRat (1023) 1000)⟩, [123, 122], ⟨areaIndex (0, 5, 8), true, ((mkRat (160747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [55, 100, 121, 85, 119, 31, 127], ⟨areaIndex (3, 5, 7), true, ((mkRat (152287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [55, 100, 121, 85, 120, 32, 128], ⟨areaIndex (3, 5, 8), true, ((mkRat (797) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [55, 106, 102, 115, 12, 33, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (9153) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [117, 35, 108, 85, 9, 89, 107], ⟨areaIndex (3, 4, 5), true, ((mkRat (4683) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [117, 35, 108, 85, 12, 33, 133], ⟨areaIndex (3, 5, 9), true, ((mkRat (195489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 0, 3, true⟩, [57, 111, 19, 115, 4, 60], ⟨areaIndex (0, 3, 6), false, ((mkRat (151179) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [58, 134, 121, 10, 58], ⟨areaIndex (0, 4, 5), false, ((mkRat (664201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, false⟩, [58, 134, 121, 10, 59, 13], ⟨areaIndex (0, 5, 7), false, ((mkRat (97669) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, false⟩, [58, 134, 121, 10, 60, 93], ⟨areaIndex (0, 5, 9), false, ((mkRat (109887) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [58, 134, 121, 10, 53, 69], ⟨areaIndex (1, 4, 5), false, ((mkRat (46211) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [58, 134, 121, 10, 94, 42, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (51003) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [136, 113, 108, 10, 13, 127, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (188039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [136, 113, 108, 10, 14, 128, 45], ⟨areaIndex (4, 5, 8), true, ((mkRat (188039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [136, 113, 108, 10, 93, 39, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (22271) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [60, 135, 123, 10, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (60603) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 2, false⟩, [60, 135, 123, 10, 4, 8], ⟨areaIndex (0, 2, 5), true, ((mkRat (112999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [60, 133, 19, 118, 9, 93], ⟨areaIndex (0, 4, 6), true, ((mkRat (172049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 9, false⟩, [137, 43, 108, 147, 8, 95, 110], ⟨areaIndex (2, 6, 9), true, ((mkRat (23723) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [137, 43, 108, 147, 12, 39, 135], ⟨areaIndex (3, 6, 9), true, ((mkRat (101849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 3, false⟩, [63, 49, 21, 93, 4, 89, 32], ⟨areaIndex (2, 3, 9), true, ((mkRat (20813) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [63, 49, 21, 93, 116, 126, 37], ⟨areaIndex (2, 7, 9), true, ((mkRat (222169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [63, 49, 21, 93, 119, 127, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (213517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 5, 7, false⟩, [63, 49, 21, 93, 16, 142, 141], ⟨areaIndex (5, 7, 9), true, ((mkRat (190781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 9), 6, 1, 4, true⟩, [139, 114, 19, 108, 2, 125, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (12661) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [140, 43, 28, 154, 1, 9, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (72779) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 4, false⟩, [140, 43, 28, 154, 2, 137], ⟨areaIndex (0, 4, 6), false, ((mkRat (378143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 5, 8, false⟩, [140, 43, 28, 154, 129, 143], ⟨areaIndex (5, 6, 8), true, ((mkRat (40937) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [75, 48, 151, 95, 55, 56], ⟨areaIndex (0, 2, 9), false, ((mkRat (27343) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [78, 48, 152, 39, 58, 59], ⟨areaIndex (0, 3, 9), false, ((mkRat (841067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [78, 48, 152, 39, 10, 137, 138], ⟨areaIndex (0, 5, 9), false, ((mkRat (542969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 8, true⟩, [78, 48, 152, 39, 79, 42], ⟨areaIndex (3, 8, 9), false, ((mkRat (517681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, true⟩, [79, 49, 98, 39, 113, 43, 157], ⟨areaIndex (5, 6, 9), true, ((mkRat (51853) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 146, 145], ⟨areaIndex (0, 1, 2), true, ((mkRat (254507) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [35, 146, 108], ⟨areaIndex (0, 2, 6), true, ((mkRat (349677) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [158, 148, 19], ⟨areaIndex (0, 2, 6), false, ((mkRat (9253) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [131, 10, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (338287) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [132, 10, 130], ⟨areaIndex (0, 3, 8), true, ((mkRat (413147) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [159, 149, 19], ⟨areaIndex (0, 3, 6), false, ((mkRat (544369) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [43, 147, 108], ⟨areaIndex (0, 4, 5), true, ((mkRat (408727) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [108, 19, 162], ⟨areaIndex (0, 5, 9), true, ((mkRat (10637) 31250))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [43, 154, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (31261) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [39, 152, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (399517) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [48, 144, 153], ⟨areaIndex (4, 5, 7), true, ((mkRat (6174) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 9⟩), [4, 170, 8, 10, 159], ⟨areaIndex (0, 2, 5), true, ((mkRat (183) 1600))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [9, 19, 155, 93, 159], ⟨areaIndex (0, 4, 6), true, ((mkRat (178793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 1, 90, 12, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (12413) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [31, 9, 172, 4, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (139331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [42, 14, 47, 167, 79], ⟨areaIndex (0, 7, 8), true, ((mkRat (143853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [150, 93, 39, 8, 159], ⟨areaIndex (2, 4, 9), true, ((mkRat (12671) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [43, 4, 35, 9, 106, 10, 168], ⟨areaIndex (2, 4, 5), true, ((mkRat (92331) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 9), [35, 12, 162, 4, 148, 10, 168], ⟨areaIndex (2, 5, 9), true, ((mkRat (84351) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [172, 18, 47, 155, 42, 175, 79], ⟨areaIndex (0, 6, 7), true, ((mkRat (122421) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [172, 19, 48, 155, 39, 182, 156], ⟨areaIndex (3, 7, 9), true, ((mkRat (10893) 50000))⟩⟩,
    ⟨.relation (.six 0 9 1 4 5 6), [171, 19, 43, 3, 28, 93, 160], ⟨areaIndex (1, 4, 6), true, ((mkRat (13103) 100000))⟩⟩,
    ⟨.relation (.six 0 9 2 4 5 6), [180, 19, 43, 8, 35, 93, 160], ⟨areaIndex (2, 4, 6), true, ((mkRat (184593) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [134, 19, 43, 12, 113, 93, 160], ⟨areaIndex (3, 4, 6), true, ((mkRat (197343) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [169, 23, 43, 163, 175, 22, 66], ⟨areaIndex (0, 5, 6), true, ((mkRat (174237) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [172, 174, 13, 29, 166, 180, 58], ⟨areaIndex (2, 5, 7), true, ((mkRat (43553) 250000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 9), [182, 144, 124, 43, 19, 173, 137], ⟨areaIndex (6, 7, 9), true, ((mkRat (7313) 62500))⟩⟩,
    ⟨.relation (.six 4 5 0 6 8 9), [18, 144, 21, 43, 19, 143, 137], ⟨areaIndex (6, 8, 9), true, ((mkRat (53657) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 43, 177, 187, 9, 35, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (6929) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [128, 187, 14, 191, 167, 43, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (184087) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 9), [39, 187, 93, 191, 12, 43, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (103711) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 51, 172, 21, 166, 49, 62], ⟨areaIndex (3, 8, 9), true, ((mkRat (57353) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [185, 164, 175], ⟨areaIndex (0, 2, 4), true, ((mkRat (713063) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [35, 174, 187], ⟨areaIndex (0, 2, 6), true, ((mkRat (95403) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [188, 174, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (381587) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [191, 10, 187], ⟨areaIndex (0, 3, 6), true, ((mkRat (378101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [43, 175, 187], ⟨areaIndex (0, 4, 5), true, ((mkRat (44603) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [187, 19, 193], ⟨areaIndex (0, 5, 9), true, ((mkRat (92737) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [182, 19, 189], ⟨areaIndex (0, 7, 9), true, ((mkRat (332429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 19, 190], ⟨areaIndex (0, 8, 9), true, ((mkRat (146657) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 6)), [43, 184, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (31703) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [179, 151, 48], ⟨areaIndex (2, 4, 7), true, ((mkRat (416537) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 183, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (20193) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 194, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (103853) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [48, 46, 189], ⟨areaIndex (4, 6, 7), true, ((mkRat (9469) 31250))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [49, 46, 190], ⟨areaIndex (4, 6, 8), true, ((mkRat (146657) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 5, 7, 8, 9) true)) ⟨areaIndex (0, 5, 9), areaIndex (0, 8, 9), areaIndex (0, 5, 8), (mkRat (1023) 1000)⟩, [200, 122], ⟨areaIndex (0, 5, 8), true, ((mkRat (177321) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [195], ⟨areaIndex (0, 1, 3), true, ((mkRat (713063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [55, 180, 199, 174, 166, 31, 205], ⟨areaIndex (3, 5, 7), true, ((mkRat (173849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [55, 180, 199, 174, 167, 32, 206], ⟨areaIndex (3, 5, 8), true, ((mkRat (94497) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [55, 185, 175, 196, 12, 150, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (102959) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [165, 35, 187, 174, 9, 177, 186], ⟨areaIndex (3, 4, 5), true, ((mkRat (52053) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [165, 35, 187, 174, 12, 150, 213], ⟨areaIndex (3, 5, 9), true, ((mkRat (108191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [58, 214, 199, 10, 58], ⟨areaIndex (0, 4, 5), false, ((mkRat (319043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, false⟩, [58, 214, 199, 10, 59, 13], ⟨areaIndex (0, 5, 7), false, ((mkRat (58323) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, false⟩, [58, 214, 199, 10, 159, 93], ⟨areaIndex (0, 5, 9), false, ((mkRat (522681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [58, 214, 199, 10, 53, 69], ⟨areaIndex (1, 4, 5), false, ((mkRat (458279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [58, 214, 199, 10, 178, 42, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (2127) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [168, 191, 187, 10, 13, 205, 207], ⟨areaIndex (4, 5, 7), true, ((mkRat (82983) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [168, 191, 187, 10, 14, 206, 208], ⟨areaIndex (4, 5, 8), true, ((mkRat (103499) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [168, 191, 187, 10, 93, 39, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (573) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [159, 215, 200, 10, 210, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (42813) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 2, false⟩, [159, 215, 200, 10, 4, 8], ⟨areaIndex (0, 2, 5), true, ((mkRat (23551) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [159, 215, 200, 10, 52, 176], ⟨areaIndex (1, 3, 5), false, ((mkRat (426421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 2, 3, true⟩, [159, 215, 200, 10, 54, 74], ⟨areaIndex (2, 3, 5), false, ((mkRat (56229) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [159, 215, 200, 10, 58, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (434221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 7, true⟩, [159, 215, 200, 10, 59, 80], ⟨areaIndex (3, 5, 7), false, ((mkRat (212897) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 1, true⟩, [159, 213, 19, 198, 210, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (19273) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [159, 213, 19, 198, 9, 93], ⟨areaIndex (0, 4, 6), true, ((mkRat (36431) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 9, false⟩, [216, 43, 187, 231, 8, 179, 181], ⟨areaIndex (2, 6, 9), true, ((mkRat (41393) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [216, 43, 187, 231, 12, 39, 215], ⟨areaIndex (3, 6, 9), true, ((mkRat (26977) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 3, false⟩, [63, 49, 202, 93, 4, 177, 32], ⟨areaIndex (2, 3, 9), true, ((mkRat (109451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [63, 49, 202, 93, 197, 204, 37], ⟨areaIndex (2, 7, 9), true, ((mkRat (240373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [63, 49, 202, 93, 166, 205, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (57749) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 5, 7, false⟩, [63, 49, 202, 93, 16, 221, 220], ⟨areaIndex (5, 7, 9), true, ((mkRat (210523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 9), 6, 1, 4, true⟩, [218, 193, 19, 187, 2, 203, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (132861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 4, false⟩, [219, 43, 28, 238, 2, 216], ⟨areaIndex (0, 4, 6), false, ((mkRat (90059) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [75, 48, 235, 179, 55, 56], ⟨areaIndex (0, 2, 9), false, ((mkRat (174899) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [78, 48, 236, 39, 10, 216, 217], ⟨areaIndex (0, 5, 9), false, ((mkRat (520813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, true⟩, [79, 49, 194, 39, 191, 43, 192], ⟨areaIndex (5, 6, 9), true, ((mkRat (26789) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 225, 224], ⟨areaIndex (0, 1, 2), true, ((mkRat (553259) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [35, 225, 187], ⟨areaIndex (0, 2, 6), true, ((mkRat (12031) 31250))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [240, 232, 19], ⟨areaIndex (0, 2, 6), false, ((mkRat (57453) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [211, 10, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (359849) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [212, 10, 209], ⟨areaIndex (0, 3, 8), true, ((mkRat (91863) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [159, 233, 19], ⟨areaIndex (0, 3, 6), false, ((mkRat (532251) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [43, 231, 187], ⟨areaIndex (0, 4, 5), true, ((mkRat (28087) 62500))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [43, 238, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (318861) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [179, 235, 48], ⟨areaIndex (2, 4, 7), true, ((mkRat (434741) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [39, 236, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (104249) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [48, 223, 237], ⟨areaIndex (4, 5, 7), true, ((mkRat (418123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [31, 214, 29, 252, 229], ⟨areaIndex (2, 3, 4), true, ((mkRat (36981) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 249, 180, 10, 228], ⟨areaIndex (0, 2, 5), true, ((mkRat (135799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [42, 14, 47, 247, 79], ⟨areaIndex (0, 7, 8), true, ((mkRat (149851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [234, 93, 39, 8, 159], ⟨areaIndex (2, 4, 9), true, ((mkRat (51321) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [43, 4, 35, 9, 185, 10, 248], ⟨areaIndex (2, 4, 5), true, ((mkRat (194937) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 9), [35, 12, 242, 4, 232, 10, 248], ⟨areaIndex (2, 5, 9), true, ((mkRat (44037) 250000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 7 9), [251, 19, 48, 244, 257, 182, 239], ⟨areaIndex (2, 7, 9), true, ((mkRat (246507) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [252, 18, 47, 198, 42, 231, 79], ⟨areaIndex (0, 6, 7), true, ((mkRat (5079) 40000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [252, 19, 48, 198, 39, 261, 239], ⟨areaIndex (3, 7, 9), true, ((mkRat (47609) 200000))⟩⟩,
    ⟨.relation (.six 0 6 3 7 8 9), [42, 19, 51, 198, 262, 18, 161], ⟨areaIndex (0, 6, 7), true, ((mkRat (31849) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 4 5 6), [250, 19, 43, 3, 28, 93, 241], ⟨areaIndex (1, 4, 6), true, ((mkRat (3443) 25000))⟩⟩,
    ⟨.relation (.six 0 9 2 4 5 6), [258, 19, 43, 8, 35, 93, 241], ⟨areaIndex (2, 4, 6), true, ((mkRat (4857) 25000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [214, 19, 43, 12, 191, 93, 241], ⟨areaIndex (3, 4, 6), true, ((mkRat (212773) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [249, 23, 43, 243, 231, 22, 66], ⟨areaIndex (0, 5, 6), true, ((mkRat (188263) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [252, 255, 13, 29, 246, 258, 58], ⟨areaIndex (2, 5, 7), true, ((mkRat (96493) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 6 9), [230, 223, 19, 250, 3, 43, 216], ⟨areaIndex (1, 6, 9), true, ((mkRat (11801) 100000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 9), [263, 223, 201, 43, 19, 253, 216], ⟨areaIndex (6, 7, 9), true, ((mkRat (8267) 62500))⟩⟩,
    ⟨.relation (.six 4 5 0 6 8 9), [18, 223, 202, 43, 19, 222, 216], ⟨areaIndex (6, 8, 9), true, ((mkRat (7487) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 43, 254, 267, 9, 35, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (28609) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [206, 267, 14, 272, 247, 43, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (202089) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 51, 252, 202, 246, 49, 62], ⟨areaIndex (3, 8, 9), true, ((mkRat (6069) 25000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [258, 255, 249], ⟨areaIndex (0, 2, 4), true, ((mkRat (24379) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [35, 255, 267], ⟨areaIndex (0, 2, 6), true, ((mkRat (208531) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [268, 255, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (84357) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [232, 276, 19], ⟨areaIndex (0, 2, 9), true, ((mkRat (717027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [272, 10, 267], ⟨areaIndex (0, 3, 6), true, ((mkRat (395699) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [233, 279, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (140903) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [43, 231, 267], ⟨areaIndex (0, 4, 5), true, ((mkRat (231709) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [267, 19, 242], ⟨areaIndex (0, 5, 9), true, ((mkRat (388419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [263, 19, 270], ⟨areaIndex (0, 7, 9), true, ((mkRat (88167) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 19, 271], ⟨areaIndex (0, 8, 9), true, ((mkRat (4778) 15625))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 5)), [227, 22, 226], ⟨areaIndex (1, 2, 3), false, ((mkRat (558337) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [265, 23, 264], ⟨areaIndex (1, 2, 4), true, ((mkRat (17) 40))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 6)), [43, 264, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (8093) 25000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [257, 260, 48], ⟨areaIndex (2, 4, 7), true, ((mkRat (442149) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 262, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (84809) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 274, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (10719) 25000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [48, 46, 270], ⟨areaIndex (4, 6, 7), true, ((mkRat (4973) 15625))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [49, 46, 271], ⟨areaIndex (4, 6, 8), true, ((mkRat (4778) 15625))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 5, 7, 8, 9) true)) ⟨areaIndex (0, 5, 9), areaIndex (0, 8, 9), areaIndex (0, 5, 8), (mkRat (1023) 1000)⟩, [282, 122], ⟨areaIndex (0, 5, 8), true, ((mkRat (185673) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [275], ⟨areaIndex (0, 1, 3), true, ((mkRat (24379) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [55, 258, 281, 255, 246, 31, 289], ⟨areaIndex (3, 5, 7), true, ((mkRat (94987) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [55, 258, 281, 255, 247, 32, 290], ⟨areaIndex (3, 5, 8), true, ((mkRat (52501) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [245, 35, 267, 255, 9, 254, 266], ⟨areaIndex (3, 4, 5), true, ((mkRat (68741) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [245, 35, 267, 255, 280, 234, 233], ⟨areaIndex (3, 5, 9), true, ((mkRat (46183) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [58, 297, 281, 10, 58], ⟨areaIndex (0, 4, 5), false, ((mkRat (623387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, false⟩, [58, 297, 281, 10, 59, 13], ⟨areaIndex (0, 5, 7), false, ((mkRat (7099) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, false⟩, [58, 297, 281, 10, 159, 93], ⟨areaIndex (0, 5, 9), false, ((mkRat (510211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [58, 297, 281, 10, 256, 42, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (3399) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [248, 272, 267, 10, 13, 289, 291], ⟨areaIndex (4, 5, 7), true, ((mkRat (109117) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [248, 272, 267, 10, 14, 290, 292], ⟨areaIndex (4, 5, 8), true, ((mkRat (432753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [248, 272, 267, 10, 93, 39, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (115803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [159, 298, 282, 10, 294, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (6067) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 2, 9, true⟩, [159, 298, 282, 10, 240, 234], ⟨areaIndex (2, 5, 9), false, ((mkRat (80849) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [159, 298, 282, 10, 58, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (103407) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 7, true⟩, [159, 298, 282, 10, 59, 80], ⟨areaIndex (3, 5, 7), false, ((mkRat (204317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 1, true⟩, [159, 233, 19, 279, 294, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (102723) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [159, 233, 19, 279, 9, 93], ⟨areaIndex (0, 4, 6), true, ((mkRat (2329) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 4, false⟩, [299, 43, 267, 311, 299], ⟨areaIndex (0, 4, 6), false, ((mkRat (85531) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 9, false⟩, [299, 43, 267, 311, 278, 257, 259], ⟨areaIndex (2, 6, 9), true, ((mkRat (54067) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [299, 43, 267, 311, 280, 39, 298], ⟨areaIndex (3, 6, 9), true, ((mkRat (225449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 3, false⟩, [63, 49, 284, 93, 4, 254, 32], ⟨areaIndex (2, 3, 9), true, ((mkRat (28333) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [63, 49, 284, 93, 277, 288, 37], ⟨areaIndex (2, 7, 9), true, ((mkRat (259267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [63, 49, 284, 93, 246, 289, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (30699) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 9), 6, 7, 8, false⟩, [301, 242, 19, 267, 256, 302, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (53907) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [75, 48, 316, 257, 55, 56], ⟨areaIndex (0, 2, 9), false, ((mkRat (174863) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [78, 48, 317, 39, 10, 299, 300], ⟨areaIndex (0, 5, 9), false, ((mkRat (254171) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, true⟩, [79, 49, 274, 39, 272, 43, 273], ⟨areaIndex (5, 6, 9), true, ((mkRat (109959) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [286, 285], ⟨areaIndex (1, 3, 4), true, ((mkRat (120561) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 255, 306], ⟨areaIndex (0, 1, 2), true, ((mkRat (617087) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [265, 276, 311], ⟨areaIndex (0, 2, 4), true, ((mkRat (398831) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [313, 276, 19], ⟨areaIndex (0, 2, 9), true, ((mkRat (72633) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [319, 313, 19], ⟨areaIndex (0, 2, 6), false, ((mkRat (565047) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [295, 10, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (187987) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [296, 10, 293], ⟨areaIndex (0, 3, 8), true, ((mkRat (488677) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [314, 279, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (178537) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [159, 314, 19], ⟨areaIndex (0, 3, 6), false, ((mkRat (261309) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [43, 311, 267], ⟨areaIndex (0, 4, 5), true, ((mkRat (467583) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [267, 19, 321], ⟨areaIndex (0, 5, 9), true, ((mkRat (195611) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [313, 23, 269], ⟨areaIndex (1, 2, 9), true, ((mkRat (213639) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [39, 317, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (53949) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [328, 2, 14, 294, 58], ⟨areaIndex (0, 1, 8), true, ((mkRat (23679) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [10, 3, 294, 332, 159], ⟨areaIndex (0, 1, 5), true, ((mkRat (48861) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 5, 9⟩), [315, 22, 29, 333, 307], ⟨areaIndex (1, 2, 3), true, ((mkRat (19433) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 294, 322, 329, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (246883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [31, 297, 29, 334, 309], ⟨areaIndex (2, 3, 4), true, ((mkRat (160803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [339, 13, 334, 324, 58], ⟨areaIndex (2, 4, 7), true, ((mkRat (229919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [29, 331, 258, 10, 308], ⟨areaIndex (0, 2, 5), true, ((mkRat (931) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [42, 14, 47, 328, 79], ⟨areaIndex (0, 7, 8), true, ((mkRat (76833) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [315, 93, 39, 325, 159], ⟨areaIndex (2, 4, 9), true, ((mkRat (1674) 15625))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [43, 4, 35, 9, 265, 10, 330], ⟨areaIndex (2, 4, 5), true, ((mkRat (100127) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 9), [35, 329, 321, 4, 313, 10, 330], ⟨areaIndex (2, 5, 9), true, ((mkRat (92567) 500000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 7 9), [340, 19, 48, 276, 343, 263, 312], ⟨areaIndex (2, 7, 9), true, ((mkRat (139131) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [334, 18, 47, 279, 42, 311, 79], ⟨areaIndex (0, 6, 7), true, ((mkRat (131699) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [334, 19, 48, 279, 39, 347, 312], ⟨areaIndex (3, 7, 9), true, ((mkRat (260683) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 4 5 6), [287, 19, 43, 3, 28, 93, 320], ⟨areaIndex (1, 4, 6), true, ((mkRat (35497) 250000))⟩⟩,
    ⟨.relation (.six 0 9 2 4 5 6), [344, 19, 43, 325, 35, 93, 320], ⟨areaIndex (2, 4, 6), true, ((mkRat (102967) 500000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [297, 19, 43, 329, 272, 93, 320], ⟨areaIndex (3, 4, 6), true, ((mkRat (225767) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [334, 323, 13, 337, 327, 286, 58], ⟨areaIndex (1, 2, 7), true, ((mkRat (538669) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [331, 23, 43, 323, 311, 22, 66], ⟨areaIndex (0, 5, 6), true, ((mkRat (100979) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [318, 323, 342, 23, 18, 352, 68], ⟨areaIndex (0, 6, 7), true, ((mkRat (71289) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [334, 341, 13, 29, 327, 344, 58], ⟨areaIndex (2, 5, 7), true, ((mkRat (205903) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 6 9), [310, 305, 19, 287, 3, 43, 299], ⟨areaIndex (1, 6, 9), true, ((mkRat (124251) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 9), [354, 305, 283, 43, 19, 303, 299], ⟨areaIndex (6, 7, 9), true, ((mkRat (144213) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 8 9), [18, 305, 284, 43, 19, 304, 299], ⟨areaIndex (6, 8, 9), true, ((mkRat (25491) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 8), [294, 49, 328, 27, 335, 39, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (206957) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 43, 339, 353, 9, 35, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (119063) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [290, 353, 14, 360, 328, 43, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (216541) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 9), [39, 353, 359, 360, 329, 43, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (110797) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 51, 334, 284, 327, 49, 62], ⟨areaIndex (3, 8, 9), true, ((mkRat (127179) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 341, 336], ⟨areaIndex (0, 1, 2), true, ((mkRat (39553) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [344, 341, 331], ⟨areaIndex (0, 2, 4), true, ((mkRat (816797) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [35, 326, 353], ⟨areaIndex (0, 2, 5), false, ((mkRat (270089) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [35, 341, 353], ⟨areaIndex (0, 2, 6), true, ((mkRat (221959) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [355, 341, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (447863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [313, 367, 19], ⟨areaIndex (0, 2, 9), true, ((mkRat (376593) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [360, 10, 353], ⟨areaIndex (0, 3, 6), true, ((mkRat (414021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [314, 370, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (73247) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [43, 311, 353], ⟨areaIndex (0, 4, 5), true, ((mkRat (240639) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [48, 62, 359], ⟨areaIndex (0, 7, 9), false, ((mkRat (662787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [49, 63, 359], ⟨areaIndex (0, 8, 9), false, ((mkRat (526087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [353, 19, 362], ⟨areaIndex (0, 5, 9), true, ((mkRat (81151) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [354, 19, 357], ⟨areaIndex (0, 7, 9), true, ((mkRat (379791) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 19, 358], ⟨areaIndex (0, 8, 9), true, ((mkRat (62691) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [350, 23, 349], ⟨areaIndex (1, 2, 4), true, ((mkRat (220461) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [378, 68, 73], ⟨areaIndex (2, 4, 8), false, ((mkRat (156743) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [343, 346, 48], ⟨areaIndex (2, 4, 7), true, ((mkRat (239199) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 348, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (446683) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 363, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (220179) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [48, 46, 357], ⟨areaIndex (4, 6, 7), true, ((mkRat (330213) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [49, 46, 358], ⟨areaIndex (4, 6, 8), true, ((mkRat (62691) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 5, 7, 8, 9) true)) ⟨areaIndex (0, 5, 9), areaIndex (0, 8, 9), areaIndex (0, 5, 8), (mkRat (1023) 1000)⟩, [375, 374], ⟨areaIndex (0, 5, 8), true, ((mkRat (197091) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [365], ⟨areaIndex (0, 1, 3), true, ((mkRat (816797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [55, 344, 372, 341, 327, 31, 381], ⟨areaIndex (3, 5, 7), true, ((mkRat (202351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [55, 344, 372, 341, 328, 32, 382], ⟨areaIndex (3, 5, 8), true, ((mkRat (111989) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [55, 350, 311, 367, 371, 315, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (57119) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [326, 35, 353, 341, 9, 339, 351], ⟨areaIndex (3, 4, 5), true, ((mkRat (289397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [326, 35, 353, 341, 371, 315, 389], ⟨areaIndex (3, 5, 9), true, ((mkRat (245589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [58, 390, 372, 10, 58], ⟨areaIndex (0, 4, 5), false, ((mkRat (304477) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, false⟩, [58, 390, 372, 10, 59, 13], ⟨areaIndex (0, 5, 7), false, ((mkRat (44231) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, false⟩, [58, 390, 372, 10, 159, 359], ⟨areaIndex (0, 5, 9), false, ((mkRat (19889) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [58, 390, 372, 10, 53, 69], ⟨areaIndex (1, 4, 5), false, ((mkRat (90801) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [330, 360, 353, 10, 13, 381, 383], ⟨areaIndex (4, 5, 7), true, ((mkRat (458099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [330, 360, 353, 10, 14, 382, 384], ⟨areaIndex (4, 5, 8), true, ((mkRat (44919) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [330, 360, 353, 10, 359, 39, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (118961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [159, 391, 375, 10, 386, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (211029) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [159, 391, 375, 10, 52, 338], ⟨areaIndex (1, 3, 5), false, ((mkRat (379699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [159, 391, 375, 10, 58, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (196597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 7, true⟩, [159, 391, 375, 10, 59, 80], ⟨areaIndex (3, 5, 7), false, ((mkRat (48951) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [159, 391, 375, 10, 342, 42, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (55357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [159, 389, 19, 370, 9, 359], ⟨areaIndex (0, 4, 6), true, ((mkRat (194543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 4, false⟩, [392, 43, 353, 404, 392], ⟨areaIndex (0, 4, 6), false, ((mkRat (78499) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 9, false⟩, [392, 43, 353, 404, 369, 343, 345], ⟨areaIndex (2, 6, 9), true, ((mkRat (230719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [392, 43, 353, 404, 371, 39, 391], ⟨areaIndex (3, 6, 9), true, ((mkRat (14963) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 1, 2, true⟩, [63, 49, 377, 359, 364, 66, 68], ⟨areaIndex (1, 2, 9), false, ((mkRat (154313) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [63, 49, 377, 359, 368, 380, 37], ⟨areaIndex (2, 7, 9), true, ((mkRat (279197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 9), 6, 7, 8, false⟩, [394, 362, 19, 353, 342, 403, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (109831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 3, false⟩, [395, 43, 28, 349, 337, 339, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (29921) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [75, 48, 409, 343, 55, 56], ⟨areaIndex (0, 2, 9), false, ((mkRat (436841) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 5, false⟩, [75, 48, 409, 343, 29, 401, 402], ⟨areaIndex (3, 5, 9), false, ((mkRat (338917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [78, 48, 348, 39, 10, 392, 393], ⟨areaIndex (0, 5, 9), false, ((mkRat (496097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 8, true⟩, [78, 48, 348, 39, 32, 379, 37], ⟨areaIndex (2, 8, 9), false, ((mkRat (138973) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, true⟩, [79, 49, 363, 39, 360, 43, 361], ⟨areaIndex (5, 6, 9), true, ((mkRat (56219) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 341, 399], ⟨areaIndex (0, 1, 2), true, ((mkRat (332009) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [350, 367, 404], ⟨areaIndex (0, 2, 4), true, ((mkRat (168879) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [406, 367, 19], ⟨areaIndex (0, 2, 9), true, ((mkRat (767637) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [412, 406, 19], ⟨areaIndex (0, 2, 6), false, ((mkRat (549963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [390, 10, 372], ⟨areaIndex (0, 3, 4), true, ((mkRat (34547) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [387, 10, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (388351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [388, 10, 385], ⟨areaIndex (0, 3, 8), true, ((mkRat (514069) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [407, 370, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (746429) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [159, 407, 19], ⟨areaIndex (0, 3, 6), false, ((mkRat (508659) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [43, 404, 353], ⟨areaIndex (0, 4, 5), true, ((mkRat (489501) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [353, 19, 416], ⟨areaIndex (0, 5, 9), true, ((mkRat (101849) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [423, 2, 14, 386, 58], ⟨areaIndex (0, 1, 8), true, ((mkRat (155007) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [10, 3, 386, 427, 159], ⟨areaIndex (0, 1, 5), true, ((mkRat (423651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [421, 19, 370, 359, 159], ⟨areaIndex (0, 4, 6), true, ((mkRat (1579) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 9⟩), [35, 419, 406, 341, 420], ⟨areaIndex (2, 5, 9), true, ((mkRat (1923) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [31, 390, 29, 381, 402], ⟨areaIndex (2, 3, 4), true, ((mkRat (87403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 7, 9⟩), [31, 391, 29, 348, 402], ⟨areaIndex (2, 3, 9), true, ((mkRat (12023) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [432, 13, 381, 418, 58], ⟨areaIndex (2, 4, 7), true, ((mkRat (502841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [432, 359, 39, 418, 58], ⟨areaIndex (2, 4, 9), true, ((mkRat (57853) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [434, 26, 47, 378, 379], ⟨areaIndex (1, 4, 7), true, ((mkRat (13999) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [401, 366, 344, 10, 426], ⟨areaIndex (2, 3, 5), false, ((mkRat (35781) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 427, 431, 10, 413], ⟨areaIndex (0, 2, 5), true, ((mkRat (82279) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [42, 14, 47, 423, 79], ⟨areaIndex (0, 7, 8), true, ((mkRat (78483) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [39, 376, 48, 424, 80], ⟨areaIndex (0, 4, 9), true, ((mkRat (10451) 50000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [378, 422, 434, 386, 436, 4, 58], ⟨areaIndex (1, 2, 7), true, ((mkRat (298767) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 5 6), [43, 386, 28, 421, 349, 10, 425], ⟨areaIndex (1, 4, 5), true, ((mkRat (333207) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 5 6 9), [28, 424, 416, 386, 356, 10, 425], ⟨areaIndex (1, 5, 9), true, ((mkRat (16987) 50000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [43, 4, 35, 421, 350, 10, 425], ⟨areaIndex (2, 4, 5), true, ((mkRat (53141) 250000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 7 9), [434, 19, 48, 367, 435, 354, 405], ⟨areaIndex (2, 7, 9), true, ((mkRat (41619) 125000))⟩⟩,
    ⟨.relation (.six 0 6 2 7 8 9), [37, 19, 51, 367, 445, 18, 415], ⟨areaIndex (0, 6, 7), true, ((mkRat (18191) 125000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [381, 19, 48, 370, 39, 446, 405], ⟨areaIndex (3, 7, 9), true, ((mkRat (298027) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [382, 19, 49, 370, 39, 18, 405], ⟨areaIndex (3, 8, 9), true, ((mkRat (70149) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 4 5 6), [442, 19, 43, 3, 28, 440, 414], ⟨areaIndex (1, 4, 6), true, ((mkRat (149137) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 2 4 5 6), [444, 19, 43, 419, 35, 440, 414], ⟨areaIndex (2, 4, 6), true, ((mkRat (44587) 200000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [390, 19, 43, 424, 360, 440, 414], ⟨areaIndex (3, 4, 6), true, ((mkRat (30543) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [426, 23, 43, 417, 430, 22, 66], ⟨areaIndex (0, 5, 6), true, ((mkRat (107327) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 9), [46, 417, 19, 378, 440, 23, 408], ⟨areaIndex (0, 4, 6), true, ((mkRat (197971) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [410, 417, 439, 23, 18, 441, 68], ⟨areaIndex (0, 6, 7), true, ((mkRat (155843) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [421, 35, 426, 411, 10, 450, 420], ⟨areaIndex (3, 4, 5), true, ((mkRat (145137) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 6 9), [367, 398, 19, 444, 419, 43, 392], ⟨areaIndex (2, 6, 9), true, ((mkRat (236417) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 9), [454, 398, 376, 43, 19, 396, 392], ⟨areaIndex (6, 7, 9), true, ((mkRat (158407) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 8 9), [18, 398, 377, 43, 19, 397, 392], ⟨areaIndex (6, 8, 9), true, ((mkRat (134639) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 8), [386, 49, 423, 27, 428, 39, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (216979) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 43, 432, 452, 421, 35, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (126493) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 9), [39, 452, 459, 460, 424, 43, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (58923) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [442, 392, 429], ⟨areaIndex (0, 1, 4), true, ((mkRat (2311) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [443, 429, 414], ⟨areaIndex (0, 1, 9), true, ((mkRat (133647) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [444, 438, 426], ⟨areaIndex (0, 2, 4), true, ((mkRat (866623) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [35, 438, 452], ⟨areaIndex (0, 2, 6), true, ((mkRat (118053) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [456, 412, 19], ⟨areaIndex (0, 2, 6), false, ((mkRat (108853) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [456, 465, 19], ⟨areaIndex (0, 2, 9), true, ((mkRat (801629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [455, 10, 426], ⟨areaIndex (0, 3, 4), true, ((mkRat (34911) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [460, 10, 452], ⟨areaIndex (0, 3, 6), true, ((mkRat (434147) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [407, 469, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (153311) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [447, 470, 373], ⟨areaIndex (0, 3, 7), true, ((mkRat (80359) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [448, 470, 374], ⟨areaIndex (0, 3, 8), true, ((mkRat (65133) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [43, 453, 452], ⟨areaIndex (0, 4, 5), true, ((mkRat (809) 1600))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [49, 63, 459], ⟨areaIndex (0, 8, 9), false, ((mkRat (103213) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [452, 19, 461], ⟨areaIndex (0, 5, 9), true, ((mkRat (851) 2000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [454, 19, 457], ⟨areaIndex (0, 7, 9), true, ((mkRat (1629) 4000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 5)), [437, 22, 400], ⟨areaIndex (1, 2, 3), false, ((mkRat (116401) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [450, 23, 449], ⟨areaIndex (1, 2, 4), true, ((mkRat (29067) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [478, 68, 73], ⟨areaIndex (2, 4, 8), false, ((mkRat (151913) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [435, 445, 48], ⟨areaIndex (2, 4, 7), true, ((mkRat (270829) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 447, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (484027) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 448, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (116649) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [49, 46, 458], ⟨areaIndex (4, 6, 8), true, ((mkRat (320639) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 5, 7, 8, 9) true)) ⟨areaIndex (0, 5, 9), areaIndex (0, 8, 9), areaIndex (0, 5, 8), (mkRat (1023) 1000)⟩, [475, 474], ⟨areaIndex (0, 5, 8), true, ((mkRat (210851) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [464], ⟨areaIndex (0, 1, 3), true, ((mkRat (866623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [55, 444, 473, 438, 471, 31, 481], ⟨areaIndex (3, 5, 7), true, ((mkRat (44597) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [55, 450, 453, 465, 472, 32, 482], ⟨areaIndex (3, 6, 8), true, ((mkRat (182423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [55, 450, 453, 465, 470, 433, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (248549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 0, 2, true⟩, [466, 35, 452, 438, 466], ⟨areaIndex (0, 2, 5), false, ((mkRat (236611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 0, 7, false⟩, [466, 35, 452, 438, 56, 454], ⟨areaIndex (0, 5, 7), false, ((mkRat (26099) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 2, 9, false⟩, [466, 35, 452, 438, 467, 456], ⟨areaIndex (2, 5, 9), true, ((mkRat (26057) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [466, 35, 452, 438, 468, 432, 451], ⟨areaIndex (3, 4, 5), true, ((mkRat (157547) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 8, false⟩, [466, 35, 452, 438, 472, 32, 487], ⟨areaIndex (3, 5, 8), true, ((mkRat (15521) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [466, 35, 452, 438, 470, 433, 488], ⟨areaIndex (3, 5, 9), true, ((mkRat (134733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 0, 4, true⟩, [412, 456, 19, 465, 464, 459], ⟨areaIndex (0, 4, 6), true, ((mkRat (104761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [58, 492, 473, 10, 58], ⟨areaIndex (0, 4, 5), false, ((mkRat (583257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, false⟩, [58, 492, 473, 10, 159, 459], ⟨areaIndex (0, 5, 9), false, ((mkRat (474483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [425, 460, 452, 10, 14, 482, 483], ⟨areaIndex (4, 5, 8), true, ((mkRat (11877) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [425, 460, 452, 10, 459, 39, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (123831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [159, 494, 475, 10, 485, 463], ⟨areaIndex (0, 1, 5), true, ((mkRat (29249) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 2, 4, true⟩, [159, 494, 475, 10, 55, 432, 435], ⟨areaIndex (2, 4, 5), false, ((mkRat (70573) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 2, 7, true⟩, [159, 494, 475, 10, 56, 31, 77], ⟨areaIndex (2, 5, 7), false, ((mkRat (5519) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [159, 494, 475, 10, 58, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (369921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 7, true⟩, [159, 494, 475, 10, 59, 80], ⟨areaIndex (3, 5, 7), false, ((mkRat (46527) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 9, true⟩, [159, 494, 475, 10, 159], ⟨areaIndex (3, 5, 9), false, ((mkRat (322567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 9, false⟩, [159, 494, 475, 10, 476, 447], ⟨areaIndex (5, 7, 9), true, ((mkRat (9) 32))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 3, 4, true⟩, [159, 488, 19, 469, 58, 39], ⟨areaIndex (3, 4, 6), false, ((mkRat (322007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 4, false⟩, [496, 43, 452, 495, 496], ⟨areaIndex (0, 4, 6), false, ((mkRat (275603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 9, false⟩, [496, 43, 452, 495, 467, 435, 491], ⟨areaIndex (2, 6, 9), true, ((mkRat (129197) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [496, 43, 452, 495, 470, 39, 494], ⟨areaIndex (3, 6, 9), true, ((mkRat (263789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 3, false⟩, [62, 48, 476, 459, 4, 432, 31], ⟨areaIndex (2, 3, 9), true, ((mkRat (31901) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 5, false⟩, [62, 48, 476, 459, 438, 501, 502], ⟨areaIndex (2, 5, 9), false, ((mkRat (273199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 9), 6, 0, 2, true⟩, [497, 461, 19, 452, 489, 412], ⟨areaIndex (0, 2, 6), false, ((mkRat (531821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 9), 6, 3, 5, false⟩, [497, 461, 19, 452, 10, 505], ⟨areaIndex (3, 5, 6), false, ((mkRat (15613) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [75, 48, 445, 435, 55, 56], ⟨areaIndex (0, 2, 9), false, ((mkRat (436237) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 5, false⟩, [75, 48, 445, 435, 29, 503, 504], ⟨areaIndex (3, 5, 9), false, ((mkRat (319561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [78, 48, 447, 39, 10, 496, 490], ⟨areaIndex (0, 5, 9), false, ((mkRat (94773) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [478, 477], ⟨areaIndex (1, 3, 4), true, ((mkRat (74319) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 438, 500], ⟨areaIndex (0, 1, 2), true, ((mkRat (362771) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [450, 465, 495], ⟨areaIndex (0, 2, 4), true, ((mkRat (904669) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [513, 35, 452], ⟨areaIndex (0, 2, 5), false, ((mkRat (224167) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [509, 465, 19], ⟨areaIndex (0, 2, 9), true, ((mkRat (411803) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [515, 465, 19], ⟨areaIndex (2, 6, 9), false, ((mkRat (153631) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [515, 509, 19], ⟨areaIndex (0, 2, 6), false, ((mkRat (13027) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [492, 10, 473], ⟨areaIndex (0, 3, 4), true, ((mkRat (913719) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [493, 10, 484], ⟨areaIndex (0, 3, 8), true, ((mkRat (552187) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [510, 469, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (98867) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [159, 510, 19], ⟨areaIndex (0, 3, 6), false, ((mkRat (242139) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [43, 495, 452], ⟨areaIndex (0, 4, 5), true, ((mkRat (64647) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [48, 459, 476], ⟨areaIndex (0, 4, 7), true, ((mkRat (717229) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [517, 19, 461], ⟨areaIndex (0, 5, 6), false, ((mkRat (263019) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [48, 499, 506], ⟨areaIndex (4, 5, 7), true, ((mkRat (498081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [526, 462, 14, 485, 58], ⟨areaIndex (0, 1, 8), true, ((mkRat (344533) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [527, 462, 459, 485, 58], ⟨areaIndex (0, 1, 9), true, ((mkRat (153841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [10, 534, 485, 475, 159], ⟨areaIndex (0, 1, 5), true, ((mkRat (9449) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 9⟩), [469, 534, 485, 19, 159], ⟨areaIndex (0, 1, 6), true, ((mkRat (127323) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 6, 9⟩), [520, 19, 465, 459, 515], ⟨areaIndex (0, 4, 6), true, ((mkRat (53467) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 9⟩), [509, 519, 23, 522, 524], ⟨areaIndex (1, 2, 9), true, ((mkRat (63347) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 5, 6⟩), [450, 438, 35, 520, 524], ⟨areaIndex (2, 4, 5), true, ((mkRat (28983) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 5, 6, 9⟩), [35, 522, 509, 438, 524], ⟨areaIndex (2, 5, 9), true, ((mkRat (114297) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 5, 9⟩), [511, 22, 29, 538, 512], ⟨areaIndex (1, 2, 3), true, ((mkRat (4319) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [31, 539, 29, 480, 502], ⟨areaIndex (2, 3, 4), true, ((mkRat (12729) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 9⟩), [31, 540, 29, 445, 502], ⟨areaIndex (2, 3, 9), true, ((mkRat (36963) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [482, 485, 518, 526, 58], ⟨areaIndex (1, 3, 8), true, ((mkRat (286737) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [31, 544, 42, 541, 70], ⟨areaIndex (2, 3, 8), true, ((mkRat (93031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 6, 9⟩), [543, 460, 29, 510, 516], ⟨areaIndex (2, 3, 6), true, ((mkRat (135293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [542, 459, 39, 520, 58], ⟨areaIndex (2, 4, 9), true, ((mkRat (32361) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 8, 9⟩), [547, 14, 49, 520, 479], ⟨areaIndex (0, 4, 9), true, ((mkRat (57259) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 475, 540, 10, 516], ⟨areaIndex (0, 2, 5), true, ((mkRat (190357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [516, 521, 29, 475, 540], ⟨areaIndex (0, 3, 5), false, ((mkRat (28053) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 6⟩), [35, 529, 43, 549, 531], ⟨areaIndex (2, 4, 5), true, ((mkRat (125087) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 4, 6⟩), [35, 529, 43, 549, 501], ⟨areaIndex (0, 5, 6), true, ((mkRat (233093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 7⟩), [29, 532, 551, 486, 503], ⟨areaIndex (2, 5, 7), true, ((mkRat (138011) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 8⟩), [29, 498, 551, 493, 503], ⟨areaIndex (2, 5, 8), true, ((mkRat (35923) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 4, 6, 8⟩), [554, 43, 35, 498, 501], ⟨areaIndex (5, 6, 8), true, ((mkRat (25119) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 4, 5⟩), [43, 536, 28, 537, 531], ⟨areaIndex (1, 4, 6), true, ((mkRat (8283) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 5⟩), [546, 552, 35, 469, 524], ⟨areaIndex (3, 5, 6), true, ((mkRat (34501) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 5⟩), [514, 524, 35, 469, 552], ⟨areaIndex (2, 3, 6), false, ((mkRat (175813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [543, 548, 39, 522, 159], ⟨areaIndex (2, 4, 9), true, ((mkRat (131331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [559, 476, 48, 522, 77], ⟨areaIndex (0, 4, 9), true, ((mkRat (9289) 40000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 5 6), [43, 485, 28, 525, 556, 10, 528], ⟨areaIndex (1, 4, 5), true, ((mkRat (373707) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [482, 19, 49, 469, 39, 18, 508], ⟨areaIndex (3, 8, 9), true, ((mkRat (33533) 100000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 4 5), [542, 475, 551, 527, 29, 560, 515], ⟨areaIndex (3, 4, 5), true, ((mkRat (350873) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 4 5), [542, 475, 551, 527, 29, 560, 503], ⟨areaIndex (0, 2, 9), true, ((mkRat (206887) 250000))⟩⟩,
    ⟨.relation (.six 0 9 2 4 5 6), [551, 19, 43, 564, 35, 560, 517], ⟨areaIndex (2, 4, 6), true, ((mkRat (4017) 15625))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [563, 19, 43, 527, 557, 560, 517], ⟨areaIndex (3, 4, 6), true, ((mkRat (7293) 25000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [563, 19, 43, 527, 557, 560, 507], ⟨areaIndex (0, 5, 9), true, ((mkRat (85859) 200000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [514, 66, 43, 541, 566, 22, 563], ⟨areaIndex (1, 2, 6), false, ((mkRat (125877) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 9), [10, 559, 567, 542, 527, 551, 516], ⟨areaIndex (0, 2, 4), true, ((mkRat (465509) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [485, 565, 525, 23, 53, 558, 524], ⟨areaIndex (1, 3, 4), true, ((mkRat (454869) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 5), [485, 35, 535, 546, 550, 568, 524], ⟨areaIndex (1, 3, 5), true, ((mkRat (243453) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [525, 35, 529, 546, 10, 565, 503], ⟨areaIndex (0, 2, 6), true, ((mkRat (60437) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [39, 572, 560, 546, 527, 565, 58], ⟨areaIndex (2, 6, 9), true, ((mkRat (70541) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 5 9), [516, 524, 567, 546, 527, 35, 573], ⟨areaIndex (0, 3, 5), false, ((mkRat (61807) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 5 9), [10, 573, 567, 546, 527, 35, 524], ⟨areaIndex (3, 5, 9), true, ((mkRat (37873) 125000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 5 9), [567, 31, 527, 553, 574, 77, 516], ⟨areaIndex (0, 2, 7), true, ((mkRat (591431) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 5), [503, 67, 570, 553, 561, 31, 571], ⟨areaIndex (2, 4, 7), false, ((mkRat (368367) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 5 6), [524, 503, 549, 566, 552, 542, 35], ⟨areaIndex (0, 3, 4), false, ((mkRat (482553) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 5 6), [549, 566, 35, 525, 552, 542, 503], ⟨areaIndex (0, 2, 6), true, ((mkRat (508161) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 5 6), [549, 566, 35, 525, 552, 542, 524], ⟨areaIndex (3, 4, 5), true, ((mkRat (360749) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 9), [46, 10, 19, 580, 560, 557, 516], ⟨areaIndex (0, 4, 6), true, ((mkRat (232339) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 2 4 6 9), [565, 575, 46, 29, 559, 557, 503], ⟨areaIndex (2, 6, 9), true, ((mkRat (282943) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 2 4 6 9), [523, 503, 565, 575, 46, 29, 557], ⟨areaIndex (2, 4, 9), false, ((mkRat (196517) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 2 4 7), [569, 42, 530, 545, 576, 482, 577], ⟨areaIndex (0, 3, 8), true, ((mkRat (72833) 125000))⟩⟩,
    ⟨.relation (.six 3 9 0 2 4 6), [565, 527, 581, 543, 579, 39, 55], ⟨areaIndex (3, 6, 9), true, ((mkRat (5699) 20000))⟩⟩,
    ⟨.relation (.six 3 9 0 2 5 6), [524, 516, 35, 527, 552, 543, 585], ⟨areaIndex (0, 2, 5), false, ((mkRat (25661) 125000))⟩⟩,
    ⟨.relation (.six 3 9 0 2 5 6), [524, 516, 35, 527, 552, 543, 549], ⟨areaIndex (3, 6, 9), false, ((mkRat (3073) 10000))⟩⟩,
    ⟨.relation (.six 3 9 0 2 5 6), [549, 585, 35, 527, 552, 543, 524], ⟨areaIndex (3, 5, 9), true, ((mkRat (77849) 250000))⟩⟩,
    ⟨.relation (.six 3 9 4 5 6 8), [43, 562, 555, 39, 483, 588, 587], ⟨areaIndex (4, 5, 8), true, ((mkRat (251207) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 6 9), [523, 496, 19, 551, 564, 43, 579], ⟨areaIndex (4, 5, 9), false, ((mkRat (155433) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 1 2 3 8), [68, 503, 541, 589, 545, 561, 551], ⟨areaIndex (1, 3, 8), false, ((mkRat (785071) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 8), [485, 49, 584, 27, 533, 39, 591], ⟨areaIndex (0, 4, 9), true, ((mkRat (25331) 100000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 5), [29, 592, 549, 39, 574, 583, 590], ⟨areaIndex (0, 2, 3), true, ((mkRat (109171) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [593, 43, 542, 552, 525, 35, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (142601) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 9), [39, 552, 592, 594, 527, 43, 578], ⟨areaIndex (5, 6, 9), true, ((mkRat (68053) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 5), [586, 587, 29, 19, 10, 582, 595], ⟨areaIndex (0, 2, 3), false, ((mkRat (206621) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 4 5), [569, 595, 551, 19, 549, 46, 523], ⟨areaIndex (0, 4, 5), true, ((mkRat (34109) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [542, 596, 578], ⟨areaIndex (0, 2, 4), false, ((mkRat (968063) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [551, 549, 597], ⟨areaIndex (0, 2, 4), true, ((mkRat (39451) 40000))⟩⟩]⟩, .interval 599 598⟩

def bittt_node_rpmmpmmppmmpEndInput : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881877) 1000000))]

def bittt_node_rpmmpmmppmmpEndFacts0 : List SFact := (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmmpmmppmmpEndSignData1 : List SignStep := (bittt_node_rpmmpmmppmmpEnd.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmpEndFacts1 : List SFact := bittt_node_rpmmpmmppmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmpEndFacts0
theorem bittt_node_rpmmpmmppmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts0 bittt_node_rpmmpmmppmmpEndSignData1 = some bittt_node_rpmmpmmppmmpEndFacts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmpEndSignData2 : List SignStep := (bittt_node_rpmmpmmppmmpEnd.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmpEndFacts2 : List SFact := bittt_node_rpmmpmmppmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmpEndFacts1
theorem bittt_node_rpmmpmmppmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts1 bittt_node_rpmmpmmppmmpEndSignData2 = some bittt_node_rpmmpmmppmmpEndFacts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmpEndSignData3 : List SignStep := (bittt_node_rpmmpmmppmmpEnd.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmpEndFacts3 : List SFact := bittt_node_rpmmpmmppmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmpEndFacts2
theorem bittt_node_rpmmpmmppmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts2 bittt_node_rpmmpmmppmmpEndSignData3 = some bittt_node_rpmmpmmppmmpEndFacts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmpEndSignData4 : List SignStep := (bittt_node_rpmmpmmppmmpEnd.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmpEndFacts4 : List SFact := bittt_node_rpmmpmmppmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmpEndFacts3
theorem bittt_node_rpmmpmmppmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts3 bittt_node_rpmmpmmppmmpEndSignData4 = some bittt_node_rpmmpmmppmmpEndFacts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmpEndSignData5 : List SignStep := (bittt_node_rpmmpmmppmmpEnd.signs.drop 32).take 8
def bittt_node_rpmmpmmppmmpEndFacts5 : List SFact := bittt_node_rpmmpmmppmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmpEndFacts4
theorem bittt_node_rpmmpmmppmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts4 bittt_node_rpmmpmmppmmpEndSignData5 = some bittt_node_rpmmpmmppmmpEndFacts5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmpEndSignData6 : List SignStep := (bittt_node_rpmmpmmppmmpEnd.signs.drop 40).take 2
def bittt_node_rpmmpmmppmmpEndFacts6 : List SFact := bittt_node_rpmmpmmppmmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmpEndFacts5
theorem bittt_node_rpmmpmmppmmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts5 bittt_node_rpmmpmmppmmpEndSignData6 = some bittt_node_rpmmpmmppmmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts0 bittt_node_rpmmpmmppmmpEnd.signs = some bittt_node_rpmmpmmppmmpEndFacts6 := by
  let chunks := bittt_node_rpmmpmmppmmpEndSignData1 ++ (bittt_node_rpmmpmmppmmpEndSignData2 ++ (bittt_node_rpmmpmmppmmpEndSignData3 ++ (bittt_node_rpmmpmmppmmpEndSignData4 ++ (bittt_node_rpmmpmmppmmpEndSignData5 ++ (bittt_node_rpmmpmmppmmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts0 steps = some bittt_node_rpmmpmmppmmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmpEndSigns1_checked (replaySigns_compose bittt_node_rpmmpmmppmmpEndSigns2_checked (replaySigns_compose bittt_node_rpmmpmmppmmpEndSigns3_checked (replaySigns_compose bittt_node_rpmmpmmppmmpEndSigns4_checked (replaySigns_compose bittt_node_rpmmpmmppmmpEndSigns5_checked (bittt_node_rpmmpmmppmmpEndSigns6_checked))))))

theorem bittt_node_rpmmpmmppmmpEndSeeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndSeeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndSeeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndSeeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndSeeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndSeeds5_checked :
    (listSlice bittt_node_rpmmpmmppmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndSeeds6_checked :
    (listSlice bittt_node_rpmmpmmppmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndSeeds7_checked :
    (listSlice bittt_node_rpmmpmmppmmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndSeeds8_checked :
    (listSlice bittt_node_rpmmpmmppmmpEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndSeeds9_checked :
    (listSlice bittt_node_rpmmpmmppmmpEnd.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndSeeds10_checked :
    (listSlice bittt_node_rpmmpmmppmmpEnd.area.seeds (80,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndSeeds_checked : bittt_node_rpmmpmmppmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmpEndSeeds0_checked, bittt_node_rpmmpmmppmmpEndSeeds1_checked, bittt_node_rpmmpmmppmmpEndSeeds2_checked, bittt_node_rpmmpmmppmmpEndSeeds3_checked, bittt_node_rpmmpmmppmmpEndSeeds4_checked, bittt_node_rpmmpmmppmmpEndSeeds5_checked, bittt_node_rpmmpmmppmmpEndSeeds6_checked, bittt_node_rpmmpmmppmmpEndSeeds7_checked, bittt_node_rpmmpmmppmmpEndSeeds8_checked, bittt_node_rpmmpmmppmmpEndSeeds9_checked, bittt_node_rpmmpmmppmmpEndSeeds10_checked]

def bittt_node_rpmmpmmppmmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨19, true, ((mkRat (12666541) 50000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨28, true, ((mkRat (209360021) 500000000))⟩,
    ⟨29, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨29, false, ((mkRat (881877) 1000000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨39, false, ((mkRat (84792921) 100000000))⟩,
    ⟨45, false, ((mkRat (38532959) 50000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨59, false, ((mkRat (32216162991) 50000000000))⟩,
    ⟨89, false, ((mkRat (69714128471) 125000000000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨127, false, ((mkRat (5738869) 6250000))⟩,
    ⟨128, false, ((mkRat (229553719) 250000000))⟩,
    ⟨134, false, ((mkRat (124226149) 226750000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨138, false, ((mkRat (418087277) 500000000))⟩,
    ⟨145, false, ((mkRat (10622190697) 22675000000))⟩,
    ⟨148, false, ((mkRat (217128303) 708593750))⟩,
    ⟨239, false, ((mkRat (182415320227) 453500000000))⟩,
    ⟨247, false, ((mkRat (10452227) 12500000))⟩,
    ⟨248, false, ((mkRat (394577) 500000))⟩,
    ⟨279, false, ((mkRat (700181419) 1250000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨379, false, ((mkRat (1252732313) 2500000000))⟩,
    ⟨26, false, ((mkRat (695877) 1000000))⟩,
    ⟨36, false, ((mkRat (66193) 100000))⟩,
    ⟨49, false, ((mkRat (113511) 250000))⟩,
    ⟨389, false, ((mkRat (529763) 1000000))⟩,
    ⟨25, true, ((mkRat (106717) 1000000))⟩,
    ⟨45, true, ((mkRat (285951) 1000000))⟩,
    ⟨46, true, ((mkRat (65617) 500000))⟩,
    ⟨245, true, ((mkRat (107011) 1000000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨134, true, ((mkRat (11919) 62500))⟩,
    ⟨246, true, ((mkRat (101971) 1000000))⟩,
    ⟨347, true, ((mkRat (62761) 200000))⟩,
    ⟨49, true, ((mkRat (99531) 500000))⟩,
    ⟨78, true, ((mkRat (131131) 1000000))⟩,
    ⟨249, true, ((mkRat (1959) 20000))⟩,
    ⟨279, true, ((mkRat (202337) 1000000))⟩,
    ⟨379, true, ((mkRat (39859) 200000))⟩,
    ⟨389, true, ((mkRat (39859) 200000))⟩,
    ⟨36, true, ((mkRat (64523) 200000))⟩,
    ⟨245, true, ((mkRat (72569) 500000))⟩,
    ⟨67, true, ((mkRat (49871) 500000))⟩,
    ⟨46, true, ((mkRat (136627) 1000000))⟩,
    ⟨67, true, ((mkRat (107947) 1000000))⟩,
    ⟨146, true, ((mkRat (105567) 1000000))⟩,
    ⟨345, true, ((mkRat (174997) 1000000))⟩,
    ⟨246, true, ((mkRat (149851) 1000000))⟩,
    ⟨346, true, ((mkRat (1927) 12500))⟩,
    ⟨56, true, ((mkRat (71839) 500000))⟩,
    ⟨257, true, ((mkRat (34933) 250000))⟩,
    ⟨259, true, ((mkRat (13029) 100000))⟩,
    ⟨269, true, ((mkRat (149751) 1000000))⟩,
    ⟨357, true, ((mkRat (4023) 40000))⟩,
    ⟨356, true, ((mkRat (104657) 1000000))⟩,
    ⟨569, true, ((mkRat (49799) 500000))⟩,
    ⟨26, true, ((mkRat (68679) 200000))⟩,
    ⟨27, true, ((mkRat (339449) 1000000))⟩,
    ⟨26, false, ((mkRat (319563) 500000))⟩,
    ⟨36, true, ((mkRat (68267) 200000))⟩,
    ⟨37, true, ((mkRat (11463) 40000))⟩,
    ⟨38, true, ((mkRat (335581) 1000000))⟩,
    ⟨45, true, ((mkRat (74661) 200000))⟩,
    ⟨89, false, ((mkRat (266991) 500000))⟩,
    ⟨59, true, ((mkRat (84069) 250000))⟩,
    ⟨79, true, ((mkRat (293947) 1000000))⟩,
    ⟨145, true, ((mkRat (291567) 1000000))⟩,
    ⟨247, true, ((mkRat (393287) 1000000))⟩,
    ⟨347, true, ((mkRat (77059) 200000))⟩,
    ⟨348, true, ((mkRat (77059) 200000))⟩,
    ⟨158, true, ((mkRat (218789) 500000))⟩,
    ⟨58, true, ((mkRat (160747) 1000000))⟩,
    ⟨357, true, ((mkRat (152287) 1000000))⟩,
    ⟨358, true, ((mkRat (797) 5000))⟩,
    ⟨369, true, ((mkRat (9153) 50000))⟩,
    ⟨345, true, ((mkRat (4683) 20000))⟩,
    ⟨359, true, ((mkRat (195489) 1000000))⟩,
    ⟨36, false, ((mkRat (151179) 250000))⟩,
    ⟨45, false, ((mkRat (664201) 1000000))⟩,
    ⟨57, false, ((mkRat (97669) 200000))⟩,
    ⟨59, false, ((mkRat (109887) 200000))⟩,
    ⟨145, false, ((mkRat (46211) 100000))⟩,
    ⟨578, true, ((mkRat (51003) 500000))⟩,
    ⟨457, true, ((mkRat (188039) 500000))⟩,
    ⟨458, true, ((mkRat (188039) 500000))⟩,
    ⟨459, true, ((mkRat (22271) 200000))⟩,
    ⟨15, true, ((mkRat (60603) 200000))⟩,
    ⟨25, true, ((mkRat (112999) 1000000))⟩,
    ⟨46, true, ((mkRat (172049) 1000000))⟩,
    ⟨269, true, ((mkRat (23723) 125000))⟩,
    ⟨369, true, ((mkRat (101849) 500000))⟩,
    ⟨239, true, ((mkRat (20813) 200000))⟩,
    ⟨279, true, ((mkRat (222169) 1000000))⟩,
    ⟨379, true, ((mkRat (213517) 1000000))⟩,
    ⟨579, true, ((mkRat (190781) 1000000))⟩,
    ⟨146, true, ((mkRat (12661) 100000))⟩,
    ⟨36, true, ((mkRat (72779) 200000))⟩,
    ⟨46, false, ((mkRat (378143) 1000000))⟩,
    ⟨568, true, ((mkRat (40937) 250000))⟩,
    ⟨29, false, ((mkRat (27343) 31250))⟩,
    ⟨39, false, ((mkRat (841067) 1000000))⟩,
    ⟨59, false, ((mkRat (542969) 1000000))⟩,
    ⟨389, false, ((mkRat (517681) 1000000))⟩,
    ⟨569, true, ((mkRat (51853) 500000))⟩,
    ⟨12, true, ((mkRat (254507) 500000))⟩,
    ⟨26, true, ((mkRat (349677) 1000000))⟩,
    ⟨26, false, ((mkRat (9253) 15625))⟩,
    ⟨37, true, ((mkRat (338287) 1000000))⟩,
    ⟨38, true, ((mkRat (413147) 1000000))⟩,
    ⟨36, false, ((mkRat (544369) 1000000))⟩,
    ⟨45, true, ((mkRat (408727) 1000000))⟩,
    ⟨59, true, ((mkRat (10637) 31250))⟩,
    ⟨145, true, ((mkRat (31261) 100000))⟩,
    ⟨347, true, ((mkRat (399517) 1000000))⟩,
    ⟨457, true, ((mkRat (6174) 15625))⟩,
    ⟨25, true, ((mkRat (183) 1600))⟩,
    ⟨46, true, ((mkRat (178793) 1000000))⟩,
    ⟨139, true, ((mkRat (12413) 62500))⟩,
    ⟨234, true, ((mkRat (139331) 1000000))⟩,
    ⟨78, true, ((mkRat (143853) 1000000))⟩,
    ⟨249, true, ((mkRat (12671) 125000))⟩,
    ⟨245, true, ((mkRat (92331) 500000))⟩,
    ⟨259, true, ((mkRat (84351) 500000))⟩,
    ⟨67, true, ((mkRat (122421) 1000000))⟩,
    ⟨379, true, ((mkRat (10893) 50000))⟩,
    ⟨146, true, ((mkRat (13103) 100000))⟩,
    ⟨246, true, ((mkRat (184593) 1000000))⟩,
    ⟨346, true, ((mkRat (197343) 1000000))⟩,
    ⟨56, true, ((mkRat (174237) 1000000))⟩,
    ⟨257, true, ((mkRat (43553) 250000))⟩,
    ⟨679, true, ((mkRat (7313) 62500))⟩,
    ⟨689, true, ((mkRat (53657) 500000))⟩,
    ⟨356, true, ((mkRat (6929) 62500))⟩,
    ⟨568, true, ((mkRat (184087) 1000000))⟩,
    ⟨569, true, ((mkRat (103711) 1000000))⟩,
    ⟨389, true, ((mkRat (57353) 250000))⟩,
    ⟨24, true, ((mkRat (713063) 1000000))⟩,
    ⟨26, true, ((mkRat (95403) 250000))⟩,
    ⟨27, true, ((mkRat (381587) 1000000))⟩,
    ⟨36, true, ((mkRat (378101) 1000000))⟩,
    ⟨45, true, ((mkRat (44603) 100000))⟩,
    ⟨59, true, ((mkRat (92737) 250000))⟩,
    ⟨79, true, ((mkRat (332429) 1000000))⟩,
    ⟨89, true, ((mkRat (146657) 500000))⟩,
    ⟨145, true, ((mkRat (31703) 100000))⟩,
    ⟨247, true, ((mkRat (416537) 1000000))⟩,
    ⟨347, true, ((mkRat (20193) 50000))⟩,
    ⟨348, true, ((mkRat (103853) 250000))⟩,
    ⟨467, true, ((mkRat (9469) 31250))⟩,
    ⟨468, true, ((mkRat (146657) 500000))⟩,
    ⟨58, true, ((mkRat (177321) 1000000))⟩,
    ⟨13, true, ((mkRat (713063) 1000000))⟩,
    ⟨357, true, ((mkRat (173849) 1000000))⟩,
    ⟨358, true, ((mkRat (94497) 500000))⟩,
    ⟨369, true, ((mkRat (102959) 500000))⟩,
    ⟨345, true, ((mkRat (52053) 200000))⟩,
    ⟨359, true, ((mkRat (108191) 500000))⟩,
    ⟨45, false, ((mkRat (319043) 500000))⟩,
    ⟨57, false, ((mkRat (58323) 125000))⟩,
    ⟨59, false, ((mkRat (522681) 1000000))⟩,
    ⟨145, false, ((mkRat (458279) 1000000))⟩,
    ⟨578, true, ((mkRat (2127) 20000))⟩,
    ⟨457, true, ((mkRat (82983) 200000))⟩,
    ⟨458, true, ((mkRat (103499) 250000))⟩,
    ⟨459, true, ((mkRat (573) 5000))⟩,
    ⟨15, true, ((mkRat (42813) 125000))⟩,
    ⟨25, true, ((mkRat (23551) 200000))⟩,
    ⟨135, false, ((mkRat (426421) 1000000))⟩,
    ⟨235, false, ((mkRat (56229) 250000))⟩,
    ⟨345, false, ((mkRat (434221) 1000000))⟩,
    ⟨357, false, ((mkRat (212897) 500000))⟩,
    ⟨16, true, ((mkRat (19273) 100000))⟩,
    ⟨46, true, ((mkRat (36431) 200000))⟩,
    ⟨269, true, ((mkRat (41393) 200000))⟩,
    ⟨369, true, ((mkRat (26977) 125000))⟩,
    ⟨239, true, ((mkRat (109451) 1000000))⟩,
    ⟨279, true, ((mkRat (240373) 1000000))⟩,
    ⟨379, true, ((mkRat (57749) 250000))⟩,
    ⟨579, true, ((mkRat (210523) 1000000))⟩,
    ⟨146, true, ((mkRat (132861) 1000000))⟩,
    ⟨46, false, ((mkRat (90059) 250000))⟩,
    ⟨29, false, ((mkRat (174899) 200000))⟩,
    ⟨59, false, ((mkRat (520813) 1000000))⟩,
    ⟨569, true, ((mkRat (26789) 250000))⟩,
    ⟨12, true, ((mkRat (553259) 1000000))⟩,
    ⟨26, true, ((mkRat (12031) 31250))⟩,
    ⟨26, false, ((mkRat (57453) 100000))⟩,
    ⟨37, true, ((mkRat (359849) 1000000))⟩,
    ⟨38, true, ((mkRat (91863) 200000))⟩,
    ⟨36, false, ((mkRat (532251) 1000000))⟩,
    ⟨45, true, ((mkRat (28087) 62500))⟩,
    ⟨145, true, ((mkRat (318861) 1000000))⟩,
    ⟨247, true, ((mkRat (434741) 1000000))⟩,
    ⟨347, true, ((mkRat (104249) 250000))⟩,
    ⟨457, true, ((mkRat (418123) 1000000))⟩,
    ⟨234, true, ((mkRat (36981) 250000))⟩,
    ⟨25, true, ((mkRat (135799) 1000000))⟩,
    ⟨78, true, ((mkRat (149851) 1000000))⟩,
    ⟨249, true, ((mkRat (51321) 500000))⟩,
    ⟨245, true, ((mkRat (194937) 1000000))⟩,
    ⟨259, true, ((mkRat (44037) 250000))⟩,
    ⟨279, true, ((mkRat (246507) 1000000))⟩,
    ⟨67, true, ((mkRat (5079) 40000))⟩,
    ⟨379, true, ((mkRat (47609) 200000))⟩,
    ⟨67, true, ((mkRat (31849) 250000))⟩,
    ⟨146, true, ((mkRat (3443) 25000))⟩,
    ⟨246, true, ((mkRat (4857) 25000))⟩,
    ⟨346, true, ((mkRat (212773) 1000000))⟩,
    ⟨56, true, ((mkRat (188263) 1000000))⟩,
    ⟨257, true, ((mkRat (96493) 500000))⟩,
    ⟨169, true, ((mkRat (11801) 100000))⟩,
    ⟨679, true, ((mkRat (8267) 62500))⟩,
    ⟨689, true, ((mkRat (7487) 62500))⟩,
    ⟨356, true, ((mkRat (28609) 250000))⟩,
    ⟨568, true, ((mkRat (202089) 1000000))⟩,
    ⟨389, true, ((mkRat (6069) 25000))⟩,
    ⟨24, true, ((mkRat (24379) 31250))⟩,
    ⟨26, true, ((mkRat (208531) 500000))⟩,
    ⟨27, true, ((mkRat (84357) 200000))⟩,
    ⟨29, true, ((mkRat (717027) 1000000))⟩,
    ⟨36, true, ((mkRat (395699) 1000000))⟩,
    ⟨39, true, ((mkRat (140903) 200000))⟩,
    ⟨45, true, ((mkRat (231709) 500000))⟩,
    ⟨59, true, ((mkRat (388419) 1000000))⟩,
    ⟨79, true, ((mkRat (88167) 250000))⟩,
    ⟨89, true, ((mkRat (4778) 15625))⟩,
    ⟨123, false, ((mkRat (558337) 1000000))⟩,
    ⟨124, true, ((mkRat (17) 40))⟩,
    ⟨145, true, ((mkRat (8093) 25000))⟩,
    ⟨247, true, ((mkRat (442149) 1000000))⟩,
    ⟨347, true, ((mkRat (84809) 200000))⟩,
    ⟨348, true, ((mkRat (10719) 25000))⟩,
    ⟨467, true, ((mkRat (4973) 15625))⟩,
    ⟨468, true, ((mkRat (4778) 15625))⟩,
    ⟨58, true, ((mkRat (185673) 1000000))⟩,
    ⟨13, true, ((mkRat (24379) 31250))⟩,
    ⟨357, true, ((mkRat (94987) 500000))⟩,
    ⟨358, true, ((mkRat (52501) 250000))⟩,
    ⟨345, true, ((mkRat (68741) 250000))⟩,
    ⟨359, true, ((mkRat (46183) 200000))⟩,
    ⟨45, false, ((mkRat (623387) 1000000))⟩,
    ⟨57, false, ((mkRat (7099) 15625))⟩,
    ⟨59, false, ((mkRat (510211) 1000000))⟩,
    ⟨578, true, ((mkRat (3399) 31250))⟩,
    ⟨457, true, ((mkRat (109117) 250000))⟩,
    ⟨458, true, ((mkRat (432753) 1000000))⟩,
    ⟨459, true, ((mkRat (115803) 1000000))⟩,
    ⟨15, true, ((mkRat (6067) 15625))⟩,
    ⟨259, false, ((mkRat (80849) 250000))⟩,
    ⟨345, false, ((mkRat (103407) 250000))⟩,
    ⟨357, false, ((mkRat (204317) 500000))⟩,
    ⟨16, true, ((mkRat (102723) 500000))⟩,
    ⟨46, true, ((mkRat (2329) 12500))⟩,
    ⟨46, false, ((mkRat (85531) 250000))⟩,
    ⟨269, true, ((mkRat (54067) 250000))⟩,
    ⟨369, true, ((mkRat (225449) 1000000))⟩,
    ⟨239, true, ((mkRat (28333) 250000))⟩,
    ⟨279, true, ((mkRat (259267) 1000000))⟩,
    ⟨379, true, ((mkRat (30699) 125000))⟩,
    ⟨678, true, ((mkRat (53907) 500000))⟩,
    ⟨29, false, ((mkRat (174863) 200000))⟩,
    ⟨59, false, ((mkRat (254171) 500000))⟩,
    ⟨569, true, ((mkRat (109959) 1000000))⟩,
    ⟨134, true, ((mkRat (120561) 500000))⟩,
    ⟨12, true, ((mkRat (617087) 1000000))⟩,
    ⟨24, true, ((mkRat (398831) 500000))⟩,
    ⟨29, true, ((mkRat (72633) 100000))⟩,
    ⟨26, false, ((mkRat (565047) 1000000))⟩,
    ⟨37, true, ((mkRat (187987) 500000))⟩,
    ⟨38, true, ((mkRat (488677) 1000000))⟩,
    ⟨39, true, ((mkRat (178537) 250000))⟩,
    ⟨36, false, ((mkRat (261309) 500000))⟩,
    ⟨45, true, ((mkRat (467583) 1000000))⟩,
    ⟨59, true, ((mkRat (195611) 500000))⟩,
    ⟨129, true, ((mkRat (213639) 500000))⟩,
    ⟨347, true, ((mkRat (53949) 125000))⟩,
    ⟨18, true, ((mkRat (23679) 40000))⟩,
    ⟨15, true, ((mkRat (48861) 125000))⟩,
    ⟨123, true, ((mkRat (19433) 125000))⟩,
    ⟨139, true, ((mkRat (246883) 1000000))⟩,
    ⟨234, true, ((mkRat (160803) 1000000))⟩,
    ⟨247, true, ((mkRat (229919) 500000))⟩,
    ⟨25, true, ((mkRat (931) 6250))⟩,
    ⟨78, true, ((mkRat (76833) 500000))⟩,
    ⟨249, true, ((mkRat (1674) 15625))⟩,
    ⟨245, true, ((mkRat (100127) 500000))⟩,
    ⟨259, true, ((mkRat (92567) 500000))⟩,
    ⟨279, true, ((mkRat (139131) 500000))⟩,
    ⟨67, true, ((mkRat (131699) 1000000))⟩,
    ⟨379, true, ((mkRat (260683) 1000000))⟩,
    ⟨146, true, ((mkRat (35497) 250000))⟩,
    ⟨246, true, ((mkRat (102967) 500000))⟩,
    ⟨346, true, ((mkRat (225767) 1000000))⟩,
    ⟨127, true, ((mkRat (538669) 1000000))⟩,
    ⟨56, true, ((mkRat (100979) 500000))⟩,
    ⟨67, true, ((mkRat (71289) 500000))⟩,
    ⟨257, true, ((mkRat (205903) 1000000))⟩,
    ⟨169, true, ((mkRat (124251) 1000000))⟩,
    ⟨679, true, ((mkRat (144213) 1000000))⟩,
    ⟨689, true, ((mkRat (25491) 200000))⟩,
    ⟨49, true, ((mkRat (206957) 1000000))⟩,
    ⟨356, true, ((mkRat (119063) 1000000))⟩,
    ⟨568, true, ((mkRat (216541) 1000000))⟩,
    ⟨569, true, ((mkRat (110797) 1000000))⟩,
    ⟨389, true, ((mkRat (127179) 500000))⟩,
    ⟨12, true, ((mkRat (39553) 62500))⟩,
    ⟨24, true, ((mkRat (816797) 1000000))⟩,
    ⟨25, false, ((mkRat (270089) 1000000))⟩,
    ⟨26, true, ((mkRat (221959) 500000))⟩,
    ⟨27, true, ((mkRat (447863) 1000000))⟩,
    ⟨29, true, ((mkRat (376593) 500000))⟩,
    ⟨36, true, ((mkRat (414021) 1000000))⟩,
    ⟨39, true, ((mkRat (73247) 100000))⟩,
    ⟨45, true, ((mkRat (240639) 500000))⟩,
    ⟨79, false, ((mkRat (662787) 1000000))⟩,
    ⟨89, false, ((mkRat (526087) 1000000))⟩,
    ⟨59, true, ((mkRat (81151) 200000))⟩,
    ⟨79, true, ((mkRat (379791) 1000000))⟩,
    ⟨89, true, ((mkRat (62691) 200000))⟩,
    ⟨124, true, ((mkRat (220461) 500000))⟩,
    ⟨248, false, ((mkRat (156743) 200000))⟩,
    ⟨247, true, ((mkRat (239199) 500000))⟩,
    ⟨347, true, ((mkRat (446683) 1000000))⟩,
    ⟨348, true, ((mkRat (220179) 500000))⟩,
    ⟨467, true, ((mkRat (330213) 1000000))⟩,
    ⟨468, true, ((mkRat (62691) 200000))⟩,
    ⟨58, true, ((mkRat (197091) 1000000))⟩,
    ⟨13, true, ((mkRat (816797) 1000000))⟩,
    ⟨357, true, ((mkRat (202351) 1000000))⟩,
    ⟨358, true, ((mkRat (111989) 500000))⟩,
    ⟨369, true, ((mkRat (57119) 250000))⟩,
    ⟨345, true, ((mkRat (289397) 1000000))⟩,
    ⟨359, true, ((mkRat (245589) 1000000))⟩,
    ⟨45, false, ((mkRat (304477) 500000))⟩,
    ⟨57, false, ((mkRat (44231) 100000))⟩,
    ⟨59, false, ((mkRat (19889) 40000))⟩,
    ⟨145, false, ((mkRat (90801) 200000))⟩,
    ⟨457, true, ((mkRat (458099) 1000000))⟩,
    ⟨458, true, ((mkRat (44919) 100000))⟩,
    ⟨459, true, ((mkRat (118961) 1000000))⟩,
    ⟨15, true, ((mkRat (211029) 500000))⟩,
    ⟨135, false, ((mkRat (379699) 1000000))⟩,
    ⟨345, false, ((mkRat (196597) 500000))⟩,
    ⟨357, false, ((mkRat (48951) 125000))⟩,
    ⟨578, true, ((mkRat (55357) 500000))⟩,
    ⟨46, true, ((mkRat (194543) 1000000))⟩,
    ⟨46, false, ((mkRat (78499) 250000))⟩,
    ⟨269, true, ((mkRat (230719) 1000000))⟩,
    ⟨369, true, ((mkRat (14963) 62500))⟩,
    ⟨129, false, ((mkRat (154313) 250000))⟩,
    ⟨279, true, ((mkRat (279197) 1000000))⟩,
    ⟨678, true, ((mkRat (109831) 1000000))⟩,
    ⟨236, true, ((mkRat (29921) 250000))⟩,
    ⟨29, false, ((mkRat (436841) 500000))⟩,
    ⟨359, false, ((mkRat (338917) 1000000))⟩,
    ⟨59, false, ((mkRat (496097) 1000000))⟩,
    ⟨289, false, ((mkRat (138973) 250000))⟩,
    ⟨569, true, ((mkRat (56219) 500000))⟩,
    ⟨12, true, ((mkRat (332009) 500000))⟩,
    ⟨24, true, ((mkRat (168879) 200000))⟩,
    ⟨29, true, ((mkRat (767637) 1000000))⟩,
    ⟨26, false, ((mkRat (549963) 1000000))⟩,
    ⟨34, true, ((mkRat (34547) 40000))⟩,
    ⟨37, true, ((mkRat (388351) 1000000))⟩,
    ⟨38, true, ((mkRat (514069) 1000000))⟩,
    ⟨39, true, ((mkRat (746429) 1000000))⟩,
    ⟨36, false, ((mkRat (508659) 1000000))⟩,
    ⟨45, true, ((mkRat (489501) 1000000))⟩,
    ⟨59, true, ((mkRat (101849) 250000))⟩,
    ⟨18, true, ((mkRat (155007) 250000))⟩,
    ⟨15, true, ((mkRat (423651) 1000000))⟩,
    ⟨46, true, ((mkRat (1579) 8000))⟩,
    ⟨259, true, ((mkRat (1923) 10000))⟩,
    ⟨234, true, ((mkRat (87403) 500000))⟩,
    ⟨239, true, ((mkRat (12023) 100000))⟩,
    ⟨247, true, ((mkRat (502841) 1000000))⟩,
    ⟨249, true, ((mkRat (57853) 500000))⟩,
    ⟨147, true, ((mkRat (13999) 125000))⟩,
    ⟨235, false, ((mkRat (35781) 200000))⟩,
    ⟨25, true, ((mkRat (82279) 500000))⟩,
    ⟨78, true, ((mkRat (78483) 500000))⟩,
    ⟨49, true, ((mkRat (10451) 50000))⟩,
    ⟨127, true, ((mkRat (298767) 500000))⟩,
    ⟨145, true, ((mkRat (333207) 1000000))⟩,
    ⟨159, true, ((mkRat (16987) 50000))⟩,
    ⟨245, true, ((mkRat (53141) 250000))⟩,
    ⟨279, true, ((mkRat (41619) 125000))⟩,
    ⟨67, true, ((mkRat (18191) 125000))⟩,
    ⟨379, true, ((mkRat (298027) 1000000))⟩,
    ⟨389, true, ((mkRat (70149) 250000))⟩,
    ⟨146, true, ((mkRat (149137) 1000000))⟩,
    ⟨246, true, ((mkRat (44587) 200000))⟩,
    ⟨346, true, ((mkRat (30543) 125000))⟩,
    ⟨56, true, ((mkRat (107327) 500000))⟩,
    ⟨46, true, ((mkRat (197971) 1000000))⟩,
    ⟨67, true, ((mkRat (155843) 1000000))⟩,
    ⟨345, true, ((mkRat (145137) 500000))⟩,
    ⟨269, true, ((mkRat (236417) 1000000))⟩,
    ⟨679, true, ((mkRat (158407) 1000000))⟩,
    ⟨689, true, ((mkRat (134639) 1000000))⟩,
    ⟨49, true, ((mkRat (216979) 1000000))⟩,
    ⟨356, true, ((mkRat (126493) 1000000))⟩,
    ⟨569, true, ((mkRat (58923) 500000))⟩,
    ⟨14, true, ((mkRat (2311) 15625))⟩,
    ⟨19, true, ((mkRat (133647) 500000))⟩,
    ⟨24, true, ((mkRat (866623) 1000000))⟩,
    ⟨26, true, ((mkRat (118053) 250000))⟩,
    ⟨26, false, ((mkRat (108853) 200000))⟩,
    ⟨29, true, ((mkRat (801629) 1000000))⟩,
    ⟨34, true, ((mkRat (34911) 40000))⟩,
    ⟨36, true, ((mkRat (434147) 1000000))⟩,
    ⟨39, true, ((mkRat (153311) 200000))⟩,
    ⟨37, true, ((mkRat (80359) 200000))⟩,
    ⟨38, true, ((mkRat (65133) 125000))⟩,
    ⟨45, true, ((mkRat (809) 1600))⟩,
    ⟨89, false, ((mkRat (103213) 200000))⟩,
    ⟨59, true, ((mkRat (851) 2000))⟩,
    ⟨79, true, ((mkRat (1629) 4000))⟩,
    ⟨123, false, ((mkRat (116401) 250000))⟩,
    ⟨124, true, ((mkRat (29067) 62500))⟩,
    ⟨248, false, ((mkRat (151913) 200000))⟩,
    ⟨247, true, ((mkRat (270829) 500000))⟩,
    ⟨347, true, ((mkRat (484027) 1000000))⟩,
    ⟨348, true, ((mkRat (116649) 250000))⟩,
    ⟨468, true, ((mkRat (320639) 1000000))⟩,
    ⟨58, true, ((mkRat (210851) 1000000))⟩,
    ⟨13, true, ((mkRat (866623) 1000000))⟩,
    ⟨357, true, ((mkRat (44597) 200000))⟩,
    ⟨368, true, ((mkRat (182423) 500000))⟩,
    ⟨369, true, ((mkRat (248549) 1000000))⟩,
    ⟨25, false, ((mkRat (236611) 1000000))⟩,
    ⟨57, false, ((mkRat (26099) 62500))⟩,
    ⟨259, true, ((mkRat (26057) 125000))⟩,
    ⟨345, true, ((mkRat (157547) 500000))⟩,
    ⟨358, true, ((mkRat (15521) 62500))⟩,
    ⟨359, true, ((mkRat (134733) 500000))⟩,
    ⟨46, true, ((mkRat (104761) 500000))⟩,
    ⟨45, false, ((mkRat (583257) 1000000))⟩,
    ⟨59, false, ((mkRat (474483) 1000000))⟩,
    ⟨458, true, ((mkRat (11877) 25000))⟩,
    ⟨459, true, ((mkRat (123831) 1000000))⟩,
    ⟨15, true, ((mkRat (29249) 62500))⟩,
    ⟨245, false, ((mkRat (70573) 250000))⟩,
    ⟨257, false, ((mkRat (5519) 15625))⟩,
    ⟨345, false, ((mkRat (369921) 1000000))⟩,
    ⟨357, false, ((mkRat (46527) 125000))⟩,
    ⟨359, false, ((mkRat (322567) 1000000))⟩,
    ⟨579, true, ((mkRat (9) 32))⟩,
    ⟨346, false, ((mkRat (322007) 1000000))⟩,
    ⟨46, false, ((mkRat (275603) 1000000))⟩,
    ⟨269, true, ((mkRat (129197) 500000))⟩,
    ⟨369, true, ((mkRat (263789) 1000000))⟩,
    ⟨239, true, ((mkRat (31901) 250000))⟩,
    ⟨259, false, ((mkRat (273199) 1000000))⟩,
    ⟨26, false, ((mkRat (531821) 1000000))⟩,
    ⟨356, false, ((mkRat (15613) 100000))⟩,
    ⟨29, false, ((mkRat (436237) 500000))⟩,
    ⟨359, false, ((mkRat (319561) 1000000))⟩,
    ⟨59, false, ((mkRat (94773) 200000))⟩,
    ⟨134, true, ((mkRat (74319) 250000))⟩,
    ⟨12, true, ((mkRat (362771) 500000))⟩,
    ⟨24, true, ((mkRat (904669) 1000000))⟩,
    ⟨25, false, ((mkRat (224167) 1000000))⟩,
    ⟨29, true, ((mkRat (411803) 500000))⟩,
    ⟨269, false, ((mkRat (153631) 500000))⟩,
    ⟨26, false, ((mkRat (13027) 25000))⟩,
    ⟨34, true, ((mkRat (913719) 1000000))⟩,
    ⟨38, true, ((mkRat (552187) 1000000))⟩,
    ⟨39, true, ((mkRat (98867) 125000))⟩,
    ⟨36, false, ((mkRat (242139) 500000))⟩,
    ⟨45, true, ((mkRat (64647) 125000))⟩,
    ⟨47, true, ((mkRat (717229) 1000000))⟩,
    ⟨56, false, ((mkRat (263019) 1000000))⟩,
    ⟨457, true, ((mkRat (498081) 1000000))⟩,
    ⟨18, true, ((mkRat (344533) 500000))⟩,
    ⟨19, true, ((mkRat (153841) 500000))⟩,
    ⟨15, true, ((mkRat (9449) 20000))⟩,
    ⟨16, true, ((mkRat (127323) 500000))⟩,
    ⟨46, true, ((mkRat (53467) 250000))⟩,
    ⟨129, true, ((mkRat (63347) 125000))⟩,
    ⟨245, true, ((mkRat (28983) 125000))⟩,
    ⟨259, true, ((mkRat (114297) 500000))⟩,
    ⟨123, true, ((mkRat (4319) 20000))⟩,
    ⟨234, true, ((mkRat (12729) 62500))⟩,
    ⟨239, true, ((mkRat (36963) 250000))⟩,
    ⟨138, true, ((mkRat (286737) 500000))⟩,
    ⟨238, true, ((mkRat (93031) 1000000))⟩,
    ⟨236, true, ((mkRat (135293) 1000000))⟩,
    ⟨249, true, ((mkRat (32361) 250000))⟩,
    ⟨49, true, ((mkRat (57259) 250000))⟩,
    ⟨25, true, ((mkRat (190357) 1000000))⟩,
    ⟨35, false, ((mkRat (28053) 200000))⟩,
    ⟨245, true, ((mkRat (125087) 500000))⟩,
    ⟨56, true, ((mkRat (233093) 1000000))⟩,
    ⟨257, true, ((mkRat (138011) 500000))⟩,
    ⟨258, true, ((mkRat (35923) 125000))⟩,
    ⟨568, true, ((mkRat (25119) 100000))⟩,
    ⟨146, true, ((mkRat (8283) 50000))⟩,
    ⟨356, true, ((mkRat (34501) 250000))⟩,
    ⟨236, false, ((mkRat (175813) 1000000))⟩,
    ⟨249, true, ((mkRat (131331) 1000000))⟩,
    ⟨49, true, ((mkRat (9289) 40000))⟩,
    ⟨145, true, ((mkRat (373707) 1000000))⟩,
    ⟨389, true, ((mkRat (33533) 100000))⟩,
    ⟨345, true, ((mkRat (350873) 1000000))⟩,
    ⟨29, true, ((mkRat (206887) 250000))⟩,
    ⟨246, true, ((mkRat (4017) 15625))⟩,
    ⟨346, true, ((mkRat (7293) 25000))⟩,
    ⟨59, true, ((mkRat (85859) 200000))⟩,
    ⟨126, false, ((mkRat (125877) 1000000))⟩,
    ⟨24, true, ((mkRat (465509) 500000))⟩,
    ⟨134, true, ((mkRat (454869) 1000000))⟩,
    ⟨135, true, ((mkRat (243453) 1000000))⟩,
    ⟨26, true, ((mkRat (60437) 125000))⟩,
    ⟨269, true, ((mkRat (70541) 250000))⟩,
    ⟨35, false, ((mkRat (61807) 500000))⟩,
    ⟨359, true, ((mkRat (37873) 125000))⟩,
    ⟨27, true, ((mkRat (591431) 1000000))⟩,
    ⟨247, false, ((mkRat (368367) 500000))⟩,
    ⟨34, false, ((mkRat (482553) 500000))⟩,
    ⟨26, true, ((mkRat (508161) 1000000))⟩,
    ⟨345, true, ((mkRat (360749) 1000000))⟩,
    ⟨46, true, ((mkRat (232339) 1000000))⟩,
    ⟨269, true, ((mkRat (282943) 1000000))⟩,
    ⟨249, false, ((mkRat (196517) 1000000))⟩,
    ⟨38, true, ((mkRat (72833) 125000))⟩,
    ⟨369, true, ((mkRat (5699) 20000))⟩,
    ⟨25, false, ((mkRat (25661) 125000))⟩,
    ⟨369, false, ((mkRat (3073) 10000))⟩,
    ⟨359, true, ((mkRat (77849) 250000))⟩,
    ⟨458, true, ((mkRat (251207) 500000))⟩,
    ⟨459, false, ((mkRat (155433) 1000000))⟩,
    ⟨138, false, ((mkRat (785071) 1000000))⟩,
    ⟨49, true, ((mkRat (25331) 100000))⟩,
    ⟨23, true, ((mkRat (109171) 1000000))⟩,
    ⟨356, true, ((mkRat (142601) 1000000))⟩,
    ⟨569, true, ((mkRat (68053) 500000))⟩,
    ⟨23, false, ((mkRat (206621) 1000000))⟩,
    ⟨45, true, ((mkRat (34109) 62500))⟩,
    ⟨24, false, ((mkRat (968063) 1000000))⟩,
    ⟨24, true, ((mkRat (39451) 40000))⟩]
theorem bittt_node_rpmmpmmppmmpEndRecords_eq : bittt_node_rpmmpmmppmmpEndRecords = bittt_node_rpmmpmmppmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmpEndArea0_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea1_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea2_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea3_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea4_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea5_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea6_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea7_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea8_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea9_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea10_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea11_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea12_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea13_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea14_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea15_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea16_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea17_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea18_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea19_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea20_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea21_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea22_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea23_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea24_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea25_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea26_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea27_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea28_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea29_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea30_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea31_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea32_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea33_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea34_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea35_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea36_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea37_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea38_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea39_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea40_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea41_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea42_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea43_checked :
    bittt_node_rpmmpmmppmmpEnd.area.checkSlice .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 bittt_node_rpmmpmmppmmpEndRecords (516,3) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmpEndArea_checked :
    bittt_node_rpmmpmmppmmpEnd.area.check .bittt bittt_node_rpmmpmmppmmpEndInput bittt_node_rpmmpmmppmmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 3)] bittt_node_rpmmpmmppmmpEndRecords_eq (by decide +kernel) bittt_node_rpmmpmmppmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmpEndArea0_checked, bittt_node_rpmmpmmppmmpEndArea1_checked, bittt_node_rpmmpmmppmmpEndArea2_checked, bittt_node_rpmmpmmppmmpEndArea3_checked, bittt_node_rpmmpmmppmmpEndArea4_checked, bittt_node_rpmmpmmppmmpEndArea5_checked, bittt_node_rpmmpmmppmmpEndArea6_checked, bittt_node_rpmmpmmppmmpEndArea7_checked, bittt_node_rpmmpmmppmmpEndArea8_checked, bittt_node_rpmmpmmppmmpEndArea9_checked, bittt_node_rpmmpmmppmmpEndArea10_checked, bittt_node_rpmmpmmppmmpEndArea11_checked, bittt_node_rpmmpmmppmmpEndArea12_checked, bittt_node_rpmmpmmppmmpEndArea13_checked, bittt_node_rpmmpmmppmmpEndArea14_checked, bittt_node_rpmmpmmppmmpEndArea15_checked, bittt_node_rpmmpmmppmmpEndArea16_checked, bittt_node_rpmmpmmppmmpEndArea17_checked, bittt_node_rpmmpmmppmmpEndArea18_checked, bittt_node_rpmmpmmppmmpEndArea19_checked, bittt_node_rpmmpmmppmmpEndArea20_checked, bittt_node_rpmmpmmppmmpEndArea21_checked, bittt_node_rpmmpmmppmmpEndArea22_checked, bittt_node_rpmmpmmppmmpEndArea23_checked, bittt_node_rpmmpmmppmmpEndArea24_checked, bittt_node_rpmmpmmppmmpEndArea25_checked, bittt_node_rpmmpmmppmmpEndArea26_checked, bittt_node_rpmmpmmppmmpEndArea27_checked, bittt_node_rpmmpmmppmmpEndArea28_checked, bittt_node_rpmmpmmppmmpEndArea29_checked, bittt_node_rpmmpmmppmmpEndArea30_checked, bittt_node_rpmmpmmppmmpEndArea31_checked, bittt_node_rpmmpmmppmmpEndArea32_checked, bittt_node_rpmmpmmppmmpEndArea33_checked, bittt_node_rpmmpmmppmmpEndArea34_checked, bittt_node_rpmmpmmppmmpEndArea35_checked, bittt_node_rpmmpmmppmmpEndArea36_checked, bittt_node_rpmmpmmppmmpEndArea37_checked, bittt_node_rpmmpmmppmmpEndArea38_checked, bittt_node_rpmmpmmppmmpEndArea39_checked, bittt_node_rpmmpmmppmmpEndArea40_checked, bittt_node_rpmmpmmppmmpEndArea41_checked, bittt_node_rpmmpmmppmmpEndArea42_checked, bittt_node_rpmmpmmppmmpEndArea43_checked]

theorem bittt_node_rpmmpmmppmmpEnd_checked : bittt_node_rpmmpmmppmmpEnd.check .bittt bittt_node_rpmmpmmppmmpEndInput (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmmpmmppmmpEndSigns_checked bittt_node_rpmmpmmppmmpEndArea_checked
  rw [← bittt_node_rpmmpmmppmmpEndRecords_eq]
  decide +kernel

def bittt_node_rpmmpmmppmmp : Branch :=
  .area bittt_node_rpmmpmmppmmpEnd

theorem bittt_node_rpmmpmmppmmp_checked : bittt_node_rpmmpmmppmmp.check .bittt [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881877) 1000000))] (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  change bittt_node_rpmmpmmppmmpEnd.check .bittt bittt_node_rpmmpmmppmmpEndInput (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rpmmpmmppmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
