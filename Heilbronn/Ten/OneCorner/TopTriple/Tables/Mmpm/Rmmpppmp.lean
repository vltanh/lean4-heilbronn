module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpppmp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmpppmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-8363073499) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-178707354029) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-244068333151) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-43080490013) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-115082064317) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-178707354029) 1000000000000)),
    .box (0, 8, 9) true ((mkRat (29157774487) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-22608519697) 200000000000)),
    .box (1, 2, 9) true ((mkRat (-107985369) 800000000)),
    .box (1, 3, 8) true ((mkRat (1144650799) 12500000000)),
    .box (1, 3, 9) true ((mkRat (-1223681037) 62500000000)),
    .box (1, 7, 8) false ((mkRat (-6725176231) 200000000000)),
    .box (2, 4, 8) false ((mkRat (383881463) 62500000000)),
    .box (2, 4, 9) false ((mkRat (2353727271) 31250000000)),
    .box (2, 6, 7) false ((mkRat (84259108623) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-27543433599) 500000000000)),
    .box (6, 8, 9) true ((mkRat (44986735289) 500000000000)),
    .line ⟨2, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨2, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .capacity ⟨(0, 7, 9), [6], 8, ((0, 7, 8), false)⟩ true ((mkRat (11222484869) 20000000000)),
    .capacity ⟨(1, 7, 8), [6], 9, ((1, 7, 9), true)⟩ false ((mkRat (121588785561) 200000000000))],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (176960724889) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (420667) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (1974190231) 20000000000))),
    (.floor (0, 1, 7) false, ((mkRat (7470625253) 20000000000))),
    (.floor (0, 1, 8) false, ((mkRat (51219151919) 200000000000))),
    (.floor (0, 1, 9) false, ((mkRat (158469044903) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (420667) 1000000))),
    (.floor (0, 2, 7) true, ((mkRat (7470625253) 20000000000))),
    (.floor (0, 2, 8) true, ((mkRat (158469044903) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (951124960071) 1000000000000))),
    (.floor (0, 3, 7) true, ((mkRat (666873) 1000000))),
    (.floor (0, 3, 9) true, ((mkRat (244068333151) 500000000000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 8) false, ((mkRat (115082064317) 250000000000))),
    (.floor (0, 4, 9) false, ((mkRat (178707354029) 1000000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (774244937) 5000000000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (570101800411) 1000000000000))),
    (.floor (1, 2, 8) true, ((mkRat (22608519697) 200000000000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [6], ((mkRat (279) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (13495490811) 62500000000))),
    (.floor (2, 3, 7) true, ((mkRat (19610734311) 200000000000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 9) true, ((mkRat (114106862767) 1000000000000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (745087437) 1250000000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (37714188661) 200000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (37714188661) 200000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (170593) 200000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988113113271) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (18063789507) 20000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (854551547857) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (18063789507) 20000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (854551547857) 1000000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (11222484869) 20000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (36696910669) 62500000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (16205735907) 25000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (890973) 1000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (21143282489) 40000000000))),
    (.cap (1, 7, 8) false .box, ((mkRat (121588785561) 200000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (793832886729) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (555335452143) 1000000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (555335452143) 1000000000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [56, 48, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (53119) 100000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [65, 43, 44], ⟨areaIndex (7, 8, 9), false, ((mkRat (46167) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [14, 18, 16, 17, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (144641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 6, 7, 8⟩), [22, 29, 23, 28, 63], ⟨areaIndex (1, 2, 6), true, ((mkRat (104503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [43, 13, 44, 12, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (7737) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [43, 25, 44, 24, 65], ⟨areaIndex (1, 3, 8), true, ((mkRat (2546) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [40, 44, 41, 43, 65], ⟨areaIndex (3, 4, 8), true, ((mkRat (32949) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [40, 2, 27, 11, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (365267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [34, 69, 38, 11, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (70159) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [48, 15, 49, 14, 66], ⟨areaIndex (0, 4, 9), true, ((mkRat (193311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 7, 8⟩), [34, 47, 39, 73, 64], ⟨areaIndex (2, 4, 8), true, ((mkRat (43713) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 7, 8, 9⟩), [39, 49, 77, 48, 66], ⟨areaIndex (2, 4, 9), true, ((mkRat (129103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 6, 7, 8⟩), [73, 45, 75, 47, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (95637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [40, 49, 73, 48, 66], ⟨areaIndex (3, 4, 9), true, ((mkRat (138293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [48, 33, 49, 32, 68], ⟨areaIndex (1, 4, 9), true, ((mkRat (9367) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 8), [26, 71, 79, 1, 29, 11, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (138743) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [42, 2, 29, 11, 72, 69, 57], ⟨areaIndex (1, 3, 6), true, ((mkRat (14121) 100000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [40, 18, 48, 82, 80, 17, 65], ⟨areaIndex (0, 4, 6), true, ((mkRat (3717) 20000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [74, 18, 75, 6, 83, 76, 55], ⟨areaIndex (1, 4, 6), true, ((mkRat (19543) 200000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 7 8), [47, 20, 43, 21, 73, 22, 64], ⟨areaIndex (1, 2, 8), true, ((mkRat (181759) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [8, 83, 38, 1, 84, 20, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (39277) 200000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [40, 29, 43, 85, 73, 28, 66], ⟨areaIndex (1, 3, 6), true, ((mkRat (154657) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 6), [11, 29, 75, 5, 84, 72, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (292617) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 2 4 6 9), [38, 33, 46, 86, 78, 29, 62], ⟨areaIndex (2, 6, 9), true, ((mkRat (103781) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 3 4 6 9), [75, 33, 46, 72, 80, 29, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (15883) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [3, 73, 29, 11, 5, 75, 60], ⟨areaIndex (0, 6, 8), true, ((mkRat (5299) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [17, 80, 19, 75, 18, 40, 53], ⟨areaIndex (6, 7, 9), true, ((mkRat (58977) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 8), [28, 73, 31, 75, 29, 40, 60], ⟨areaIndex (6, 7, 8), true, ((mkRat (44717) 250000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 8 9), [29, 80, 33, 75, 30, 73, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (49571) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [74, 53, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (405709) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [38, 87, 84], ⟨areaIndex (0, 2, 4), true, ((mkRat (95047) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [90, 87, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (196583) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [40, 11, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (148387) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [40, 11, 56], ⟨areaIndex (0, 3, 7), true, ((mkRat (148387) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [73, 11, 57], ⟨areaIndex (0, 3, 8), true, ((mkRat (228369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [80, 11, 55], ⟨areaIndex (0, 4, 9), true, ((mkRat (117433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [80, 11, 67], ⟨areaIndex (0, 3, 9), true, ((mkRat (558227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [79, 84, 92], ⟨areaIndex (0, 4, 8), true, ((mkRat (493447) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [17, 18, 93], ⟨areaIndex (0, 7, 9), true, ((mkRat (151977) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [92, 18, 95], ⟨areaIndex (0, 8, 9), true, ((mkRat (202051) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [75, 88, 85], ⟨areaIndex (1, 3, 4), true, ((mkRat (39269) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [91, 88, 30], ⟨areaIndex (1, 3, 9), true, ((mkRat (374721) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [79, 85, 29], ⟨areaIndex (1, 4, 8), true, ((mkRat (17897) 62500))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [48, 81, 32], ⟨areaIndex (1, 4, 7), true, ((mkRat (27967) 100000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [28, 29, 94], ⟨areaIndex (1, 7, 8), true, ((mkRat (91217) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [48, 46, 93], ⟨areaIndex (4, 6, 7), true, ((mkRat (151977) 500000))⟩⟩,
    ⟨.relation (.contact 0), [97], ⟨areaIndex (0, 1, 3), true, ((mkRat (95047) 200000))⟩⟩,
    ⟨.relation (.contact 0), [96], ⟨areaIndex (0, 2, 4), false, ((mkRat (405709) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [114, 38, 84, 87, 11, 34], ⟨areaIndex (3, 4, 6), true, ((mkRat (158469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [114, 38, 84, 87, 101, 36, 73], ⟨areaIndex (3, 6, 8), true, ((mkRat (7369) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [114, 38, 84, 87, 103, 37, 80], ⟨areaIndex (3, 6, 9), true, ((mkRat (170863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [53, 115, 84, 89, 104, 73], ⟨areaIndex (4, 6, 8), true, ((mkRat (4157) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [53, 115, 84, 89, 106, 44, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (142893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [55, 117, 18, 89, 2, 107, 81], ⟨areaIndex (1, 4, 6), true, ((mkRat (31461) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 3, false⟩, [56, 48, 105, 102, 7, 34, 35], ⟨areaIndex (2, 3, 9), true, ((mkRat (135683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [56, 48, 105, 102, 100, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (6199) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 9, false⟩, [59, 38, 120, 70, 108, 121, 80], ⟨areaIndex (3, 6, 9), true, ((mkRat (174009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [61, 43, 111, 72, 61], ⟨areaIndex (1, 3, 8), false, ((mkRat (86621) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [61, 43, 111, 72, 32, 122], ⟨areaIndex (7, 8, 9), true, ((mkRat (34159) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [62, 118, 29, 120, 0, 97, 10], ⟨areaIndex (0, 2, 6), true, ((mkRat (217837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [62, 118, 29, 120, 113, 11, 101], ⟨areaIndex (0, 3, 6), true, ((mkRat (101017) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [64, 48, 122, 80, 113, 2, 4], ⟨areaIndex (0, 1, 9), true, ((mkRat (186651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [64, 48, 122, 80, 11, 99], ⟨areaIndex (0, 4, 9), true, ((mkRat (240679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [64, 48, 122, 80, 100, 56], ⟨areaIndex (0, 7, 9), false, ((mkRat (110623) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [65, 125, 44, 43, 7, 9, 98], ⟨areaIndex (0, 2, 8), true, ((mkRat (190247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [65, 125, 44, 43, 40, 80], ⟨areaIndex (3, 4, 8), true, ((mkRat (139381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [65, 125, 44, 43, 115, 112, 46], ⟨areaIndex (4, 6, 8), true, ((mkRat (28887) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 4, true⟩, [66, 125, 49, 48, 110, 109], ⟨areaIndex (1, 4, 9), true, ((mkRat (94789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [66, 125, 49, 48, 40, 132], ⟨areaIndex (3, 4, 9), true, ((mkRat (139563) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [38, 126, 84], ⟨areaIndex (0, 2, 4), true, ((mkRat (496687) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [123, 127, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (671077) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [115, 88, 120], ⟨areaIndex (1, 3, 4), true, ((mkRat (43897) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [123, 88, 30], ⟨areaIndex (1, 3, 9), true, ((mkRat (210833) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [48, 134, 32], ⟨areaIndex (1, 4, 7), true, ((mkRat (280789) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [133, 120, 29], ⟨areaIndex (1, 4, 8), true, ((mkRat (363279) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 8, 9) 6), [29, 30, 119], ⟨areaIndex (1, 8, 9), true, ((mkRat (328893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [136, 113, 51, 50, 53], ⟨areaIndex (0, 1, 2), true, ((mkRat (40579) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 9⟩), [127, 128, 113, 18, 55], ⟨areaIndex (0, 1, 6), true, ((mkRat (5599) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [11, 18, 127, 129, 55], ⟨areaIndex (0, 4, 6), true, ((mkRat (217313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [132, 100, 43, 11, 64], ⟨areaIndex (0, 3, 8), true, ((mkRat (7553) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [135, 146, 44, 11, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (142983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [43, 139, 44, 24, 65], ⟨areaIndex (1, 3, 8), true, ((mkRat (46709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [34, 145, 38, 11, 114], ⟨areaIndex (3, 4, 6), true, ((mkRat (166841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [135, 99, 48, 11, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (120933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [147, 150, 49, 11, 57], ⟨areaIndex (3, 4, 9), true, ((mkRat (71989) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 7, 8, 9⟩), [48, 141, 49, 140, 66], ⟨areaIndex (1, 4, 9), true, ((mkRat (107859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 7, 9⟩), [43, 142, 44, 111, 124], ⟨areaIndex (7, 8, 9), true, ((mkRat (14897) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [116, 2, 29, 11, 148, 145, 57], ⟨areaIndex (1, 3, 6), true, ((mkRat (163853) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [138, 18, 149, 128, 154, 150, 55], ⟨areaIndex (1, 4, 6), true, ((mkRat (130589) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [136, 154, 38, 113, 145, 20, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (6141) 25000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [11, 29, 147, 144, 146, 155, 57], ⟨areaIndex (1, 3, 6), true, ((mkRat (32773) 200000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 8), [28, 147, 111, 149, 29, 40, 60], ⟨areaIndex (6, 7, 8), true, ((mkRat (213989) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [113, 133, 11, 29, 2, 116, 60], ⟨areaIndex (0, 6, 8), true, ((mkRat (12963) 50000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [113, 46, 138, 18, 2, 123, 53], ⟨areaIndex (1, 6, 9), true, ((mkRat (102421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [138, 53, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (147543) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [7, 114, 11], ⟨areaIndex (2, 3, 4), true, ((mkRat (116353) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [38, 156, 145], ⟨areaIndex (0, 2, 4), true, ((mkRat (555953) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [133, 145, 159], ⟨areaIndex (0, 4, 8), true, ((mkRat (38813) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [159, 18, 119], ⟨areaIndex (0, 8, 9), true, ((mkRat (495153) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [149, 157, 155], ⟨areaIndex (1, 3, 4), true, ((mkRat (92259) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [48, 152, 32], ⟨areaIndex (1, 4, 7), true, ((mkRat (293859) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [28, 29, 158], ⟨areaIndex (1, 7, 8), true, ((mkRat (399989) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [43, 44, 153], ⟨areaIndex (3, 7, 9), true, ((mkRat (33497) 100000))⟩⟩,
    ⟨.relation (.contact 0), [163], ⟨areaIndex (0, 1, 3), true, ((mkRat (555953) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [161], ⟨areaIndex (0, 2, 4), false, ((mkRat (147543) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 0, 3, true⟩, [171, 38, 145, 156, 7, 53], ⟨areaIndex (0, 3, 6), false, ((mkRat (545077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [171, 38, 145, 156, 11, 162], ⟨areaIndex (3, 4, 6), true, ((mkRat (188453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [171, 38, 145, 156, 146, 36, 147], ⟨areaIndex (3, 6, 8), true, ((mkRat (32097) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [171, 38, 145, 156, 137, 121, 151], ⟨areaIndex (3, 6, 9), true, ((mkRat (205939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [53, 173, 145, 127, 164, 147], ⟨areaIndex (4, 6, 8), true, ((mkRat (37471) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [53, 173, 145, 127, 165, 44, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (84849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [55, 175, 18, 127, 11, 150], ⟨areaIndex (0, 4, 6), true, ((mkRat (108937) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 7, true⟩, [55, 175, 18, 127, 100, 130], ⟨areaIndex (0, 6, 7), false, ((mkRat (278881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [55, 175, 18, 127, 2, 166, 152], ⟨areaIndex (1, 4, 6), true, ((mkRat (140107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [61, 43, 168, 148, 167, 40], ⟨areaIndex (4, 7, 8), true, ((mkRat (342233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [61, 43, 168, 148, 32, 169], ⟨areaIndex (7, 8, 9), true, ((mkRat (160087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [62, 176, 29, 180, 143, 163, 131], ⟨areaIndex (0, 2, 6), true, ((mkRat (4034) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [62, 176, 29, 180, 170, 11, 146], ⟨areaIndex (0, 3, 6), true, ((mkRat (56953) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [64, 181, 43, 147, 11, 100], ⟨areaIndex (0, 3, 8), true, ((mkRat (122531) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [64, 48, 169, 151, 11, 99], ⟨areaIndex (0, 4, 9), true, ((mkRat (30749) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [64, 48, 169, 151, 100, 56], ⟨areaIndex (0, 7, 9), false, ((mkRat (273323) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 6, false⟩, [65, 182, 44, 43, 172, 179, 18], ⟨areaIndex (0, 6, 8), false, ((mkRat (196821) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [65, 182, 44, 43, 55, 187], ⟨areaIndex (0, 8, 9), false, ((mkRat (16497) 25000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [38, 183, 178], ⟨areaIndex (0, 2, 4), true, ((mkRat (11381) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [175, 184, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (754563) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [159, 18, 177], ⟨areaIndex (0, 8, 9), true, ((mkRat (260979) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [173, 157, 180], ⟨areaIndex (1, 3, 4), true, ((mkRat (19697) 40000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [175, 157, 160], ⟨areaIndex (1, 3, 9), true, ((mkRat (18889) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [191, 2, 186, 170, 53], ⟨areaIndex (0, 1, 9), true, ((mkRat (209423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 9⟩), [184, 195, 170, 18, 55], ⟨areaIndex (0, 1, 6), true, ((mkRat (86081) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [11, 18, 184, 186, 55], ⟨areaIndex (0, 4, 6), true, ((mkRat (117333) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [162, 170, 193, 7, 53], ⟨areaIndex (1, 2, 3), true, ((mkRat (44319) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [40, 170, 193, 100, 53], ⟨areaIndex (1, 3, 7), true, ((mkRat (152043) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [151, 185, 44, 11, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (72399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [43, 191, 44, 100, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (250613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [43, 194, 44, 199, 65], ⟨areaIndex (1, 3, 8), true, ((mkRat (25799) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [162, 197, 38, 11, 171], ⟨areaIndex (3, 4, 6), true, ((mkRat (96963) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [174, 2, 29, 11, 202, 197, 57], ⟨areaIndex (1, 3, 6), true, ((mkRat (174159) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [193, 18, 203, 195, 204, 186, 55], ⟨areaIndex (1, 4, 6), true, ((mkRat (9453) 62500))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [174, 195, 29, 191, 202, 18, 189], ⟨areaIndex (1, 3, 6), true, ((mkRat (176177) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [190, 206, 38, 170, 197, 198, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (149297) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [11, 29, 200, 196, 201, 205, 57], ⟨areaIndex (1, 3, 6), true, ((mkRat (177037) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 8 9), [201, 46, 44, 197, 192, 203, 55], ⟨areaIndex (4, 6, 8), true, ((mkRat (171261) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [170, 209, 11, 29, 2, 174, 188], ⟨areaIndex (1, 3, 4), true, ((mkRat (496917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [210, 53, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (84971) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [53, 170, 50], ⟨areaIndex (1, 3, 4), false, ((mkRat (155183) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [38, 207, 197], ⟨areaIndex (0, 2, 4), true, ((mkRat (31313) 50000))⟩⟩,
    ⟨.relation (.contact 0), [213], ⟨areaIndex (0, 1, 3), true, ((mkRat (31313) 50000))⟩⟩,
    ⟨.relation (.contact 0), [211], ⟨areaIndex (0, 2, 4), false, ((mkRat (84971) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 1, 3, true⟩, [215, 38, 197, 207, 214, 198, 212], ⟨areaIndex (1, 3, 6), false, ((mkRat (87323) 500000))⟩⟩]⟩, .interval 208 216⟩

def mmpm_node_rmmpppmpEndInput : Box := [((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]

def mmpm_node_rmmpppmpEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))

def mmpm_node_rmmpppmpEndSignData1 : List SignStep := (mmpm_node_rmmpppmpEnd.signs.drop 0).take 8
def mmpm_node_rmmpppmpEndFacts1 : List SFact := mmpm_node_rmmpppmpEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmpEndFacts0
theorem mmpm_node_rmmpppmpEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts0 mmpm_node_rmmpppmpEndSignData1 = some mmpm_node_rmmpppmpEndFacts1 := by
  decide +kernel

def mmpm_node_rmmpppmpEndSignData2 : List SignStep := (mmpm_node_rmmpppmpEnd.signs.drop 8).take 8
def mmpm_node_rmmpppmpEndFacts2 : List SFact := mmpm_node_rmmpppmpEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmpEndFacts1
theorem mmpm_node_rmmpppmpEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts1 mmpm_node_rmmpppmpEndSignData2 = some mmpm_node_rmmpppmpEndFacts2 := by
  decide +kernel

def mmpm_node_rmmpppmpEndSignData3 : List SignStep := (mmpm_node_rmmpppmpEnd.signs.drop 16).take 8
def mmpm_node_rmmpppmpEndFacts3 : List SFact := mmpm_node_rmmpppmpEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmpEndFacts2
theorem mmpm_node_rmmpppmpEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts2 mmpm_node_rmmpppmpEndSignData3 = some mmpm_node_rmmpppmpEndFacts3 := by
  decide +kernel

def mmpm_node_rmmpppmpEndSignData4 : List SignStep := (mmpm_node_rmmpppmpEnd.signs.drop 24).take 7
def mmpm_node_rmmpppmpEndFacts4 : List SFact := mmpm_node_rmmpppmpEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmpEndFacts3
theorem mmpm_node_rmmpppmpEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts3 mmpm_node_rmmpppmpEndSignData4 = some mmpm_node_rmmpppmpEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts0 mmpm_node_rmmpppmpEnd.signs = some mmpm_node_rmmpppmpEndFacts4 := by
  let chunks := mmpm_node_rmmpppmpEndSignData1 ++ (mmpm_node_rmmpppmpEndSignData2 ++ (mmpm_node_rmmpppmpEndSignData3 ++ (mmpm_node_rmmpppmpEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmpppmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts0 steps = some mmpm_node_rmmpppmpEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmpppmpEndSigns1_checked (replaySigns_compose mmpm_node_rmmpppmpEndSigns2_checked (replaySigns_compose mmpm_node_rmmpppmpEndSigns3_checked (mmpm_node_rmmpppmpEndSigns4_checked))))

theorem mmpm_node_rmmpppmpEndSeeds0_checked :
    (listSlice mmpm_node_rmmpppmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndSeeds1_checked :
    (listSlice mmpm_node_rmmpppmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndSeeds2_checked :
    (listSlice mmpm_node_rmmpppmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndSeeds3_checked :
    (listSlice mmpm_node_rmmpppmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndSeeds4_checked :
    (listSlice mmpm_node_rmmpppmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndSeeds5_checked :
    (listSlice mmpm_node_rmmpppmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndSeeds6_checked :
    (listSlice mmpm_node_rmmpppmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndSeeds7_checked :
    (listSlice mmpm_node_rmmpppmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndSeeds8_checked :
    (listSlice mmpm_node_rmmpppmpEnd.area.seeds (64,3)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndSeeds_checked : mmpm_node_rmmpppmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppmpEndSeeds0_checked, mmpm_node_rmmpppmpEndSeeds1_checked, mmpm_node_rmmpppmpEndSeeds2_checked, mmpm_node_rmmpppmpEndSeeds3_checked, mmpm_node_rmmpppmpEndSeeds4_checked, mmpm_node_rmmpppmpEndSeeds5_checked, mmpm_node_rmmpppmpEndSeeds6_checked, mmpm_node_rmmpppmpEndSeeds7_checked, mmpm_node_rmmpppmpEndSeeds8_checked]

def mmpm_node_rmmpppmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (176960724889) 1000000000000))⟩,
    ⟨13, true, ((mkRat (420667) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (1974190231) 20000000000))⟩,
    ⟨17, true, ((mkRat (7470625253) 20000000000))⟩,
    ⟨18, true, ((mkRat (51219151919) 200000000000))⟩,
    ⟨19, true, ((mkRat (158469044903) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (420667) 1000000))⟩,
    ⟨27, true, ((mkRat (7470625253) 20000000000))⟩,
    ⟨28, true, ((mkRat (158469044903) 1000000000000))⟩,
    ⟨34, true, ((mkRat (951124960071) 1000000000000))⟩,
    ⟨37, true, ((mkRat (666873) 1000000))⟩,
    ⟨39, true, ((mkRat (244068333151) 500000000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (115082064317) 250000000000))⟩,
    ⟨49, true, ((mkRat (178707354029) 1000000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (774244937) 5000000000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨127, true, ((mkRat (570101800411) 1000000000000))⟩,
    ⟨128, true, ((mkRat (22608519697) 200000000000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (279) 1000))⟩,
    ⟨234, true, ((mkRat (13495490811) 62500000000))⟩,
    ⟨237, true, ((mkRat (19610734311) 200000000000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (114106862767) 1000000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (745087437) 1250000000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (37714188661) 200000000000))⟩,
    ⟨23, false, ((mkRat (37714188661) 200000000000))⟩,
    ⟨24, false, ((mkRat (170593) 200000))⟩,
    ⟨34, false, ((mkRat (988113113271) 1000000000000))⟩,
    ⟨37, false, ((mkRat (18063789507) 20000000000))⟩,
    ⟨39, false, ((mkRat (854551547857) 1000000000000))⟩,
    ⟨47, false, ((mkRat (18063789507) 20000000000))⟩,
    ⟨48, false, ((mkRat (854551547857) 1000000000000))⟩,
    ⟨79, false, ((mkRat (11222484869) 20000000000))⟩,
    ⟨124, false, ((mkRat (36696910669) 62500000000))⟩,
    ⟨134, false, ((mkRat (16205735907) 25000000000))⟩,
    ⟨137, false, ((mkRat (890973) 1000000))⟩,
    ⟨148, false, ((mkRat (21143282489) 40000000000))⟩,
    ⟨178, false, ((mkRat (121588785561) 200000000000))⟩,
    ⟨347, false, ((mkRat (793832886729) 1000000000000))⟩,
    ⟨379, false, ((mkRat (555335452143) 1000000000000))⟩,
    ⟨478, false, ((mkRat (555335452143) 1000000000000))⟩,
    ⟨49, false, ((mkRat (53119) 100000))⟩,
    ⟨789, false, ((mkRat (46167) 125000))⟩,
    ⟨46, true, ((mkRat (144641) 1000000))⟩,
    ⟨126, true, ((mkRat (104503) 1000000))⟩,
    ⟨38, true, ((mkRat (7737) 40000))⟩,
    ⟨138, true, ((mkRat (2546) 15625))⟩,
    ⟨348, true, ((mkRat (32949) 250000))⟩,
    ⟨134, true, ((mkRat (365267) 1000000))⟩,
    ⟨346, true, ((mkRat (70159) 500000))⟩,
    ⟨49, true, ((mkRat (193311) 1000000))⟩,
    ⟨248, true, ((mkRat (43713) 250000))⟩,
    ⟨249, true, ((mkRat (129103) 1000000))⟩,
    ⟨468, true, ((mkRat (95637) 1000000))⟩,
    ⟨349, true, ((mkRat (138293) 1000000))⟩,
    ⟨149, true, ((mkRat (9367) 100000))⟩,
    ⟨36, true, ((mkRat (138743) 500000))⟩,
    ⟨136, true, ((mkRat (14121) 100000))⟩,
    ⟨46, true, ((mkRat (3717) 20000))⟩,
    ⟨146, true, ((mkRat (19543) 200000))⟩,
    ⟨128, true, ((mkRat (181759) 1000000))⟩,
    ⟨26, true, ((mkRat (39277) 200000))⟩,
    ⟨136, true, ((mkRat (154657) 1000000))⟩,
    ⟨36, true, ((mkRat (292617) 1000000))⟩,
    ⟨269, true, ((mkRat (103781) 1000000))⟩,
    ⟨369, true, ((mkRat (15883) 125000))⟩,
    ⟨68, true, ((mkRat (5299) 25000))⟩,
    ⟨679, true, ((mkRat (58977) 500000))⟩,
    ⟨678, true, ((mkRat (44717) 250000))⟩,
    ⟨689, true, ((mkRat (49571) 500000))⟩,
    ⟨13, false, ((mkRat (405709) 500000))⟩,
    ⟨24, true, ((mkRat (95047) 200000))⟩,
    ⟨29, true, ((mkRat (196583) 500000))⟩,
    ⟨47, true, ((mkRat (148387) 200000))⟩,
    ⟨37, true, ((mkRat (148387) 200000))⟩,
    ⟨38, true, ((mkRat (228369) 1000000))⟩,
    ⟨49, true, ((mkRat (117433) 500000))⟩,
    ⟨39, true, ((mkRat (558227) 1000000))⟩,
    ⟨48, true, ((mkRat (493447) 1000000))⟩,
    ⟨79, true, ((mkRat (151977) 500000))⟩,
    ⟨89, true, ((mkRat (202051) 500000))⟩,
    ⟨134, true, ((mkRat (39269) 100000))⟩,
    ⟨139, true, ((mkRat (374721) 1000000))⟩,
    ⟨148, true, ((mkRat (17897) 62500))⟩,
    ⟨147, true, ((mkRat (27967) 100000))⟩,
    ⟨178, true, ((mkRat (91217) 250000))⟩,
    ⟨467, true, ((mkRat (151977) 500000))⟩,
    ⟨13, true, ((mkRat (95047) 200000))⟩,
    ⟨24, false, ((mkRat (405709) 500000))⟩,
    ⟨346, true, ((mkRat (158469) 1000000))⟩,
    ⟨368, true, ((mkRat (7369) 62500))⟩,
    ⟨369, true, ((mkRat (170863) 1000000))⟩,
    ⟨468, true, ((mkRat (4157) 40000))⟩,
    ⟨689, true, ((mkRat (142893) 1000000))⟩,
    ⟨146, true, ((mkRat (31461) 250000))⟩,
    ⟨239, true, ((mkRat (135683) 1000000))⟩,
    ⟨379, true, ((mkRat (6199) 20000))⟩,
    ⟨369, true, ((mkRat (174009) 1000000))⟩,
    ⟨138, false, ((mkRat (86621) 200000))⟩,
    ⟨789, true, ((mkRat (34159) 250000))⟩,
    ⟨26, true, ((mkRat (217837) 1000000))⟩,
    ⟨36, true, ((mkRat (101017) 250000))⟩,
    ⟨19, true, ((mkRat (186651) 1000000))⟩,
    ⟨49, true, ((mkRat (240679) 1000000))⟩,
    ⟨79, false, ((mkRat (110623) 200000))⟩,
    ⟨28, true, ((mkRat (190247) 1000000))⟩,
    ⟨348, true, ((mkRat (139381) 1000000))⟩,
    ⟨468, true, ((mkRat (28887) 200000))⟩,
    ⟨149, true, ((mkRat (94789) 1000000))⟩,
    ⟨349, true, ((mkRat (139563) 1000000))⟩,
    ⟨24, true, ((mkRat (496687) 1000000))⟩,
    ⟨39, true, ((mkRat (671077) 1000000))⟩,
    ⟨134, true, ((mkRat (43897) 100000))⟩,
    ⟨139, true, ((mkRat (210833) 500000))⟩,
    ⟨147, true, ((mkRat (280789) 1000000))⟩,
    ⟨148, true, ((mkRat (363279) 1000000))⟩,
    ⟨189, true, ((mkRat (328893) 1000000))⟩,
    ⟨12, true, ((mkRat (40579) 200000))⟩,
    ⟨16, true, ((mkRat (5599) 40000))⟩,
    ⟨46, true, ((mkRat (217313) 1000000))⟩,
    ⟨38, true, ((mkRat (7553) 31250))⟩,
    ⟨348, true, ((mkRat (142983) 1000000))⟩,
    ⟨138, true, ((mkRat (46709) 250000))⟩,
    ⟨346, true, ((mkRat (166841) 1000000))⟩,
    ⟨49, true, ((mkRat (120933) 500000))⟩,
    ⟨349, true, ((mkRat (71989) 500000))⟩,
    ⟨149, true, ((mkRat (107859) 1000000))⟩,
    ⟨789, true, ((mkRat (14897) 100000))⟩,
    ⟨136, true, ((mkRat (163853) 1000000))⟩,
    ⟨146, true, ((mkRat (130589) 1000000))⟩,
    ⟨26, true, ((mkRat (6141) 25000))⟩,
    ⟨136, true, ((mkRat (32773) 200000))⟩,
    ⟨678, true, ((mkRat (213989) 1000000))⟩,
    ⟨68, true, ((mkRat (12963) 50000))⟩,
    ⟨169, true, ((mkRat (102421) 1000000))⟩,
    ⟨13, false, ((mkRat (147543) 200000))⟩,
    ⟨234, true, ((mkRat (116353) 500000))⟩,
    ⟨24, true, ((mkRat (555953) 1000000))⟩,
    ⟨48, true, ((mkRat (38813) 62500))⟩,
    ⟨89, true, ((mkRat (495153) 1000000))⟩,
    ⟨134, true, ((mkRat (92259) 200000))⟩,
    ⟨147, true, ((mkRat (293859) 1000000))⟩,
    ⟨178, true, ((mkRat (399989) 1000000))⟩,
    ⟨379, true, ((mkRat (33497) 100000))⟩,
    ⟨13, true, ((mkRat (555953) 1000000))⟩,
    ⟨24, false, ((mkRat (147543) 200000))⟩,
    ⟨36, false, ((mkRat (545077) 1000000))⟩,
    ⟨346, true, ((mkRat (188453) 1000000))⟩,
    ⟨368, true, ((mkRat (32097) 250000))⟩,
    ⟨369, true, ((mkRat (205939) 1000000))⟩,
    ⟨468, true, ((mkRat (37471) 250000))⟩,
    ⟨689, true, ((mkRat (84849) 500000))⟩,
    ⟨46, true, ((mkRat (108937) 500000))⟩,
    ⟨67, false, ((mkRat (278881) 1000000))⟩,
    ⟨146, true, ((mkRat (140107) 1000000))⟩,
    ⟨478, true, ((mkRat (342233) 1000000))⟩,
    ⟨789, true, ((mkRat (160087) 1000000))⟩,
    ⟨26, true, ((mkRat (4034) 15625))⟩,
    ⟨36, true, ((mkRat (56953) 125000))⟩,
    ⟨38, true, ((mkRat (122531) 500000))⟩,
    ⟨49, true, ((mkRat (30749) 125000))⟩,
    ⟨79, false, ((mkRat (273323) 500000))⟩,
    ⟨68, false, ((mkRat (196821) 500000))⟩,
    ⟨89, false, ((mkRat (16497) 25000))⟩,
    ⟨24, true, ((mkRat (11381) 20000))⟩,
    ⟨39, true, ((mkRat (754563) 1000000))⟩,
    ⟨89, true, ((mkRat (260979) 500000))⟩,
    ⟨134, true, ((mkRat (19697) 40000))⟩,
    ⟨139, true, ((mkRat (18889) 40000))⟩,
    ⟨19, true, ((mkRat (209423) 1000000))⟩,
    ⟨16, true, ((mkRat (86081) 500000))⟩,
    ⟨46, true, ((mkRat (117333) 500000))⟩,
    ⟨123, true, ((mkRat (44319) 250000))⟩,
    ⟨137, true, ((mkRat (152043) 200000))⟩,
    ⟨348, true, ((mkRat (72399) 500000))⟩,
    ⟨38, true, ((mkRat (250613) 1000000))⟩,
    ⟨138, true, ((mkRat (25799) 125000))⟩,
    ⟨346, true, ((mkRat (96963) 500000))⟩,
    ⟨136, true, ((mkRat (174159) 1000000))⟩,
    ⟨146, true, ((mkRat (9453) 62500))⟩,
    ⟨136, true, ((mkRat (176177) 1000000))⟩,
    ⟨26, true, ((mkRat (149297) 500000))⟩,
    ⟨136, true, ((mkRat (177037) 1000000))⟩,
    ⟨468, true, ((mkRat (171261) 1000000))⟩,
    ⟨134, true, ((mkRat (496917) 1000000))⟩,
    ⟨13, false, ((mkRat (84971) 125000))⟩,
    ⟨134, false, ((mkRat (155183) 250000))⟩,
    ⟨24, true, ((mkRat (31313) 50000))⟩,
    ⟨13, true, ((mkRat (31313) 50000))⟩,
    ⟨24, false, ((mkRat (84971) 125000))⟩,
    ⟨136, false, ((mkRat (87323) 500000))⟩]
theorem mmpm_node_rmmpppmpEndRecords_eq : mmpm_node_rmmpppmpEndRecords = mmpm_node_rmmpppmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmpppmpEndArea0_checked :
    mmpm_node_rmmpppmpEnd.area.checkSlice .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 mmpm_node_rmmpppmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndArea1_checked :
    mmpm_node_rmmpppmpEnd.area.checkSlice .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 mmpm_node_rmmpppmpEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndArea2_checked :
    mmpm_node_rmmpppmpEnd.area.checkSlice .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 mmpm_node_rmmpppmpEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndArea3_checked :
    mmpm_node_rmmpppmpEnd.area.checkSlice .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 mmpm_node_rmmpppmpEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndArea4_checked :
    mmpm_node_rmmpppmpEnd.area.checkSlice .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 mmpm_node_rmmpppmpEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndArea5_checked :
    mmpm_node_rmmpppmpEnd.area.checkSlice .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 mmpm_node_rmmpppmpEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndArea6_checked :
    mmpm_node_rmmpppmpEnd.area.checkSlice .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 mmpm_node_rmmpppmpEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndArea7_checked :
    mmpm_node_rmmpppmpEnd.area.checkSlice .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 mmpm_node_rmmpppmpEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndArea8_checked :
    mmpm_node_rmmpppmpEnd.area.checkSlice .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 mmpm_node_rmmpppmpEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndArea9_checked :
    mmpm_node_rmmpppmpEnd.area.checkSlice .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 mmpm_node_rmmpppmpEndRecords (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndArea10_checked :
    mmpm_node_rmmpppmpEnd.area.checkSlice .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 mmpm_node_rmmpppmpEndRecords (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndArea11_checked :
    mmpm_node_rmmpppmpEnd.area.checkSlice .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 mmpm_node_rmmpppmpEndRecords (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndArea12_checked :
    mmpm_node_rmmpppmpEnd.area.checkSlice .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 mmpm_node_rmmpppmpEndRecords (144,6) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmpEndArea_checked :
    mmpm_node_rmmpppmpEnd.area.check .mmpm mmpm_node_rmmpppmpEndInput mmpm_node_rmmpppmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmpppmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 6)] mmpm_node_rmmpppmpEndRecords_eq (by decide +kernel) mmpm_node_rmmpppmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppmpEndArea0_checked, mmpm_node_rmmpppmpEndArea1_checked, mmpm_node_rmmpppmpEndArea2_checked, mmpm_node_rmmpppmpEndArea3_checked, mmpm_node_rmmpppmpEndArea4_checked, mmpm_node_rmmpppmpEndArea5_checked, mmpm_node_rmmpppmpEndArea6_checked, mmpm_node_rmmpppmpEndArea7_checked, mmpm_node_rmmpppmpEndArea8_checked, mmpm_node_rmmpppmpEndArea9_checked, mmpm_node_rmmpppmpEndArea10_checked, mmpm_node_rmmpppmpEndArea11_checked, mmpm_node_rmmpppmpEndArea12_checked]

theorem mmpm_node_rmmpppmpEnd_checked : mmpm_node_rmmpppmpEnd.check .mmpm mmpm_node_rmmpppmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmpppmpEndSigns_checked mmpm_node_rmmpppmpEndArea_checked
  rw [← mmpm_node_rmmpppmpEndRecords_eq]
  decide +kernel

def mmpm_node_rmmpppmp : Branch :=
  .area mmpm_node_rmmpppmpEnd

theorem mmpm_node_rmmpppmp_checked : mmpm_node_rmmpppmp.check .mmpm [((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))) = true := by
  change mmpm_node_rmmpppmpEnd.check .mmpm mmpm_node_rmmpppmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))) = true
  rw [mmpm_node_rmmpppmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
